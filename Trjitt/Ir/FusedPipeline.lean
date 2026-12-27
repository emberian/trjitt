import Trjitt.Ir.FrameOps
import Trjitt.Ir.DirectEntries
import Trjitt.Ir.StackAliasFold
import Trjitt.Ir.QuickMacroFusion
import Trjitt.AxiomGate
import Trjitt.FastByteSlab
import Trjitt.ArenaSlabs
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.PackedSem
import Trjitt.Ir.OpMeta
import Trjitt.Ir.CfgSummary
import Trjitt.Ir.PassBase
import Trjitt.Ir.DomWindowHoist
import Trjitt.Ir.DeadStoreAndCopyDce
import Trjitt.Ir.MacroRules
import Trjitt.Backend.BitVecBridges

/-!
# Verified Mealy-Transducer Pass Fusion & Single-CFG Optimizer (`Trjitt.Ir.FusedPipeline`)

Eliminates the 6× redundant `(cfg, flow, mprot, RPO)` rebuilds, 6× `IrOpView` slot decodes,
unmasked empty-table `kill`/`meet` allocations, and `RC = 2` slab clones across the IR
optimization pipeline via two orthogonal verified constructions:

1. **Generic Verified Mealy-Transducer Product Combinator (`HeaderRpoSpec` / `HeaderRpoSpec.fuse`):**
   - Captures any forward RPO dataflow analysis + single-slot rewriter whose `holds`, `rewriteOp`,
     and `transferOp` depend solely on `(p.version, p.cfg)` (`ProgHeaderEq`), together with an
     explicit fused `@[inline] stepOp : PackedIrProg → State → IrOpView → IrOpView × State`
     witness (`stepOp_eq : stepOp p s op = (rewriteOp p s op, transferOp p s op)`) so composed
     passes never recompute intermediate rewrites.
   - `HeaderRpoSpec.fuse (A B : HeaderRpoSpec) : HeaderRpoSpec` proves product soundness once
     and feeds `A`'s rewritten output `op1` directly into `B` in registers within a single RPO walk.
   - Generic flow/macro-protection transfer theorems (`exactFlowSound_of_headerRpo`,
     `macroProtected_of_headerRpo`) transfer `ExactFlowSound` and `FusedMacroProtectedSpec` across
     any fused transducer with zero runtime cost.
2. **4-Way Fused Active-Masked Forward Transducer (`fusedForwardSpec`):**
   - `fastCopyPropSpec` (`FastCopyTable := UInt64` — 11 × 4-bit nibbles packed in one unboxed
     register word: `0` heap bytes, `0` allocations, `O(1)` `t == 0` fast-exit everywhere).
   - `fastAffineOriginsSpec` (`FastOriginTable`: 92-byte C-slab `baReadU64LE`/`baReadU32LE` with
     `UInt32` active bitmask at byte 88, `O(1)` empty fast-exit, `m >>> k == 0` early-exit loops,
     and `0`-alloc `meet` whenever disjoint or no entries agree).
   - `fastSpillForwardSpec` (`FastSlotTable`: 68-byte C-slab `baReadU32LE` with `UInt32` active
     bitmask at byte 64, `O(1)` empty fast-exit, `m >>> k == 0` early-exit kill/overlap loops,
     and `0`-alloc `meet`).
   - `fastRedStoreElimSpec` (same 68-byte active-masked `FastSlotTable` tracking writable `[r10+off]`
     `.b8` slots, upgraded to full cross-block RPO + 2-predecessor diamond `meet`).
3. **Single Shared `(cfg, flow, mprot)` Pipeline (`optimizePackedFused`):**
   - Computes `(cfg, flow, mprot)` **ONCE** (`buildFusedCfg`, `buildExactFlow`, `buildFusedMacroProt`).
   - Runs `fusedForwardSpec` in **ONE** RPO walk using `RC = 1` FBIP destructuring (`setSlotLinear`,
     `bitSetSetLinear`, erased `Ghost` proofs, zero `p` retention across writes).
   - Runs `runFusedFrameWinAccWith` (single-pass `r10` frame lowering + candidate-only dual-window
     rewriting reusing `cfg` & `mprot`), `DomWindowHoist.rewriteDomWindowsWith` (reusing the SAME
     `cfg` & `flow`), and `DeadStoreAndCopyDce.deadDefElimPass` (`FastLiveness` sparse worklist).

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO custom `axiom`,
ZERO `bv_decide`, ZERO `native_decide`, ZERO `Array (Option ...)`, ZERO runtime validators.
-/

namespace Trjitt.Ir.FusedPipeline

open Trjitt.Sbpf
open Trjitt.FastByteSlab
open Trjitt.ArenaSlabs
open Trjitt.Ir
open Trjitt.Ir.DeadStoreAndCopyDce
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges

/-! ## 0. FBIP `RC = 1` Linear Slab Primitives & Pure-Kernel Bit-Mask Lemmas -/

/-- Destructuring `RC = 1` linear slot writer: unpacks `PackedIrProg` before mutating `slots`
    via 1-instruction `baWriteU64LE` so `slots` stays exclusive (`0` full-program `memcpy`!). -/
@[inline] def setSlotLinear (p : PackedIrProg) (pc : Nat) (op : IrOpView) : PackedIrProg :=
  match p with
  | ⟨version, cfg, entryPc, numSlots, slots, leaders, rawText⟩ =>
    let base := 16 * pc
    if base + 16 ≤ slots.size then
      let (lo, hi) := op.encodeSlot
      let s1 := baWriteU64LE slots base lo
      let s2 := baWriteU64LE s1 (base + 8) hi
      ⟨version, cfg, entryPc, numSlots, s2, leaders, rawText⟩
    else
      ⟨version, cfg, entryPc, numSlots, slots, leaders, rawText⟩

theorem setSlotLinear_eq_setSlot (p : PackedIrProg) (pc : Nat) (op : IrOpView) :
    setSlotLinear p pc op = p.setSlot pc op := by
  rw [PackedIrProg.setSlot_eq_fast]
  cases p
  rfl

/-- Destructuring `RC = 1` linear `BitSet.set`: unpacks `BitSet` before mutating `bytes`
    so `vis` / `mprot` never trigger `RC = 2` `ByteArray` clones. -/
@[inline] def bitSetSetLinear (bs : BitSet) (idx : Nat) : BitSet :=
  match bs with
  | ⟨numBits, bytes⟩ =>
    let byteIdx := idx / 8
    let bitIdx  := (idx % 8).toUInt8
    if byteIdx < bytes.size then
      let cur := bytes.get! byteIdx
      ⟨numBits, bytes.set! byteIdx (cur ||| ((1 : UInt8) <<< bitIdx))⟩
    else
      ⟨numBits, bytes⟩

theorem bitSetSetLinear_eq_set (bs : BitSet) (idx : Nat) :
    bitSetSetLinear bs idx = bs.set idx := by
  cases bs
  rfl

/-- Exact single-op flow-edge relation (equals `HasFlowEdge p q tgt` when `op = p.getSlot q`). -/
def hasFlowEdgeOp (op : IrOpView) (q tgt : Nat) : Prop :=
  match op with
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

theorem hasFlowEdgeOp_eq_hasFlowEdge (p : PackedIrProg) (q tgt : Nat) :
    hasFlowEdgeOp (p.getSlot q) q tgt = HasFlowEdge p q tgt := rfl

@[inline] private def fMaskBit32 (i : Nat) : UInt32 :=
  (1 : UInt32) <<< i.toUInt32

private theorem fMaskBit32_getLsbD (i k : Nat) (hi : i < 32) (hk : k < 32) :
    (fMaskBit32 i).toBitVec.getLsbD k = decide (k = i) := by
  unfold fMaskBit32
  rw [UInt32.toBitVec_shiftLeft]
  have hi32 : (i.toUInt32.toBitVec % 32#32).toNat = i := by
    rw [BitVec.toNat_umod]
    change (i % 2 ^ 32) % 32 = i
    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 32), Nat.mod_eq_of_lt hi]
  change ((1 : UInt32).toBitVec <<< (i.toUInt32.toBitVec % 32#32).toNat).getLsbD k = decide (k = i)
  rw [hi32, BitVec.getLsbD_shiftLeft]
  by_cases hlt : k < i
  · simp [hk, hlt, show k ≠ i by omega]
  · by_cases heq : k = i
    · subst heq; simp [hk]
    · simp [hk, hlt, heq]; omega

private theorem fMaskBit32_and_bne_zero_iff (m : UInt32) (i : Nat) (hi : i < 32) :
    ((m &&& fMaskBit32 i) != 0) = m.toBitVec.getLsbD i := by
  cases hb : m.toBitVec.getLsbD i with
  | false =>
    have h0 : m &&& fMaskBit32 i = 0 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, fMaskBit32_getLsbD i k hi hk]
      by_cases he : k = i
      · subst he; simp [hb]
      · simp [he]
    rw [h0]; rfl
  | true =>
    have hne : m &&& fMaskBit32 i ≠ 0 := fun h0 => by
      have hg := congrArg (fun x : UInt32 => x.toBitVec.getLsbD i) h0
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, fMaskBit32_getLsbD i i hi hi, hb] at hg
      simp at hg
    simp [bne_iff_ne, hne]

private theorem fMaskBit32_set_self (m : UInt32) (i : Nat) (hi : i < 32) :
    (((m ||| fMaskBit32 i) &&& fMaskBit32 i) != 0) = true := by
  rw [fMaskBit32_and_bne_zero_iff _ i hi, UInt32.toBitVec_or, BitVec.getLsbD_or,
      fMaskBit32_getLsbD i i hi hi]
  simp

private theorem fMaskBit32_clear_self (m : UInt32) (i : Nat) (hi : i < 32) :
    (((m &&& ~~~fMaskBit32 i) &&& fMaskBit32 i) != 0) = false := by
  have hnot : (~~~fMaskBit32 i).toBitVec = ~~~(fMaskBit32 i).toBitVec := rfl
  rw [fMaskBit32_and_bne_zero_iff _ i hi, UInt32.toBitVec_and, BitVec.getLsbD_and,
      hnot, BitVec.getLsbD_not, fMaskBit32_getLsbD i i hi hi]
  simp

private theorem fMaskBit32_set_ne (m : UInt32) (i j : Nat) (hi : i < 32) (hj : j < 32) (hne : i ≠ j) :
    (((m ||| fMaskBit32 i) &&& fMaskBit32 j) != 0) = ((m &&& fMaskBit32 j) != 0) := by
  rw [fMaskBit32_and_bne_zero_iff _ j hj, fMaskBit32_and_bne_zero_iff _ j hj,
      UInt32.toBitVec_or, BitVec.getLsbD_or, fMaskBit32_getLsbD i j hi hj]
  simp [Ne.symm hne]

private theorem fMaskBit32_clear_ne (m : UInt32) (i j : Nat) (hi : i < 32) (hj : j < 32) (hne : i ≠ j) :
    (((m &&& ~~~fMaskBit32 i) &&& fMaskBit32 j) != 0) = ((m &&& fMaskBit32 j) != 0) := by
  have hnot : (~~~fMaskBit32 i).toBitVec = ~~~(fMaskBit32 i).toBitVec := rfl
  rw [fMaskBit32_and_bne_zero_iff _ j hj, fMaskBit32_and_bne_zero_iff _ j hj,
      UInt32.toBitVec_and, BitVec.getLsbD_and, hnot, BitVec.getLsbD_not,
      fMaskBit32_getLsbD i j hi hj]
  simp [Ne.symm hne, hj]

/-- Early-exit bit-scan lemma: if `m >>> k = 0`, then bit `j` of `m` is `0` for all `k ≤ j < 32`. -/
private theorem u32_shr_eq_zero_bit_false (m : UInt32) (k j : Nat)
    (hk : k < 32) (hj : j < 32) (hle : k ≤ j)
    (hz : m >>> k.toUInt32 = 0) :
    ((m &&& fMaskBit32 j) != 0) = false := by
  rw [fMaskBit32_and_bne_zero_iff m j hj]
  have h0 := congrArg (fun x : UInt32 => x.toBitVec.getLsbD (j - k)) hz
  rw [UInt32.toBitVec_shiftRight] at h0
  have hkm : (k.toUInt32.toBitVec % 32#32).toNat = k := by
    rw [BitVec.toNat_umod]
    change (k % 2 ^ 32) % 32 = k
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt hk]
  have h0' : (m.toBitVec >>> (k.toUInt32.toBitVec % 32#32).toNat).getLsbD (j - k) = false := by
    simpa using h0
  rw [hkm, BitVec.getLsbD_ushiftRight, show k + (j - k) = j by omega] at h0'
  exact h0'

private theorem baReadU32LE_zeroByteArray_fp (n off : Nat) :
    baReadU32LE (zeroByteArray n) off = 0 := by
  unfold baReadU32LE
  split
  · simp only [zeroByteArray_get!]; rfl
  · rfl

private theorem baReadU64LE_baWriteU32LE_disjoint (b : ByteArray) (off4 off8 : Nat) (v : UInt32)
    (hdisj : off4 + 4 ≤ off8 ∨ off8 + 8 ≤ off4) :
    baReadU64LE (baWriteU32LE b off4 v) off8 = baReadU64LE b off8 := by
  unfold baReadU64LE
  rw [baWriteU32LE_size]
  split
  · rw [baReadU32LE_write_disjoint b off4 off8 v (by omega),
        baReadU32LE_write_disjoint b off4 (off8 + 4) v (by omega)]
  · rfl

private theorem baReadU32LE_baWriteU64LE_disjoint (b : ByteArray) (off8 off4 : Nat) (v : UInt64)
    (hdisj : off8 + 8 ≤ off4 ∨ off4 + 4 ≤ off8) :
    baReadU32LE (baWriteU64LE b off8 v) off4 = baReadU32LE b off4 := by
  unfold baReadU32LE
  rw [baWriteU64LE_size]
  split
  · repeat rw [baWriteU64LE_get!_out b off8 _ v (by omega)]
  · rfl

private theorem uint8_ofNat_toNat_fp (x : UInt8) : x.toNat.toUInt8 = x := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change x.toNat % 256 = x.toNat
  exact Nat.mod_eq_of_lt x.toBitVec.isLt

private theorem irOpView_beq_refl_fp (op : IrOpView) : (op == op) = true := by
  have hAlu : ∀ x : AluOp, (x == x) = true := fun x => by cases x <;> rfl
  have hMem : ∀ x : MemWidth, (x == x) = true := fun x => by cases x <;> rfl
  have hJmp : ∀ x : JmpCond, (x == x) = true := fun x => by cases x <;> rfl
  have hEnd : ∀ x : EndianKind, (x == x) = true := fun x => by cases x <;> rfl
  have hMac : ∀ x : MacroKind, (x == x) = true := fun x => by cases x <;> rfl
  have hI16 : ∀ x : Int16, (x == x) = true := fun x => by cases x; simp [BEq.beq]
  have hI32 : ∀ x : Int32, (x == x) = true := fun x => by cases x; simp [BEq.beq]
  cases op <;> (
    change instBEqIrOpView.beq _ _ = true
    unfold instBEqIrOpView.beq
    split
    · simp only [hAlu, hMem, hJmp, hEnd, hMac, hI16, hI32, beq_self_eq_true, Bool.and_self]
    · rename_i hne _; exact absurd rfl hne)

private theorem slotSpan_pos_fp (op : IrOpView) : 0 < op.slotSpan := by
  cases op with
  | macroOp _ sp _ _ _ _ _ _ _ _ =>
    simp only [IrOpView.slotSpan]
    by_cases h0 : (sp == 0) = true
    · simp only [h0, ↓reduceIte]; omega
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hne : sp ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
      have hnt : sp.toNat ≠ 0 := fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      omega
  | _ => simp [IrOpView.slotSpan]

private theorem bitvec_getLsbD_ge_fp {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD, Nat.testBit]
  have hpow : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  have hlt : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le x.isLt hpow
  have hdiv : x.toNat >>> i = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hlt
  rw [hdiv]; rfl

private theorem int32_ofInt_toInt_eq_fp (x : Int) (hlo : -2147483648 ≤ x) (hhi : x ≤ 2147483647) :
    (Int32.ofInt x).toInt = x := by
  change (BitVec.ofInt 32 x).toInt = x
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  have hdiv : ((2 ^ 32 : Nat) + 1 : Int) / 2 = 2147483648 := by decide
  rw [hdiv]
  by_cases hnonneg : 0 ≤ x
  · rw [Int.emod_eq_of_lt hnonneg (by omega), ite_eq_left (by omega)]
  · have hm : x % (2 ^ 32 : Nat) = x + (2 ^ 32 : Nat) := by
      have h1 : (x + (2 ^ 32 : Nat)) % (2 ^ 32 : Nat) = x + (2 ^ 32 : Nat) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rwa [Int.add_emod_right] at h1
    rw [hm, ite_eq_right (by omega)]; omega

/-! ## 1. Verified Mealy-Transducer Product Combinator (`HeaderRpoSpec` / `HeaderRpoSpec.fuse`) -/

/-- Specification of a header-invariant forward RPO Mealy transducer:
    - `holds`, `rewriteOp`, and `transferOp` depend ONLY on `(p.version, p.cfg)` (`ProgHeaderEq`).
    - `stepOp` computes `(rewriteOp p s op, transferOp p s op)` in one fused dispatch so chained
      transducers never recompute intermediate rewrites.
    - `rewrite_calls` & `rewrite_flow` guarantee every fused pass automatically preserves
      `ExactFlowSound` and `FusedMacroProtectedSpec` across the shared `(cfg, flow, mprot)`. -/
structure HeaderRpoSpec where
  name          : String
  State         : Type
  [instInhab    : Inhabited State]
  empty         : State
  holds         : PackedIrProg → State → VmState → Prop
  holds_empty   : ∀ p vm, holds p empty vm
  holds_hdr     : ∀ {p' p : PackedIrProg} {s : State} {vm : VmState},
    ProgHeaderEq p' p → holds p s vm → holds p' s vm
  meet          : State → State → State
  meet_left     : ∀ p s1 s2 vm, holds p s1 vm → holds p (meet s1 s2) vm
  meet_right    : ∀ p s1 s2 vm, holds p s2 vm → holds p (meet s1 s2) vm
  rewriteOp     : PackedIrProg → State → IrOpView → IrOpView
  rewrite_hdr   : ∀ {p' p : PackedIrProg} (s : State) (op : IrOpView),
    ProgHeaderEq p' p → rewriteOp p' s op = rewriteOp p s op
  rewrite_wf    : ∀ p s op, rewriteOp p s op ≠ op → (rewriteOp p s op).WellFormed
  rewrite_emp   : ∀ p s op, (rewriteOp p s op == .empty) = (op == .empty)
  rewrite_calls : ∀ p s op,
    (∀ tgt, rewriteOp p s op = .callImm tgt → op = .callImm tgt) ∧
    (∀ h, rewriteOp p s op = .callSyscall h → op = .callSyscall h) ∧
    (∀ r, rewriteOp p s op = .callReg r → op = .callReg r) ∧
    (rewriteOp p s op = .exit → op = .exit) ∧
    (∀ kind sp ct ca r0 r1 r2 r3 a0 a1,
      rewriteOp p s op = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 →
      op = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1)
  rewrite_flow  : ∀ p s op q tgt,
    hasFlowEdgeOp (rewriteOp p s op) q tgt → hasFlowEdgeOp op q tgt
  rewrite_step  : ∀ (p' p : PackedIrProg) (sys : SyscallHandler) (s : State) (op : IrOpView) (st : PackedIrState),
    ProgHeaderEq p' p →
    (∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty)) →
    ((∃ kind sp ct ca r0 r1 r2 r3 a0 a1, op = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
      p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3)) →
    RegsWf st.vm →
    ¬ st.vm.cu ≤ 0 →
    holds p s st.vm →
    stepOpView p' sys (rewriteOp p s op) st false =
      stepOpView p sys op st false
  transferOp    : PackedIrProg → State → IrOpView → State
  transfer_hdr  : ∀ {p' p : PackedIrProg} (s : State) (op : IrOpView),
    ProgHeaderEq p' p → transferOp p' s op = transferOp p s op
  transfer_sound : ∀ (p : PackedIrProg) (sys : SyscallHandler) (s : State) (op : IrOpView) (st st' : PackedIrState),
    RegsWf st.vm → ¬ st.vm.cu ≤ 0 → holds p s st.vm →
    (∀ tgt, op ≠ .callImm tgt) →
    (∀ h, op ≠ .callSyscall h) →
    (∀ r, op ≠ .callReg r) →
    op ≠ .exit →
    (stepOpView p sys op st false = .cont st' →
      holds p (transferOp p s op) st'.vm) ∧
    (∀ e sv, stepOpView p sys op st false = .contSpan e st' sv →
      holds p (transferOp p s op) st'.vm)
  stepOp        : PackedIrProg → State → IrOpView → IrOpView × State
  stepOp_eq     : ∀ p s op, stepOp p s op = (rewriteOp p s op, transferOp p s op)

attribute [instance] HeaderRpoSpec.instInhab

theorem HeaderRpoSpec.stepOp_hdr (spec : HeaderRpoSpec) {p' p : PackedIrProg}
    (s : spec.State) (op : IrOpView) (hhdr : ProgHeaderEq p' p) :
    spec.stepOp p' s op = spec.stepOp p s op := by
  rw [spec.stepOp_eq, spec.stepOp_eq, spec.rewrite_hdr s op hhdr, spec.transfer_hdr s op hhdr]

/-- **Generic Verified Mealy-Transducer Product Combinator (`HeaderRpoSpec.fuse`):**
    Fuses any two `HeaderRpoSpec` passes `A` and `B` into a single pass running in one RPO walk,
    piping `A`'s rewritten output `op1` straight into `B` in registers (`0` intermediate slot writes,
    `0` extra `getSlot` decodes, `0` duplicate `rewriteOp` evaluations via `stepOp`). -/
@[inline] def HeaderRpoSpec.fuse (A B : HeaderRpoSpec) : HeaderRpoSpec where
  name          := A.name ++ "⊗" ++ B.name
  State         := A.State × B.State
  instInhab     := ⟨(A.empty, B.empty)⟩
  empty         := (A.empty, B.empty)
  holds         := fun p s vm => A.holds p s.1 vm ∧ B.holds p s.2 vm
  holds_empty   := fun p vm => ⟨A.holds_empty p vm, B.holds_empty p vm⟩
  holds_hdr     := fun hhdr ⟨hA, hB⟩ => ⟨A.holds_hdr hhdr hA, B.holds_hdr hhdr hB⟩
  meet          := fun s1 s2 => (A.meet s1.1 s2.1, B.meet s1.2 s2.2)
  meet_left     := fun p s1 s2 vm ⟨hA, hB⟩ => ⟨A.meet_left p s1.1 s2.1 vm hA, B.meet_left p s1.2 s2.2 vm hB⟩
  meet_right    := fun p s1 s2 vm ⟨hA, hB⟩ => ⟨A.meet_right p s1.1 s2.1 vm hA, B.meet_right p s1.2 s2.2 vm hB⟩
  rewriteOp     := fun p s op0 => B.rewriteOp p s.2 (A.rewriteOp p s.1 op0)
  rewrite_hdr   := fun s op0 hhdr => by
    rw [A.rewrite_hdr s.1 op0 hhdr, B.rewrite_hdr s.2 _ hhdr]
  rewrite_wf    := fun p s op0 hne => by
    by_cases hB : B.rewriteOp p s.2 (A.rewriteOp p s.1 op0) = A.rewriteOp p s.1 op0
    · rw [hB]
      exact A.rewrite_wf p s.1 op0 (fun hA => hne (hB.trans hA))
    · exact B.rewrite_wf p s.2 (A.rewriteOp p s.1 op0) hB
  rewrite_emp   := fun p s op0 =>
    (B.rewrite_emp p s.2 (A.rewriteOp p s.1 op0)).trans (A.rewrite_emp p s.1 op0)
  rewrite_calls := fun p s op0 =>
    let hcA := A.rewrite_calls p s.1 op0
    let hcB := B.rewrite_calls p s.2 (A.rewriteOp p s.1 op0)
    ⟨fun tgt h => hcA.1 tgt (hcB.1 tgt h),
     fun h heq => hcA.2.1 h (hcB.2.1 h heq),
     fun r heq => hcA.2.2.1 r (hcB.2.2.1 r heq),
     fun heq => hcA.2.2.2.1 (hcB.2.2.2.1 heq),
     fun k sp ct ca r0 r1 r2 r3 a0 a1 heq =>
       hcA.2.2.2.2 k sp ct ca r0 r1 r2 r3 a0 a1 (hcB.2.2.2.2 k sp ct ca r0 r1 r2 r3 a0 a1 heq)⟩
  rewrite_flow  := fun p s op0 q tgt h =>
    A.rewrite_flow p s.1 op0 q tgt (B.rewrite_flow p s.2 (A.rewriteOp p s.1 op0) q tgt h)
  rewrite_step  := fun p' p sys s op0 st hhdr hemp htail hwf hcu ⟨hA, hB⟩ => by
    have htail1 : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1,
        A.rewriteOp p s.1 op0 = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
        p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
        p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3) := by
      rintro ⟨k, sp, ct, ca, r0, r1, r2, r3, a0, a1, hm⟩
      exact htail ⟨k, sp, ct, ca, r0, r1, r2, r3, a0, a1,
        (A.rewrite_calls p s.1 op0).2.2.2.2 k sp ct ca r0 r1 r2 r3 a0 a1 hm⟩
    have hBstep := B.rewrite_step p' p sys s.2 (A.rewriteOp p s.1 op0) st hhdr hemp htail1 hwf hcu hB
    have hAstep := A.rewrite_step p p sys s.1 op0 st (ProgHeaderEq.refl p) (fun _ => rfl)
      (fun _ => ⟨rfl, rfl⟩) hwf hcu hA
    exact hBstep.trans hAstep
  transferOp    := fun p s op0 =>
    let op1 := A.rewriteOp p s.1 op0
    (A.transferOp p s.1 op0, B.transferOp p s.2 op1)
  transfer_hdr  := fun s op0 hhdr => by
    dsimp only
    rw [A.rewrite_hdr s.1 op0 hhdr, A.transfer_hdr s.1 op0 hhdr, B.transfer_hdr s.2 _ hhdr]
  transfer_sound := fun p sys s op0 st st' hwf hcu ⟨hA, hB⟩ hni hns hnr hnx => by
    have hAstep := A.rewrite_step p p sys s.1 op0 st (ProgHeaderEq.refl p) (fun _ => rfl)
      (fun _ => ⟨rfl, rfl⟩) hwf hcu hA
    have htrA := A.transfer_sound p sys s.1 op0 st st' hwf hcu hA hni hns hnr hnx
    have hcA := A.rewrite_calls p s.1 op0
    have htrB := B.transfer_sound p sys s.2 (A.rewriteOp p s.1 op0) st st' hwf hcu hB
      (fun tgt h => hni tgt (hcA.1 tgt h))
      (fun h heq => hns h (hcA.2.1 h heq))
      (fun r heq => hnr r (hcA.2.2.1 r heq))
      (fun heq => hnx (hcA.2.2.2.1 heq))
    exact ⟨fun h => ⟨htrA.1 h, htrB.1 (hAstep.trans h)⟩,
           fun e sv h => ⟨htrA.2 e sv h, htrB.2 e sv (hAstep.trans h)⟩⟩
  stepOp        := fun p s op0 =>
    let (op1, sA') := A.stepOp p s.1 op0
    let (op2, sB') := B.stepOp p s.2 op1
    (op2, (sA', sB'))
  stepOp_eq     := fun p s op0 => by
    change ((B.stepOp p s.2 (A.stepOp p s.1 op0).1).1,
            (A.stepOp p s.1 op0).2,
            (B.stepOp p s.2 (A.stepOp p s.1 op0).1).2) = _
    rw [A.stepOp_eq p s.1 op0, B.stepOp_eq p s.2 (A.rewriteOp p s.1 op0)]

/-! ## 2. Zero-Copy Erased-`Prop` Fused RPO Engine (`runHeaderRpoAccWith` & `mkHeaderRpoPassWith`) -/

/-- Zero-runtime-cost erased ghost wrapper (`Prop`-erased in LCNF -> `0` closures, `RC = 1` FBIP). -/
private def FGhost (α : Type u) : Type u := { P : α → Prop // ∃ x : α, P = (· = x) }

@[inline] private def FGhost.mk {α : Type u} (x : α) : FGhost α := ⟨(· = x), x, rfl⟩

private noncomputable def FGhost.val {α : Type u} (g : FGhost α) : α := Classical.choose g.2

private theorem FGhost.val_mk {α : Type u} (x : α) : (FGhost.mk x).val = x := by
  have h := Classical.choose_spec (FGhost.mk x).2
  have hx : (x = x) = (x = Classical.choose (FGhost.mk x).2) := congrFun h x
  exact (hx.mp rfl).symm

@[inline] private def FGhost.map {α : Type u} {β : Type v} (f : α → β) (g : FGhost α) : FGhost β :=
  ⟨fun y => ∃ x, g.1 x ∧ y = f x, by
    obtain ⟨x, hx⟩ := g.2
    refine ⟨f x, funext fun y => propext ⟨?_, ?_⟩⟩
    · rintro ⟨x', hx', rfl⟩; rw [hx] at hx'; subst hx'; rfl
    · rintro rfl; exact ⟨x, hx.symm ▸ rfl, rfl⟩⟩

private theorem FGhost.val_map {α : Type u} {β : Type v} (f : α → β) (g : FGhost α) :
    (g.map f).val = f g.val := by
  have h1 := Classical.choose_spec g.2
  have h2 := Classical.choose_spec (g.map f).2
  have hfg : (g.map f).1 (f g.val) := ⟨g.val, h1.symm ▸ rfl, rfl⟩
  have hfg' : (g.map f).1 (f g.val) = (f g.val = (g.map f).val) := congrFun h2 (f g.val)
  exact (hfg'.mp hfg).symm

/-- Macro-tail protection invariant: the tail slots `q + 1` and `q + 3` of every `.macroOp` at `q`
    are marked in `mprot`. -/
def FusedMacroProtectedSpec (p : PackedIrProg) (mprot : BitSet) : Prop :=
  ∀ q < p.numSlots,
    (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot q = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
    (q + 1 < p.numSlots → mprot.test (q + 1) = true) ∧
    (q + 3 < p.numSlots → mprot.test (q + 3) = true)

/-- Erased-`Prop` invariant carried monotonically across the fused RPO engine. -/
private structure HeaderRpoAccInv (spec : HeaderRpoSpec) (p : PackedIrProg) (cfg : CfgSummary)
    (flow : ExactFlow) (mprot : BitSet)
    (prog : PackedIrProg) (blkOut : Array spec.State) (blkExitPc : Array UInt32)
    (specState : Nat → spec.State) : Prop where
  hdr          : ProgHeaderEq prog p
  emptyEq      : ∀ q, (prog.getSlot q == .empty) = (p.getSlot q == .empty)
  macroTails   : ∀ q, mprot.test q = true → prog.getSlot q = p.getSlot q
  slotRewritten : ∀ q < p.numSlots,
    prog.getSlot q = p.getSlot q ∨ prog.getSlot q = spec.rewriteOp p (specState q) (p.getSlot q)
  barrierEmpty : ∀ q < p.numSlots, flow.inDegOf q ≥ 3 → specState q = spec.empty
  callRegEmpty : flow.hasCallReg = true → ∀ q < p.numSlots, p.isLeader q = true → specState q = spec.empty
  edgePres     : ∀ q < p.numSlots, ∀ tgt < p.numSlots, HasFlowEdge p q tgt →
    ∀ sys st st', RegsWf st.vm → ¬ st.vm.cu ≤ 0 → spec.holds p (specState q) st.vm → st.vm.pc = q →
      (stepOpView p sys (p.getSlot q) st false = .cont st' → st'.vm.pc = tgt →
        spec.holds p (specState tgt) st'.vm) ∧
      (∀ e sv, stepOpView p sys (p.getSlot q) st false = .contSpan e st' sv → st'.vm.pc = tgt →
        spec.holds p (specState tgt) st'.vm)
  exitSound    : ∀ b, b < blkExitPc.size → blkExitPc[b]! ≠ noBlockId →
    b < blkOut.size ∧
    let q := blkExitPc[b]!.toNat
    q < p.numSlots ∧
    ∀ sys st st', RegsWf st.vm → ¬ st.vm.cu ≤ 0 → spec.holds p (specState q) st.vm → st.vm.pc = q →
      (∀ tgt, p.getSlot q ≠ .callImm tgt) →
      (∀ h, p.getSlot q ≠ .callSyscall h) →
      (∀ r, p.getSlot q ≠ .callReg r) →
      p.getSlot q ≠ .exit →
      (stepOpView p sys (p.getSlot q) st false = .cont st' → spec.holds p blkOut[b]! st'.vm) ∧
      (∀ e sv, stepOpView p sys (p.getSlot q) st false = .contSpan e st' sv → spec.holds p blkOut[b]! st'.vm)

/-- Zero-overhead erased-`Prop` accumulator (`runtime fields = (prog, blkOut, blkExitPc)`). -/
private structure HeaderRpoAcc (spec : HeaderRpoSpec) (p : PackedIrProg) (cfg : CfgSummary)
    (flow : ExactFlow) (mprot : BitSet) where
  prog      : PackedIrProg
  blkOut    : Array spec.State
  blkExitPc : Array UInt32
  specState : FGhost (Nat → spec.State)
  inv       : HeaderRpoAccInv spec p cfg flow mprot prog blkOut blkExitPc specState.val

/-- Strengthen `specState` at `pc` (zero-op identity at runtime because `FGhost` is erased!). -/
@[inline] private def headerRpoSetSpecState {spec : HeaderRpoSpec} {p : PackedIrProg} {cfg : CfgSummary}
    {flow : ExactFlow} {mprot : BitSet}
    (acc : HeaderRpoAcc spec p cfg flow mprot) (pc : Nat) (newS : spec.State)
    (hcurEmpty : acc.specState.val pc = spec.empty)
    (hnotBarr : flow.inDegOf pc ≥ 3 → newS = spec.empty)
    (hnotCallReg : flow.hasCallReg = true → p.isLeader pc = true → newS = spec.empty)
    (hinEdges : ∀ q < p.numSlots, HasFlowEdge p q pc →
      ∀ sys st st', RegsWf st.vm → ¬ st.vm.cu ≤ 0 → spec.holds p (acc.specState.val q) st.vm → st.vm.pc = q →
        (stepOpView p sys (p.getSlot q) st false = .cont st' → st'.vm.pc = pc → spec.holds p newS st'.vm) ∧
        (∀ e sv, stepOpView p sys (p.getSlot q) st false = .contSpan e st' sv → st'.vm.pc = pc → spec.holds p newS st'.vm))
    (hnotSelf : ∀ q < p.numSlots, HasFlowEdge p q pc → q ≠ pc)
    (hnotUnwritten : acc.prog.getSlot pc = p.getSlot pc) :
    HeaderRpoAcc spec p cfg flow mprot :=
  match acc with
  | ⟨prog, blkOut, blkExitPc, specState, inv⟩ =>
    let specStateG : FGhost (Nat → spec.State) :=
      specState.map (fun st x => if x == pc then newS else st x)
    have hval : ∀ x, specStateG.val x = if x == pc then newS else specState.val x := fun x => by
      dsimp only [specStateG]; rw [FGhost.val_map]
    have hweaken : ∀ x vm, spec.holds p (specStateG.val x) vm → spec.holds p (specState.val x) vm := by
      intro x vm hx
      rw [hval x] at hx
      split at hx
      · rename_i heq; have hxpc := beq_iff_eq.mp heq; subst hxpc
        rw [hcurEmpty]; exact spec.holds_empty p vm
      · exact hx
    ⟨prog, blkOut, blkExitPc, specStateG, {
      hdr := inv.hdr
      emptyEq := inv.emptyEq
      macroTails := inv.macroTails
      slotRewritten := fun q hq => by
        by_cases he : q = pc
        · subst he; exact Or.inl hnotUnwritten
        · have hne : (q == pc) = false := beq_false_of_ne he
          rw [hval q]
          simpa only [hne, Bool.false_eq_true, ↓reduceIte] using inv.slotRewritten q hq
      barrierEmpty := fun q hq hb => by
        rw [hval q]; split
        · rename_i heq; have := beq_iff_eq.mp heq; subst this; exact hnotBarr hb
        · exact inv.barrierEmpty q hq hb
      callRegEmpty := fun hcr q hq hl => by
        rw [hval q]; split
        · rename_i heq; have := beq_iff_eq.mp heq; subst this; exact hnotCallReg hcr hl
        · exact inv.callRegEmpty hcr q hq hl
      edgePres := fun q hq tgt ht hedge sys st st' hwf hcu hs hpc => by
        have hs0 := hweaken q st.vm hs
        by_cases het : tgt = pc
        · subst het
          have hqne := hnotSelf q hq hedge
          have hqeq : specStateG.val q = specState.val q := by
            rw [hval q, beq_false_of_ne hqne]; rfl
          rw [hval tgt]
          simp only [beq_self_eq_true, ↓reduceIte]
          exact hinEdges q hq hedge sys st st' hwf hcu (hqeq ▸ hs) hpc
        · have hne : (tgt == pc) = false := beq_false_of_ne het
          rw [hval tgt]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact inv.edgePres q hq tgt ht hedge sys st st' hwf hcu hs0 hpc
      exitSound := fun b hb hne => by
        obtain ⟨hbOut, hqLt, hstep⟩ := inv.exitSound b hb hne
        refine ⟨hbOut, hqLt, fun sys st st' hwf hcu hs hpc hni hns hnr hnx => ?_⟩
        exact hstep sys st st' hwf hcu (hweaken _ st.vm hs) hpc hni hns hnr hnx
    }⟩

private theorem headerRpoSetSpecState_specState_val {spec : HeaderRpoSpec} {p : PackedIrProg}
    {cfg : CfgSummary} {flow : ExactFlow} {mprot : BitSet}
    (acc : HeaderRpoAcc spec p cfg flow mprot) (pc : Nat) (newS : spec.State)
    (h1 h2 h3 h4 h5 h6) (x : Nat) :
    (headerRpoSetSpecState acc pc newS h1 h2 h3 h4 h5 h6).specState.val x =
      if x == pc then newS else acc.specState.val x := by
  cases acc; unfold headerRpoSetSpecState; dsimp only; rw [FGhost.val_map]

private theorem headerRpoSetSpecState_prog {spec : HeaderRpoSpec} {p : PackedIrProg}
    {cfg : CfgSummary} {flow : ExactFlow} {mprot : BitSet}
    (acc : HeaderRpoAcc spec p cfg flow mprot) (pc : Nat) (newS : spec.State)
    (h1 h2 h3 h4 h5 h6) :
    (headerRpoSetSpecState acc pc newS h1 h2 h3 h4 h5 h6).prog = acc.prog := by
  cases acc; rfl

private theorem headerRpoSetSpecState_blkOut {spec : HeaderRpoSpec} {p : PackedIrProg}
    {cfg : CfgSummary} {flow : ExactFlow} {mprot : BitSet}
    (acc : HeaderRpoAcc spec p cfg flow mprot) (pc : Nat) (newS : spec.State)
    (h1 h2 h3 h4 h5 h6) :
    (headerRpoSetSpecState acc pc newS h1 h2 h3 h4 h5 h6).blkOut = acc.blkOut := by
  cases acc; rfl

private theorem headerRpoSetSpecState_blkExitPc {spec : HeaderRpoSpec} {p : PackedIrProg}
    {cfg : CfgSummary} {flow : ExactFlow} {mprot : BitSet}
    (acc : HeaderRpoAcc spec p cfg flow mprot) (pc : Nat) (newS : spec.State)
    (h1 h2 h3 h4 h5 h6) :
    (headerRpoSetSpecState acc pc newS h1 h2 h3 h4 h5 h6).blkExitPc = acc.blkExitPc := by
  cases acc; rfl

/-- FBIP `RC = 1` single-slot write using `setSlotLinear` and precomputed `(oldOp, newOp)` from `stepOp`. -/
private def headerRpoWriteSlot {spec : HeaderRpoSpec} {p : PackedIrProg} {cfg : CfgSummary}
    {flow : ExactFlow} {mprot : BitSet}
    (acc : HeaderRpoAcc spec p cfg flow mprot) (pc : Nat) (oldOp newOp : IrOpView)
    (hOld : oldOp = p.getSlot pc)
    (hNew : newOp = spec.rewriteOp p (acc.specState.val pc) oldOp)
    (hlt : 16 * pc + 16 ≤ p.slots.size) (hunprot : mprot.test pc = false) :
    HeaderRpoAcc spec p cfg flow mprot :=
  if heq : (newOp == oldOp) = true then acc
  else
    match acc with
    | ⟨prog, blkOut, blkExitPc, specState, inv⟩ =>
      have hne : newOp ≠ oldOp := fun h => heq (by rw [h]; exact irOpView_beq_refl_fp oldOp)
      let prog' := setSlotLinear prog pc newOp
      have hprogEq : prog' = prog.setSlot pc newOp := setSlotLinear_eq_setSlot prog pc newOp
      have hlt' : 16 * pc + 16 ≤ prog.slots.size := by rw [inv.hdr.slotsSz_eq]; exact hlt
      have hwf : newOp.WellFormed := by
        rw [hNew] at hne ⊢
        exact spec.rewrite_wf p (specState.val pc) oldOp hne
      have hself : prog'.getSlot pc = newOp := by
        rw [hprogEq]; exact PackedIrProg.getSlot_setSlot_self prog pc newOp hlt' hwf
      ⟨prog', blkOut, blkExitPc, specState, {
        hdr := hprogEq ▸ inv.hdr.setSlot pc newOp
        emptyEq := fun q => by
          by_cases he : q = pc
          · subst he; rw [hself, hNew, hOld]; exact spec.rewrite_emp p (specState.val q) (p.getSlot q)
          · rw [hprogEq, PackedIrProg.getSlot_setSlot_ne prog pc q newOp (Ne.symm he)]
            exact inv.emptyEq q
        macroTails := fun q hq => by
          by_cases he : q = pc
          · subst he; rw [hunprot] at hq; cases hq
          · rw [hprogEq, PackedIrProg.getSlot_setSlot_ne prog pc q newOp (Ne.symm he)]
            exact inv.macroTails q hq
        slotRewritten := fun q hq => by
          by_cases he : q = pc
          · subst he; rw [hself, hNew, hOld]; exact Or.inr rfl
          · rw [hprogEq, PackedIrProg.getSlot_setSlot_ne prog pc q newOp (Ne.symm he)]
            exact inv.slotRewritten q hq
        barrierEmpty := inv.barrierEmpty
        callRegEmpty := inv.callRegEmpty
        edgePres := inv.edgePres
        exitSound := inv.exitSound
      }⟩

private theorem headerRpoWriteSlot_props {spec : HeaderRpoSpec} {p : PackedIrProg} {cfg : CfgSummary}
    {flow : ExactFlow} {mprot : BitSet}
    (acc : HeaderRpoAcc spec p cfg flow mprot) (pc : Nat) (oldOp newOp : IrOpView)
    (hOld hNew hlt hunprot) :
    let acc' := headerRpoWriteSlot acc pc oldOp newOp hOld hNew hlt hunprot
    acc'.specState = acc.specState ∧
    acc'.blkOut = acc.blkOut ∧
    acc'.blkExitPc = acc.blkExitPc ∧
    (∀ x, x ≠ pc → acc'.prog.getSlot x = acc.prog.getSlot x) := by
  cases acc with
  | mk prog blkOut blkExitPc specState inv =>
    unfold headerRpoWriteSlot
    dsimp only
    split
    · exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    · refine ⟨rfl, rfl, rfl, fun x hne => ?_⟩
      dsimp only
      rw [setSlotLinear_eq_setSlot]
      exact PackedIrProg.getSlot_setSlot_ne prog pc x newOp (Ne.symm hne)

@[inline] private def headerRpoMaybeWriteSlot {spec : HeaderRpoSpec} {p : PackedIrProg} {cfg : CfgSummary}
    {flow : ExactFlow} {mprot : BitSet}
    (acc : HeaderRpoAcc spec p cfg flow mprot) (pc : Nat) (oldOp newOp : IrOpView)
    (hOld : oldOp = p.getSlot pc)
    (hNew : newOp = spec.rewriteOp p (acc.specState.val pc) oldOp)
    (hlt : 16 * pc + 16 ≤ p.slots.size) :
    HeaderRpoAcc spec p cfg flow mprot :=
  if hunp : mprot.test pc = false then
    headerRpoWriteSlot acc pc oldOp newOp hOld hNew hlt hunp
  else acc

private theorem headerRpoMaybeWriteSlot_props {spec : HeaderRpoSpec} {p : PackedIrProg} {cfg : CfgSummary}
    {flow : ExactFlow} {mprot : BitSet}
    (acc : HeaderRpoAcc spec p cfg flow mprot) (pc : Nat) (oldOp newOp : IrOpView)
    (hOld hNew hlt) :
    let acc' := headerRpoMaybeWriteSlot acc pc oldOp newOp hOld hNew hlt
    acc'.specState = acc.specState ∧
    acc'.blkOut = acc.blkOut ∧
    acc'.blkExitPc = acc.blkExitPc ∧
    (∀ x, x ≠ pc → acc'.prog.getSlot x = acc.prog.getSlot x) := by
  unfold headerRpoMaybeWriteSlot; split
  · exact headerRpoWriteSlot_props acc pc oldOp newOp hOld hNew hlt _
  · exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

/-- Destructuring `RC = 1` block-exit recorder for `(blkOut[b], blkExitPc[b])`. -/
private def headerRpoRecordExit {spec : HeaderRpoSpec} {p : PackedIrProg} {cfg : CfgSummary}
    {flow : ExactFlow} {mprot : BitSet}
    (acc : HeaderRpoAcc spec p cfg flow mprot) (b exitPc : Nat) (outS : spec.State)
    (hbOut : b < acc.blkOut.size) (hbExit : b < acc.blkExitPc.size)
    (hexitLt : exitPc < p.numSlots) (hexitU32 : exitPc.toUInt32.toNat = exitPc)
    (hspec : ∀ sys st st', RegsWf st.vm → ¬ st.vm.cu ≤ 0 → spec.holds p (acc.specState.val exitPc) st.vm → st.vm.pc = exitPc →
      (∀ tgt, p.getSlot exitPc ≠ .callImm tgt) →
      (∀ h, p.getSlot exitPc ≠ .callSyscall h) →
      (∀ r, p.getSlot exitPc ≠ .callReg r) →
      p.getSlot exitPc ≠ .exit →
      (stepOpView p sys (p.getSlot exitPc) st false = .cont st' → spec.holds p outS st'.vm) ∧
      (∀ e sv, stepOpView p sys (p.getSlot exitPc) st false = .contSpan e st' sv → spec.holds p outS st'.vm)) :
    HeaderRpoAcc spec p cfg flow mprot :=
  match acc with
  | ⟨prog, blkOut, blkExitPc, specState, inv⟩ =>
    ⟨prog, blkOut.set! b outS, blkExitPc.set! b exitPc.toUInt32, specState, {
      hdr := inv.hdr
      emptyEq := inv.emptyEq
      macroTails := inv.macroTails
      slotRewritten := inv.slotRewritten
      barrierEmpty := inv.barrierEmpty
      callRegEmpty := inv.callRegEmpty
      edgePres := inv.edgePres
      exitSound := fun b' hb' hne' => by
        rw [array_set_bang_size] at hb'
        by_cases he : b' = b
        · subst he
          rw [getElem_bang_set_bang_self blkExitPc b' exitPc.toUInt32 hbExit,
              getElem_bang_set_bang_self blkOut b' outS hbOut, hexitU32]
          exact ⟨by rw [array_set_bang_size]; exact hbOut, hexitLt, hspec⟩
        · rw [getElem_bang_set_bang_ne blkExitPc b b' exitPc.toUInt32 (Ne.symm he)] at hne' ⊢
          rw [getElem_bang_set_bang_ne blkOut b b' outS (Ne.symm he)]
          obtain ⟨h1, h2, h3⟩ := inv.exitSound b' hb' hne'
          exact ⟨by rw [array_set_bang_size]; exact h1, h2, h3⟩
    }⟩

private theorem headerRpoRecordExit_blkOut {spec : HeaderRpoSpec} {p : PackedIrProg} {cfg : CfgSummary}
    {flow : ExactFlow} {mprot : BitSet}
    (acc : HeaderRpoAcc spec p cfg flow mprot) (b exitPc : Nat) (outS : spec.State)
    (h1 h2 h3 h4 h5) :
    (headerRpoRecordExit acc b exitPc outS h1 h2 h3 h4 h5).blkOut = acc.blkOut.set! b outS := by
  cases acc; rfl

private theorem headerRpoRecordExit_blkExitPc {spec : HeaderRpoSpec} {p : PackedIrProg} {cfg : CfgSummary}
    {flow : ExactFlow} {mprot : BitSet}
    (acc : HeaderRpoAcc spec p cfg flow mprot) (b exitPc : Nat) (outS : spec.State)
    (h1 h2 h3 h4 h5) :
    (headerRpoRecordExit acc b exitPc outS h1 h2 h3 h4 h5).blkExitPc = acc.blkExitPc.set! b exitPc.toUInt32 := by
  cases acc; rfl

private theorem headerRpoRecordExit_specState {spec : HeaderRpoSpec} {p : PackedIrProg} {cfg : CfgSummary}
    {flow : ExactFlow} {mprot : BitSet}
    (acc : HeaderRpoAcc spec p cfg flow mprot) (b exitPc : Nat) (outS : spec.State)
    (h1 h2 h3 h4 h5) :
    (headerRpoRecordExit acc b exitPc outS h1 h2 h3 h4 h5).specState = acc.specState := by
  cases acc; rfl

private theorem headerRpoRecordExit_prog {spec : HeaderRpoSpec} {p : PackedIrProg} {cfg : CfgSummary}
    {flow : ExactFlow} {mprot : BitSet}
    (acc : HeaderRpoAcc spec p cfg flow mprot) (b exitPc : Nat) (outS : spec.State)
    (h1 h2 h3 h4 h5) :
    (headerRpoRecordExit acc b exitPc outS h1 h2 h3 h4 h5).prog = acc.prog := by
  cases acc; rfl

@[inline] private def isSeqFusedOp : IrOpView → Bool
  | .empty | .exit | .callImm _ | .callSyscall _ | .callReg _
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .fusedCmpBranch _ _ _ _ _ _ _ _ _
  | .macroOp .pubkeyEqBranch _ _ _ _ _ _ _ _ _ => false
  | _ => true

private theorem isSeqFusedOp_spec (p : PackedIrProg) (pc : Nat)
    (hseq : isSeqFusedOp (p.getSlot pc) = true) :
    HasFlowEdge p pc (pc + (p.getSlot pc).slotSpan) ∧
    (∀ tgt, p.getSlot pc ≠ .callImm tgt) ∧
    (∀ h, p.getSlot pc ≠ .callSyscall h) ∧
    (∀ r, p.getSlot pc ≠ .callReg r) ∧
    p.getSlot pc ≠ .exit ∧
    0 < (p.getSlot pc).slotSpan := by
  cases hop : p.getSlot pc with
  | empty | exit | callImm _ | callSyscall _ | callReg _
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    rw [hop] at hseq; simp [isSeqFusedOp] at hseq
  | macroOp kind span _ _ _ _ _ _ _ _ =>
    cases kind with
    | pubkeyEqBranch => rw [hop] at hseq; simp [isSeqFusedOp] at hseq
    | _ =>
      refine ⟨by simp [HasFlowEdge, hop, IrOpView.slotSpan],
              fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
              fun h => (by cases h), ?_⟩
      simp only [IrOpView.slotSpan]
      by_cases h0 : (span == 0) = true
      · simp [h0]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        have hne : span ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
        have hnt : span.toNat ≠ 0 := fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
        omega
  | _ =>
    refine ⟨by simp [HasFlowEdge, hop, IrOpView.slotSpan],
            fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
            fun h => (by cases h), by simp [IrOpView.slotSpan]⟩

/-- Zero-op erased sequential state propagation helper. -/
@[noinline] private def headerRpoStepSeqAcc {spec : HeaderRpoSpec} {p : PackedIrProg} {cfg : CfgSummary}
    {flow : ExactFlow} {mprot : BitSet}
    (hflow : ExactFlowSound p cfg flow) (acc1 : HeaderRpoAcc spec p cfg flow mprot)
    (cur : Nat) (hcurN : cur < p.numSlots) (curS nextS : spec.State)
    (hcurEq : acc1.specState.val cur = curS)
    (hnextEq : nextS = spec.transferOp p curS (p.getSlot cur))
    (hnextN : cur + (p.getSlot cur).slotSpan < p.numSlots)
    (hseqCond : isSeqFusedOp (p.getSlot cur) = true ∧
      flow.inDegOf (cur + (p.getSlot cur).slotSpan) = 1 ∧
      p.isLeader (cur + (p.getSlot cur).slotSpan) = false)
    (hnextClean : acc1.specState.val (cur + (p.getSlot cur).slotSpan) = spec.empty ∧
      acc1.prog.getSlot (cur + (p.getSlot cur).slotSpan) = p.getSlot (cur + (p.getSlot cur).slotSpan)) :
    HeaderRpoAcc spec p cfg flow mprot :=
  let nextPc := cur + (p.getSlot cur).slotSpan
  have hseqSpec := isSeqFusedOp_spec p cur hseqCond.1
  headerRpoSetSpecState acc1 nextPc nextS hnextClean.1
    (fun hb => by rw [hseqCond.2.1] at hb; exact absurd hb (by decide))
    (fun _ hl => by rw [hseqCond.2.2] at hl; cases hl)
    (fun q hq hedge sys st st' hwf hcu hs hpc => by
      have hqeq : q = cur := hflow.edgeUnique q hq cur hcurN nextPc hnextN hedge hseqSpec.1 hseqCond.2.1
      subst hqeq
      rw [hcurEq] at hs
      have htr := spec.transfer_sound p sys curS (p.getSlot q) st st' hwf hcu hs
        hseqSpec.2.1 hseqSpec.2.2.1 hseqSpec.2.2.2.1 hseqSpec.2.2.2.2.1
      rw [hnextEq]
      exact ⟨fun h _ => htr.1 h, fun e sv h _ => htr.2 e sv h⟩)
    (fun q hq hedge => by
      have hqeq : q = cur := hflow.edgeUnique q hq cur hcurN nextPc hnextN hedge hseqSpec.1 hseqCond.2.1
      have hpos := hseqSpec.2.2.2.2.2
      omega)
    hnextClean.2

/-- Single-decode, single-`stepOp`, zero-`p`-retention block walker for any `HeaderRpoSpec`.
    Reads `acc.prog.getSlot cur` (using `hcurProg : acc.prog.getSlot cur = p.getSlot cur`) and
    passes `acc.prog` to `spec.stepOp` (using `spec.stepOp_hdr`), so `p` is 100% erased at
    runtime and `acc.prog.slots` mutates in place at `RC = 1`! -/
@[specialize spec] private def walkFusedRpoBlockLoop (spec : HeaderRpoSpec) (p : PackedIrProg) (cfg : CfgSummary)
    (flow : ExactFlow) (hflow : ExactFlowSound p cfg flow) (mprot : BitSet)
    (hszSlots : p.slots.size = 16 * p.numSlots) (endPc : Nat) (hend : endPc ≤ p.numSlots) :
    ∀ (_fuel cur : Nat) (acc : HeaderRpoAcc spec p cfg flow mprot) (curS : spec.State),
      (cur < endPc → acc.specState.val cur = curS ∧ acc.prog.getSlot cur = p.getSlot cur) →
      (∀ x, cur < x → x < endPc → acc.specState.val x = spec.empty ∧ acc.prog.getSlot x = p.getSlot x) →
      HeaderRpoAcc spec p cfg flow mprot × Nat × spec.State × Bool
  | 0, cur, acc, curS, _, _ => (acc, cur, curS, false)
  | fuel + 1, cur, acc, curS, hcurC, htailClean =>
    if hlt : cur < endPc then
      have hcurN : cur < p.numSlots := Nat.lt_of_lt_of_le hlt hend
      have hcurS : acc.specState.val cur = curS := (hcurC hlt).1
      have hcurProg : acc.prog.getSlot cur = p.getSlot cur := (hcurC hlt).2
      let op := acc.prog.getSlot cur
      let stepPair := spec.stepOp acc.prog curS op
      let newOp := stepPair.1
      let nextS := stepPair.2
      have hstepEq : stepPair = (spec.rewriteOp p curS (p.getSlot cur), spec.transferOp p curS (p.getSlot cur)) := by
        dsimp only [stepPair, op]
        rw [hcurProg, spec.stepOp_hdr curS (p.getSlot cur) acc.inv.hdr, spec.stepOp_eq]
      have hNew : newOp = spec.rewriteOp p (acc.specState.val cur) op := by
        have h1 : newOp = spec.rewriteOp p curS (p.getSlot cur) := congrArg Prod.fst hstepEq
        exact h1.trans (by dsimp only [op]; rw [hcurS, hcurProg])
      have hNext : nextS = spec.transferOp p curS (p.getSlot cur) := congrArg Prod.snd hstepEq
      let acc1 := headerRpoMaybeWriteSlot acc cur op newOp hcurProg hNew (by rw [hszSlots]; omega)
      have hprops1 := headerRpoMaybeWriteSlot_props acc cur op newOp hcurProg hNew (by rw [hszSlots]; omega)
      have htail1 : ∀ x, cur < x → x < endPc → acc1.specState.val x = spec.empty ∧ acc1.prog.getSlot x = p.getSlot x :=
        fun x hgt hxe => ⟨by rw [hprops1.1]; exact (htailClean x hgt hxe).1,
                          by rw [hprops1.2.2.2 x (by omega)]; exact (htailClean x hgt hxe).2⟩
      let stride := op.slotSpan
      let nextPc := cur + stride
      if hterm : cfgOpIsTerminator op = true then
        (acc1, cur, nextS, true)
      else if hnextLt : nextPc < endPc then
        if hseqCond : isSeqFusedOp op = true ∧ flow.inDegOf nextPc = 1 ∧ acc1.prog.isLeader nextPc = false then
          have hcurLtNext : cur < nextPc := by dsimp only [nextPc, stride]; have := slotSpan_pos_fp op; omega
          have hnextClean := htail1 nextPc hcurLtNext hnextLt
          have hnextN : nextPc < p.numSlots := Nat.lt_of_lt_of_le hnextLt hend
          have hnextPcEq : nextPc = cur + (p.getSlot cur).slotSpan := by dsimp only [nextPc, stride, op]; rw [hcurProg]
          have hseqCondP : isSeqFusedOp (p.getSlot cur) = true ∧
              flow.inDegOf (cur + (p.getSlot cur).slotSpan) = 1 ∧
              p.isLeader (cur + (p.getSlot cur).slotSpan) = false :=
            ⟨hcurProg ▸ hseqCond.1, hnextPcEq ▸ hseqCond.2.1,
             by rw [← acc1.inv.hdr.isLeader_eq, ← hnextPcEq]; exact hseqCond.2.2⟩
          let acc2 := headerRpoStepSeqAcc hflow acc1 cur hcurN curS nextS
            (by rw [hprops1.1]; exact hcurS) hNext (hnextPcEq ▸ hnextN) hseqCondP (hnextPcEq ▸ hnextClean)
          walkFusedRpoBlockLoop spec p cfg flow hflow mprot hszSlots endPc hend fuel nextPc acc2 nextS
            (fun _ => ⟨by dsimp only [acc2, headerRpoStepSeqAcc]; rw [headerRpoSetSpecState_specState_val]; simp [hnextPcEq],
                       by dsimp only [acc2, headerRpoStepSeqAcc]; rw [headerRpoSetSpecState_prog]; exact hnextClean.2⟩)
            (fun x hgx hxe => by
              have hne : (x == cur + (p.getSlot cur).slotSpan) = false := beq_false_of_ne (by omega)
              refine ⟨?_, ?_⟩
              · dsimp only [acc2, headerRpoStepSeqAcc]
                rw [headerRpoSetSpecState_specState_val]
                simp only [hne, Bool.false_eq_true, ↓reduceIte]
                exact (htail1 x (by omega) hxe).1
              · dsimp only [acc2, headerRpoStepSeqAcc]
                rw [headerRpoSetSpecState_prog]
                exact (htail1 x (by omega) hxe).2)
        else
          have hcurLtNext : cur < nextPc := by dsimp only [nextPc, stride]; have := slotSpan_pos_fp op; omega
          walkFusedRpoBlockLoop spec p cfg flow hflow mprot hszSlots endPc hend fuel nextPc acc1 spec.empty
            (fun _ => htail1 nextPc hcurLtNext hnextLt)
            (fun x hgx hxe => htail1 x (by omega) hxe)
      else
        (acc1, cur, nextS, true)
    else
      (acc, cur, curS, false)

private theorem walkFusedRpoBlockLoop_spec (spec : HeaderRpoSpec) (p : PackedIrProg) (cfg : CfgSummary)
    (flow : ExactFlow) (hflow : ExactFlowSound p cfg flow) (mprot : BitSet)
    (hszSlots : p.slots.size = 16 * p.numSlots) (endPc : Nat) (hend : endPc ≤ p.numSlots) :
    ∀ (fuel cur : Nat) (acc : HeaderRpoAcc spec p cfg flow mprot) (curS : spec.State)
      (hcurC : cur < endPc → acc.specState.val cur = curS ∧ acc.prog.getSlot cur = p.getSlot cur)
      (htailClean : ∀ x, cur < x → x < endPc → acc.specState.val x = spec.empty ∧ acc.prog.getSlot x = p.getSlot x),
      let r := walkFusedRpoBlockLoop spec p cfg flow hflow mprot hszSlots endPc hend fuel cur acc curS hcurC htailClean
      (∀ x, (x < cur ∨ endPc ≤ x) → r.1.specState.val x = acc.specState.val x ∧ r.1.prog.getSlot x = acc.prog.getSlot x) ∧
      (r.2.2.2 = true →
        r.2.1 < p.numSlots ∧
        ∀ sys st st', RegsWf st.vm → ¬ st.vm.cu ≤ 0 → spec.holds p (r.1.specState.val r.2.1) st.vm → st.vm.pc = r.2.1 →
          (∀ tgt, p.getSlot r.2.1 ≠ .callImm tgt) →
          (∀ h, p.getSlot r.2.1 ≠ .callSyscall h) →
          (∀ r', p.getSlot r.2.1 ≠ .callReg r') →
          p.getSlot r.2.1 ≠ .exit →
          (stepOpView p sys (p.getSlot r.2.1) st false = .cont st' → spec.holds p r.2.2.1 st'.vm) ∧
          (∀ e sv, stepOpView p sys (p.getSlot r.2.1) st false = .contSpan e st' sv → spec.holds p r.2.2.1 st'.vm)) ∧
      r.1.blkOut = acc.blkOut ∧ r.1.blkExitPc = acc.blkExitPc
  | 0, _, _, _, _, _ => ⟨fun _ _ => ⟨rfl, rfl⟩, fun h => (by cases h), rfl, rfl⟩
  | fuel + 1, cur, acc, curS, hcurC, htailClean => by
    unfold walkFusedRpoBlockLoop
    split
    · rename_i hlt
      dsimp only
      have hcurN : cur < p.numSlots := Nat.lt_of_lt_of_le hlt hend
      have hcurS : acc.specState.val cur = curS := (hcurC hlt).1
      have hcurProg : acc.prog.getSlot cur = p.getSlot cur := (hcurC hlt).2
      have hstepEq : spec.stepOp acc.prog curS (acc.prog.getSlot cur) =
          (spec.rewriteOp p curS (p.getSlot cur), spec.transferOp p curS (p.getSlot cur)) := by
        rw [hcurProg, spec.stepOp_hdr curS (p.getSlot cur) acc.inv.hdr, spec.stepOp_eq]
      have hNext : (spec.stepOp acc.prog curS (acc.prog.getSlot cur)).2 = spec.transferOp p curS (p.getSlot cur) :=
        congrArg Prod.snd hstepEq
      let acc1 := headerRpoMaybeWriteSlot acc cur (acc.prog.getSlot cur)
        (spec.stepOp acc.prog curS (acc.prog.getSlot cur)).1
        hcurProg ((congrArg Prod.fst hstepEq).trans (by rw [hcurS, hcurProg])) (by rw [hszSlots]; omega)
      have hprops1 := headerRpoMaybeWriteSlot_props acc cur (acc.prog.getSlot cur)
        (spec.stepOp acc.prog curS (acc.prog.getSlot cur)).1
        hcurProg ((congrArg Prod.fst hstepEq).trans (by rw [hcurS, hcurProg])) (by rw [hszSlots]; omega)
      split
      · rename_i hterm
        refine ⟨fun x hx => ⟨by rw [hprops1.1], hprops1.2.2.2 x (by omega)⟩, fun _ => ?_, hprops1.2.1, hprops1.2.2.1⟩
        refine ⟨hcurN, fun sys st st' hwf hcu hs hpc hni hns hnr hnx => ?_⟩
        rw [hprops1.1, hcurS] at hs
        rw [hNext]
        exact spec.transfer_sound p sys curS (p.getSlot cur) st st' hwf hcu hs hni hns hnr hnx
      · rename_i hterm
        split
        · rename_i hnextLt
          split
          · rename_i hseqCond
            have hcurLtNext : cur < cur + (acc.prog.getSlot cur).slotSpan := by
              have := slotSpan_pos_fp (acc.prog.getSlot cur); omega
            have hnextPcEq : cur + (acc.prog.getSlot cur).slotSpan = cur + (p.getSlot cur).slotSpan := by
              rw [hcurProg]
            have hnextClean : acc1.specState.val (cur + (acc.prog.getSlot cur).slotSpan) = spec.empty ∧
                acc1.prog.getSlot (cur + (acc.prog.getSlot cur).slotSpan) = p.getSlot (cur + (acc.prog.getSlot cur).slotSpan) :=
              ⟨by rw [hprops1.1]; exact (htailClean _ hcurLtNext hnextLt).1,
               by rw [hprops1.2.2.2 _ (by omega)]; exact (htailClean _ hcurLtNext hnextLt).2⟩
            have hseqCondP : isSeqFusedOp (p.getSlot cur) = true ∧
                flow.inDegOf (cur + (p.getSlot cur).slotSpan) = 1 ∧
                p.isLeader (cur + (p.getSlot cur).slotSpan) = false :=
              ⟨hcurProg ▸ hseqCond.1, hnextPcEq ▸ hseqCond.2.1,
               by rw [← acc1.inv.hdr.isLeader_eq, ← hnextPcEq]; exact hseqCond.2.2⟩
            let acc2 := headerRpoStepSeqAcc hflow acc1 cur hcurN curS
              (spec.stepOp acc.prog curS (acc.prog.getSlot cur)).2
              (by rw [hprops1.1]; exact hcurS) hNext
              (hnextPcEq ▸ Nat.lt_of_lt_of_le hnextLt hend) hseqCondP (hnextPcEq ▸ hnextClean)
            have ih := walkFusedRpoBlockLoop_spec spec p cfg flow hflow mprot hszSlots endPc hend fuel
              (cur + (acc.prog.getSlot cur).slotSpan) acc2 (spec.stepOp acc.prog curS (acc.prog.getSlot cur)).2
              (fun _ => ⟨by dsimp only [acc2, headerRpoStepSeqAcc]; rw [headerRpoSetSpecState_specState_val]; simp [hnextPcEq],
                         by dsimp only [acc2, headerRpoStepSeqAcc]; rw [headerRpoSetSpecState_prog]; exact hnextClean.2⟩)
              (fun x hgx hxe => by
                have hne : (x == cur + (p.getSlot cur).slotSpan) = false := beq_false_of_ne (by omega)
                refine ⟨?_, ?_⟩
                · dsimp only [acc2, headerRpoStepSeqAcc]; rw [headerRpoSetSpecState_specState_val]
                  simp only [hne, Bool.false_eq_true, ↓reduceIte]
                  rw [hprops1.1]; exact (htailClean x (by omega) hxe).1
                · dsimp only [acc2, headerRpoStepSeqAcc]; rw [headerRpoSetSpecState_prog]
                  rw [hprops1.2.2.2 x (by omega)]; exact (htailClean x (by omega) hxe).2)
            refine ⟨fun x hx => ?_, ih.2.1,
                    ih.2.2.1.trans (by dsimp only [acc2, headerRpoStepSeqAcc]; rw [headerRpoSetSpecState_blkOut]; exact hprops1.2.1),
                    ih.2.2.2.trans (by dsimp only [acc2, headerRpoStepSeqAcc]; rw [headerRpoSetSpecState_blkExitPc]; exact hprops1.2.2.1)⟩
            have h1 := ih.1 x (by omega)
            have hneN : (x == cur + (p.getSlot cur).slotSpan) = false := beq_false_of_ne (by omega)
            refine ⟨?_, ?_⟩
            · rw [h1.1]; dsimp only [acc2, headerRpoStepSeqAcc]; rw [headerRpoSetSpecState_specState_val]
              simp only [hneN, Bool.false_eq_true, ↓reduceIte]; rw [hprops1.1]
            · rw [h1.2]; dsimp only [acc2, headerRpoStepSeqAcc]; rw [headerRpoSetSpecState_prog]
              exact hprops1.2.2.2 x (by omega)
          · rename_i hseqCond
            have hcurLtNext : cur < cur + (acc.prog.getSlot cur).slotSpan := by
              have := slotSpan_pos_fp (acc.prog.getSlot cur); omega
            have ih := walkFusedRpoBlockLoop_spec spec p cfg flow hflow mprot hszSlots endPc hend fuel
              (cur + (acc.prog.getSlot cur).slotSpan) acc1 spec.empty
              (fun _ => ⟨by rw [hprops1.1]; exact (htailClean _ hcurLtNext hnextLt).1,
                         by rw [hprops1.2.2.2 _ (by omega)]; exact (htailClean _ hcurLtNext hnextLt).2⟩)
              (fun x hgx hxe => ⟨by rw [hprops1.1]; exact (htailClean x (by omega) hxe).1,
                                 by rw [hprops1.2.2.2 x (by omega)]; exact (htailClean x (by omega) hxe).2⟩)
            refine ⟨fun x hx => ?_, ih.2.1, ih.2.2.1.trans hprops1.2.1, ih.2.2.2.trans hprops1.2.2.1⟩
            have h1 := ih.1 x (by omega)
            exact ⟨by rw [h1.1, hprops1.1], by rw [h1.2]; exact hprops1.2.2.2 x (by omega)⟩
        · rename_i hnextLt
          refine ⟨fun x hx => ⟨by rw [hprops1.1], hprops1.2.2.2 x (by omega)⟩, fun _ => ?_, hprops1.2.1, hprops1.2.2.1⟩
          refine ⟨hcurN, fun sys st st' hwf hcu hs hpc hni hns hnr hnx => ?_⟩
          rw [hprops1.1, hcurS] at hs
          rw [hNext]
          exact spec.transfer_sound p sys curS (p.getSlot cur) st st' hwf hcu hs hni hns hnr hnx
    · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun h => (by cases h), rfl, rfl⟩

private def findEnclosingBlockLoop (starts : Array UInt32) (pc : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if starts[mid]!.toNat ≤ pc then
        findEnclosingBlockLoop starts pc fuel mid hi
      else
        findEnclosingBlockLoop starts pc fuel lo mid
    else lo

@[inline] private def findEnclosingBlockFast (cfg : CfgSummary) (pc : Nat) : UInt32 :=
  let direct := cfg.blockOfPc pc
  if direct != noBlockId then direct
  else
    let n := min cfg.blockStart.size cfg.blockEnd.size
    if n == 0 then noBlockId
    else
      let lo := findEnclosingBlockLoop cfg.blockStart pc 32 0 n
      if lo < n && cfg.blockStart[lo]!.toNat ≤ pc && pc < cfg.blockEnd[lo]!.toNat then
        lo.toUInt32
      else noBlockId

private abbrev BlockWalker (spec : HeaderRpoSpec) :=
  ∀ (p : PackedIrProg) (cfg : CfgSummary) (flow : ExactFlow) (_ : ExactFlowSound p cfg flow)
    (mprot : BitSet) (_ : p.slots.size = 16 * p.numSlots) (endPc : Nat) (_ : endPc ≤ p.numSlots)
    (_fuel cur : Nat) (acc : HeaderRpoAcc spec p cfg flow mprot) (curS : spec.State),
    (cur < endPc → acc.specState.val cur = curS ∧ acc.prog.getSlot cur = p.getSlot cur) →
    (∀ x, cur < x → x < endPc → acc.specState.val x = spec.empty ∧ acc.prog.getSlot x = p.getSlot x) →
    HeaderRpoAcc spec p cfg flow mprot × Nat × spec.State × Bool

private theorem blockWalker_spec (spec : HeaderRpoSpec)
    (walk : BlockWalker spec) (hw : walk = walkFusedRpoBlockLoop spec) (p : PackedIrProg) (cfg : CfgSummary)
    (flow : ExactFlow) (hflow : ExactFlowSound p cfg flow) (mprot : BitSet)
    (hszSlots : p.slots.size = 16 * p.numSlots) (endPc : Nat) (hend : endPc ≤ p.numSlots) :
    ∀ (fuel cur : Nat) (acc : HeaderRpoAcc spec p cfg flow mprot) (curS : spec.State)
      (hcurC : cur < endPc → acc.specState.val cur = curS ∧ acc.prog.getSlot cur = p.getSlot cur)
      (htailClean : ∀ x, cur < x → x < endPc → acc.specState.val x = spec.empty ∧ acc.prog.getSlot x = p.getSlot x),
      let r := walk p cfg flow hflow mprot hszSlots endPc hend fuel cur acc curS hcurC htailClean
      (∀ x, (x < cur ∨ endPc ≤ x) → r.1.specState.val x = acc.specState.val x ∧ r.1.prog.getSlot x = acc.prog.getSlot x) ∧
      (r.2.2.2 = true →
        r.2.1 < p.numSlots ∧
        ∀ sys st st', RegsWf st.vm → ¬ st.vm.cu ≤ 0 → spec.holds p (r.1.specState.val r.2.1) st.vm → st.vm.pc = r.2.1 →
          (∀ tgt, p.getSlot r.2.1 ≠ .callImm tgt) →
          (∀ h, p.getSlot r.2.1 ≠ .callSyscall h) →
          (∀ r', p.getSlot r.2.1 ≠ .callReg r') →
          p.getSlot r.2.1 ≠ .exit →
          (stepOpView p sys (p.getSlot r.2.1) st false = .cont st' → spec.holds p r.2.2.1 st'.vm) ∧
          (∀ e sv, stepOpView p sys (p.getSlot r.2.1) st false = .contSpan e st' sv → spec.holds p r.2.2.1 st'.vm)) ∧
      r.1.blkOut = acc.blkOut ∧ r.1.blkExitPc = acc.blkExitPc := by
  subst walk
  exact walkFusedRpoBlockLoop_spec spec p cfg flow hflow mprot hszSlots endPc hend

/-- Process blocks in `cfg.rpoOrder` left-to-right using linear `bitSetSetLinear` (`RC = 1`). -/
@[specialize spec walk] private def headerRpoBlocksLoop (spec : HeaderRpoSpec)
    (walk : BlockWalker spec) (hw : walk = walkFusedRpoBlockLoop spec) (p : PackedIrProg) (cfg : CfgSummary)
    (flow : ExactFlow) (hflow : ExactFlowSound p cfg flow) (mprot : BitSet)
    (hszSlots : p.slots.size = 16 * p.numSlots) (hsmall : p.numSlots < 2 ^ 32)
    (hblkWf : cfg.blockStart.size = cfg.numBlocks ∧ cfg.blockEnd.size = cfg.numBlocks ∧
      ∀ b < cfg.numBlocks, cfg.blockStart[b]!.toNat < cfg.blockEnd[b]!.toNat ∧
        cfg.blockEnd[b]!.toNat ≤ p.numSlots ∧ (Reach.directView p).isLeader cfg.blockStart[b]!.toNat = true)
    (hdisj : ∀ b1 b2, b1 < cfg.numBlocks → b2 < cfg.numBlocks → b1 ≠ b2 →
      cfg.blockEnd[b1]!.toNat ≤ cfg.blockStart[b2]!.toNat ∨ cfg.blockEnd[b2]!.toNat ≤ cfg.blockStart[b1]!.toNat) :
    ∀ (_rem _rpoIdx : Nat) (acc : HeaderRpoAcc spec p cfg flow mprot) (vis : BitSet),
      acc.blkOut.size = cfg.numBlocks →
      acc.blkExitPc.size = cfg.numBlocks →
      vis.bytes.size = (cfg.numBlocks + 7) / 8 →
      (∀ b < cfg.numBlocks, vis.test b = false →
        ∀ x, cfg.blockStart[b]!.toNat ≤ x → x < cfg.blockEnd[b]!.toNat →
          acc.specState.val x = spec.empty ∧ acc.prog.getSlot x = p.getSlot x) →
      HeaderRpoAcc spec p cfg flow mprot
  | 0, _, acc, _, _, _, _, _ => acc
  | rem + 1, rpoIdx, acc, vis, hbOutSz, hbExitSz, hvisSz, hunvis =>
    if hrpo : rpoIdx < cfg.rpoOrder.size then
      let b := cfg.rpoOrder[rpoIdx]!.toNat
      if hbv : b < cfg.numBlocks ∧ vis.test b = false then
        let hb := hbv.1
        have hbw := hblkWf.2.2 b hb
        let startPc := cfg.blockStart[b]!.toNat
        let endPc := cfg.blockEnd[b]!.toNat
        have hcleanBlk := hunvis b hb hbv.2
        let accEntry :
            { t : HeaderRpoAcc spec p cfg flow mprot × spec.State //
              t.1.specState.val startPc = t.2 ∧
              (∀ x, x ≠ startPc → t.1.specState.val x = acc.specState.val x) ∧
              t.1.prog = acc.prog ∧ t.1.blkOut = acc.blkOut ∧ t.1.blkExitPc = acc.blkExitPc } :=
          if hcross : (flow.hasCallReg = false ∨ acc.prog.isLeader startPc = false) ∧ b < 2 ^ 32 ∧ cfg.blockOfPc startPc = b.toUInt32 ∧ b.toUInt32 ≠ noBlockId then
            have hbu : b.toUInt32.toNat = b := by
              simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hcross.2.1]
            if hd1 : flow.inDegOf startPc = 1 then
              let p0Pc := (flow.predPc0Of b).toNat
              let pb0 := (findEnclosingBlockFast cfg p0Pc).toNat
              if hp0ok : pb0 < acc.blkExitPc.size ∧ acc.blkExitPc[pb0]! ≠ noBlockId ∧
                  acc.blkExitPc[pb0]!.toNat = p0Pc ∧ p0Pc ≠ startPc then
                let s0 := acc.blkOut[pb0]!
                have hb0 := acc.inv.exitSound pb0 hp0ok.1 hp0ok.2.1
                let acc' := headerRpoSetSpecState acc startPc s0 (hcleanBlk startPc (Nat.le_refl _) hbw.1).1
                  (fun hbar => by rw [hd1] at hbar; exact absurd hbar (by decide))
                  (fun hcr hl => by
                    have hc := hcross.1
                    rw [acc.inv.hdr.isLeader_eq, hl, hcr] at hc
                    simp at hc)
                  (fun q hq hedge sys st st' hwf hcu hs hpc => by
                    have hqeq : q = p0Pc := by
                      have := hflow.edgeBlk1 hsmall q hq startPc (by omega) hedge hd1 b.toUInt32
                        hcross.2.2.1 hcross.2.2.2 (by rw [hbu]; exact hb) (by rw [hbu, hblkWf.1]; exact hb)
                        (by rw [hbu])
                      rw [hbu] at this; exact this
                    have hqex : acc.blkExitPc[pb0]!.toNat = q := hp0ok.2.2.1.trans hqeq.symm
                    have hnoCall : (∀ t, p.getSlot q ≠ .callImm t) ∧ (∀ h, p.getSlot q ≠ .callSyscall h) ∧
                        (∀ r, p.getSlot q ≠ .callReg r) ∧ p.getSlot q ≠ .exit := by
                      cases hop : p.getSlot q <;> simp [HasFlowEdge, hop] at hedge
                      all_goals exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
                    have hstep := hb0.2.2 sys st st' hwf hcu (hqex.symm ▸ hs) (hpc.trans hqex.symm)
                      (hqex.symm ▸ hnoCall.1) (hqex.symm ▸ hnoCall.2.1)
                      (hqex.symm ▸ hnoCall.2.2.1) (hqex.symm ▸ hnoCall.2.2.2)
                    exact ⟨fun h _ => hstep.1 (hqex.symm ▸ h), fun e sv h _ => hstep.2 e sv (hqex.symm ▸ h)⟩)
                  (fun q hq hedge => by
                    have hqeq := hflow.edgeBlk1 hsmall q hq startPc (by omega) hedge hd1 b.toUInt32
                      hcross.2.2.1 hcross.2.2.2 (by rw [hbu]; exact hb) (by rw [hbu, hblkWf.1]; exact hb) (by rw [hbu])
                    rw [hbu] at hqeq; omega)
                  (hcleanBlk startPc (Nat.le_refl _) hbw.1).2
                ⟨(acc', s0), by dsimp only [acc']; rw [headerRpoSetSpecState_specState_val]; simp,
                  fun x hne => by dsimp only [acc']; rw [headerRpoSetSpecState_specState_val, beq_false_of_ne hne]; rfl,
                  by dsimp only [acc']; exact headerRpoSetSpecState_prog ..,
                  by dsimp only [acc']; exact headerRpoSetSpecState_blkOut ..,
                  by dsimp only [acc']; exact headerRpoSetSpecState_blkExitPc ..⟩
              else
                ⟨(acc, spec.empty), (hcleanBlk startPc (Nat.le_refl _) hbw.1).1, fun _ _ => rfl, rfl, rfl, rfl⟩
            else if hd2 : flow.inDegOf startPc = 2 then
              let p0Pc := (flow.predPc0Of b).toNat
              let p1Pc := (flow.predPc1Of b).toNat
              let pb0 := (findEnclosingBlockFast cfg p0Pc).toNat
              let pb1 := (findEnclosingBlockFast cfg p1Pc).toNat
              if hdiam : pb0 < acc.blkExitPc.size ∧ acc.blkExitPc[pb0]! ≠ noBlockId ∧
                  acc.blkExitPc[pb0]!.toNat = p0Pc ∧ p0Pc ≠ startPc ∧
                  pb1 < acc.blkExitPc.size ∧ acc.blkExitPc[pb1]! ≠ noBlockId ∧
                  acc.blkExitPc[pb1]!.toNat = p1Pc ∧ p1Pc ≠ startPc then
                let sMeet := spec.meet acc.blkOut[pb0]! acc.blkOut[pb1]!
                have hb0 := acc.inv.exitSound pb0 hdiam.1 hdiam.2.1
                have hb1 := acc.inv.exitSound pb1 hdiam.2.2.2.2.1 hdiam.2.2.2.2.2.1
                let acc' := headerRpoSetSpecState acc startPc sMeet (hcleanBlk startPc (Nat.le_refl _) hbw.1).1
                  (fun hbar => by rw [hd2] at hbar; exact absurd hbar (by decide))
                  (fun hcr hl => by
                    have hc := hcross.1
                    rw [acc.inv.hdr.isLeader_eq, hl, hcr] at hc
                    simp at hc)
                  (fun q hq hedge sys st st' hwf hcu hs hpc => by
                    have hqor := hflow.edgeBlk2 hsmall q hq startPc (by omega) hedge hd2 b.toUInt32
                      hcross.2.2.1 hcross.2.2.2 (by rw [hbu]; exact hb) (by rw [hbu, hblkWf.1]; exact hb) (by rw [hbu])
                    rw [hbu] at hqor
                    have hnoCall : (∀ t, p.getSlot q ≠ .callImm t) ∧ (∀ h, p.getSlot q ≠ .callSyscall h) ∧
                        (∀ r, p.getSlot q ≠ .callReg r) ∧ p.getSlot q ≠ .exit := by
                      cases hop : p.getSlot q <;> simp [HasFlowEdge, hop] at hedge
                      all_goals exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
                    rcases hqor with hq0 | hq1
                    · have hqex : acc.blkExitPc[pb0]!.toNat = q := hdiam.2.2.1.trans hq0.symm
                      have hstep := hb0.2.2 sys st st' hwf hcu (hqex.symm ▸ hs) (hpc.trans hqex.symm)
                        (hqex.symm ▸ hnoCall.1) (hqex.symm ▸ hnoCall.2.1)
                        (hqex.symm ▸ hnoCall.2.2.1) (hqex.symm ▸ hnoCall.2.2.2)
                      exact ⟨fun h _ => spec.meet_left p _ _ _ (hstep.1 (hqex.symm ▸ h)),
                             fun e sv h _ => spec.meet_left p _ _ _ (hstep.2 e sv (hqex.symm ▸ h))⟩
                    · have hqex : acc.blkExitPc[pb1]!.toNat = q := hdiam.2.2.2.2.2.2.1.trans hq1.symm
                      have hstep := hb1.2.2 sys st st' hwf hcu (hqex.symm ▸ hs) (hpc.trans hqex.symm)
                        (hqex.symm ▸ hnoCall.1) (hqex.symm ▸ hnoCall.2.1)
                        (hqex.symm ▸ hnoCall.2.2.1) (hqex.symm ▸ hnoCall.2.2.2)
                      exact ⟨fun h _ => spec.meet_right p _ _ _ (hstep.1 (hqex.symm ▸ h)),
                             fun e sv h _ => spec.meet_right p _ _ _ (hstep.2 e sv (hqex.symm ▸ h))⟩)
                  (fun q hq hedge => by
                    have hqor := hflow.edgeBlk2 hsmall q hq startPc (by omega) hedge hd2 b.toUInt32
                      hcross.2.2.1 hcross.2.2.2 (by rw [hbu]; exact hb) (by rw [hbu, hblkWf.1]; exact hb) (by rw [hbu])
                    rw [hbu] at hqor; rcases hqor with hq0 | hq1 <;> omega)
                  (hcleanBlk startPc (Nat.le_refl _) hbw.1).2
                ⟨(acc', sMeet), by dsimp only [acc']; rw [headerRpoSetSpecState_specState_val]; simp,
                  fun x hne => by dsimp only [acc']; rw [headerRpoSetSpecState_specState_val, beq_false_of_ne hne]; rfl,
                  by dsimp only [acc']; exact headerRpoSetSpecState_prog ..,
                  by dsimp only [acc']; exact headerRpoSetSpecState_blkOut ..,
                  by dsimp only [acc']; exact headerRpoSetSpecState_blkExitPc ..⟩
              else
                ⟨(acc, spec.empty), (hcleanBlk startPc (Nat.le_refl _) hbw.1).1, fun _ _ => rfl, rfl, rfl, rfl⟩
            else
              ⟨(acc, spec.empty), (hcleanBlk startPc (Nat.le_refl _) hbw.1).1, fun _ _ => rfl, rfl, rfl, rfl⟩
          else
            ⟨(acc, spec.empty), (hcleanBlk startPc (Nat.le_refl _) hbw.1).1, fun _ _ => rfl, rfl, rfl, rfl⟩
        let walkRes :=
          walk p cfg flow hflow mprot hszSlots endPc hbw.2.1
            (endPc - startPc) startPc accEntry.1.1 accEntry.1.2
            (fun _ => ⟨accEntry.2.1, by rw [accEntry.2.2.2.1]; exact (hcleanBlk startPc (Nat.le_refl _) hbw.1).2⟩)
            (fun x hgt hxe => by
              rw [accEntry.2.2.1 x (by omega), accEntry.2.2.2.1]
              exact hcleanBlk x (by omega) hxe)
        have hWspec := blockWalker_spec spec walk hw p cfg flow hflow mprot hszSlots endPc hbw.2.1
          (endPc - startPc) startPc accEntry.1.1 accEntry.1.2
          (fun _ => ⟨accEntry.2.1, by rw [accEntry.2.2.2.1]; exact (hcleanBlk startPc (Nat.le_refl _) hbw.1).2⟩)
          (fun x hgt hxe => by
            rw [accEntry.2.2.1 x (by omega), accEntry.2.2.2.1]
            exact hcleanBlk x (by omega) hxe)
        have hWszOut : walkRes.1.blkOut.size = cfg.numBlocks := by
          dsimp only [walkRes]; rw [hWspec.2.2.1, accEntry.2.2.2.2.1]; exact hbOutSz
        have hWszExit : walkRes.1.blkExitPc.size = cfg.numBlocks := by
          dsimp only [walkRes]; rw [hWspec.2.2.2, accEntry.2.2.2.2.2]; exact hbExitSz
        let accFinal :=
          if hex : walkRes.2.2.2 = true ∧ b < walkRes.1.blkOut.size ∧ b < walkRes.1.blkExitPc.size then
            have hexS := hWspec.2.1 hex.1
            headerRpoRecordExit walkRes.1 b walkRes.2.1 walkRes.2.2.1 hex.2.1 hex.2.2 hexS.1
              (by
                have hlt32 : walkRes.2.1 < 2 ^ 32 := Nat.lt_trans hexS.1 hsmall
                simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32])
              hexS.2
          else walkRes.1
        let vis' := bitSetSetLinear vis b
        have hvisEq : vis' = vis.set b := bitSetSetLinear_eq_set vis b
        headerRpoBlocksLoop spec walk hw p cfg flow hflow mprot hszSlots hsmall hblkWf hdisj rem (rpoIdx + 1)
          accFinal vis'
          (by dsimp only [accFinal]; split
              · rw [headerRpoRecordExit_blkOut, array_set_bang_size]; exact hWszOut
              · exact hWszOut)
          (by dsimp only [accFinal]; split
              · rw [headerRpoRecordExit_blkExitPc, array_set_bang_size]; exact hWszExit
              · exact hWszExit)
          (by rw [hvisEq, BitSet.size_set]; exact hvisSz)
          (fun b' hb' hvis' x hxs hxe => by
            rw [hvisEq] at hvis'
            have hneb : b' ≠ b := fun heq => by
              subst heq
              have ht := BitSet.test_set_self vis b (by omega)
              rw [ht] at hvis'; cases hvis'
            have hvis0 : vis.test b' = false := by
              rwa [BitSet.test_set_ne vis b b' (Ne.symm hneb)] at hvis'
            have hdisj' := hdisj b b' hb hb' (Ne.symm hneb)
            have hxout : x < startPc ∨ endPc ≤ x := by omega
            have hax := hWspec.1 x hxout
            have hrecEq : accFinal.specState.val x = walkRes.1.specState.val x ∧ accFinal.prog.getSlot x = walkRes.1.prog.getSlot x := by
              dsimp only [accFinal]; split
              · rw [headerRpoRecordExit_specState, headerRpoRecordExit_prog]; exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
            rw [hrecEq.1, hrecEq.2]
            dsimp only [walkRes]
            rw [hax.1, hax.2, accEntry.2.2.1 x (by omega), accEntry.2.2.2.1]
            exact hunvis b' hb' hvis0 x hxs hxe)
      else
        headerRpoBlocksLoop spec walk hw p cfg flow hflow mprot hszSlots hsmall hblkWf hdisj rem (rpoIdx + 1)
          acc vis hbOutSz hbExitSz hvisSz hunvis
    else
      acc

/-- Execute a `HeaderRpoSpec` pass over `p` reusing precomputed `(cfg, flow, mprot)`. -/
@[inline] private def runHeaderRpoAccWith (spec : HeaderRpoSpec)
    (walk : BlockWalker spec) (hw : walk = walkFusedRpoBlockLoop spec) (p : PackedIrProg) (cfg : CfgSummary)
    (flow : ExactFlow) (hflow : ExactFlowSound p cfg flow) (mprot : BitSet)
    (hsz : p.slots.size = 16 * p.numSlots) (hsmall : p.numSlots < 2 ^ 32)
    (hblkWf : cfg.blockStart.size = cfg.numBlocks ∧ cfg.blockEnd.size = cfg.numBlocks ∧
      ∀ b < cfg.numBlocks, cfg.blockStart[b]!.toNat < cfg.blockEnd[b]!.toNat ∧
        cfg.blockEnd[b]!.toNat ≤ p.numSlots ∧ (Reach.directView p).isLeader cfg.blockStart[b]!.toNat = true)
    (hdisj : ∀ b1 b2, b1 < cfg.numBlocks → b2 < cfg.numBlocks → b1 ≠ b2 →
      cfg.blockEnd[b1]!.toNat ≤ cfg.blockStart[b2]!.toNat ∨ cfg.blockEnd[b2]!.toNat ≤ cfg.blockStart[b1]!.toNat) :
    HeaderRpoAcc spec p cfg flow mprot :=
  let initAcc : HeaderRpoAcc spec p cfg flow mprot := {
    prog := p
    blkOut := Array.replicate cfg.numBlocks spec.empty
    blkExitPc := Array.replicate cfg.numBlocks noBlockId
    specState := FGhost.mk (fun _ => spec.empty)
    inv := {
      hdr := ProgHeaderEq.refl p
      emptyEq := fun _ => rfl
      macroTails := fun _ _ => rfl
      slotRewritten := fun _ _ => Or.inl rfl
      barrierEmpty := fun _ _ _ => by rw [FGhost.val_mk]
      callRegEmpty := fun _ _ _ _ => by rw [FGhost.val_mk]
      edgePres := fun _ _ _ _ _ _ _ _ _ _ _ _ => by
        rw [FGhost.val_mk]; exact ⟨fun _ _ => spec.holds_empty _ _, fun _ _ _ _ => spec.holds_empty _ _⟩
      exitSound := fun b hb hne => by
        rw [getElem!_pos _ b hb, Array.getElem_replicate] at hne
        exact absurd rfl hne
    }
  }
  headerRpoBlocksLoop spec walk hw p cfg flow hflow mprot hsz hsmall hblkWf hdisj
    cfg.rpoOrder.size 0 initAcc (BitSet.empty cfg.numBlocks)
    (Array.size_replicate) (Array.size_replicate) (zeroByteArray_size _)
    (fun _ _ _ _ _ _ => ⟨by rw [FGhost.val_mk], rfl⟩)

/-- **Generic `ExactFlowSound` Transfer Across ANY `HeaderRpoSpec`:**
    Proves once that the shared `(cfg, flow)` remains exact after running any (fused) `HeaderRpoSpec`. -/
private theorem exactFlowSound_of_headerRpo (spec : HeaderRpoSpec) (p : PackedIrProg) (cfg : CfgSummary)
    (flow : ExactFlow) (mprot : BitSet) (acc : HeaderRpoAcc spec p cfg flow mprot)
    (hflow : ExactFlowSound p cfg flow) : ExactFlowSound acc.prog cfg flow := by
  have hhdr := acc.inv.hdr
  have hrew := acc.inv.slotRewritten
  have hcallImm : ∀ q < p.numSlots, ∀ tgt, acc.prog.getSlot q = .callImm tgt → p.getSlot q = .callImm tgt := fun q hq tgt h => by
    rcases hrew q hq with heq | hr
    · exact heq.symm.trans h
    · exact (spec.rewrite_calls p (acc.specState.val q) (p.getSlot q)).1 tgt (hr.symm.trans h)
  have hcallSys : ∀ q < p.numSlots, ∀ h, acc.prog.getSlot q = .callSyscall h → p.getSlot q = .callSyscall h := fun q hq h he => by
    rcases hrew q hq with heq | hr
    · exact heq.symm.trans he
    · exact (spec.rewrite_calls p (acc.specState.val q) (p.getSlot q)).2.1 h (hr.symm.trans he)
  have hcallReg : ∀ q < p.numSlots, ∀ r, acc.prog.getSlot q = .callReg r → p.getSlot q = .callReg r := fun q hq r he => by
    rcases hrew q hq with heq | hr
    · exact heq.symm.trans he
    · exact (spec.rewrite_calls p (acc.specState.val q) (p.getSlot q)).2.2.1 r (hr.symm.trans he)
  have hedge : ∀ q < p.numSlots, ∀ tgt, HasFlowEdge acc.prog q tgt → HasFlowEdge p q tgt := fun q hq tgt he => by
    rw [← hasFlowEdgeOp_eq_hasFlowEdge] at he ⊢
    rcases hrew q hq with heq | hr
    · rwa [heq] at he
    · rw [hr] at he; exact spec.rewrite_flow p (acc.specState.val q) (p.getSlot q) q tgt he
  exact {
    inDegSz     := by rw [hhdr.numSlots_eq]; exact hflow.inDegSz
    p0Sz        := hflow.p0Sz
    p1Sz        := hflow.p1Sz
    entryBarr   := fun h => by rw [hhdr.entryPc_eq, hhdr.numSlots_eq] at h; rw [hhdr.entryPc_eq]; exact hflow.entryBarr h
    noCallReg   := fun hcr q hq r hop =>
      hflow.noCallReg hcr q (hhdr.numSlots_eq ▸ hq) r (hcallReg q (hhdr.numSlots_eq ▸ hq) r hop)
    callImmBarr := fun q hq tgt hop => by
      have hq0 : q < p.numSlots := hhdr.numSlots_eq ▸ hq
      have hci := hflow.callImmBarr q hq0 tgt (hcallImm q hq0 tgt hop)
      rw [hhdr.numSlots_eq]; exact hci
    callSysBarr := fun q hq h hop => by
      have hq0 : q < p.numSlots := hhdr.numSlots_eq ▸ hq
      have hcs := hflow.callSysBarr q hq0 h (hcallSys q hq0 h hop)
      rw [hhdr.numSlots_eq]; exact hcs
    callRegBarr := fun q hq r hop => by
      have hq0 : q < p.numSlots := hhdr.numSlots_eq ▸ hq
      have hcr := hflow.callRegBarr q hq0 r (hcallReg q hq0 r hop)
      rw [hhdr.numSlots_eq]; exact hcr
    rawCallBarr := fun q hq hraw h1 => by
      have hq0 : q < p.numSlots := hhdr.numSlots_eq ▸ hq
      have hraw0 : rawTextIsCallOpcode p q = true := by
        unfold rawTextIsCallOpcode at hraw ⊢; rwa [hhdr.rawText_eq] at hraw
      exact hflow.rawCallBarr q hq0 hraw0 (hhdr.numSlots_eq ▸ h1)
    edgePos     := fun q hq tgt ht he =>
      hflow.edgePos q (hhdr.numSlots_eq ▸ hq) tgt (hhdr.numSlots_eq ▸ ht) (hedge q (hhdr.numSlots_eq ▸ hq) tgt he)
    edgeUnique  := fun q1 h1 q2 h2 tgt ht e1 e2 hd =>
      hflow.edgeUnique q1 (hhdr.numSlots_eq ▸ h1) q2 (hhdr.numSlots_eq ▸ h2) tgt (hhdr.numSlots_eq ▸ ht)
        (hedge q1 (hhdr.numSlots_eq ▸ h1) tgt e1) (hedge q2 (hhdr.numSlots_eq ▸ h2) tgt e2) hd
    edgeBlk1    := fun hsm q hq tgt ht he hd =>
      hflow.edgeBlk1 (hhdr.numSlots_eq ▸ hsm) q (hhdr.numSlots_eq ▸ hq) tgt (hhdr.numSlots_eq ▸ ht)
        (hedge q (hhdr.numSlots_eq ▸ hq) tgt he) hd
    edgeBlk2    := fun hsm q hq tgt ht he hd =>
      hflow.edgeBlk2 (hhdr.numSlots_eq ▸ hsm) q (hhdr.numSlots_eq ▸ hq) tgt (hhdr.numSlots_eq ▸ ht)
        (hedge q (hhdr.numSlots_eq ▸ hq) tgt he) hd
  }

/-- **Generic `FusedMacroProtectedSpec` Transfer Across ANY `HeaderRpoSpec`.** -/
private theorem macroProtected_of_headerRpo (spec : HeaderRpoSpec) (p : PackedIrProg) (cfg : CfgSummary)
    (flow : ExactFlow) (mprot : BitSet) (acc : HeaderRpoAcc spec p cfg flow mprot)
    (hmprot : FusedMacroProtectedSpec p mprot) : FusedMacroProtectedSpec acc.prog mprot := fun q hq hm => by
  have hhdr := acc.inv.hdr
  have hq0 : q < p.numSlots := hhdr.numSlots_eq ▸ hq
  rcases hm with ⟨kind, sp, ct, ca, r0, r1, r2, r3, a0, a1, hop⟩
  have hop0 : p.getSlot q = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 := by
    rcases acc.inv.slotRewritten q hq0 with heq | hr
    · exact heq.symm.trans hop
    · exact (spec.rewrite_calls p (acc.specState.val q) (p.getSlot q)).2.2.2.2
        kind sp ct ca r0 r1 r2 r3 a0 a1 (hr.symm.trans hop)
  have hmp := hmprot q hq0 ⟨kind, sp, ct, ca, r0, r1, r2, r3, a0, a1, hop0⟩
  rw [hhdr.numSlots_eq]; exact hmp

/-! ### Step-Preservation Helpers & Universal Soundness of `HeaderRpoAcc` -/

private theorem decodeAtWithMode_call_rawOpcode_fp (ver : Version) (raw : ByteArray) (pc : Nat)
    (perm : Bool) (insn : Insn)
    (hdec : decodeAtWithMode ver raw pc perm = .ok insn)
    (hcall : (∃ tgt, insn = .callImm tgt) ∨ (∃ r, insn = .callReg r)) :
    let off := 8 * pc
    off < raw.size ∧ (raw.get! off = 0x85 ∨ raw.get! off = 0x8d) := by
  unfold decodeAtWithMode at hdec
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hdec
  cases hr : readRawWord raw pc with
  | none => rw [hr] at hdec; cases hdec
  | some w =>
    rw [hr] at hdec; unfold readRawWord at hr; dsimp only at hr
    split at hr
    · rename_i hle
      injection hr with hw
      have hoff : 8 * pc < raw.size := by omega
      have hopc : raw.get! (8 * pc) = w.opc := by
        have hcomm : pc * 8 = 8 * pc := Nat.mul_comm pc 8
        rw [← hw]; dsimp only; rw [hcomm]
      refine ⟨hoff, ?_⟩
      rw [hopc]; dsimp only at hdec
      split at hdec
      all_goals first
        | (left; assumption)
        | (right; assumption)
        | (rcases hcall with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (repeat (first | split at hdec | cases hdec)))
    · cases hr

private theorem stepOpView_ofInsn_cold_step_fp (p : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (insn : Insn) {st st' : PackedIrState} (hwf : RegsWf st.vm) :
    (stepOpView p sys (IrOpView.ofInsn insn) st true = .cont st' →
      st'.coldMidBlock = !p.isLeader st'.vm.pc ∧
      (st'.vm.frames = st.vm.frames ∨
       (0 < st.vm.frames.size ∧ st'.vm.frames = st.vm.frames.pop) ∨
       (((∃ tgt, insn = .callImm tgt) ∨ (∃ r, insn = .callReg r)) ∧
        ∃ f, f.returnPc = st.vm.pc + 1 ∧ st'.vm.frames = st.vm.frames.push f))) ∧
    (∀ e sv, stepOpView p sys (IrOpView.ofInsn insn) st true = .contSpan e st' sv → False) := by
  cases insn with
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | endian _ _ | lddw _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | ldx _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], Or.inl rfl⟩
  | stx _ _ _ _ | stImm _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp, Or.inl rfl⟩
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [IrOpView.ofInsn, stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.clearWins], Or.inl rfl⟩
  | callImm tgt =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    refine ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inr ⟨Or.inl ⟨tgt, rfl⟩, _, rfl, rfl⟩)⟩
  | callSyscall hash =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
    | halt _ _ => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | cont vm' =>
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      have hfr := (hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hwf hs).2.2
      exact ⟨by simp [PackedIrState.clearWins], Or.inl hfr⟩
  | callReg r =>
    simp only [IrOpView.ofInsn, stepOpView, IrOpView.slotSpan]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    refine ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inr ⟨Or.inr ⟨r, rfl⟩, _, rfl, rfl⟩)⟩
  | exit =>
    simp only [IrOpView.ofInsn, stepOpView]; split
    · rename_i hpos
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact ⟨by simp [PackedIrState.clearWins], Or.inr (Or.inl ⟨hpos, rfl⟩)⟩
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩

private theorem stepOpView_nonCall_frames_cold_fp (p : PackedIrProg) (sys : SyscallHandler)
    (op : IrOpView) {st st' : PackedIrState} (hcold : st.coldMidBlock = false)
    (hni : ∀ tgt, op ≠ .callImm tgt) (hns : ∀ h, op ≠ .callSyscall h)
    (hnr : ∀ r, op ≠ .callReg r) (hnx : op ≠ .exit) :
    (stepOpView p sys op st false = .cont st' → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) ∧
    (∀ e sv, stepOpView p sys op st false = .contSpan e st' sv → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) := by
  have hmc : ∀ {cost : Nat} {oocPc : Nat → Nat} {nextSt : PackedIrState},
      nextSt.coldMidBlock = false → nextSt.vm.frames = st.vm.frames →
      (stepMacroCond st cost oocPc nextSt = .cont st' → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) ∧
      (∀ e sv, stepMacroCond st cost oocPc nextSt = .contSpan e st' sv → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) := by
    intro cost oocPc nextSt hnc hnf; refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; exact ⟨hnc, hnf⟩
      cases h
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h; exact ⟨hnc, hnf⟩
  have hmf : ∀ {slotIdx : Nat} {code : ExitCode} {faultVm : VmState} {memAt : Nat → GuestMem},
      (stepMacroFaultAt st slotIdx code faultVm memAt = .cont st' → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) ∧
      (∀ e sv, stepMacroFaultAt st slotIdx code faultVm memAt = .contSpan e st' sv → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) := by
    intro _ _ _ _; refine ⟨fun h => ?_, fun _ _ h => ?_⟩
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

private theorem array_push_get!_lt_fp {α : Type} [Inhabited α] (a : Array α) (v : α) (i : Nat)
    (hi : i < a.size) : (a.push v)[i]! = a[i]! := by
  rw [getElem!_pos _ i (by rw [Array.size_push]; omega), Array.getElem_push_lt hi, getElem!_pos _ i hi]

private theorem array_push_get!_eq_fp {α : Type} [Inhabited α] (a : Array α) (v : α) :
    (a.push v)[a.size]! = v := by
  rw [getElem!_pos _ a.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]

private theorem array_pop_get!_fp {α : Type} [Inhabited α] (a : Array α) (i : Nat) (hi : i < a.size - 1) :
    a.pop[i]! = a[i]! := by
  have hi' : i < a.pop.size := by rw [Array.size_pop]; exact hi
  rw [getElem!_pos a.pop i hi', getElem!_pos a i (by omega), Array.getElem_pop]

/-- Universal lockstep soundness of any `HeaderRpoAcc` certificate (including multi-way fused specs!). -/
private theorem headerRpoAcc_sound (spec : HeaderRpoSpec) (p : PackedIrProg) (cfg : CfgSummary)
    (flow : ExactFlow) (hflow : ExactFlowSound p cfg flow) (mprot : BitSet)
    (hmprot : FusedMacroProtectedSpec p mprot) (hsz : p.slots.size = 16 * p.numSlots)
    (acc : HeaderRpoAcc spec p cfg flow mprot)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys) (fuel : Nat) (vm : VmState)
    (hentry : EntryState p vm) :
    OutcomeObsEq (packedSemantics.runFuel acc.prog sys fuel vm)
                 (packedSemantics.runFuel p sys fuel vm) := by
  let p' := acc.prog
  have hinv := acc.inv
  let R : PackedIrState → PackedIrState → Prop := fun st1 st2 =>
    st1 = st2 ∧
    RegsWf st2.vm ∧
    (st2.coldMidBlock = false → st2.vm.pc < p.numSlots →
      spec.holds p (acc.specState.val st2.vm.pc) st2.vm) ∧
    (st2.coldMidBlock = true → flow.hasCallReg = true) ∧
    (∀ i, i < st2.vm.frames.size → st2.vm.frames[i]!.returnPc < p.numSlots →
      acc.specState.val st2.vm.frames[i]!.returnPc = spec.empty)
  apply runFuel_obsEq_of_stepRel R (fun _ _ h => congrArg PackedIrState.vm h.1)
  · intro st st2 ⟨hstEq, hregs, hholds, hcrImp, hframes⟩
    subst hstEq
    unfold stepPackedIr
    rw [hinv.hdr.numSlots_eq, hinv.hdr.isLeader_eq, hinv.emptyEq,
        hinv.hdr.version_eq, hinv.hdr.rawText_eq]
    split
    · exact ⟨rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl⟩
      · rename_i hcu hpcGe
        have hpcLt : st.vm.pc < p.numSlots := by omega
        split
        · rename_i hcoldCond
          have hcoldT : st.coldMidBlock = true := by
            simp only [Bool.and_eq_true] at hcoldCond; exact hcoldCond.1
          have hcr : flow.hasCallReg = true := hcrImp hcoldT
          split
          · exact ⟨rfl, rfl⟩
          · cases hdec : decodeAtWithMode p.version p.rawText st.vm.pc p.version.staticSyscalls with
            | error _ => exact ⟨rfl, rfl⟩
            | ok insn =>
              have hcongr : stepOpView p' sys (IrOpView.ofInsn insn) st true =
                  stepOpView p sys (IrOpView.ofInsn insn) st true := by
                apply stepOpView_congr_prog p' p sys (IrOpView.ofInsn insn) st true
                  hinv.hdr hinv.emptyEq
                rintro ⟨_, _, _, _, _, _, _, _, _, _, hmac⟩
                cases insn <;> cases hmac
              dsimp only; rw [hcongr]
              cases hres : stepOpView p sys (IrOpView.ofInsn insn) st true with
              | halt c v => exact ⟨rfl, rfl⟩
              | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
              | contSpan e st' sv =>
                exact False.elim ((stepOpView_ofInsn_cold_step_fp p sys hsys insn (st := st) (st' := st') hregs).2 e sv hres)
              | cont st' =>
                have hcoldStep := stepOpView_ofInsn_cold_step_fp p sys hsys insn (st := st) (st' := st') hregs
                have hregStep := stepOpView_preserves_regsWf p sys hsys (IrOpView.ofInsn insn) (st := st) (st' := st') true hregs
                obtain ⟨hcold', hfrCase⟩ := hcoldStep.1 hres
                refine ⟨rfl, hregStep.1 hres, fun hcF hlt' => ?_, fun _ => hcr, fun i hi hretLt => ?_⟩
                · have hlead : p.isLeader st'.vm.pc = true := by
                    rw [hcF] at hcold'
                    cases hl : p.isLeader st'.vm.pc
                    · rw [hl] at hcold'; cases hcold'
                    · rfl
                  rw [hinv.callRegEmpty hcr st'.vm.pc hlt' hlead]; exact spec.holds_empty p st'.vm
                · rcases hfrCase with hfeq | ⟨hpos, hfpop⟩ | ⟨hcall, f, hfret, hfpush⟩
                  · rw [hfeq] at hi hretLt ⊢; exact hframes i hi hretLt
                  · rw [hfpop, Array.size_pop] at hi
                    rw [hfpop, array_pop_get!_fp _ i hi] at hretLt ⊢
                    exact hframes i (by omega) hretLt
                  · rw [hfpush, Array.size_push] at hi
                    by_cases hilt : i < st.vm.frames.size
                    · rw [hfpush, array_push_get!_lt_fp _ _ i hilt] at hretLt ⊢
                      exact hframes i hilt hretLt
                    · have hieq : i = st.vm.frames.size := by omega
                      subst hieq
                      rw [hfpush, array_push_get!_eq_fp, hfret] at hretLt ⊢
                      have hraw := decodeAtWithMode_call_rawOpcode_fp p.version p.rawText st.vm.pc p.version.staticSyscalls insn hdec hcall
                      have hrawB : rawTextIsCallOpcode p st.vm.pc = true := by
                        unfold rawTextIsCallOpcode
                        simp only [hraw.1, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]; exact hraw.2
                      exact hinv.barrierEmpty (st.vm.pc + 1) hretLt (hflow.rawCallBarr st.vm.pc hpcLt hrawB hretLt)
        · rename_i hnotCold
          let st0 : PackedIrState := { st with coldMidBlock := false }
          have hholds0 : spec.holds p (acc.specState.val st.vm.pc) st.vm := by
            cases hc : st.coldMidBlock with
            | false => exact hholds hc hpcLt
            | true =>
              have hlead : p.isLeader st.vm.pc = true := by
                cases hl : p.isLeader st.vm.pc
                · exfalso; apply hnotCold; simp [hc, hl]
                · rfl
              rw [hinv.callRegEmpty (hcrImp hc) st.vm.pc hpcLt hlead]
              exact spec.holds_empty p st.vm
          have hmacroProt : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot st.vm.pc = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
              p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
              p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3) := fun hm => by
            have hmp := hmprot st.vm.pc hpcLt hm
            have hslot : ∀ q, (q < p.numSlots → mprot.test q = true) → p'.getSlot q = p.getSlot q := fun q hq => by
              by_cases hltq : q < p.numSlots
              · exact hinv.macroTails q (hq hltq)
              · unfold PackedIrProg.getSlot PackedIrProg.getSlotRaw
                rw [hinv.hdr.slotsSz_eq]
                have hge : ¬ (16 * q + 16 ≤ p.slots.size) := by rw [hsz]; omega
                simp [hge]
            exact ⟨hslot _ hmp.1, hslot _ hmp.2⟩
          have hstepEq : stepOpView p' sys (p'.getSlot st.vm.pc) st0 false =
              stepOpView p sys (p.getSlot st.vm.pc) st0 false := by
            rcases hinv.slotRewritten st.vm.pc hpcLt with heq | hrew
            · rw [heq]
              exact stepOpView_congr_prog p' p sys (p.getSlot st.vm.pc) st0 false
                hinv.hdr hinv.emptyEq hmacroProt
            · rw [hrew]
              exact spec.rewrite_step p' p sys (acc.specState.val st.vm.pc) (p.getSlot st.vm.pc) st0
                hinv.hdr hinv.emptyEq hmacroProt hregs hcu hholds0
          rw [hstepEq]
          have hregStep := fun st' => stepOpView_preserves_regsWf p sys hsys (p.getSlot st.vm.pc) (st := st0) (st' := st') false hregs
          cases hop : p.getSlot st.vm.pc with
          | callImm tgt =>
            cases hres : stepOpView p sys (.callImm tgt) st0 false with
            | halt c v => exact ⟨rfl, rfl⟩
            | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
            | contSpan e st' sv =>
              simp only [stepOpView] at hres; split at hres; · cases hres
              split at hres; · cases hres
              cases hres
            | cont st' =>
              have hreg' : RegsWf st'.vm := (hregStep st').1 (by rw [hop]; exact hres)
              simp only [stepOpView, IrOpView.slotSpan] at hres
              split at hres; · cases hres
              split at hres; · cases hres
              injection hres with hst'; subst hst'
              have hcb := hflow.callImmBarr st.vm.pc hpcLt tgt hop
              refine ⟨rfl, hreg', fun _ hlt' => ?_, fun h => (by cases h), fun i hi hretLt => ?_⟩
              · simp only [PackedIrState.clearWins] at hlt' ⊢
                rw [hinv.barrierEmpty tgt.toNat hlt' (hcb.1 hlt')]; exact spec.holds_empty p _
              · simp only [PackedIrState.clearWins, Array.size_push] at hi; dsimp only [st0] at hi
                by_cases hilt : i < st.vm.frames.size
                · simp only [PackedIrState.clearWins] at hretLt ⊢; dsimp only [st0] at hretLt ⊢
                  rw [array_push_get!_lt_fp _ _ i hilt] at hretLt ⊢
                  exact hframes i hilt hretLt
                · have hieq : i = st.vm.frames.size := by omega
                  subst hieq
                  simp only [PackedIrState.clearWins] at hretLt ⊢; dsimp only [st0] at hretLt ⊢
                  rw [array_push_get!_eq_fp] at hretLt ⊢
                  exact hinv.barrierEmpty (st.vm.pc + 1) hretLt (hcb.2 hretLt)
          | callSyscall hash =>
            cases hres : stepOpView p sys (.callSyscall hash) st0 false with
            | halt c v => exact ⟨rfl, rfl⟩
            | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
            | contSpan e st' sv =>
              simp only [stepOpView, IrOpView.slotSpan] at hres; dsimp only [st0] at hres
              cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } <;> (rw [hs] at hres; cases hres)
            | cont st' =>
              have hreg' : RegsWf st'.vm := (hregStep st').1 (by rw [hop]; exact hres)
              simp only [stepOpView, IrOpView.slotSpan] at hres; dsimp only [st0] at hres
              cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
              | halt _ _ => rw [hs] at hres; cases hres
              | cont vm' =>
                rw [hs] at hres; injection hres with hst'; subst hst'
                have hsw := hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hregs hs
                have hsb := hflow.callSysBarr st.vm.pc hpcLt hash hop
                refine ⟨rfl, hreg', fun _ hlt' => ?_, fun h => (by cases h), fun i hi hretLt => ?_⟩
                · simp only [PackedIrState.clearWins, hsw.2.1] at hlt' ⊢
                  rw [hinv.barrierEmpty (st.vm.pc + 1) hlt' (hsb hlt')]; exact spec.holds_empty p _
                · simp only [PackedIrState.clearWins, hsw.2.2] at hi hretLt ⊢
                  exact hframes i hi hretLt
          | callReg r =>
            have hcr : flow.hasCallReg = true := by
              cases hf : flow.hasCallReg with
              | true => rfl
              | false => exact absurd hop (hflow.noCallReg hf st.vm.pc hpcLt r)
            cases hres : stepOpView p sys (.callReg r) st0 false with
            | halt c v => exact ⟨rfl, rfl⟩
            | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
            | contSpan e st' sv =>
              simp only [stepOpView] at hres
              split at hres; · cases hres
              split at hres; · cases hres
              split at hres; · cases hres
              cases hres
            | cont st' =>
              have hreg' : RegsWf st'.vm := (hregStep st').1 (by rw [hop]; exact hres)
              simp only [stepOpView, IrOpView.slotSpan] at hres
              split at hres; · cases hres
              split at hres; · cases hres
              split at hres; · cases hres
              injection hres with hst'; subst hst'
              have hrb := hflow.callRegBarr st.vm.pc hpcLt r hop
              refine ⟨rfl, hreg', fun hcF hlt' => ?_, fun _ => hcr, fun i hi hretLt => ?_⟩
              · simp only [PackedIrState.clearWins] at hcF hlt' ⊢; dsimp only [st0] at hcF hlt' ⊢
                have hlead : p.isLeader ((({ st.vm with cu := st.vm.cu - 1 }.getReg r) - p.cfg.textVaddr).toNat / 8) = true := by
                  cases hl : p.isLeader ((({ st.vm with cu := st.vm.cu - 1 }.getReg r) - p.cfg.textVaddr).toNat / 8)
                  · rw [hl] at hcF; cases hcF
                  · rfl
                rw [hinv.callRegEmpty hcr _ hlt' hlead]; exact spec.holds_empty p _
              · simp only [PackedIrState.clearWins, Array.size_push] at hi; dsimp only [st0] at hi
                by_cases hilt : i < st.vm.frames.size
                · simp only [PackedIrState.clearWins] at hretLt ⊢; dsimp only [st0] at hretLt ⊢
                  rw [array_push_get!_lt_fp _ _ i hilt] at hretLt ⊢
                  exact hframes i hilt hretLt
                · have hieq : i = st.vm.frames.size := by omega
                  subst hieq
                  simp only [PackedIrState.clearWins] at hretLt ⊢; dsimp only [st0] at hretLt ⊢
                  rw [array_push_get!_eq_fp] at hretLt ⊢
                  exact hinv.barrierEmpty (st.vm.pc + 1) hretLt (hrb hretLt)
          | exit =>
            cases hres : stepOpView p sys .exit st0 false with
            | halt c v => exact ⟨rfl, rfl⟩
            | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
            | contSpan e st' sv => simp only [stepOpView] at hres; split at hres <;> cases hres
            | cont st' =>
              have hreg' : RegsWf st'.vm := (hregStep st').1 (by rw [hop]; exact hres)
              simp only [stepOpView] at hres; dsimp only [st0] at hres
              split at hres
              · rename_i hpos
                injection hres with hst'; subst hst'
                refine ⟨rfl, hreg', fun _ hlt' => ?_, fun h => (by cases h), fun i hi hretLt => ?_⟩
                · simp only [PackedIrState.clearWins] at hlt' ⊢
                  change spec.holds p (acc.specState.val st.vm.frames[st.vm.frames.size - 1]!.returnPc) _
                  rw [hframes (st.vm.frames.size - 1) (by omega) hlt']
                  exact spec.holds_empty p _
                · simp only [PackedIrState.clearWins, Array.size_pop] at hi
                  simp only [PackedIrState.clearWins] at hretLt ⊢
                  rw [array_pop_get!_fp _ i hi] at hretLt ⊢
                  exact hframes i (by omega) hretLt
              · cases hres
          | _ =>
            have hnoCall : (∀ t, p.getSlot st.vm.pc ≠ .callImm t) ∧
                (∀ h, p.getSlot st.vm.pc ≠ .callSyscall h) ∧
                (∀ r, p.getSlot st.vm.pc ≠ .callReg r) ∧ p.getSlot st.vm.pc ≠ .exit := by
              rw [hop]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
            cases hres : stepOpView p sys _ st0 false with
            | halt c v => exact ⟨rfl, rfl⟩
            | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
            | cont st' =>
              have hfc := stepOpView_nonCall_frames_cold_fp p sys (p.getSlot st.vm.pc)
                (st := st0) (st' := st') rfl hnoCall.1 hnoCall.2.1 hnoCall.2.2.1 hnoCall.2.2.2
              have hedgeAll := stepOpView_hasFlowEdge p sys st0 st' st.vm.pc rfl
                hnoCall.1 hnoCall.2.1 hnoCall.2.2.1 hnoCall.2.2.2
              obtain ⟨hcF', hfrEq⟩ := hfc.1 (by rw [hop]; exact hres)
              refine ⟨rfl, (hregStep st').1 (by rw [hop]; exact hres), fun _ hlt' => ?_, fun h => (by rw [hcF'] at h; cases h), fun i hi hretLt => ?_⟩
              · have hedge : HasFlowEdge p st.vm.pc st'.vm.pc := hedgeAll.1 (by rw [hop]; exact hres)
                exact (hinv.edgePres st.vm.pc hpcLt st'.vm.pc hlt' hedge sys st0 st' hregs hcu hholds0 rfl).1
                  (by rw [hop]; exact hres) rfl
              · rw [hfrEq] at hi hretLt ⊢; exact hframes i hi hretLt
            | contSpan e st' sv =>
              have hfc := stepOpView_nonCall_frames_cold_fp p sys (p.getSlot st.vm.pc)
                (st := st0) (st' := st') rfl hnoCall.1 hnoCall.2.1 hnoCall.2.2.1 hnoCall.2.2.2
              have hedgeAll := stepOpView_hasFlowEdge p sys st0 st' st.vm.pc rfl
                hnoCall.1 hnoCall.2.1 hnoCall.2.2.1 hnoCall.2.2.2
              obtain ⟨hcF', hfrEq⟩ := hfc.2 e sv (by rw [hop]; exact hres)
              refine ⟨rfl, ⟨rfl, (hregStep st').2 e sv (by rw [hop]; exact hres), fun _ hlt' => ?_, fun h => (by rw [hcF'] at h; cases h), fun i hi hretLt => ?_⟩, fun _ => rfl⟩
              · have hedge : HasFlowEdge p st.vm.pc st'.vm.pc := hedgeAll.2 e sv (by rw [hop]; exact hres)
                exact (hinv.edgePres st.vm.pc hpcLt st'.vm.pc hlt' hedge sys st0 st' hregs hcu hholds0 rfl).2 e sv
                  (by rw [hop]; exact hres) rfl
              · rw [hfrEq] at hi hretLt ⊢; exact hframes i hi hretLt
  · refine ⟨rfl, hentry.regsWf, fun _ hlt => ?_, fun h => (by cases h), fun i hi _ => ?_⟩
    · rw [hentry.pc] at hlt ⊢
      rw [hinv.barrierEmpty p.entryPc hlt (hflow.entryBarr hlt)]
      exact spec.holds_empty p vm
    · rw [hentry.frames] at hi; simp at hi

/-! ## 3. Active-Masked 4-Way Fused Forward Transducer (`fusedForwardSpec`) -/

/-! ### 3.1 Pass 1: Register-Packed 64-Bit Copy Propagation (`fastCopyPropSpec`) -/

/-- 11 × 4-bit nibbles packed into ONE unboxed `UInt64` (`0` = none, `1..11` = `r0..r10`).
    `0` heap bytes, `0` allocations, `O(1)` `t == 0` fast-exit everywhere. -/
abbrev FastCopyTable := UInt64

@[inline] private def fastCopyNibble (t : FastCopyTable) (r : Nat) : UInt64 :=
  if r < 11 then (t >>> (r.toUInt64 * 4)) &&& 0xF else 0

@[inline] private def fastCopySetNibble (t : FastCopyTable) (r : Nat) (nib : UInt64) : FastCopyTable :=
  if r < 11 then
    let sh := r.toUInt64 * 4
    (t &&& ~~~((0xF : UInt64) <<< sh)) ||| ((nib &&& 0xF) <<< sh)
  else t

@[inline] private def fastCopyOf (t : FastCopyTable) (r : Reg) : Reg :=
  if t == 0 then r
  else
    let nib := fastCopyNibble t r.toNat
    if 1 ≤ nib && nib ≤ 11 then (nib - 1).toUInt8 else r

private theorem u64_mul4_mod64_fp (r : Nat) (hr : r < 11) :
    ((r.toUInt64 * 4).toBitVec % 64#64).toNat = 4 * r := by
  have h1 : (r.toUInt64 * 4).toNat = 4 * r := by
    rw [UInt64.toNat_mul]
    change (r % 2 ^ 64 * 4) % 2 ^ 64 = 4 * r
    rw [Nat.mod_eq_of_lt (by omega : r < 2 ^ 64), Nat.mod_eq_of_lt (by omega : r * 4 < 2 ^ 64)]
    omega
  rw [BitVec.toNat_umod]
  change (r.toUInt64 * 4).toNat % 64 = 4 * r
  rw [h1, Nat.mod_eq_of_lt (by omega : 4 * r < 64)]

private theorem nat_testBit_eq_false_of_lt_fp {n i : Nat} (h : n < 2 ^ i) : n.testBit i = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl

private theorem u64_and_0xF_getLsbD_fp (x : UInt64) (i : Nat) :
    (x &&& (0xF : UInt64)).toBitVec.getLsbD i = (decide (i < 4) && x.toBitVec.getLsbD i) := by
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
  have h15 : (0xF : UInt64).toBitVec = 15#64 := rfl
  rw [h15]
  by_cases hi : i < 4
  · have hmask : (15#64).getLsbD i = true := by
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    rw [hmask]; simp [hi]
  · have hmask : (15#64).getLsbD i = false := by
      by_cases hi64 : i < 64
      · rw [BitVec.getLsbD_eq_getElem hi64]
        change ((15 : Nat).testBit i) = false
        exact nat_testBit_eq_false_of_lt_fp (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) (show 4 ≤ i by omega)))
      · exact bitvec_getLsbD_ge_fp (15#64) (by omega)
    rw [hmask]; simp [hi]

private theorem u64_shl_r4_getLsbD_fp (x : UInt64) (r i : Nat) (hr : r < 11) (hi : i < 64) :
    (x <<< (r.toUInt64 * 4)).toBitVec.getLsbD i =
      (decide (4 * r ≤ i) && x.toBitVec.getLsbD (i - 4 * r)) := by
  rw [UInt64.toBitVec_shiftLeft]
  change (x.toBitVec <<< ((r.toUInt64 * 4).toBitVec % 64#64).toNat).getLsbD i = _
  rw [u64_mul4_mod64_fp r hr, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < 4 * r
  · simp [hi, hlt, show ¬ (4 * r ≤ i) by omega]
  · simp [hi, hlt, show 4 * r ≤ i by omega]

private theorem u64_shr_r4_getLsbD_fp (x : UInt64) (r i : Nat) (hr : r < 11) :
    (x >>> (r.toUInt64 * 4)).toBitVec.getLsbD i = x.toBitVec.getLsbD (4 * r + i) := by
  rw [UInt64.toBitVec_shiftRight]
  change (x.toBitVec >>> ((r.toUInt64 * 4).toBitVec % 64#64).toNat).getLsbD i = _
  rw [u64_mul4_mod64_fp r hr, BitVec.getLsbD_ushiftRight]

private theorem fastCopyNibble_zero (r : Nat) : fastCopyNibble 0 r = 0 := by
  unfold fastCopyNibble; split
  · rename_i hr
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
    rw [u64_and_0xF_getLsbD_fp, u64_shr_r4_getLsbD_fp _ r i hr]
    simp
  · rfl

private theorem fastCopyNibble_set_self (t : FastCopyTable) (r : Nat) (nib : UInt64)
    (hr : r < 11) (hnib : nib.toNat < 16) :
    fastCopyNibble (fastCopySetNibble t r nib) r = nib := by
  unfold fastCopyNibble fastCopySetNibble
  simp only [hr, ↓reduceIte]
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [u64_and_0xF_getLsbD_fp, u64_shr_r4_getLsbD_fp _ r i hr]
  by_cases hi4 : i < 4
  · have hpos : 4 * r + i < 64 := by omega
    have hnot : (~~~((0xF : UInt64) <<< (r.toUInt64 * 4))).toBitVec = ~~~(((0xF : UInt64) <<< (r.toUInt64 * 4)).toBitVec) := rfl
    rw [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_and, BitVec.getLsbD_and,
        hnot, BitVec.getLsbD_not,
        u64_shl_r4_getLsbD_fp 0xF r (4 * r + i) hr hpos,
        u64_shl_r4_getLsbD_fp (nib &&& 0xF) r (4 * r + i) hr hpos]
    have hsub : 4 * r + i - 4 * r = i := by omega
    have h15 : (0xF : UInt64).toBitVec = 15#64 := rfl
    have h0xF : (15#64).getLsbD i = true := by
      match i, hi4 with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    rw [hsub, u64_and_0xF_getLsbD_fp, h15, h0xF]
    simp [hi4, hpos]
  · simp only [hi4, decide_false, Bool.false_and]
    symm
    rw [BitVec.getLsbD_eq_getElem hi]
    change nib.toNat.testBit i = false
    exact nat_testBit_eq_false_of_lt_fp (Nat.lt_of_lt_of_le (show nib.toNat < 2 ^ 4 by omega) (Nat.pow_le_pow_right (by omega) (show 4 ≤ i by omega)))

private theorem fastCopyNibble_set_ne (t : FastCopyTable) (r j : Nat) (nib : UInt64) (hne : r ≠ j) :
    fastCopyNibble (fastCopySetNibble t r nib) j = fastCopyNibble t j := by
  unfold fastCopyNibble fastCopySetNibble
  by_cases hr : r < 11
  · simp only [hr, ↓reduceIte]
    by_cases hj : j < 11
    · simp only [hj, ↓reduceIte]
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [u64_and_0xF_getLsbD_fp, u64_and_0xF_getLsbD_fp,
          u64_shr_r4_getLsbD_fp _ j i hj, u64_shr_r4_getLsbD_fp _ j i hj]
      by_cases hi4 : i < 4
      · have hpos : 4 * j + i < 64 := by omega
        have hnot : (~~~((0xF : UInt64) <<< (r.toUInt64 * 4))).toBitVec = ~~~(((0xF : UInt64) <<< (r.toUInt64 * 4)).toBitVec) := rfl
        rw [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_and, BitVec.getLsbD_and,
            hnot, BitVec.getLsbD_not,
            u64_shl_r4_getLsbD_fp 0xF r (4 * j + i) hr hpos,
            u64_shl_r4_getLsbD_fp (nib &&& 0xF) r (4 * j + i) hr hpos]
        by_cases hle : 4 * r ≤ 4 * j + i
        · have hge4 : 4 ≤ 4 * j + i - 4 * r := by omega
          have h15 : (0xF : UInt64).toBitVec = 15#64 := rfl
          have h0xF : (15#64).getLsbD (4 * j + i - 4 * r) = false := by
            by_cases h64 : 4 * j + i - 4 * r < 64
            · rw [BitVec.getLsbD_eq_getElem h64]
              change ((15 : Nat).testBit (4 * j + i - 4 * r)) = false
              exact nat_testBit_eq_false_of_lt_fp (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) hge4))
            · exact bitvec_getLsbD_ge_fp (15#64) (by omega)
          have hnibF : (nib &&& 0xF).toBitVec.getLsbD (4 * j + i - 4 * r) = false := by
            rw [u64_and_0xF_getLsbD_fp]; simp [show ¬ (4 * j + i - 4 * r < 4) by omega]
          rw [h15, h0xF, hnibF]
          simp [hi4, hpos, hle]
        · simp [hi4, hpos, hle]
      · simp [hi4]
    · simp only [hj, ↓reduceIte]
  · simp only [hr, ↓reduceIte]

private def fastCopyKillRegLoop (dstNib : UInt64) : Nat → FastCopyTable → FastCopyTable
  | 0, t => t
  | k + 1, t =>
    if t == 0 then 0
    else
      let t1 := if fastCopyNibble t k == dstNib then fastCopySetNibble t k 0 else t
      fastCopyKillRegLoop dstNib k t1

@[inline] private def fastCopyKillReg (t : FastCopyTable) (dst : Reg) : FastCopyTable :=
  if t == 0 then 0
  else
    let t0 := fastCopySetNibble t dst.toNat 0
    if t0 == 0 then 0
    else fastCopyKillRegLoop (dst.toUInt64 + 1) 11 t0

private def fastCopyMeetLoop (t1 t2 : FastCopyTable) : Nat → FastCopyTable → FastCopyTable
  | 0, acc => acc
  | k + 1, acc =>
    let n1 := fastCopyNibble t1 k
    let acc1 := if 1 ≤ n1 && n1 ≤ 11 && n1 == fastCopyNibble t2 k then fastCopySetNibble acc k n1 else acc
    fastCopyMeetLoop t1 t2 k acc1

@[inline] private def fastCopyMeet (t1 t2 : FastCopyTable) : FastCopyTable :=
  if t1 == 0 || t2 == 0 then 0
  else if t1 == t2 then t1
  else fastCopyMeetLoop t1 t2 11 0

private def fastCopyHolds (_ : PackedIrProg) (t : FastCopyTable) (vm : VmState) : Prop :=
  ∀ r : Nat, r < 11 →
    1 ≤ fastCopyNibble t r ∧ fastCopyNibble t r ≤ 11 →
      vm.getReg r.toUInt8 = vm.getReg (fastCopyNibble t r - 1).toUInt8

private theorem fastCopyHolds_zero (p : PackedIrProg) (vm : VmState) :
    fastCopyHolds p 0 vm := by
  intro r _ h; rw [fastCopyNibble_zero] at h; exact absurd h.1 (by decide)

private theorem fastCopyHolds_sameRegs (p : PackedIrProg) (t : FastCopyTable) (vm1 vm2 : VmState)
    (hregs : vm2.regs = vm1.regs) (h : fastCopyHolds p t vm1) :
    fastCopyHolds p t vm2 := by
  intro r hr hc
  have hg : ∀ x, vm2.getReg x = vm1.getReg x := fun x => by unfold VmState.getReg; rw [hregs]
  rw [hg, hg]; exact h r hr hc

private theorem fastCopyOf_eq {p : PackedIrProg} {t : FastCopyTable} {vm : VmState}
    (h : fastCopyHolds p t vm) (r : Reg) :
    vm.getReg (fastCopyOf t r) = vm.getReg r := by
  unfold fastCopyOf
  by_cases hz : (t == 0) = true
  · simp only [hz, ↓reduceIte]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : (1 ≤ fastCopyNibble t r.toNat && fastCopyNibble t r.toNat ≤ 11) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hrLt : r.toNat < 11 :=
        match Nat.lt_or_ge r.toNat 11 with
        | Or.inl hlt => hlt
        | Or.inr hge => by
          have h0 : fastCopyNibble t r.toNat = 0 := by unfold fastCopyNibble; simp [show ¬ (r.toNat < 11) by omega]
          rw [h0] at hc; exact absurd hc.1 (by decide)
      have heq := h r.toNat hrLt hc
      rw [uint8_ofNat_toNat_fp r] at heq
      exact heq.symm
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]

private theorem fastCopyKillRegLoop_sound (p : PackedIrProg) (vm : VmState) (dst : Reg) :
    ∀ k t,
      fastCopyHolds p t vm →
      (∀ r < 11, k ≤ r → 1 ≤ fastCopyNibble t r ∧ fastCopyNibble t r ≤ 11 → r ≠ dst.toNat ∧ fastCopyNibble t r ≠ dst.toUInt64 + 1) →
      (fastCopyNibble t dst.toNat = 0) →
      let t' := fastCopyKillRegLoop (dst.toUInt64 + 1) k t
      fastCopyHolds p t' vm ∧
      (∀ r < 11, 1 ≤ fastCopyNibble t' r ∧ fastCopyNibble t' r ≤ 11 → r ≠ dst.toNat ∧ fastCopyNibble t' r ≠ dst.toUInt64 + 1)
  | 0, t, hh, hrest, _ => ⟨hh, fun r hr hc => hrest r hr (Nat.zero_le r) hc⟩
  | k + 1, t, hh, hrest, hdst0 => by
    unfold fastCopyKillRegLoop; dsimp only
    by_cases hz : (t == 0) = true
    · simp only [hz, ↓reduceIte]
      exact ⟨fastCopyHolds_zero p vm, fun r _ hc => by rw [fastCopyNibble_zero] at hc; exact absurd hc.1 (by decide)⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      let t1 := if fastCopyNibble t k == dst.toUInt64 + 1 then fastCopySetNibble t k 0 else t
      have ht1H : fastCopyHolds p t1 vm := by
        intro r hr hc
        dsimp only [t1] at hc ⊢
        split at hc
        · rename_i hm
          simp only [hm, ↓reduceIte]
          by_cases heq : r = k
          · subst heq; rw [fastCopyNibble_set_self t r 0 hr (by decide)] at hc; exact absurd hc.1 (by decide)
          · rw [fastCopyNibble_set_ne t k r 0 (Ne.symm heq)] at hc ⊢; exact hh r hr hc
        · rename_i hm
          simp only [hm]
          exact hh r hr hc
      have ht1Dst0 : fastCopyNibble t1 dst.toNat = 0 := by
        dsimp only [t1]; split
        · by_cases heq : k = dst.toNat
          · subst heq
            by_cases hlt : dst.toNat < 11
            · exact fastCopyNibble_set_self t dst.toNat 0 hlt (by decide)
            · unfold fastCopyNibble; simp [hlt]
          · rw [fastCopyNibble_set_ne t k dst.toNat 0 heq]; exact hdst0
        · exact hdst0
      have ht1Rest : ∀ r < 11, k ≤ r → 1 ≤ fastCopyNibble t1 r ∧ fastCopyNibble t1 r ≤ 11 → r ≠ dst.toNat ∧ fastCopyNibble t1 r ≠ dst.toUInt64 + 1 := by
        intro r hr hkr hc
        by_cases heq : r = k
        · subst heq
          dsimp only [t1] at hc ⊢
          by_cases hm : (fastCopyNibble t r == dst.toUInt64 + 1) = true
          · simp only [hm, ↓reduceIte] at hc
            rw [fastCopyNibble_set_self t r 0 hr (by decide)] at hc; exact absurd hc.1 (by decide)
          · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hc ⊢
            have hneR : r ≠ dst.toNat := fun he => by subst he; rw [hdst0] at hc; exact absurd hc.1 (by decide)
            have hneN : fastCopyNibble t r ≠ dst.toUInt64 + 1 := fun he => hm (beq_iff_eq.mpr he)
            exact ⟨hneR, hneN⟩
        · have hne : k ≠ r := fun h => heq h.symm
          have hnEq : fastCopyNibble t1 r = fastCopyNibble t r := by
            dsimp only [t1]; split
            · exact fastCopyNibble_set_ne t k r 0 hne
            · rfl
          rw [hnEq] at hc ⊢
          exact hrest r hr (by omega) hc
      exact fastCopyKillRegLoop_sound p vm dst k t1 ht1H ht1Rest ht1Dst0

private theorem fastCopyHolds_setReg_kill (p : PackedIrProg) (t : FastCopyTable) (vm : VmState)
    (dst : Reg) (v : UInt64) (h : fastCopyHolds p t vm) :
    fastCopyHolds p (fastCopyKillReg t dst) (vm.setReg dst v) := by
  unfold fastCopyKillReg
  by_cases hz : (t == 0) = true
  · simp only [hz, ↓reduceIte]; exact fastCopyHolds_zero p _
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    by_cases hz0 : (fastCopySetNibble t dst.toNat 0 == 0) = true
    · simp only [hz0, ↓reduceIte]; exact fastCopyHolds_zero p _
    · simp only [hz0, Bool.false_eq_true, ↓reduceIte]
      let t0 := fastCopySetNibble t dst.toNat 0
      have ht0H : fastCopyHolds p t0 vm := by
        intro r hr hc
        by_cases he : r = dst.toNat
        · subst he; dsimp only [t0] at hc; rw [fastCopyNibble_set_self t dst.toNat 0 hr (by decide)] at hc
          exact absurd hc.1 (by decide)
        · dsimp only [t0] at hc ⊢; rw [fastCopyNibble_set_ne t dst.toNat r 0 (Ne.symm he)] at hc ⊢
          exact h r hr hc
      have ht0Dst0 : fastCopyNibble t0 dst.toNat = 0 := by
        dsimp only [t0]
        by_cases hlt : dst.toNat < 11
        · exact fastCopyNibble_set_self t dst.toNat 0 hlt (by decide)
        · unfold fastCopyNibble; simp [hlt]
      obtain ⟨hkH, hkClean⟩ := fastCopyKillRegLoop_sound p vm dst 11 t0 ht0H (fun r hr hge _ => by omega) ht0Dst0
      intro r hr hc
      obtain ⟨hneR, hneN⟩ := hkClean r hr hc
      have hneReg1 : r.toUInt8 ≠ dst := fun he => hneR (by
        have h1 : r.toUInt8.toNat = r := by
          simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show r < 256 by omega)]
        rw [← h1, he])
      have hneReg2 : (fastCopyNibble (fastCopyKillRegLoop (dst.toUInt64 + 1) 11 t0) r - 1).toUInt8 ≠ dst := fun he => by
        apply hneN
        have hlo : 1 ≤ (fastCopyNibble (fastCopyKillRegLoop (dst.toUInt64 + 1) 11 t0) r).toNat := hc.1
        have hhi : (fastCopyNibble (fastCopyKillRegLoop (dst.toUInt64 + 1) 11 t0) r).toNat ≤ 11 := hc.2
        have hdNat : dst.toNat = (fastCopyNibble (fastCopyKillRegLoop (dst.toUInt64 + 1) 11 t0) r).toNat - 1 := by
          have h2 := congrArg UInt8.toNat he
          rw [UInt64.toNat_toUInt8, UInt64.toNat_sub_of_le _ _ hc.1] at h2
          change ((fastCopyNibble (fastCopyKillRegLoop (dst.toUInt64 + 1) 11 t0) r).toNat - 1) % 256 = dst.toNat at h2
          rw [Nat.mod_eq_of_lt (by omega)] at h2; exact h2.symm
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (fastCopyNibble (fastCopyKillRegLoop (dst.toUInt64 + 1) 11 t0) r).toNat = (dst.toUInt64 + 1).toNat
        rw [UInt64.toNat_add, UInt8.toNat_toUInt64]
        change _ = (dst.toNat + 1) % 2 ^ 64
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [vmState_getReg_setReg_ne vm dst r.toUInt8 v hneReg1,
          vmState_getReg_setReg_ne vm dst _ v hneReg2]
      exact hkH r hr hc

private theorem fastCopyMeetLoop_left (p : PackedIrProg) (t1 t2 : FastCopyTable) (vm : VmState)
    (h1 : fastCopyHolds p t1 vm) :
    ∀ k acc, fastCopyHolds p acc vm → fastCopyHolds p (fastCopyMeetLoop t1 t2 k acc) vm
  | 0, _, hacc => hacc
  | k + 1, acc, hacc => by
    unfold fastCopyMeetLoop; dsimp only
    apply fastCopyMeetLoop_left p t1 t2 vm h1 k
    by_cases hc : (1 ≤ fastCopyNibble t1 k && fastCopyNibble t1 k ≤ 11 && fastCopyNibble t1 k == fastCopyNibble t2 k) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have hkLt : k < 11 :=
        match Nat.lt_or_ge k 11 with
        | Or.inl hlt => hlt
        | Or.inr hge => by
          have h0 : fastCopyNibble t1 k = 0 := by unfold fastCopyNibble; simp [show ¬ (k < 11) by omega]
          rw [h0] at hc; exact absurd hc.1.1 (by decide)
      intro r hr hrC
      by_cases he : r = k
      · subst he
        have hnibLt : (fastCopyNibble t1 r).toNat < 16 := by
          have : (fastCopyNibble t1 r).toNat ≤ 11 := hc.1.2; omega
        rw [fastCopyNibble_set_self acc r _ hr hnibLt] at hrC ⊢
        exact h1 r hr hc.1
      · rw [fastCopyNibble_set_ne acc k r _ (Ne.symm he)] at hrC ⊢
        exact hacc r hr hrC
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hacc

private theorem fastCopyMeetLoop_right (p : PackedIrProg) (t1 t2 : FastCopyTable) (vm : VmState)
    (h2 : fastCopyHolds p t2 vm) :
    ∀ k acc, fastCopyHolds p acc vm → fastCopyHolds p (fastCopyMeetLoop t1 t2 k acc) vm
  | 0, _, hacc => hacc
  | k + 1, acc, hacc => by
    unfold fastCopyMeetLoop; dsimp only
    apply fastCopyMeetLoop_right p t1 t2 vm h2 k
    by_cases hc : (1 ≤ fastCopyNibble t1 k && fastCopyNibble t1 k ≤ 11 && fastCopyNibble t1 k == fastCopyNibble t2 k) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have hkLt : k < 11 :=
        match Nat.lt_or_ge k 11 with
        | Or.inl hlt => hlt
        | Or.inr hge => by
          have h0 : fastCopyNibble t1 k = 0 := by unfold fastCopyNibble; simp [show ¬ (k < 11) by omega]
          rw [h0] at hc; exact absurd hc.1.1 (by decide)
      intro r hr hrC
      by_cases he : r = k
      · subst he
        have hnibLt : (fastCopyNibble t1 r).toNat < 16 := by
          have : (fastCopyNibble t1 r).toNat ≤ 11 := hc.1.2; omega
        rw [fastCopyNibble_set_self acc r _ hr hnibLt] at hrC ⊢
        have h12 := hc.2
        rw [h12] at hc ⊢
        exact h2 r hr hc.1
      · rw [fastCopyNibble_set_ne acc k r _ (Ne.symm he)] at hrC ⊢
        exact hacc r hr hrC
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hacc

@[inline] private def fastCopyRewriteOp (_ : PackedIrProg) (t : FastCopyTable) (op : IrOpView) : IrOpView :=
  if t == 0 then op
  else
    match op with
    | .alu64Reg aop dst src => .alu64Reg aop dst (fastCopyOf t src)
    | .alu32Reg aop dst src => .alu32Reg aop dst (fastCopyOf t src)
    | .jcc64Imm c dst off imm => .jcc64Imm c (fastCopyOf t dst) off imm
    | .jcc64Reg c dst src off => .jcc64Reg c (fastCopyOf t dst) (fastCopyOf t src) off
    | .jcc32Imm c dst off imm => .jcc32Imm c (fastCopyOf t dst) off imm
    | .jcc32Reg c dst src off => .jcc32Reg c (fastCopyOf t dst) (fastCopyOf t src) off
    | .ldx w dst src off => .ldx w dst (fastCopyOf t src) off
    | .stx w dst src off => .stx w (fastCopyOf t dst) (fastCopyOf t src) off
    | .stImm w dst off imm => .stImm w (fastCopyOf t dst) off imm
    | .fastFrameStoreReg w src off => .fastFrameStoreReg w (fastCopyOf t src) off
    | .fastWinStoreReg ws w base src origOff delta =>
      if ws.toNat < 2 then .fastWinStoreReg ws w base (fastCopyOf t src) origOff delta else op
    | _ => op

@[inline] private def fastCopyTransferOp (_ : PackedIrProg) (t : FastCopyTable) (op : IrOpView) : FastCopyTable :=
  match op with
  | .alu64Reg .mov dst src =>
    if dst == src then t
    else if dst.toNat < 11 && src.toNat < 11 then
      let c := fastCopyOf t src
      let root := if c != dst && c.toNat < 11 then c else src
      fastCopySetNibble (fastCopyKillReg t dst) dst.toNat (root.toUInt64 + 1)
    else fastCopyKillReg t dst
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .lddw dst _ | .ldx _ dst _ _ | .fastFrameLoad _ dst _ | .fastWinLoad _ _ dst _ _ _ =>
    fastCopyKillReg t dst
  | .frameBump _ =>
    fastCopyKillReg t 10
  | .stx _ _ _ _ | .stImm _ _ _ _ | .fastFrameStoreReg _ _ _ | .fastFrameStoreImm _ _ _
  | .fastWinStoreReg _ _ _ _ _ _ | .fastWinStoreImm _ _ _ _ _ _
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .nop _ | .checkedWindow _ _ _ _ _ => t
  | .fusedCmpBranch _ _ aop _ dst _ _ _ _ => if fusedWritesDst aop then fastCopyKillReg t dst else t
  | .callImm _ | .callSyscall _ | .callReg _ | .exit | .empty | .macroOp _ _ _ _ _ _ _ _ _ _ => 0

private theorem fastCopyRewriteOp_step (p' p : PackedIrProg) (sys : SyscallHandler)
    (t : FastCopyTable) (op : IrOpView) (st : PackedIrState)
    (hhdr : ProgHeaderEq p' p)
    (hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty))
    (hmprot : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, op = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
      p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3))
    (_ : RegsWf st.vm) (_ : ¬ st.vm.cu ≤ 0) (hholds : fastCopyHolds p t st.vm) :
    stepOpView p' sys (fastCopyRewriteOp p t op) st false = stepOpView p sys op st false := by
  unfold fastCopyRewriteOp
  by_cases hz : (t == 0) = true
  · simp only [hz, ↓reduceIte]
    exact stepOpView_congr_prog p' p sys op st false hhdr hemp hmprot
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hres : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg (fastCopyOf t r) =
        ({ st.vm with cu := st.vm.cu - 1 }).getReg r := fun r => fastCopyOf_eq hholds r
    cases op with
    | alu64Reg _ _ _ | alu32Reg _ _ _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _
    | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _
    | fastFrameStoreReg _ _ _ =>
      simp only [stepOpView, hhdr.version_eq, hhdr.cfg_eq, IrOpView.slotSpan, Bool.false_and, hres]
    | fastWinStoreReg ws w base src origOff delta =>
      dsimp only
      split
      · simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, Bool.false_and, hres]
      · exact stepOpView_congr_prog p' p sys _ st false hhdr hemp
          (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    | _ =>
      exact stepOpView_congr_prog p' p sys _ st false hhdr hemp hmprot

private theorem fastCopyTransferOp_sound (p : PackedIrProg) (sys : SyscallHandler)
    (t : FastCopyTable) (op : IrOpView) (st st' : PackedIrState)
    (hwf : RegsWf st.vm) (_ : ¬ st.vm.cu ≤ 0) (hholds : fastCopyHolds p t st.vm)
    (hni : ∀ tgt, op ≠ .callImm tgt) (hns : ∀ h, op ≠ .callSyscall h)
    (hnr : ∀ r, op ≠ .callReg r) (hnx : op ≠ .exit) :
    (stepOpView p sys op st false = .cont st' → fastCopyHolds p (fastCopyTransferOp p t op) st'.vm) ∧
    (∀ e sv, stepOpView p sys op st false = .contSpan e st' sv → fastCopyHolds p (fastCopyTransferOp p t op) st'.vm) := by
  have hregSelf : ∀ (dst : Reg), (st.vm.setReg dst (st.vm.getReg dst)).regs = st.vm.regs := fun dst => by
    unfold VmState.setReg VmState.getReg; dsimp only
    apply Array.ext
    · simp
    · intro i hi1 hi2
      have h1 : (st.vm.regs.set! dst.toNat st.vm.regs[dst.toNat]!)[i]'hi1 =
          (st.vm.regs.set! dst.toNat st.vm.regs[dst.toNat]!)[i]! := (getElem!_pos _ i hi1).symm
      have h2 : st.vm.regs[i]'hi2 = st.vm.regs[i]! := (getElem!_pos _ i hi2).symm
      rw [h1, h2]
      by_cases he : dst.toNat = i
      · subst he; exact getElem_bang_set_bang_self st.vm.regs dst.toNat _ hi2
      · exact getElem_bang_set_bang_ne st.vm.regs dst.toNat i _ he
  cases op with
  | empty => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | callImm tgt => exact absurd rfl (hni tgt)
  | callSyscall h => exact absurd rfl (hns h)
  | callReg r => exact absurd rfl (hnr r)
  | exit => exact absurd rfl hnx
  | macroOp _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨fun _ => fastCopyHolds_zero p _, fun _ _ _ => fastCopyHolds_zero p _⟩
  | alu64Reg aop dst src =>
    cases aop with
    | mov =>
      simp only [stepOpView, evalAlu64, fastCopyTransferOp]
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      by_cases hds : (dst == src) = true
      · simp only [hds, ↓reduceIte]
        have heq : dst = src := beq_iff_eq.mp hds
        subst heq
        exact fastCopyHolds_sameRegs p t st.vm _ (hregSelf dst) hholds
      · simp only [hds, Bool.false_eq_true, ↓reduceIte]
        have hne : dst ≠ src := fun h => hds (beq_iff_eq.mpr h)
        by_cases hlt2 : (dst.toNat < 11 && src.toNat < 11) = true
        · simp only [hlt2, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt2
          have hkill := fastCopyHolds_setReg_kill p t st.vm dst (st.vm.getReg src) hholds
          let c := fastCopyOf t src
          let root := if c != dst && c.toNat < 11 then c else src
          have hrootLt : root.toNat < 11 := by
            dsimp only [root]; split
            · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
            · exact hlt2.2
          have hrootNe : root ≠ dst := by
            dsimp only [root]; split
            · rename_i hc; simp only [Bool.and_eq_true, bne_iff_ne] at hc; exact hc.1
            · exact hne.symm
          have hrootEq : st.vm.getReg src = st.vm.getReg root := by
            dsimp only [root]; split
            · exact (fastCopyOf_eq hholds src).symm
            · rfl
          have hres : fastCopyHolds p (fastCopySetNibble (fastCopyKillReg t dst) dst.toNat (root.toUInt64 + 1))
              (st.vm.setReg dst (st.vm.getReg src)) := by
            intro r hr hc
            by_cases he : r = dst.toNat
            · subst he
              have hnibLt : (root.toUInt64 + 1).toNat < 16 := by
                rw [UInt64.toNat_add, UInt8.toNat_toUInt64]
                change (root.toNat + 1) % 2 ^ 64 < 16
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [fastCopyNibble_set_self _ dst.toNat _ hr hnibLt]
              have hrEq : dst.toNat.toUInt8 = dst := uint8_ofNat_toNat_fp dst
              have hsubEq : (root.toUInt64 + 1 - 1).toUInt8 = root := by
                have haddNat : (root.toUInt64 + 1).toNat = root.toNat + 1 := by
                  rw [UInt64.toNat_add, UInt8.toNat_toUInt64]
                  change (root.toNat + 1) % 2 ^ 64 = root.toNat + 1
                  exact Nat.mod_eq_of_lt (by omega)
                apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                change (root.toUInt64 + 1 - 1).toUInt8.toNat = root.toNat
                rw [UInt64.toNat_toUInt8, UInt64.toNat_sub_of_le _ _ (by change 1 ≤ (root.toUInt64 + 1).toNat; omega), haddNat]
                change (root.toNat + 1 - 1) % 256 = root.toNat; omega
              rw [hrEq, hsubEq,
                  vmState_getReg_setReg_self st.vm dst _ (show dst.toNat < st.vm.regs.size by unfold RegsWf at hwf; omega),
                  vmState_getReg_setReg_ne st.vm dst root _ hrootNe, hrootEq]
            · rw [fastCopyNibble_set_ne _ dst.toNat r _ (Ne.symm he)] at hc ⊢
              exact hkill r hr hc
          exact fastCopyHolds_sameRegs p _ _ _ rfl hres
        · simp only [hlt2, Bool.false_eq_true, ↓reduceIte]
          exact fastCopyHolds_sameRegs p _ _ _ rfl (fastCopyHolds_setReg_kill p t st.vm dst _ hholds)
    | _ =>
      simp only [stepOpView, fastCopyTransferOp]; split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact fastCopyHolds_sameRegs p _ _ _ rfl (fastCopyHolds_setReg_kill p t st.vm dst _ hholds)
  | alu64Imm _ dst _ | alu32Imm _ dst _ | alu32Reg _ dst _
  | ldx _ dst _ _ | fastFrameLoad _ dst _ | fastWinLoad _ _ dst _ _ _ =>
    simp only [stepOpView, fastCopyTransferOp]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact fastCopyHolds_sameRegs p _ _ _ rfl (fastCopyHolds_setReg_kill p t st.vm dst _ hholds)
  | endian _ dst | lddw dst _ =>
    simp only [stepOpView, fastCopyTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact fastCopyHolds_sameRegs p _ _ _ rfl (fastCopyHolds_setReg_kill p t st.vm dst _ hholds)
  | frameBump _ =>
    simp only [stepOpView, fastCopyTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact fastCopyHolds_sameRegs p _ _ _ rfl (fastCopyHolds_setReg_kill p t st.vm 10 _ hholds)
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView, fastCopyTransferOp]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact fastCopyHolds_sameRegs p t st.vm _ rfl hholds
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView, fastCopyTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact fastCopyHolds_sameRegs p t st.vm _ rfl hholds
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView, fastCopyTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    unfold PackedIrState.setWin; split <;> exact fastCopyHolds_sameRegs p t st.vm _ rfl hholds
  | nop _ =>
    simp only [stepOpView, stepMacroFixed, fastCopyTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; exact fastCopyHolds_sameRegs p t st.vm _ rfl hholds
      cases h
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h; exact fastCopyHolds_sameRegs p t st.vm _ rfl hholds
  | fusedCmpBranch _ _ aop _ dst _ _ _ _ =>
    simp only [stepOpView, fastCopyTransferOp]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h
    cases fusedWritesDst aop
    · exact fastCopyHolds_sameRegs p t st.vm _ rfl hholds
    · exact fastCopyHolds_sameRegs p _ (st.vm.setReg dst _) _ rfl
        (fastCopyHolds_setReg_kill p t st.vm dst _ hholds)

/-- **Header-Invariant Transducer 1 (`fastCopyPropSpec`):** Zero-heap 64-bit register copy propagation. -/
def fastCopyPropSpec : HeaderRpoSpec where
  name          := "fastCopyProp"
  State         := FastCopyTable
  empty         := 0
  holds         := fastCopyHolds
  holds_empty   := fastCopyHolds_zero
  holds_hdr     := fun _ h => h
  meet          := fastCopyMeet
  meet_left     := fun p t1 t2 vm h1 => by
    unfold fastCopyMeet
    split
    · exact fastCopyHolds_zero p vm
    · split
      · exact h1
      · exact fastCopyMeetLoop_left p t1 t2 vm h1 11 0 (fastCopyHolds_zero p vm)
  meet_right    := fun p t1 t2 vm h2 => by
    unfold fastCopyMeet
    split
    · exact fastCopyHolds_zero p vm
    · split
      · rename_i _ heq; rw [beq_iff_eq.mp heq]; exact h2
      · exact fastCopyMeetLoop_right p t1 t2 vm h2 11 0 (fastCopyHolds_zero p vm)
  rewriteOp     := fastCopyRewriteOp
  rewrite_hdr   := fun _ _ _ => rfl
  rewrite_wf    := fun p t op hne => by
    unfold fastCopyRewriteOp at hne ⊢
    by_cases hz : (t == 0) = true
    · simp only [hz, ↓reduceIte] at hne; exact absurd rfl hne
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      cases op with
      | fastWinStoreReg ws w base src origOff delta =>
        dsimp only at hne ⊢
        by_cases hws : ws.toNat < 2
        · simp only [hws, ↓reduceIte]; exact hws
        · simp only [hws, ↓reduceIte] at hne; exact absurd rfl hne
      | alu64Reg _ _ _ | alu32Reg _ _ _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _
      | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _
      | fastFrameStoreReg _ _ _ => trivial
      | _ => exact absurd rfl hne
  rewrite_emp   := fun _ t op => by
    unfold fastCopyRewriteOp; split
    · rfl
    · cases op with
      | fastWinStoreReg _ _ _ _ _ _ => dsimp only; split <;> rfl
      | _ => rfl
  rewrite_calls := fun _ t op => by
    unfold fastCopyRewriteOp; split
    · exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun _ _ _ _ _ _ _ _ _ _ h => h⟩
    · cases op <;> dsimp only
      all_goals try exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun _ _ _ _ _ _ _ _ _ _ h => h⟩
      all_goals try (split <;> exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h), fun _ _ _ _ _ _ _ _ _ _ h => (by cases h)⟩)
      all_goals exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h), fun _ _ _ _ _ _ _ _ _ _ h => (by cases h)⟩
  rewrite_flow  := fun _ t op q dst h => by
    unfold fastCopyRewriteOp at h; split at h
    · exact h
    · cases op with
      | fastWinStoreReg _ _ _ _ _ _ => dsimp only at h; split at h <;> exact h
      | _ => exact h
  rewrite_step  := fastCopyRewriteOp_step
  transferOp    := fastCopyTransferOp
  transfer_hdr  := fun _ _ _ => rfl
  transfer_sound := fastCopyTransferOp_sound
  stepOp        := fun p t op => (fastCopyRewriteOp p t op, fastCopyTransferOp p t op)
  stepOp_eq     := fun _ _ _ => rfl

/-! ### 3.2 Pass 2: Active-Masked 92-Byte Affine-Origin Propagation (`fastAffineOriginsSpec`) -/

/-- A predecessor's exit facts may be read by several successors. Keep
    exclusive tables in place, materialize the shared all-zero seed only on
    first insertion, and fork a live predecessor snapshot only on mutation.
    The pointer test accelerates equality with the static zero table. -/
@[noinline] private def forkTable (t zero : ByteArray) (_hz : zeroByteArray zero.size = zero) : ByteArray :=
  letI : Decidable (t = zero) := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) t zero
    (fun _ => ByteArray.decEq t zero)
  if t = zero then zeroByteArray t.size else t.extract 0 t.size

private theorem forkTable_eq (t zero : ByteArray) (hz : zeroByteArray zero.size = zero) :
    forkTable t zero hz = t := by
  unfold forkTable
  split
  · subst t; exact hz
  · exact ByteArray.extract_zero_size

private def writableTable (t zero : ByteArray) (_hz : zeroByteArray zero.size = zero) : ByteArray := t

@[inline] private def prepareTable (t zero : ByteArray) (hz : zeroByteArray zero.size = zero) : ByteArray :=
  withIsExclusive t (fun own => if own then t else forkTable t zero hz)
    (by simp only [forkTable_eq, ite_self])

@[csimp] private theorem writableTable_eq : writableTable = prepareTable := by
  funext t zero hz
  simp only [writableTable, prepareTable, withIsExclusive, forkTable_eq, ite_self]

#trjitt_verify_axioms writableTable_eq

/-- On the last kill, an owned table can be reused by the next insertion.
    Shared predecessor snapshots are left alone. Replace every byte, including
    any unmasked data, so even malformed tables give the same result. -/
private def resetTable (_t zero : ByteArray) : ByteArray := zero

private theorem resetTable_copy (t zero : ByteArray) (h : t.size = zero.size) :
    zero.copySlice 0 t 0 zero.size false = zero := by
  simp [ByteArray.copySlice_eq_append, h]

@[inline] private def resetOwned (t zero : ByteArray) : ByteArray :=
  if h : t.size = zero.size then
    withIsExclusive t (fun own => if own then zero.copySlice 0 t 0 zero.size false else zero)
      (by simp only [resetTable_copy t zero h, ite_self])
  else zero

@[csimp] private theorem resetTable_eq : resetTable = resetOwned := by
  funext t zero
  unfold resetTable resetOwned
  split
  · rename_i h
    simp only [withIsExclusive, resetTable_copy t zero h, ite_self]
  · rfl

#trjitt_verify_axioms resetTable_eq

/-- 92-byte C-slab: 11 × `UInt64` entries at bytes `0..87` + `UInt32` active mask at byte `88`. -/
abbrev FastOriginTable := ByteArray

private def emptyFastOrigin : FastOriginTable := zeroByteArray 92

@[inline] private def fastOriginPack (root : Reg) (delta : Int32) : UInt64 :=
  ((root.toUInt64 + 1) <<< 32) ||| delta.toUInt32.toUInt64

@[inline] private def fastOriginValid (w : UInt64) : Bool :=
  let tag := w >>> 32
  1 ≤ tag && tag ≤ 11

@[inline] private def fastOriginRoot (w : UInt64) : Reg :=
  ((w >>> 32) - 1).toUInt8

@[inline] private def fastOriginDelta (w : UInt64) : Int32 :=
  Int32.ofUInt32 w.toUInt32

@[inline] private def fastOriginWord (t : FastOriginTable) (r : Nat) : UInt64 :=
  if r < 11 then baReadU64LE t (8 * r) else 0

private theorem fastOriginPack_unpack (root : Reg) (hroot : root.toNat < 11) (delta : Int32) :
    fastOriginValid (fastOriginPack root delta) = true ∧
    fastOriginRoot (fastOriginPack root delta) = root ∧
    fastOriginDelta (fastOriginPack root delta) = delta := by
  have hsh32 : ((32 : UInt64).toBitVec % 64#64).toNat = 32 := by decide
  have hhi : (fastOriginPack root delta) >>> 32 = root.toUInt64 + 1 := by
    unfold fastOriginPack
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [UInt64.toBitVec_shiftRight]
    change ((((root.toUInt64 + 1) <<< 32) ||| delta.toUInt32.toUInt64).toBitVec >>> ((32 : UInt64).toBitVec % 64#64).toNat).getLsbD i = _
    rw [hsh32, BitVec.getLsbD_ushiftRight, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_shiftLeft]
    change (((root.toUInt64 + 1).toBitVec <<< ((32 : UInt64).toBitVec % 64#64).toNat).getLsbD (32 + i) ||
            delta.toUInt32.toUInt64.toBitVec.getLsbD (32 + i)) = _
    rw [hsh32, BitVec.getLsbD_shiftLeft]
    have hdFalse : delta.toUInt32.toUInt64.toBitVec.getLsbD (32 + i) = false := by
      have hconv : delta.toUInt32.toUInt64.toBitVec = delta.toUInt32.toBitVec.setWidth 64 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
        change delta.toUInt32.toUInt64.toNat = delta.toUInt32.toNat % 2 ^ 64
        rw [UInt32.toNat_toUInt64]; exact (Nat.mod_eq_of_lt (Nat.lt_trans delta.toUInt32.toBitVec.isLt (by decide))).symm
      rw [hconv, BitVec.getLsbD_setWidth]
      by_cases hlt : 32 + i < 64
      · simp [hlt]
      · simp [hlt]
    rw [hdFalse, Bool.or_false]
    by_cases h32 : i < 32
    · have hsub : 32 + i - 32 = i := by omega
      simp [show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega, hsub]
    · simp only [show ¬ (32 + i < 64) by omega, decide_false, Bool.false_and]
      symm
      rw [BitVec.getLsbD_eq_getElem hi]
      change (root.toUInt64 + 1).toNat.testBit i = false
      have hlt12 : (root.toUInt64 + 1).toNat < 12 := by
        rw [UInt64.toNat_add, UInt8.toNat_toUInt64]
        change (root.toNat + 1) % 2 ^ 64 < 12; rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact nat_testBit_eq_false_of_lt_fp (Nat.lt_of_lt_of_le hlt12 (Nat.le_trans (by decide : 12 ≤ 2 ^ 32) (Nat.pow_le_pow_right (by omega) (by omega))))
  have hlo : (fastOriginPack root delta).toUInt32 = delta.toUInt32 := by
    unfold fastOriginPack
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have htrunc : ∀ x : UInt64, x.toUInt32.toBitVec.getLsbD i = x.toBitVec.getLsbD i := fun x => by
      have h := uint64_toUInt32_toBitVec x
      rw [h, BitVec.getLsbD_setWidth]; simp [hi]
    rw [htrunc, UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_shiftLeft]
    change (((root.toUInt64 + 1).toBitVec <<< ((32 : UInt64).toBitVec % 64#64).toNat).getLsbD i ||
            delta.toUInt32.toUInt64.toBitVec.getLsbD i) = _
    rw [hsh32, BitVec.getLsbD_shiftLeft]
    simp only [show i < 64 by omega, hi, decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_or]
    have hconv : delta.toUInt32.toUInt64.toBitVec = delta.toUInt32.toBitVec.setWidth 64 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
      change delta.toUInt32.toUInt64.toNat = delta.toUInt32.toNat % 2 ^ 64
      rw [UInt32.toNat_toUInt64]; exact (Nat.mod_eq_of_lt (Nat.lt_trans delta.toUInt32.toBitVec.isLt (by decide))).symm
    rw [hconv, BitVec.getLsbD_setWidth]; simp [show i < 64 by omega]
  have haddNat : (root.toUInt64 + 1).toNat = root.toNat + 1 := by
    rw [UInt64.toNat_add, UInt8.toNat_toUInt64]
    change (root.toNat + 1) % 2 ^ 64 = root.toNat + 1; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold fastOriginValid; rw [hhi]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by change 1 ≤ (root.toUInt64 + 1).toNat; omega,
           by change (root.toUInt64 + 1).toNat ≤ 11; omega⟩
  · unfold fastOriginRoot; rw [hhi]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (root.toUInt64 + 1 - 1).toUInt8.toNat = root.toNat
    rw [UInt64.toNat_toUInt8, UInt64.toNat_sub_of_le _ _ (by change 1 ≤ (root.toUInt64 + 1).toNat; omega), haddNat]
    change (root.toNat + 1 - 1) % 256 = root.toNat; omega
  · unfold fastOriginDelta; rw [hlo]

private theorem fastOriginValid_root_lt (w : UInt64) (hv : fastOriginValid w = true) :
    (fastOriginRoot w).toNat < 11 := by
  unfold fastOriginValid at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  unfold fastOriginRoot
  rw [UInt64.toNat_toUInt8, UInt64.toNat_sub_of_le _ _ hv.1]
  have h1 : 1 ≤ (w >>> 32).toNat := hv.1
  have h11 : (w >>> 32).toNat ≤ 11 := hv.2
  change ((w >>> 32).toNat - 1) % 256 < 11
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem fastOriginValid_ne_zero (w : UInt64) (hv : fastOriginValid w = true) : w ≠ 0 := by
  intro h; subst h; simp [fastOriginValid] at hv

private theorem baReadU64LE_zeroByteArray_fp (n off : Nat) :
    baReadU64LE (zeroByteArray n) off = 0 := by
  unfold baReadU64LE; split
  · rw [baReadU32LE_zeroByteArray_fp, baReadU32LE_zeroByteArray_fp]; rfl
  · rfl

private theorem fastOriginWord_empty (r : Nat) : fastOriginWord emptyFastOrigin r = 0 := by
  unfold fastOriginWord emptyFastOrigin; split
  · exact baReadU64LE_zeroByteArray_fp 92 (8 * r)
  · rfl

@[inline] private def fastOriginSet (t : FastOriginTable) (r : Nat) (w : UInt64) : FastOriginTable :=
  if r < 11 && 92 ≤ t.size then
    let m := baReadU32LE t 88
    let m' := if w == 0 then m &&& ~~~fMaskBit32 r else m ||| fMaskBit32 r
    if m' == 0 then resetTable t emptyFastOrigin
    else
      let t1 := baWriteU64LE (writableTable t emptyFastOrigin (by simp [emptyFastOrigin])) (8 * r) w
      baWriteU32LE t1 88 m'
  else t

private def fastOriginMaskSound (t : FastOriginTable) : Prop :=
  92 ≤ t.size ∧
  ∀ r < 11, fastOriginValid (fastOriginWord t r) = true → ((baReadU32LE t 88 &&& fMaskBit32 r) != 0) = true

private def fastOriginHolds (_ : PackedIrProg) (t : FastOriginTable) (vm : VmState) : Prop :=
  fastOriginMaskSound t ∧
  ∀ r < 11,
    fastOriginValid (fastOriginWord t r) = true →
      vm.getReg r.toUInt8 = vm.getReg (fastOriginRoot (fastOriginWord t r)) + sextInt64 (fastOriginDelta (fastOriginWord t r)).toInt

private theorem fastOriginHolds_empty (p : PackedIrProg) (vm : VmState) :
    fastOriginHolds p emptyFastOrigin vm :=
  ⟨⟨by unfold emptyFastOrigin; rw [zeroByteArray_size]; omega,
    fun r _ hv => by rw [fastOriginWord_empty] at hv; simp [fastOriginValid] at hv⟩,
   fun r _ hv => by rw [fastOriginWord_empty] at hv; simp [fastOriginValid] at hv⟩

private theorem fastOriginHolds_sameRegs (p : PackedIrProg) (t : FastOriginTable) (vm1 vm2 : VmState)
    (hregs : vm2.regs = vm1.regs) (h : fastOriginHolds p t vm1) :
    fastOriginHolds p t vm2 := by
  refine ⟨h.1, fun r hr hv => ?_⟩
  have hg : ∀ x, vm2.getReg x = vm1.getReg x := fun x => by unfold VmState.getReg; rw [hregs]
  rw [hg, hg]; exact h.2 r hr hv

private theorem fastOriginSet_zero_spec (p : PackedIrProg) (t : FastOriginTable) (vm : VmState) (k : Nat)
    (hk : k < 11) (hh : fastOriginHolds p t vm) :
    let t' := fastOriginSet t k 0
    fastOriginHolds p t' vm ∧
    fastOriginValid (fastOriginWord t' k) = false ∧
    ∀ j < 11, j ≠ k → fastOriginValid (fastOriginWord t' j) = true → fastOriginWord t' j = fastOriginWord t j := by
  have hsz : 92 ≤ t.size := hh.1.1
  unfold fastOriginSet writableTable resetTable
  simp only [hk, hsz, decide_true, Bool.and_self, ↓reduceIte, beq_self_eq_true]
  by_cases hm0 : (baReadU32LE t 88 &&& ~~~fMaskBit32 k == 0) = true
  · simp only [hm0, ↓reduceIte]
    refine ⟨fastOriginHolds_empty p vm, by rw [fastOriginWord_empty]; rfl, fun j _ _ hv => by
      rw [fastOriginWord_empty] at hv; simp [fastOriginValid] at hv⟩
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
    let m' := baReadU32LE t 88 &&& ~~~fMaskBit32 k
    have hsz1 : 92 ≤ (baWriteU64LE t (8 * k) 0).size := by rw [baWriteU64LE_size]; exact hsz
    have hsz2 : 92 ≤ (baWriteU32LE (baWriteU64LE t (8 * k) 0) 88 m').size := by rw [baWriteU32LE_size]; exact hsz1
    have hwk : fastOriginWord (baWriteU32LE (baWriteU64LE t (8 * k) 0) 88 m') k = 0 := by
      unfold fastOriginWord; simp only [hk, ↓reduceIte]
      rw [baReadU64LE_baWriteU32LE_disjoint _ 88 (8 * k) m' (by omega),
          baReadU64LE_write_self t (8 * k) 0 (by omega)]
    have hwj : ∀ j < 11, j ≠ k → fastOriginWord (baWriteU32LE (baWriteU64LE t (8 * k) 0) 88 m') j = fastOriginWord t j := by
      intro j hj hne
      unfold fastOriginWord; simp only [hj, ↓reduceIte]
      rw [baReadU64LE_baWriteU32LE_disjoint _ 88 (8 * j) m' (by omega),
          baReadU64LE_write_disjoint t (8 * k) (8 * j) 0 (by omega)]
    have hmRd : baReadU32LE (baWriteU32LE (baWriteU64LE t (8 * k) 0) 88 m') 88 = m' :=
      baReadU32LE_write_self _ 88 m' (by omega)
    refine ⟨⟨⟨hsz2, fun j hj hv => ?_⟩, fun j hj hv => ?_⟩, by rw [hwk]; rfl, fun j hj hne _ => hwj j hj hne⟩
    · by_cases he : j = k
      · subst he; rw [hwk] at hv; simp [fastOriginValid] at hv
      · rw [hwj j hj he] at hv
        rw [hmRd]; dsimp only [m']
        rw [fMaskBit32_clear_ne _ k j (by omega) (by omega) (Ne.symm he)]
        exact hh.1.2 j hj hv
    · by_cases he : j = k
      · subst he; rw [hwk] at hv; simp [fastOriginValid] at hv
      · rw [hwj j hj he] at hv ⊢; exact hh.2 j hj hv

private theorem fastOriginSet_valid_holds (p : PackedIrProg) (t : FastOriginTable) (vm : VmState)
    (k : Nat) (w : UInt64) (hk : k < 11) (hwv : fastOriginValid w = true)
    (hh : fastOriginHolds p t vm)
    (hnew : vm.getReg k.toUInt8 = vm.getReg (fastOriginRoot w) + sextInt64 (fastOriginDelta w).toInt) :
    fastOriginHolds p (fastOriginSet t k w) vm := by
  have hsz : 92 ≤ t.size := hh.1.1
  have hwne : (w == 0) = false := beq_false_of_ne (fastOriginValid_ne_zero w hwv)
  have hmNe0 : ((baReadU32LE t 88 ||| fMaskBit32 k) == 0) = false := by
    apply beq_false_of_ne; intro h0
    have hbit := fMaskBit32_set_self (baReadU32LE t 88) k (by omega)
    rw [h0] at hbit; simp at hbit
  unfold fastOriginSet writableTable resetTable
  simp only [hk, hsz, decide_true, Bool.and_self, ↓reduceIte, hwne, Bool.false_eq_true, hmNe0]
  have hsz1 : 92 ≤ (baWriteU64LE t (8 * k) w).size := by rw [baWriteU64LE_size]; exact hsz
  have hsz2 : 92 ≤ (baWriteU32LE (baWriteU64LE t (8 * k) w) 88 (baReadU32LE t 88 ||| fMaskBit32 k)).size := by
    rw [baWriteU32LE_size]; exact hsz1
  have hmRd : baReadU32LE (baWriteU32LE (baWriteU64LE t (8 * k) w) 88 (baReadU32LE t 88 ||| fMaskBit32 k)) 88 =
      baReadU32LE t 88 ||| fMaskBit32 k := baReadU32LE_write_self _ 88 _ (by omega)
  refine ⟨⟨hsz2, fun j hj hv => ?_⟩, fun j hj hv => ?_⟩
  · rw [hmRd]
    by_cases he : j = k
    · subst he; exact fMaskBit32_set_self _ j (by omega)
    · rw [fMaskBit32_set_ne _ k j (by omega) (by omega) (Ne.symm he)]
      have hwj : fastOriginWord (baWriteU32LE (baWriteU64LE t (8 * k) w) 88 (baReadU32LE t 88 ||| fMaskBit32 k)) j = fastOriginWord t j := by
        unfold fastOriginWord; simp only [hj, ↓reduceIte]
        rw [baReadU64LE_baWriteU32LE_disjoint _ 88 (8 * j) (baReadU32LE t 88 ||| fMaskBit32 k) (by omega),
            baReadU64LE_write_disjoint t (8 * k) (8 * j) w (by omega)]
      rw [hwj] at hv; exact hh.1.2 j hj hv
  · by_cases he : j = k
    · subst he
      have hwk : fastOriginWord (baWriteU32LE (baWriteU64LE t (8 * j) w) 88 (baReadU32LE t 88 ||| fMaskBit32 j)) j = w := by
        unfold fastOriginWord; simp only [hj, ↓reduceIte]
        rw [baReadU64LE_baWriteU32LE_disjoint _ 88 (8 * j) (baReadU32LE t 88 ||| fMaskBit32 j) (by omega),
            baReadU64LE_write_self t (8 * j) w (by omega)]
      rw [hwk]; exact hnew
    · have hwj : fastOriginWord (baWriteU32LE (baWriteU64LE t (8 * k) w) 88 (baReadU32LE t 88 ||| fMaskBit32 k)) j = fastOriginWord t j := by
        unfold fastOriginWord; simp only [hj, ↓reduceIte]
        rw [baReadU64LE_baWriteU32LE_disjoint _ 88 (8 * j) (baReadU32LE t 88 ||| fMaskBit32 k) (by omega),
            baReadU64LE_write_disjoint t (8 * k) (8 * j) w (by omega)]
      rw [hwj] at hv ⊢; exact hh.2 j hj hv

private def fastOriginKillRegLoop (dst : Reg) : Nat → Nat → FastOriginTable → FastOriginTable
  | 0, _, t => t
  | rem + 1, k, t =>
    let m := baReadU32LE t 88
    if (m >>> k.toUInt32) == 0 then t
    else
      let t1 :=
        if (m &&& fMaskBit32 k) != 0 then
          if k == dst.toNat then
            fastOriginSet t k 0
          else
            let w := baReadU64LE t (8 * k)
            if fastOriginValid w && fastOriginRoot w == dst then fastOriginSet t k 0 else t
        else t
      fastOriginKillRegLoop dst rem (k + 1) t1

@[inline] private def fastOriginKillReg (t : FastOriginTable) (dst : Reg) : FastOriginTable :=
  if t.size < 92 then emptyFastOrigin
  else if baReadU32LE t 88 == 0 then t
  else fastOriginKillRegLoop dst 11 0 t

private theorem fastOriginKillRegLoop_sound (p : PackedIrProg) (vm : VmState) (dst : Reg) :
    ∀ rem k t, k + rem ≤ 11 →
      fastOriginHolds p t vm →
      (∀ r < 11, r < k → fastOriginValid (fastOriginWord t r) = true → r ≠ dst.toNat ∧ fastOriginRoot (fastOriginWord t r) ≠ dst) →
      let t' := fastOriginKillRegLoop dst rem k t
      fastOriginHolds p t' vm ∧
      (∀ r < 11, r < k + rem → fastOriginValid (fastOriginWord t' r) = true → r ≠ dst.toNat ∧ fastOriginRoot (fastOriginWord t' r) ≠ dst)
  | 0, _, _, _, hh, hprev => ⟨hh, hprev⟩
  | rem + 1, k, t, hkr, hh, hprev => by
    unfold fastOriginKillRegLoop; dsimp only
    have hkLt : k < 11 := by omega
    by_cases hsh : (baReadU32LE t 88 >>> k.toUInt32 == 0) = true
    · simp only [hsh, ↓reduceIte]
      have hz := beq_iff_eq.mp hsh
      refine ⟨hh, fun r hr hlt hv => ?_⟩
      by_cases hrk : r < k
      · exact hprev r hr hrk hv
      · have hbf := u32_shr_eq_zero_bit_false (baReadU32LE t 88) k r (by omega) (by omega) (by omega) hz
        have hbt := hh.1.2 r hr hv
        rw [hbf] at hbt; cases hbt
    · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
      let t1 :=
        if (baReadU32LE t 88 &&& fMaskBit32 k) != 0 then
          if k == dst.toNat then fastOriginSet t k 0
          else
            let w := baReadU64LE t (8 * k)
            if fastOriginValid w && fastOriginRoot w == dst then fastOriginSet t k 0 else t
        else t
      have ht1Spec : fastOriginHolds p t1 vm ∧
          (∀ r < 11, r < k + 1 → fastOriginValid (fastOriginWord t1 r) = true → r ≠ dst.toNat ∧ fastOriginRoot (fastOriginWord t1 r) ≠ dst) := by
        dsimp only [t1]
        by_cases hbit : ((baReadU32LE t 88 &&& fMaskBit32 k) != 0) = true
        · simp only [hbit, ↓reduceIte]
          by_cases hkd : (k == dst.toNat) = true
          · simp only [hkd, ↓reduceIte]
            obtain ⟨h1, h2, h3⟩ := fastOriginSet_zero_spec p t vm k hkLt hh
            refine ⟨h1, fun r hr hlt hv => ?_⟩
            by_cases he : r = k
            · subst he; rw [h2] at hv; cases hv
            · have hweq := h3 r hr he hv; rw [hweq] at hv ⊢; exact hprev r hr (by omega) hv
          · simp only [hkd, Bool.false_eq_true, ↓reduceIte]
            have hneKD : k ≠ dst.toNat := fun h => hkd (beq_iff_eq.mpr h)
            by_cases hmatch : (fastOriginValid (baReadU64LE t (8 * k)) && fastOriginRoot (baReadU64LE t (8 * k)) == dst) = true
            · simp only [hmatch, ↓reduceIte]
              obtain ⟨h1, h2, h3⟩ := fastOriginSet_zero_spec p t vm k hkLt hh
              refine ⟨h1, fun r hr hlt hv => ?_⟩
              by_cases he : r = k
              · subst he; rw [h2] at hv; cases hv
              · have hweq := h3 r hr he hv; rw [hweq] at hv ⊢; exact hprev r hr (by omega) hv
            · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]
              refine ⟨hh, fun r hr hlt hv => ?_⟩
              by_cases he : r = k
              · subst he
                have hwk : fastOriginWord t r = baReadU64LE t (8 * r) := by unfold fastOriginWord; simp [hr]
                rw [hwk] at hv ⊢
                exact ⟨hneKD, fun heq => hmatch (by simp [hv, heq])⟩
              · exact hprev r hr (by omega) hv
        · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hh, fun r hr hlt hv => ?_⟩
          by_cases he : r = k
          · subst he; have hbt := hh.1.2 r hr hv; rw [hbt] at hbit; exact absurd rfl hbit
          · exact hprev r hr (by omega) hv
      have ih := fastOriginKillRegLoop_sound p vm dst rem (k + 1) t1 (by omega) ht1Spec.1 ht1Spec.2
      exact ⟨ih.1, fun r hr hlt hv => ih.2 r hr (by omega) hv⟩

private theorem fastOriginHolds_setReg_kill (p : PackedIrProg) (t : FastOriginTable) (vm : VmState)
    (dst : Reg) (v : UInt64) (hh : fastOriginHolds p t vm) :
    fastOriginHolds p (fastOriginKillReg t dst) (vm.setReg dst v) := by
  unfold fastOriginKillReg
  have hsz : ¬ (t.size < 92) := by have := hh.1.1; omega
  simp only [hsz, ↓reduceIte]
  by_cases hm0 : (baReadU32LE t 88 == 0) = true
  · simp only [hm0, ↓reduceIte]
    have hz := beq_iff_eq.mp hm0
    refine ⟨hh.1, fun r hr hv => ?_⟩
    have hbt := hh.1.2 r hr hv; rw [hz] at hbt; simp at hbt
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hkH, hkClean⟩ := fastOriginKillRegLoop_sound p vm dst 11 0 t (by omega) hh (fun _ _ h0 _ => by omega)
    refine ⟨hkH.1, fun r hr hv => ?_⟩
    obtain ⟨hneR, hneRoot⟩ := hkClean r hr hr hv
    have hneReg : r.toUInt8 ≠ dst := fun he => hneR (by
      have h1 : r.toUInt8.toNat = r := by
        simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show r < 256 by omega)]
      rw [← h1, he])
    rw [vmState_getReg_setReg_ne vm dst r.toUInt8 v hneReg,
        vmState_getReg_setReg_ne vm dst _ v hneRoot]
    exact hkH.2 r hr hv

private def fastOriginMeetLoop (t1 t2 : FastOriginTable) (mBoth : UInt32) :
    Nat → Nat → Bool → FastOriginTable → FastOriginTable
  | 0, _, _, acc => acc
  | rem + 1, k, hasAny, acc =>
    if (mBoth >>> k.toUInt32) == 0 then acc
    else if (mBoth &&& fMaskBit32 k) != 0 then
      let w1 := baReadU64LE t1 (8 * k)
      if fastOriginValid w1 && w1 == baReadU64LE t2 (8 * k) then
        let acc0 := if hasAny then acc else zeroByteArray 92
        let acc1 := fastOriginSet acc0 k w1
        fastOriginMeetLoop t1 t2 mBoth rem (k + 1) true acc1
      else
        fastOriginMeetLoop t1 t2 mBoth rem (k + 1) hasAny acc
    else
      fastOriginMeetLoop t1 t2 mBoth rem (k + 1) hasAny acc

@[inline] private def fastOriginMeet (t1 t2 : FastOriginTable) : FastOriginTable :=
  if t1.size < 92 || t2.size < 92 then emptyFastOrigin
  else
    let mBoth := baReadU32LE t1 88 &&& baReadU32LE t2 88
    if mBoth == 0 then emptyFastOrigin
    else fastOriginMeetLoop t1 t2 mBoth 11 0 false emptyFastOrigin

private theorem fastOriginMeetLoop_left (p : PackedIrProg) (t1 t2 : FastOriginTable) (mBoth : UInt32)
    (vm : VmState) (h1 : fastOriginHolds p t1 vm) :
    ∀ rem k hasAny acc, k + rem ≤ 11 → fastOriginHolds p acc vm →
      fastOriginHolds p (fastOriginMeetLoop t1 t2 mBoth rem k hasAny acc) vm
  | 0, _, _, _, _, hacc => hacc
  | rem + 1, k, hasAny, acc, hkr, hacc => by
    unfold fastOriginMeetLoop; dsimp only
    split
    · exact hacc
    · split
      · split
        · rename_i _ _ hm
          simp only [Bool.and_eq_true, beq_iff_eq] at hm
          apply fastOriginMeetLoop_left p t1 t2 mBoth vm h1 rem (k + 1) true _ (by omega)
          have hacc0 : fastOriginHolds p (if hasAny then acc else zeroByteArray 92) vm := by
            split
            · exact hacc
            · exact fastOriginHolds_empty p vm
          have hkLt : k < 11 := by omega
          have hwk : fastOriginWord t1 k = baReadU64LE t1 (8 * k) := by unfold fastOriginWord; simp [hkLt]
          exact fastOriginSet_valid_holds p _ vm k (baReadU64LE t1 (8 * k)) hkLt hm.1 hacc0
            (by rw [← hwk]; exact h1.2 k hkLt (by rw [hwk]; exact hm.1))
        · exact fastOriginMeetLoop_left p t1 t2 mBoth vm h1 rem (k + 1) hasAny acc (by omega) hacc
      · exact fastOriginMeetLoop_left p t1 t2 mBoth vm h1 rem (k + 1) hasAny acc (by omega) hacc

private theorem fastOriginMeetLoop_right (p : PackedIrProg) (t1 t2 : FastOriginTable) (mBoth : UInt32)
    (vm : VmState) (h2 : fastOriginHolds p t2 vm) :
    ∀ rem k hasAny acc, k + rem ≤ 11 → fastOriginHolds p acc vm →
      fastOriginHolds p (fastOriginMeetLoop t1 t2 mBoth rem k hasAny acc) vm
  | 0, _, _, _, _, hacc => hacc
  | rem + 1, k, hasAny, acc, hkr, hacc => by
    unfold fastOriginMeetLoop; dsimp only
    split
    · exact hacc
    · split
      · split
        · rename_i _ _ hm
          simp only [Bool.and_eq_true, beq_iff_eq] at hm
          apply fastOriginMeetLoop_right p t1 t2 mBoth vm h2 rem (k + 1) true _ (by omega)
          have hacc0 : fastOriginHolds p (if hasAny then acc else zeroByteArray 92) vm := by
            split
            · exact hacc
            · exact fastOriginHolds_empty p vm
          have hkLt : k < 11 := by omega
          have hwk : fastOriginWord t2 k = baReadU64LE t2 (8 * k) := by unfold fastOriginWord; simp [hkLt]
          exact fastOriginSet_valid_holds p _ vm k (baReadU64LE t1 (8 * k)) hkLt hm.1 hacc0
            (by rw [hm.2, ← hwk]; exact h2.2 k hkLt (by rw [hwk, ← hm.2]; exact hm.1))
        · exact fastOriginMeetLoop_right p t1 t2 mBoth vm h2 rem (k + 1) hasAny acc (by omega) hacc
      · exact fastOriginMeetLoop_right p t1 t2 mBoth vm h2 rem (k + 1) hasAny acc (by omega) hacc

@[inline] private def fastOriginRewriteOp (_ : PackedIrProg) (t : FastOriginTable) (op : IrOpView) : IrOpView :=
  if baReadU32LE t 88 == 0 then op
  else
    match op with
    | .ldx w dst src off =>
      let ws := fastOriginWord t src.toNat
      if fastOriginValid ws then
        let root := fastOriginRoot ws
        let d : Int := (fastOriginDelta ws).toInt + off.toInt
        if -32768 ≤ d && d ≤ 32767 then .ldx w dst root (Int16.ofInt d) else op
      else op
    | .stx w dst src off =>
      let wd := fastOriginWord t dst.toNat
      if fastOriginValid wd then
        let root := fastOriginRoot wd
        let d : Int := (fastOriginDelta wd).toInt + off.toInt
        if -32768 ≤ d && d ≤ 32767 then .stx w root src (Int16.ofInt d) else op
      else op
    | .stImm w dst off imm =>
      let wd := fastOriginWord t dst.toNat
      if fastOriginValid wd then
        let root := fastOriginRoot wd
        let d : Int := (fastOriginDelta wd).toInt + off.toInt
        if -32768 ≤ d && d ≤ 32767 then .stImm w root (Int16.ofInt d) imm else op
      else op
    | _ => op

@[inline] private def fastOriginTransferOp (p : PackedIrProg) (t : FastOriginTable) (op : IrOpView) : FastOriginTable :=
  match op with
  | .alu64Reg .mov dst src =>
    if dst == src then t
    else if dst.toNat < 11 && src.toNat < 11 then
      let ws := if baReadU32LE t 88 == 0 then 0 else fastOriginWord t src.toNat
      let newW := if fastOriginValid ws && fastOriginRoot ws != dst then ws else fastOriginPack src 0
      fastOriginSet (fastOriginKillReg t dst) dst.toNat newW
    else fastOriginKillReg t dst
  | .alu64Imm .add dst imm =>
    if dst.toNat < 11 && baReadU32LE t 88 != 0 then
      let wd := fastOriginWord t dst.toNat
      if fastOriginValid wd && fastOriginRoot wd != dst then
        let d : Int := (fastOriginDelta wd).toInt + imm.toInt
        if -2147483648 ≤ d && d ≤ 2147483647 then
          fastOriginSet (fastOriginKillReg t dst) dst.toNat (fastOriginPack (fastOriginRoot wd) (Int32.ofInt d))
        else fastOriginKillReg t dst
      else fastOriginKillReg t dst
    else fastOriginKillReg t dst
  | .alu64Imm .sub dst imm =>
    if !p.version.swapSubImm && dst.toNat < 11 && baReadU32LE t 88 != 0 then
      let wd := fastOriginWord t dst.toNat
      if fastOriginValid wd && fastOriginRoot wd != dst then
        let d : Int := (fastOriginDelta wd).toInt - imm.toInt
        if -2147483648 ≤ d && d ≤ 2147483647 then
          fastOriginSet (fastOriginKillReg t dst) dst.toNat (fastOriginPack (fastOriginRoot wd) (Int32.ofInt d))
        else fastOriginKillReg t dst
      else fastOriginKillReg t dst
    else fastOriginKillReg t dst
  | .frameBump delta =>
    if baReadU32LE t 88 != 0 then
      let wd := fastOriginWord t 10
      if fastOriginValid wd && fastOriginRoot wd != 10 then
        let d : Int := (fastOriginDelta wd).toInt + delta.toInt
        if -2147483648 ≤ d && d ≤ 2147483647 then
          fastOriginSet (fastOriginKillReg t 10) 10 (fastOriginPack (fastOriginRoot wd) (Int32.ofInt d))
        else fastOriginKillReg t 10
      else fastOriginKillReg t 10
    else fastOriginKillReg t 10
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .lddw dst _ | .ldx _ dst _ _ | .fastFrameLoad _ dst _ | .fastWinLoad _ _ dst _ _ _ =>
    fastOriginKillReg t dst
  | .stx _ _ _ _ | .stImm _ _ _ _ | .fastFrameStoreReg _ _ _ | .fastFrameStoreImm _ _ _
  | .fastWinStoreReg _ _ _ _ _ _ | .fastWinStoreImm _ _ _ _ _ _
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .nop _ | .checkedWindow _ _ _ _ _ => t
  | .fusedCmpBranch _ _ aop _ dst _ _ _ _ => if fusedWritesDst aop then fastOriginKillReg t dst else t
  | .callImm _ | .callSyscall _ | .callReg _ | .exit | .empty | .macroOp _ _ _ _ _ _ _ _ _ _ => emptyFastOrigin

private theorem fastOriginRewriteOp_step (p' p : PackedIrProg) (sys : SyscallHandler)
    (t : FastOriginTable) (op : IrOpView) (st : PackedIrState)
    (hhdr : ProgHeaderEq p' p)
    (hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty))
    (hmprot : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, op = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
      p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3))
    (_ : RegsWf st.vm) (_ : ¬ st.vm.cu ≤ 0) (hholds : fastOriginHolds p t st.vm) :
    stepOpView p' sys (fastOriginRewriteOp p t op) st false = stepOpView p sys op st false := by
  have haddr : ∀ (base : Reg) (off : Int16),
      fastOriginValid (fastOriginWord t base.toNat) = true →
      -32768 ≤ (fastOriginDelta (fastOriginWord t base.toNat)).toInt + off.toInt →
      (fastOriginDelta (fastOriginWord t base.toNat)).toInt + off.toInt ≤ 32767 →
      st.vm.getReg (fastOriginRoot (fastOriginWord t base.toNat)) +
        sextInt64 (Int16.ofInt ((fastOriginDelta (fastOriginWord t base.toNat)).toInt + off.toInt)).toInt =
      st.vm.getReg base + sextInt64 off.toInt := by
    intro base off hv hlo hhi
    have hlt : base.toNat < 11 :=
      match Nat.lt_or_ge base.toNat 11 with
      | Or.inl hlt => hlt
      | Or.inr hge => by
        have h0 : fastOriginWord t base.toNat = 0 := by unfold fastOriginWord; simp [show ¬ (base.toNat < 11) by omega]
        rw [h0] at hv; simp [fastOriginValid] at hv
    have heq := hholds.2 base.toNat hlt hv
    rw [uint8_ofNat_toNat_fp base] at heq
    exact (affine_mem_vaddr_eq (st.vm.getReg base) (st.vm.getReg (fastOriginRoot (fastOriginWord t base.toNat)))
      (fastOriginDelta (fastOriginWord t base.toNat)).toInt off heq hlo hhi).symm
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  unfold fastOriginRewriteOp
  split
  · exact stepOpView_congr_prog p' p sys op st false hhdr hemp hmprot
  · cases op with
    | ldx w dst src off =>
      dsimp only
      by_cases hv : fastOriginValid (fastOriginWord t src.toNat) = true
      · simp only [hv, ↓reduceIte]
        by_cases hrng : (-32768 ≤ (fastOriginDelta (fastOriginWord t src.toNat)).toInt + off.toInt &&
            (fastOriginDelta (fastOriginWord t src.toNat)).toInt + off.toInt ≤ 32767) = true
        · simp only [hrng, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng
          have ha := haddr src off hv hrng.1 hrng.2
          simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, Bool.false_and, hgr, ha]
        · simp only [hrng, Bool.false_eq_true, ↓reduceIte]
          exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
      · simp only [hv]
        exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    | stx w dst src off =>
      dsimp only
      by_cases hv : fastOriginValid (fastOriginWord t dst.toNat) = true
      · simp only [hv, ↓reduceIte]
        by_cases hrng : (-32768 ≤ (fastOriginDelta (fastOriginWord t dst.toNat)).toInt + off.toInt &&
            (fastOriginDelta (fastOriginWord t dst.toNat)).toInt + off.toInt ≤ 32767) = true
        · simp only [hrng, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng
          have ha := haddr dst off hv hrng.1 hrng.2
          simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, Bool.false_and, hgr, ha]
        · simp only [hrng, Bool.false_eq_true, ↓reduceIte]
          exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
      · simp only [hv]
        exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    | stImm w dst off imm =>
      dsimp only
      by_cases hv : fastOriginValid (fastOriginWord t dst.toNat) = true
      · simp only [hv, ↓reduceIte]
        by_cases hrng : (-32768 ≤ (fastOriginDelta (fastOriginWord t dst.toNat)).toInt + off.toInt &&
            (fastOriginDelta (fastOriginWord t dst.toNat)).toInt + off.toInt ≤ 32767) = true
        · simp only [hrng, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng
          have ha := haddr dst off hv hrng.1 hrng.2
          simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, Bool.false_and, hgr, ha]
        · simp only [hrng, Bool.false_eq_true, ↓reduceIte]
          exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
      · simp only [hv]
        exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    | _ =>
      exact stepOpView_congr_prog p' p sys _ st false hhdr hemp hmprot

private theorem fastOriginTransferOp_sound (p : PackedIrProg) (sys : SyscallHandler)
    (t : FastOriginTable) (op : IrOpView) (st st' : PackedIrState)
    (hwf : RegsWf st.vm) (_ : ¬ st.vm.cu ≤ 0) (hholds : fastOriginHolds p t st.vm)
    (hni : ∀ tgt, op ≠ .callImm tgt) (hns : ∀ h, op ≠ .callSyscall h)
    (hnr : ∀ r, op ≠ .callReg r) (hnx : op ≠ .exit) :
    (stepOpView p sys op st false = .cont st' → fastOriginHolds p (fastOriginTransferOp p t op) st'.vm) ∧
    (∀ e sv, stepOpView p sys op st false = .contSpan e st' sv → fastOriginHolds p (fastOriginTransferOp p t op) st'.vm) := by
  have hregSelf : ∀ (dst : Reg), (st.vm.setReg dst (st.vm.getReg dst)).regs = st.vm.regs := fun dst => by
    unfold VmState.setReg VmState.getReg; dsimp only
    apply Array.ext
    · simp
    · intro i hi1 hi2
      have h1 : (st.vm.regs.set! dst.toNat st.vm.regs[dst.toNat]!)[i]'hi1 =
          (st.vm.regs.set! dst.toNat st.vm.regs[dst.toNat]!)[i]! := (getElem!_pos _ i hi1).symm
      have h2 : st.vm.regs[i]'hi2 = st.vm.regs[i]! := (getElem!_pos _ i hi2).symm
      rw [h1, h2]
      by_cases he : dst.toNat = i
      · subst he; exact getElem_bang_set_bang_self st.vm.regs dst.toNat _ hi2
      · exact getElem_bang_set_bang_ne st.vm.regs dst.toNat i _ he
  cases op with
  | empty => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | callImm tgt => exact absurd rfl (hni tgt)
  | callSyscall h => exact absurd rfl (hns h)
  | callReg r => exact absurd rfl (hnr r)
  | exit => exact absurd rfl hnx
  | macroOp _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨fun _ => fastOriginHolds_empty p _, fun _ _ _ => fastOriginHolds_empty p _⟩
  | alu64Reg aop dst src =>
    cases aop with
    | mov =>
      simp only [stepOpView, evalAlu64, fastOriginTransferOp]
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      by_cases hds : (dst == src) = true
      · simp only [hds, ↓reduceIte]
        have heq : dst = src := beq_iff_eq.mp hds; subst heq
        exact fastOriginHolds_sameRegs p t st.vm _ (hregSelf dst) hholds
      · simp only [hds, Bool.false_eq_true, ↓reduceIte]
        have hne : dst ≠ src := fun h => hds (beq_iff_eq.mpr h)
        by_cases hlt2 : (dst.toNat < 11 && src.toNat < 11) = true
        · simp only [hlt2, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt2
          have hdstLt := hlt2.1; have hsrcLt := hlt2.2
          have hkill := fastOriginHolds_setReg_kill p t st.vm dst (st.vm.getReg src) hholds
          by_cases hc : (fastOriginValid (if baReadU32LE t 88 == 0 then 0 else fastOriginWord t src.toNat) &&
              fastOriginRoot (if baReadU32LE t 88 == 0 then 0 else fastOriginWord t src.toNat) != dst) = true
          · simp only [hc, ↓reduceIte]
            simp only [Bool.and_eq_true, bne_iff_ne] at hc
            have hwsEq : (if baReadU32LE t 88 == 0 then 0 else fastOriginWord t src.toNat) = fastOriginWord t src.toNat := by
              split
              · rename_i hm0; exfalso
                have hv0 : fastOriginValid 0 = true := by simpa [hm0] using hc.1
                simp [fastOriginValid] at hv0
              · rfl
            have hnew := fastOriginSet_valid_holds p (fastOriginKillReg t dst) (st.vm.setReg dst (st.vm.getReg src))
              dst.toNat (if baReadU32LE t 88 == 0 then 0 else fastOriginWord t src.toNat) hdstLt hc.1 hkill (by
                rw [uint8_ofNat_toNat_fp dst,
                    vmState_getReg_setReg_self st.vm dst _ (show dst.toNat < st.vm.regs.size by unfold RegsWf at hwf; omega),
                    vmState_getReg_setReg_ne st.vm dst _ _ hc.2, hwsEq]
                have := hholds.2 src.toNat hsrcLt (hwsEq ▸ hc.1)
                rwa [uint8_ofNat_toNat_fp src] at this)
            exact fastOriginHolds_sameRegs p _ _ _ rfl hnew
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hvp, hrp, hdp⟩ := fastOriginPack_unpack src hsrcLt 0
            have hnew := fastOriginSet_valid_holds p (fastOriginKillReg t dst) (st.vm.setReg dst (st.vm.getReg src))
              dst.toNat (fastOriginPack src 0) hdstLt hvp hkill (by
                have h0 : sextInt64 (0 : Int32).toInt = 0 := sextInt64_zero
                rw [uint8_ofNat_toNat_fp dst, hrp, hdp,
                    vmState_getReg_setReg_self st.vm dst _ (show dst.toNat < st.vm.regs.size by unfold RegsWf at hwf; omega),
                    vmState_getReg_setReg_ne st.vm dst src _ hne.symm, h0, UInt64.add_zero])
            exact fastOriginHolds_sameRegs p _ _ _ rfl hnew
        · simp only [hlt2, Bool.false_eq_true, ↓reduceIte]
          exact fastOriginHolds_sameRegs p _ _ _ rfl (fastOriginHolds_setReg_kill p t st.vm dst _ hholds)
    | _ =>
      simp only [stepOpView, fastOriginTransferOp]; split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact fastOriginHolds_sameRegs p _ _ _ rfl (fastOriginHolds_setReg_kill p t st.vm dst _ hholds)
  | alu64Imm aop dst imm =>
    cases aop with
    | add =>
      simp only [stepOpView, evalAlu64, fastOriginTransferOp]
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      by_cases hcond : (dst.toNat < 11 && baReadU32LE t 88 != 0) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hdstLt := hcond.1
        by_cases hc : (fastOriginValid (fastOriginWord t dst.toNat) && fastOriginRoot (fastOriginWord t dst.toNat) != dst) = true
        · simp only [hc, ↓reduceIte]
          simp only [Bool.and_eq_true, bne_iff_ne] at hc
          by_cases hrng : (-2147483648 ≤ (fastOriginDelta (fastOriginWord t dst.toNat)).toInt + imm.toInt &&
              (fastOriginDelta (fastOriginWord t dst.toNat)).toInt + imm.toInt ≤ 2147483647) = true
          · simp only [hrng, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng
            have hrootLt := fastOriginValid_root_lt _ hc.1
            obtain ⟨hvp, hrp, hdp⟩ := fastOriginPack_unpack _ hrootLt (Int32.ofInt ((fastOriginDelta (fastOriginWord t dst.toNat)).toInt + imm.toInt))
            have hkill := fastOriginHolds_setReg_kill p t st.vm dst (st.vm.getReg dst + sext32To64 imm) hholds
            have hnew := fastOriginSet_valid_holds p (fastOriginKillReg t dst) _ dst.toNat _ hdstLt hvp hkill (by
              rw [uint8_ofNat_toNat_fp dst, hrp, hdp,
                  vmState_getReg_setReg_self st.vm dst _ (show dst.toNat < st.vm.regs.size by unfold RegsWf at hwf; omega),
                  vmState_getReg_setReg_ne st.vm dst _ _ hc.2,
                  int32_ofInt_toInt_eq_fp _ hrng.1 hrng.2]
              have hdOld := hholds.2 dst.toNat hdstLt hc.1
              rw [uint8_ofNat_toNat_fp dst] at hdOld
              rw [hdOld, UInt64.add_assoc, sext32To64_eq_sextInt64, ← sextInt64_add])
            exact fastOriginHolds_sameRegs p _ _ _ rfl hnew
          · simp only [hrng, Bool.false_eq_true, ↓reduceIte]
            exact fastOriginHolds_sameRegs p _ _ _ rfl (fastOriginHolds_setReg_kill p t st.vm dst _ hholds)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact fastOriginHolds_sameRegs p _ _ _ rfl (fastOriginHolds_setReg_kill p t st.vm dst _ hholds)
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact fastOriginHolds_sameRegs p _ _ _ rfl (fastOriginHolds_setReg_kill p t st.vm dst _ hholds)
    | sub =>
      simp only [stepOpView, evalAlu64, fastOriginTransferOp]
      cases hsw : p.version.swapSubImm with
      | true =>
        simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact fastOriginHolds_sameRegs p _ _ _ rfl (fastOriginHolds_setReg_kill p t st.vm dst _ hholds)
      | false =>
        simp only [Bool.true_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        by_cases hcond : (dst.toNat < 11 && baReadU32LE t 88 != 0) = true
        · simp only [hcond, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hdstLt := hcond.1
          by_cases hc : (fastOriginValid (fastOriginWord t dst.toNat) && fastOriginRoot (fastOriginWord t dst.toNat) != dst) = true
          · simp only [hc, ↓reduceIte]
            simp only [Bool.and_eq_true, bne_iff_ne] at hc
            by_cases hrng : (-2147483648 ≤ (fastOriginDelta (fastOriginWord t dst.toNat)).toInt - imm.toInt &&
                (fastOriginDelta (fastOriginWord t dst.toNat)).toInt - imm.toInt ≤ 2147483647) = true
            · simp only [hrng, ↓reduceIte]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng
              have hrootLt := fastOriginValid_root_lt _ hc.1
              obtain ⟨hvp, hrp, hdp⟩ := fastOriginPack_unpack _ hrootLt (Int32.ofInt ((fastOriginDelta (fastOriginWord t dst.toNat)).toInt - imm.toInt))
              have hkill := fastOriginHolds_setReg_kill p t st.vm dst (st.vm.getReg dst - sext32To64 imm) hholds
              have hnew := fastOriginSet_valid_holds p (fastOriginKillReg t dst) _ dst.toNat _ hdstLt hvp hkill (by
                rw [uint8_ofNat_toNat_fp dst, hrp, hdp,
                    vmState_getReg_setReg_self st.vm dst _ (show dst.toNat < st.vm.regs.size by unfold RegsWf at hwf; omega),
                    vmState_getReg_setReg_ne st.vm dst _ _ hc.2,
                    int32_ofInt_toInt_eq_fp _ hrng.1 hrng.2]
                have hdOld := hholds.2 dst.toNat hdstLt hc.1
                rw [uint8_ofNat_toNat_fp dst] at hdOld
                rw [hdOld, sext32To64_eq_sextInt64, sextInt64_sub]
                apply UInt64.eq_of_toBitVec_eq
                simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, BitVec.sub_eq_add_neg, BitVec.add_assoc])
              exact fastOriginHolds_sameRegs p _ _ _ rfl hnew
            · simp only [hrng, Bool.false_eq_true, ↓reduceIte]
              exact fastOriginHolds_sameRegs p _ _ _ rfl (fastOriginHolds_setReg_kill p t st.vm dst _ hholds)
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            exact fastOriginHolds_sameRegs p _ _ _ rfl (fastOriginHolds_setReg_kill p t st.vm dst _ hholds)
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact fastOriginHolds_sameRegs p _ _ _ rfl (fastOriginHolds_setReg_kill p t st.vm dst _ hholds)
    | _ =>
      simp only [stepOpView, fastOriginTransferOp]; split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact fastOriginHolds_sameRegs p _ _ _ rfl (fastOriginHolds_setReg_kill p t st.vm dst _ hholds)
  | frameBump delta =>
    simp only [stepOpView, fastOriginTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    by_cases hm : (baReadU32LE t 88 != 0) = true
    · simp only [hm, ↓reduceIte]
      by_cases hc : (fastOriginValid (fastOriginWord t 10) && fastOriginRoot (fastOriginWord t 10) != 10) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, bne_iff_ne] at hc
        by_cases hrng : (-2147483648 ≤ (fastOriginDelta (fastOriginWord t 10)).toInt + delta.toInt &&
            (fastOriginDelta (fastOriginWord t 10)).toInt + delta.toInt ≤ 2147483647) = true
        · simp only [hrng, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng
          have hrootLt := fastOriginValid_root_lt _ hc.1
          obtain ⟨hvp, hrp, hdp⟩ := fastOriginPack_unpack _ hrootLt (Int32.ofInt ((fastOriginDelta (fastOriginWord t 10)).toInt + delta.toInt))
          have hkill := fastOriginHolds_setReg_kill p t st.vm 10 (st.vm.getReg 10 + sext32To64 delta) hholds
          have hnew := fastOriginSet_valid_holds p (fastOriginKillReg t 10) _ 10 _ (by decide) hvp hkill (by
            have h10Eq : Nat.toUInt8 10 = (10 : Reg) := rfl
            rw [h10Eq, hrp, hdp,
                vmState_getReg_setReg_self st.vm 10 _ (show (10 : Reg).toNat < st.vm.regs.size by unfold RegsWf at hwf; have : (10 : Reg).toNat = 10 := rfl; omega),
                vmState_getReg_setReg_ne st.vm 10 _ _ hc.2,
                int32_ofInt_toInt_eq_fp _ hrng.1 hrng.2]
            have hdOld := hholds.2 10 (by decide) hc.1
            change st.vm.getReg 10 = st.vm.getReg (fastOriginRoot (fastOriginWord t 10)) + sextInt64 (fastOriginDelta (fastOriginWord t 10)).toInt at hdOld
            rw [hdOld, UInt64.add_assoc, sext32To64_eq_sextInt64, ← sextInt64_add])
          exact fastOriginHolds_sameRegs p _ _ _ rfl hnew
        · simp only [hrng, Bool.false_eq_true, ↓reduceIte]
          exact fastOriginHolds_sameRegs p _ _ _ rfl (fastOriginHolds_setReg_kill p t st.vm 10 _ hholds)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact fastOriginHolds_sameRegs p _ _ _ rfl (fastOriginHolds_setReg_kill p t st.vm 10 _ hholds)
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      exact fastOriginHolds_sameRegs p _ _ _ rfl (fastOriginHolds_setReg_kill p t st.vm 10 _ hholds)
  | alu32Imm _ dst _ | alu32Reg _ dst _ | ldx _ dst _ _ | fastFrameLoad _ dst _ | fastWinLoad _ _ dst _ _ _ =>
    simp only [stepOpView, fastOriginTransferOp]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact fastOriginHolds_sameRegs p _ _ _ rfl (fastOriginHolds_setReg_kill p t st.vm dst _ hholds)
  | endian _ dst | lddw dst _ =>
    simp only [stepOpView, fastOriginTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact fastOriginHolds_sameRegs p _ _ _ rfl (fastOriginHolds_setReg_kill p t st.vm dst _ hholds)
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView, fastOriginTransferOp]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact fastOriginHolds_sameRegs p t st.vm _ rfl hholds
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView, fastOriginTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact fastOriginHolds_sameRegs p t st.vm _ rfl hholds
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView, fastOriginTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    unfold PackedIrState.setWin; split <;> exact fastOriginHolds_sameRegs p t st.vm _ rfl hholds
  | nop _ =>
    simp only [stepOpView, stepMacroFixed, fastOriginTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; exact fastOriginHolds_sameRegs p t st.vm _ rfl hholds
      cases h
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h; exact fastOriginHolds_sameRegs p t st.vm _ rfl hholds
  | fusedCmpBranch _ _ aop _ dst _ _ _ _ =>
    simp only [stepOpView, fastOriginTransferOp]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h
    cases fusedWritesDst aop
    · exact fastOriginHolds_sameRegs p t st.vm _ rfl hholds
    · exact fastOriginHolds_sameRegs p _ (st.vm.setReg dst _) _ rfl
        (fastOriginHolds_setReg_kill p t st.vm dst _ hholds)

/-- **Header-Invariant Transducer 2 (`fastAffineOriginsSpec`):** Active-masked 92-byte affine origins. -/
def fastAffineOriginsSpec : HeaderRpoSpec where
  name          := "fastAffineOrigins"
  State         := FastOriginTable
  empty         := emptyFastOrigin
  holds         := fastOriginHolds
  holds_empty   := fastOriginHolds_empty
  holds_hdr     := fun _ h => h
  meet          := fastOriginMeet
  meet_left     := fun p t1 t2 vm h1 => by
    unfold fastOriginMeet; split
    · exact fastOriginHolds_empty p vm
    · dsimp only; split
      · exact fastOriginHolds_empty p vm
      · exact fastOriginMeetLoop_left p t1 t2 _ vm h1 11 0 false emptyFastOrigin (by omega) (fastOriginHolds_empty p vm)
  meet_right    := fun p t1 t2 vm h2 => by
    unfold fastOriginMeet; split
    · exact fastOriginHolds_empty p vm
    · dsimp only; split
      · exact fastOriginHolds_empty p vm
      · exact fastOriginMeetLoop_right p t1 t2 _ vm h2 11 0 false emptyFastOrigin (by omega) (fastOriginHolds_empty p vm)
  rewriteOp     := fastOriginRewriteOp
  rewrite_hdr   := fun _ _ _ => rfl
  rewrite_wf    := fun _ t op hne => by
    unfold fastOriginRewriteOp at hne ⊢
    by_cases hm : (baReadU32LE t 88 == 0) = true
    · simp only [hm, ↓reduceIte] at hne; exact absurd rfl hne
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      cases op <;> simp only at hne ⊢
      all_goals try exact absurd rfl hne
      all_goals (repeat split) <;> try exact absurd rfl hne
      all_goals trivial
  rewrite_emp   := fun _ t op => by
    unfold fastOriginRewriteOp; split
    · rfl
    · cases op <;> simp only
      all_goals (repeat split) <;> rfl
  rewrite_calls := fun _ t op => by
    unfold fastOriginRewriteOp; split
    · exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun _ _ _ _ _ _ _ _ _ _ h => h⟩
    · cases op <;> simp only
      all_goals try exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun _ _ _ _ _ _ _ _ _ _ h => h⟩
      all_goals (repeat split) <;> exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h), fun _ _ _ _ _ _ _ _ _ _ h => (by cases h)⟩
  rewrite_flow  := fun _ t op q dst h => by
    unfold fastOriginRewriteOp at h; split at h
    · exact h
    · cases op <;> simp only at h
      all_goals (repeat split at h) <;> exact h
  rewrite_step  := fastOriginRewriteOp_step
  transferOp    := fastOriginTransferOp
  transfer_hdr  := fun t op hhdr => by
    cases op with
    | alu64Imm aop dst imm => cases aop <;> simp [fastOriginTransferOp, hhdr.version_eq]
    | alu64Reg aop dst src => cases aop <;> rfl
    | _ => rfl
  transfer_sound := fastOriginTransferOp_sound
  stepOp        := fun p t op => (fastOriginRewriteOp p t op, fastOriginTransferOp p t op)
  stepOp_eq     := fun _ _ _ => rfl

/-! ### 3.3 Shared Active-Masked 68-Byte Frame-Slot Table (`FastSlotTable`) -/

/-- 68-byte C-slab: 16 × `UInt32` `(regTag, off16)` words at bytes `0..63` + `UInt32` active mask at byte `64`.
    Shared between `fastSpillForwardSpec` (load cache) and `fastRedStoreElimSpec` (writable-store cache). -/
abbrev FastSlotTable := ByteArray

private def emptyFastSlot : FastSlotTable := zeroByteArray 68

@[inline] private def fastSlotIdx (off : Int16) : Nat :=
  (off.toUInt16.toNat / 8) % 16

@[inline] private def fastSlotPack (reg : Reg) (off : Int16) : UInt32 :=
  ((reg.toUInt32 + 1) <<< 16) ||| off.toUInt16.toUInt32

@[inline] private def fastSlotValid (w : UInt32) : Bool :=
  let tag := w >>> 16
  1 ≤ tag && tag ≤ 11

@[inline] private def fastSlotReg (w : UInt32) : Reg :=
  ((w >>> 16) - 1).toUInt8

@[inline] private def fastSlotOff (w : UInt32) : Int16 :=
  Int16.ofUInt16 w.toUInt16

@[inline] private def fastSlotWord (t : FastSlotTable) (idx : Nat) : UInt32 :=
  if idx < 16 then baReadU32LE t (4 * idx) else 0

private theorem fastSlotPack_unpack (reg : Reg) (hreg : reg.toNat < 11) (off : Int16) :
    fastSlotValid (fastSlotPack reg off) = true ∧
    fastSlotReg (fastSlotPack reg off) = reg ∧
    fastSlotOff (fastSlotPack reg off) = off := by
  have h16m : ((16 : UInt32).toBitVec % 32#32).toNat = 16 := by decide
  have hhi : (fastSlotPack reg off) >>> 16 = reg.toUInt32 + 1 := by
    unfold fastSlotPack
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [UInt32.toBitVec_shiftRight]
    change ((((reg.toUInt32 + 1) <<< 16) ||| off.toUInt16.toUInt32).toBitVec >>> ((16 : UInt32).toBitVec % 32#32).toNat).getLsbD i = _
    rw [h16m, BitVec.getLsbD_ushiftRight, UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_shiftLeft]
    change (((reg.toUInt32 + 1).toBitVec <<< ((16 : UInt32).toBitVec % 32#32).toNat).getLsbD (16 + i) ||
            off.toUInt16.toUInt32.toBitVec.getLsbD (16 + i)) = _
    rw [h16m, BitVec.getLsbD_shiftLeft]
    have hoffFalse : off.toUInt16.toUInt32.toBitVec.getLsbD (16 + i) = false := by
      have hc : off.toUInt16.toUInt32.toBitVec = off.toUInt16.toBitVec.setWidth 32 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
        change off.toUInt16.toUInt32.toNat = off.toUInt16.toNat % 2 ^ 32
        rw [UInt16.toNat_toUInt32]; exact (Nat.mod_eq_of_lt (Nat.lt_trans off.toUInt16.toBitVec.isLt (by decide))).symm
      rw [hc, BitVec.getLsbD_setWidth]
      by_cases hlt : 16 + i < 32
      · simp [hlt]
      · simp [hlt]
    rw [hoffFalse, Bool.or_false]
    by_cases h16 : i < 16
    · have hsub : 16 + i - 16 = i := by omega
      simp [show 16 + i < 32 by omega, show ¬ (16 + i < 16) by omega, hsub]
    · simp only [show ¬ (16 + i < 32) by omega, decide_false, Bool.false_and]
      symm
      rw [BitVec.getLsbD_eq_getElem hi]
      change (reg.toUInt32 + 1).toNat.testBit i = false
      have hlt12 : (reg.toUInt32 + 1).toNat < 12 := by
        rw [UInt32.toNat_add, UInt8.toNat_toUInt32]
        change (reg.toNat + 1) % 2 ^ 32 < 12; rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact nat_testBit_eq_false_of_lt_fp (Nat.lt_of_lt_of_le hlt12 (Nat.le_trans (by decide : 12 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by omega) (by omega))))
  have hlo : (fastSlotPack reg off).toUInt16 = off.toUInt16 := by
    unfold fastSlotPack
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have htrunc : ∀ x : UInt32, x.toUInt16.toBitVec.getLsbD i = x.toBitVec.getLsbD i := fun x => by
      have hc : x.toUInt16.toBitVec = x.toBitVec.setWidth 16 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
        change x.toUInt16.toNat = x.toNat % 2 ^ 16; rw [UInt32.toNat_toUInt16]
      rw [hc, BitVec.getLsbD_setWidth]; simp [hi]
    rw [htrunc, UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_shiftLeft]
    change (((reg.toUInt32 + 1).toBitVec <<< ((16 : UInt32).toBitVec % 32#32).toNat).getLsbD i ||
            off.toUInt16.toUInt32.toBitVec.getLsbD i) = _
    rw [h16m, BitVec.getLsbD_shiftLeft]
    simp only [show i < 32 by omega, hi, decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_or]
    have hc : off.toUInt16.toUInt32.toBitVec = off.toUInt16.toBitVec.setWidth 32 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
      change off.toUInt16.toUInt32.toNat = off.toUInt16.toNat % 2 ^ 32
      rw [UInt16.toNat_toUInt32]; exact (Nat.mod_eq_of_lt (Nat.lt_trans off.toUInt16.toBitVec.isLt (by decide))).symm
    rw [hc, BitVec.getLsbD_setWidth]; simp [show i < 32 by omega]
  have haddNat : (reg.toUInt32 + 1).toNat = reg.toNat + 1 := by
    rw [UInt32.toNat_add, UInt8.toNat_toUInt32]
    change (reg.toNat + 1) % 2 ^ 32 = reg.toNat + 1; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold fastSlotValid; rw [hhi]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by change 1 ≤ (reg.toUInt32 + 1).toNat; omega,
           by change (reg.toUInt32 + 1).toNat ≤ 11; omega⟩
  · unfold fastSlotReg; rw [hhi]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (reg.toUInt32 + 1 - 1).toUInt8.toNat = reg.toNat
    rw [UInt32.toNat_toUInt8, UInt32.toNat_sub_of_le _ _ (by change 1 ≤ (reg.toUInt32 + 1).toNat; omega), haddNat]
    change (reg.toNat + 1 - 1) % 256 = reg.toNat; omega
  · unfold fastSlotOff; rw [hlo]

private theorem fastSlotValid_ne_zero (w : UInt32) (hv : fastSlotValid w = true) : w ≠ 0 := by
  intro h; subst h; simp [fastSlotValid] at hv

private theorem fastSlotValid_reg_lt (w : UInt32) (hv : fastSlotValid w = true) :
    (fastSlotReg w).toNat < 11 := by
  unfold fastSlotValid at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  unfold fastSlotReg
  rw [UInt32.toNat_toUInt8, UInt32.toNat_sub_of_le _ _ hv.1]
  have h1 : 1 ≤ (w >>> 16).toNat := hv.1
  have h11 : (w >>> 16).toNat ≤ 11 := hv.2
  change ((w >>> 16).toNat - 1) % 256 < 11
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem fastSlotWord_empty (i : Nat) : fastSlotWord emptyFastSlot i = 0 := by
  unfold fastSlotWord emptyFastSlot; split
  · exact baReadU32LE_zeroByteArray_fp 68 (4 * i)
  · rfl

@[inline] private def fastSlotSet (t : FastSlotTable) (idx : Nat) (w : UInt32) : FastSlotTable :=
  if idx < 16 && 68 ≤ t.size then
    let m := baReadU32LE t 64
    let m' := if w == 0 then m &&& ~~~fMaskBit32 idx else m ||| fMaskBit32 idx
    if m' == 0 then resetTable t emptyFastSlot
    else
      let t1 := baWriteU32LE (writableTable t emptyFastSlot (by simp [emptyFastSlot])) (4 * idx) w
      baWriteU32LE t1 64 m'
  else t

@[inline] private def fastSlotLookup (t : FastSlotTable) (off : Int16) : UInt8 :=
  let m := baReadU32LE t 64
  if m == 0 then 0xFF
  else
    let idx := fastSlotIdx off
    if (m &&& fMaskBit32 idx) == 0 then 0xFF
    else
      let w := baReadU32LE t (4 * idx)
      if fastSlotValid w && fastSlotOff w == off then fastSlotReg w else 0xFF

private def fastSlotMaskSound (t : FastSlotTable) : Prop :=
  68 ≤ t.size ∧
  ∀ i < 16, fastSlotValid (fastSlotWord t i) = true → ((baReadU32LE t 64 &&& fMaskBit32 i) != 0) = true

private def FastSlotHolds (P : PackedIrProg → VmState → Int16 → Reg → Prop)
    (p : PackedIrProg) (t : FastSlotTable) (vm : VmState) : Prop :=
  fastSlotMaskSound t ∧
  ∀ i < 16,
    fastSlotValid (fastSlotWord t i) = true → P p vm (fastSlotOff (fastSlotWord t i)) (fastSlotReg (fastSlotWord t i))

private theorem fastSlotHolds_empty (P : PackedIrProg → VmState → Int16 → Reg → Prop)
    (p : PackedIrProg) (vm : VmState) :
    FastSlotHolds P p emptyFastSlot vm :=
  ⟨⟨by unfold emptyFastSlot; rw [zeroByteArray_size]; omega,
    fun i _ hv => by rw [fastSlotWord_empty] at hv; simp [fastSlotValid] at hv⟩,
   fun i _ hv => by rw [fastSlotWord_empty] at hv; simp [fastSlotValid] at hv⟩

private theorem fastSlotLookup_spec {P : PackedIrProg → VmState → Int16 → Reg → Prop}
    {p : PackedIrProg} {t : FastSlotTable} {vm : VmState}
    (hh : FastSlotHolds P p t vm) (off : Int16)
    (hlt : (fastSlotLookup t off).toNat < 11) :
    P p vm off (fastSlotLookup t off) := by
  unfold fastSlotLookup at hlt ⊢
  by_cases hm0 : (baReadU32LE t 64 == 0) = true
  · simp only [hm0, ↓reduceIte] at hlt; exact absurd hlt (by decide)
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
    by_cases hbit : ((baReadU32LE t 64 &&& fMaskBit32 (fastSlotIdx off)) == 0) = true
    · simp only [hbit, ↓reduceIte] at hlt; exact absurd hlt (by decide)
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      have hidxLt : fastSlotIdx off < 16 := Nat.mod_lt _ (by decide)
      by_cases hc : (fastSlotValid (baReadU32LE t (4 * fastSlotIdx off)) &&
          fastSlotOff (baReadU32LE t (4 * fastSlotIdx off)) == off) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have hw : fastSlotWord t (fastSlotIdx off) = baReadU32LE t (4 * fastSlotIdx off) := by
          unfold fastSlotWord; simp [hidxLt]
        have hp := hh.2 (fastSlotIdx off) hidxLt (by rw [hw]; exact hc.1)
        rw [hw, hc.2] at hp; exact hp
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hlt; exact absurd hlt (by decide)

private theorem fastSlotSet_zero_spec (P : PackedIrProg → VmState → Int16 → Reg → Prop)
    (p : PackedIrProg) (t : FastSlotTable) (vm : VmState) (k : Nat) (hk : k < 16)
    (hh : FastSlotHolds P p t vm) :
    let t' := fastSlotSet t k 0
    FastSlotHolds P p t' vm ∧
    fastSlotValid (fastSlotWord t' k) = false ∧
    ∀ j < 16, j ≠ k → fastSlotValid (fastSlotWord t' j) = true → fastSlotWord t' j = fastSlotWord t j := by
  have hsz : 68 ≤ t.size := hh.1.1
  unfold fastSlotSet writableTable resetTable
  simp only [hk, hsz, decide_true, Bool.and_self, ↓reduceIte, beq_self_eq_true]
  by_cases hm0 : (baReadU32LE t 64 &&& ~~~fMaskBit32 k == 0) = true
  · simp only [hm0, ↓reduceIte]
    refine ⟨fastSlotHolds_empty P p vm, by rw [fastSlotWord_empty]; rfl, fun j _ _ hv => by
      rw [fastSlotWord_empty] at hv; simp [fastSlotValid] at hv⟩
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
    let m' := baReadU32LE t 64 &&& ~~~fMaskBit32 k
    have hsz1 : 68 ≤ (baWriteU32LE t (4 * k) 0).size := by rw [baWriteU32LE_size]; exact hsz
    have hsz2 : 68 ≤ (baWriteU32LE (baWriteU32LE t (4 * k) 0) 64 m').size := by rw [baWriteU32LE_size]; exact hsz1
    have hwk : fastSlotWord (baWriteU32LE (baWriteU32LE t (4 * k) 0) 64 m') k = 0 := by
      unfold fastSlotWord; simp only [hk, ↓reduceIte]
      rw [baReadU32LE_write_disjoint _ 64 (4 * k) m' (by omega),
          baReadU32LE_write_self t (4 * k) 0 (by omega)]
    have hwj : ∀ j < 16, j ≠ k → fastSlotWord (baWriteU32LE (baWriteU32LE t (4 * k) 0) 64 m') j = fastSlotWord t j := by
      intro j hj hne
      unfold fastSlotWord; simp only [hj, ↓reduceIte]
      rw [baReadU32LE_write_disjoint _ 64 (4 * j) m' (by omega),
          baReadU32LE_write_disjoint t (4 * k) (4 * j) 0 (by omega)]
    have hmRd : baReadU32LE (baWriteU32LE (baWriteU32LE t (4 * k) 0) 64 m') 64 = m' :=
      baReadU32LE_write_self _ 64 m' (by omega)
    refine ⟨⟨⟨hsz2, fun j hj hv => ?_⟩, fun j hj hv => ?_⟩, by rw [hwk]; rfl, fun j hj hne _ => hwj j hj hne⟩
    · by_cases he : j = k
      · subst he; rw [hwk] at hv; simp [fastSlotValid] at hv
      · rw [hwj j hj he] at hv
        rw [hmRd]; dsimp only [m']
        rw [fMaskBit32_clear_ne _ k j (by omega) (by omega) (Ne.symm he)]
        exact hh.1.2 j hj hv
    · by_cases he : j = k
      · subst he; rw [hwk] at hv; simp [fastSlotValid] at hv
      · rw [hwj j hj he] at hv ⊢; exact hh.2 j hj hv

private theorem fastSlotSet_valid_holds (P : PackedIrProg → VmState → Int16 → Reg → Prop)
    (p : PackedIrProg) (t : FastSlotTable) (vm : VmState) (k : Nat) (w : UInt32)
    (hk : k < 16) (hwv : fastSlotValid w = true) (hh : FastSlotHolds P p t vm)
    (hnew : P p vm (fastSlotOff w) (fastSlotReg w)) :
    FastSlotHolds P p (fastSlotSet t k w) vm := by
  have hsz : 68 ≤ t.size := hh.1.1
  have hwne : (w == 0) = false := beq_false_of_ne (fastSlotValid_ne_zero w hwv)
  have hmNe0 : ((baReadU32LE t 64 ||| fMaskBit32 k) == 0) = false := by
    apply beq_false_of_ne; intro h0
    have hbit := fMaskBit32_set_self (baReadU32LE t 64) k (by omega)
    rw [h0] at hbit; simp at hbit
  unfold fastSlotSet writableTable resetTable
  simp only [hk, hsz, decide_true, Bool.and_self, ↓reduceIte, hwne, Bool.false_eq_true, hmNe0]
  have hsz1 : 68 ≤ (baWriteU32LE t (4 * k) w).size := by rw [baWriteU32LE_size]; exact hsz
  have hsz2 : 68 ≤ (baWriteU32LE (baWriteU32LE t (4 * k) w) 64 (baReadU32LE t 64 ||| fMaskBit32 k)).size := by
    rw [baWriteU32LE_size]; exact hsz1
  have hmRd : baReadU32LE (baWriteU32LE (baWriteU32LE t (4 * k) w) 64 (baReadU32LE t 64 ||| fMaskBit32 k)) 64 =
      baReadU32LE t 64 ||| fMaskBit32 k := baReadU32LE_write_self _ 64 _ (by omega)
  refine ⟨⟨hsz2, fun j hj hv => ?_⟩, fun j hj hv => ?_⟩
  · rw [hmRd]
    by_cases he : j = k
    · subst he; exact fMaskBit32_set_self _ j (by omega)
    · rw [fMaskBit32_set_ne _ k j (by omega) (by omega) (Ne.symm he)]
      have hwj : fastSlotWord (baWriteU32LE (baWriteU32LE t (4 * k) w) 64 (baReadU32LE t 64 ||| fMaskBit32 k)) j = fastSlotWord t j := by
        unfold fastSlotWord; simp only [hj, ↓reduceIte]
        rw [baReadU32LE_write_disjoint _ 64 (4 * j) (baReadU32LE t 64 ||| fMaskBit32 k) (by omega),
            baReadU32LE_write_disjoint t (4 * k) (4 * j) w (by omega)]
      rw [hwj] at hv; exact hh.1.2 j hj hv
  · by_cases he : j = k
    · subst he
      have hwk : fastSlotWord (baWriteU32LE (baWriteU32LE t (4 * j) w) 64 (baReadU32LE t 64 ||| fMaskBit32 j)) j = w := by
        unfold fastSlotWord; simp only [hj, ↓reduceIte]
        rw [baReadU32LE_write_disjoint _ 64 (4 * j) (baReadU32LE t 64 ||| fMaskBit32 j) (by omega),
            baReadU32LE_write_self t (4 * j) w (by omega)]
      rw [hwk]; exact hnew
    · have hwj : fastSlotWord (baWriteU32LE (baWriteU32LE t (4 * k) w) 64 (baReadU32LE t 64 ||| fMaskBit32 k)) j = fastSlotWord t j := by
        unfold fastSlotWord; simp only [hj, ↓reduceIte]
        rw [baReadU32LE_write_disjoint _ 64 (4 * j) (baReadU32LE t 64 ||| fMaskBit32 k) (by omega),
            baReadU32LE_write_disjoint t (4 * k) (4 * j) w (by omega)]
      rw [hwj] at hv ⊢; exact hh.2 j hj hv

private def fastSlotKillRegLoop (dst : Reg) : Nat → Nat → FastSlotTable → FastSlotTable
  | 0, _, t => t
  | rem + 1, k, t =>
    let m := baReadU32LE t 64
    if (m >>> k.toUInt32) == 0 then t
    else
      let t1 :=
        if (m &&& fMaskBit32 k) != 0 then
          let w := baReadU32LE t (4 * k)
          if fastSlotValid w && fastSlotReg w == dst then fastSlotSet t k 0 else t
        else t
      fastSlotKillRegLoop dst rem (k + 1) t1

@[inline] private def fastSlotKillReg (t : FastSlotTable) (dst : Reg) : FastSlotTable :=
  if dst == 10 || t.size < 68 then emptyFastSlot
  else if baReadU32LE t 64 == 0 then t
  else fastSlotKillRegLoop dst 16 0 t

private theorem fastSlotKillRegLoop_sound (P : PackedIrProg → VmState → Int16 → Reg → Prop)
    (p : PackedIrProg) (vm : VmState) (dst : Reg) :
    ∀ rem k t, k + rem ≤ 16 →
      FastSlotHolds P p t vm →
      (∀ i < 16, i < k → fastSlotValid (fastSlotWord t i) = true → fastSlotReg (fastSlotWord t i) ≠ dst) →
      let t' := fastSlotKillRegLoop dst rem k t
      FastSlotHolds P p t' vm ∧
      (∀ i < 16, i < k + rem → fastSlotValid (fastSlotWord t' i) = true → fastSlotReg (fastSlotWord t' i) ≠ dst)
  | 0, _, _, _, hh, hprev => ⟨hh, hprev⟩
  | rem + 1, k, t, hkr, hh, hprev => by
    unfold fastSlotKillRegLoop; dsimp only
    have hkLt : k < 16 := by omega
    by_cases hsh : (baReadU32LE t 64 >>> k.toUInt32 == 0) = true
    · simp only [hsh, ↓reduceIte]
      have hz := beq_iff_eq.mp hsh
      refine ⟨hh, fun i hi hlt hv => ?_⟩
      by_cases hik : i < k
      · exact hprev i hi hik hv
      · have hbf := u32_shr_eq_zero_bit_false (baReadU32LE t 64) k i (by omega) (by omega) (by omega) hz
        have hbt := hh.1.2 i hi hv
        rw [hbf] at hbt; cases hbt
    · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
      let t1 :=
        if (baReadU32LE t 64 &&& fMaskBit32 k) != 0 then
          let w := baReadU32LE t (4 * k)
          if fastSlotValid w && fastSlotReg w == dst then fastSlotSet t k 0 else t
        else t
      have ht1Spec : FastSlotHolds P p t1 vm ∧
          (∀ i < 16, i < k + 1 → fastSlotValid (fastSlotWord t1 i) = true → fastSlotReg (fastSlotWord t1 i) ≠ dst) := by
        dsimp only [t1]
        by_cases hbit : ((baReadU32LE t 64 &&& fMaskBit32 k) != 0) = true
        · simp only [hbit, ↓reduceIte]
          by_cases hm : (fastSlotValid (baReadU32LE t (4 * k)) && fastSlotReg (baReadU32LE t (4 * k)) == dst) = true
          · simp only [hm, ↓reduceIte]
            obtain ⟨h1, h2, h3⟩ := fastSlotSet_zero_spec P p t vm k hkLt hh
            refine ⟨h1, fun i hi hlt hv => ?_⟩
            by_cases he : i = k
            · subst he; rw [h2] at hv; cases hv
            · have hweq := h3 i hi he hv; rw [hweq] at hv ⊢; exact hprev i hi (by omega) hv
          · simp only [hm, Bool.false_eq_true, ↓reduceIte]
            refine ⟨hh, fun i hi hlt hv => ?_⟩
            by_cases he : i = k
            · subst he
              have hwk : fastSlotWord t i = baReadU32LE t (4 * i) := by unfold fastSlotWord; simp [hi]
              rw [hwk] at hv ⊢
              exact fun heq => hm (by simp [hv, heq])
            · exact hprev i hi (by omega) hv
        · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hh, fun i hi hlt hv => ?_⟩
          by_cases he : i = k
          · subst he; have hbt := hh.1.2 i hi hv; rw [hbt] at hbit; exact absurd rfl hbit
          · exact hprev i hi (by omega) hv
      have ih := fastSlotKillRegLoop_sound P p vm dst rem (k + 1) t1 (by omega) ht1Spec.1 ht1Spec.2
      exact ⟨ih.1, fun i hi hlt hv => ih.2 i hi (by omega) hv⟩

private theorem fastSlotKillReg_spec (P : PackedIrProg → VmState → Int16 → Reg → Prop)
    (p : PackedIrProg) (t : FastSlotTable) (vm : VmState) (dst : Reg)
    (hh : FastSlotHolds P p t vm) :
    FastSlotHolds P p (fastSlotKillReg t dst) vm ∧
    (∀ i < 16, fastSlotValid (fastSlotWord (fastSlotKillReg t dst) i) = true →
      dst ≠ 10 ∧ fastSlotReg (fastSlotWord (fastSlotKillReg t dst) i) ≠ dst) := by
  unfold fastSlotKillReg
  by_cases h10 : (dst == 10 || t.size < 68) = true
  · simp only [h10, ↓reduceIte]
    exact ⟨fastSlotHolds_empty P p vm, fun i _ hv => by rw [fastSlotWord_empty] at hv; simp [fastSlotValid] at hv⟩
  · simp only [h10, Bool.false_eq_true, ↓reduceIte]
    have hne10 : dst ≠ 10 := fun h => h10 (by simp [h])
    by_cases hm0 : (baReadU32LE t 64 == 0) = true
    · simp only [hm0, ↓reduceIte]
      have hz := beq_iff_eq.mp hm0
      exact ⟨hh, fun i hi hv => by have hbt := hh.1.2 i hi hv; rw [hz] at hbt; simp at hbt⟩
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2⟩ := fastSlotKillRegLoop_sound P p vm dst 16 0 t (by omega) hh (fun _ _ h0 _ => by omega)
      exact ⟨h1, fun i hi hv => ⟨hne10, h2 i hi hi hv⟩⟩

private def fastSlotKillOverlapLoop (storeOff : Int16) (storeBytes : Int) :
    Nat → Nat → FastSlotTable → FastSlotTable
  | 0, _, t => t
  | rem + 1, k, t =>
    let m := baReadU32LE t 64
    if (m >>> k.toUInt32) == 0 then t
    else
      let t1 :=
        if (m &&& fMaskBit32 k) != 0 then
          let w := baReadU32LE t (4 * k)
          if fastSlotValid w then
            let off1 := (fastSlotOff w).toInt
            if off1 + 8 ≤ storeOff.toInt || storeOff.toInt + storeBytes ≤ off1 then t
            else fastSlotSet t k 0
          else t
        else t
      fastSlotKillOverlapLoop storeOff storeBytes rem (k + 1) t1

@[inline] private def fastSlotKillOverlap (t : FastSlotTable) (storeOff : Int16) (w : MemWidth) : FastSlotTable :=
  if t.size < 68 then emptyFastSlot
  else if baReadU32LE t 64 == 0 then t
  else fastSlotKillOverlapLoop storeOff (w.bytes.toNat : Int) 16 0 t

private theorem fastSlotKillOverlapLoop_sound (P : PackedIrProg → VmState → Int16 → Reg → Prop)
    (p : PackedIrProg) (vm : VmState) (storeOff : Int16) (storeBytes : Int) :
    ∀ rem k t, k + rem ≤ 16 →
      FastSlotHolds P p t vm →
      (∀ i < 16, i < k → fastSlotValid (fastSlotWord t i) = true →
        (fastSlotOff (fastSlotWord t i)).toInt + 8 ≤ storeOff.toInt ∨
        storeOff.toInt + storeBytes ≤ (fastSlotOff (fastSlotWord t i)).toInt) →
      let t' := fastSlotKillOverlapLoop storeOff storeBytes rem k t
      FastSlotHolds P p t' vm ∧
      (∀ i < 16, i < k + rem → fastSlotValid (fastSlotWord t' i) = true →
        (fastSlotOff (fastSlotWord t' i)).toInt + 8 ≤ storeOff.toInt ∨
        storeOff.toInt + storeBytes ≤ (fastSlotOff (fastSlotWord t' i)).toInt)
  | 0, _, _, _, hh, hprev => ⟨hh, hprev⟩
  | rem + 1, k, t, hkr, hh, hprev => by
    unfold fastSlotKillOverlapLoop; dsimp only
    have hkLt : k < 16 := by omega
    by_cases hsh : (baReadU32LE t 64 >>> k.toUInt32 == 0) = true
    · simp only [hsh, ↓reduceIte]
      have hz := beq_iff_eq.mp hsh
      refine ⟨hh, fun i hi hlt hv => ?_⟩
      by_cases hik : i < k
      · exact hprev i hi hik hv
      · have hbf := u32_shr_eq_zero_bit_false (baReadU32LE t 64) k i (by omega) (by omega) (by omega) hz
        have hbt := hh.1.2 i hi hv
        rw [hbf] at hbt; cases hbt
    · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
      let t1 :=
        if (baReadU32LE t 64 &&& fMaskBit32 k) != 0 then
          let w := baReadU32LE t (4 * k)
          if fastSlotValid w then
            let off1 := (fastSlotOff w).toInt
            if off1 + 8 ≤ storeOff.toInt || storeOff.toInt + storeBytes ≤ off1 then t
            else fastSlotSet t k 0
          else t
        else t
      have ht1Spec : FastSlotHolds P p t1 vm ∧
          (∀ i < 16, i < k + 1 → fastSlotValid (fastSlotWord t1 i) = true →
            (fastSlotOff (fastSlotWord t1 i)).toInt + 8 ≤ storeOff.toInt ∨
            storeOff.toInt + storeBytes ≤ (fastSlotOff (fastSlotWord t1 i)).toInt) := by
        dsimp only [t1]
        by_cases hbit : ((baReadU32LE t 64 &&& fMaskBit32 k) != 0) = true
        · simp only [hbit, ↓reduceIte]
          by_cases hvK : fastSlotValid (baReadU32LE t (4 * k)) = true
          · simp only [hvK, ↓reduceIte]
            by_cases hdisj : ((fastSlotOff (baReadU32LE t (4 * k))).toInt + 8 ≤ storeOff.toInt ||
                storeOff.toInt + storeBytes ≤ (fastSlotOff (baReadU32LE t (4 * k))).toInt) = true
            · simp only [hdisj, ↓reduceIte]
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hdisj
              refine ⟨hh, fun i hi hlt hv => ?_⟩
              by_cases he : i = k
              · subst he
                have hwk : fastSlotWord t i = baReadU32LE t (4 * i) := by unfold fastSlotWord; simp [hi]
                rw [hwk]; exact hdisj
              · exact hprev i hi (by omega) hv
            · simp only [hdisj, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨h1, h2, h3⟩ := fastSlotSet_zero_spec P p t vm k hkLt hh
              refine ⟨h1, fun i hi hlt hv => ?_⟩
              by_cases he : i = k
              · subst he; rw [h2] at hv; cases hv
              · have hweq := h3 i hi he hv; rw [hweq] at hv ⊢; exact hprev i hi (by omega) hv
          · have hvKF : fastSlotValid (baReadU32LE t (4 * k)) = false := Bool.eq_false_iff.mpr hvK
            simp only [hvKF, Bool.false_eq_true, ↓reduceIte]
            refine ⟨hh, fun i hi hlt hv => ?_⟩
            by_cases he : i = k
            · subst he
              have hwk : fastSlotWord t i = baReadU32LE t (4 * i) := by unfold fastSlotWord; simp [hi]
              rw [hwk] at hv; exact absurd hv hvK
            · exact hprev i hi (by omega) hv
        · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hh, fun i hi hlt hv => ?_⟩
          by_cases he : i = k
          · subst he; have hbt := hh.1.2 i hi hv; rw [hbt] at hbit; exact absurd rfl hbit
          · exact hprev i hi (by omega) hv
      have ih := fastSlotKillOverlapLoop_sound P p vm storeOff storeBytes rem (k + 1) t1 (by omega) ht1Spec.1 ht1Spec.2
      exact ⟨ih.1, fun i hi hlt hv => ih.2 i hi (by omega) hv⟩

private theorem fastSlotKillOverlap_spec (P : PackedIrProg → VmState → Int16 → Reg → Prop)
    (p : PackedIrProg) (t : FastSlotTable) (vm : VmState) (storeOff : Int16) (w : MemWidth)
    (hh : FastSlotHolds P p t vm) :
    FastSlotHolds P p (fastSlotKillOverlap t storeOff w) vm ∧
    (∀ i < 16, fastSlotValid (fastSlotWord (fastSlotKillOverlap t storeOff w) i) = true →
      (fastSlotOff (fastSlotWord (fastSlotKillOverlap t storeOff w) i)).toInt + 8 ≤ storeOff.toInt ∨
      storeOff.toInt + (w.bytes.toNat : Int) ≤ (fastSlotOff (fastSlotWord (fastSlotKillOverlap t storeOff w) i)).toInt) := by
  unfold fastSlotKillOverlap
  have hsz : ¬ (t.size < 68) := by have := hh.1.1; omega
  simp only [hsz, ↓reduceIte]
  by_cases hm0 : (baReadU32LE t 64 == 0) = true
  · simp only [hm0, ↓reduceIte]
    have hz := beq_iff_eq.mp hm0
    exact ⟨hh, fun i hi hv => by have hbt := hh.1.2 i hi hv; rw [hz] at hbt; simp at hbt⟩
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨h1, h2⟩ := fastSlotKillOverlapLoop_sound P p vm storeOff (w.bytes.toNat : Int) 16 0 t (by omega) hh
      (fun _ _ h0 _ => by omega)
    exact ⟨h1, fun i hi hv => h2 i hi hi hv⟩

private def fastSlotMeetLoop (t1 t2 : FastSlotTable) (mBoth : UInt32) :
    Nat → Nat → Bool → FastSlotTable → FastSlotTable
  | 0, _, _, acc => acc
  | rem + 1, k, hasAny, acc =>
    if (mBoth >>> k.toUInt32) == 0 then acc
    else if (mBoth &&& fMaskBit32 k) != 0 then
      let w1 := baReadU32LE t1 (4 * k)
      if fastSlotValid w1 && w1 == baReadU32LE t2 (4 * k) then
        let acc0 := if hasAny then acc else zeroByteArray 68
        let acc1 := fastSlotSet acc0 k w1
        fastSlotMeetLoop t1 t2 mBoth rem (k + 1) true acc1
      else
        fastSlotMeetLoop t1 t2 mBoth rem (k + 1) hasAny acc
    else
      fastSlotMeetLoop t1 t2 mBoth rem (k + 1) hasAny acc

@[inline] private def fastSlotMeet (t1 t2 : FastSlotTable) : FastSlotTable :=
  if t1.size < 68 || t2.size < 68 then emptyFastSlot
  else
    let mBoth := baReadU32LE t1 64 &&& baReadU32LE t2 64
    if mBoth == 0 then emptyFastSlot
    else fastSlotMeetLoop t1 t2 mBoth 16 0 false emptyFastSlot

private theorem fastSlotMeetLoop_left (P : PackedIrProg → VmState → Int16 → Reg → Prop)
    (p : PackedIrProg) (t1 t2 : FastSlotTable) (mBoth : UInt32) (vm : VmState)
    (h1 : FastSlotHolds P p t1 vm) :
    ∀ rem k hasAny acc, k + rem ≤ 16 → FastSlotHolds P p acc vm →
      FastSlotHolds P p (fastSlotMeetLoop t1 t2 mBoth rem k hasAny acc) vm
  | 0, _, _, _, _, hacc => hacc
  | rem + 1, k, hasAny, acc, hkr, hacc => by
    unfold fastSlotMeetLoop; dsimp only
    split
    · exact hacc
    · split
      · split
        · rename_i _ _ hm
          simp only [Bool.and_eq_true, beq_iff_eq] at hm
          apply fastSlotMeetLoop_left P p t1 t2 mBoth vm h1 rem (k + 1) true _ (by omega)
          have hacc0 : FastSlotHolds P p (if hasAny then acc else zeroByteArray 68) vm := by
            split
            · exact hacc
            · exact fastSlotHolds_empty P p vm
          have hkLt : k < 16 := by omega
          have hwk : fastSlotWord t1 k = baReadU32LE t1 (4 * k) := by unfold fastSlotWord; simp [hkLt]
          exact fastSlotSet_valid_holds P p _ vm k (baReadU32LE t1 (4 * k)) hkLt hm.1 hacc0
            (by rw [← hwk]; exact h1.2 k hkLt (by rw [hwk]; exact hm.1))
        · exact fastSlotMeetLoop_left P p t1 t2 mBoth vm h1 rem (k + 1) hasAny acc (by omega) hacc
      · exact fastSlotMeetLoop_left P p t1 t2 mBoth vm h1 rem (k + 1) hasAny acc (by omega) hacc

private theorem fastSlotMeetLoop_right (P : PackedIrProg → VmState → Int16 → Reg → Prop)
    (p : PackedIrProg) (t1 t2 : FastSlotTable) (mBoth : UInt32) (vm : VmState)
    (h2 : FastSlotHolds P p t2 vm) :
    ∀ rem k hasAny acc, k + rem ≤ 16 → FastSlotHolds P p acc vm →
      FastSlotHolds P p (fastSlotMeetLoop t1 t2 mBoth rem k hasAny acc) vm
  | 0, _, _, _, _, hacc => hacc
  | rem + 1, k, hasAny, acc, hkr, hacc => by
    unfold fastSlotMeetLoop; dsimp only
    split
    · exact hacc
    · split
      · split
        · rename_i _ _ hm
          simp only [Bool.and_eq_true, beq_iff_eq] at hm
          apply fastSlotMeetLoop_right P p t1 t2 mBoth vm h2 rem (k + 1) true _ (by omega)
          have hacc0 : FastSlotHolds P p (if hasAny then acc else zeroByteArray 68) vm := by
            split
            · exact hacc
            · exact fastSlotHolds_empty P p vm
          have hkLt : k < 16 := by omega
          have hwk : fastSlotWord t2 k = baReadU32LE t2 (4 * k) := by unfold fastSlotWord; simp [hkLt]
          exact fastSlotSet_valid_holds P p _ vm k (baReadU32LE t1 (4 * k)) hkLt hm.1 hacc0
            (by rw [hm.2, ← hwk]; exact h2.2 k hkLt (by rw [hwk, ← hm.2]; exact hm.1))
        · exact fastSlotMeetLoop_right P p t1 t2 mBoth vm h2 rem (k + 1) hasAny acc (by omega) hacc
      · exact fastSlotMeetLoop_right P p t1 t2 mBoth vm h2 rem (k + 1) hasAny acc (by omega) hacc

private theorem fastSlotMeet_left (P : PackedIrProg → VmState → Int16 → Reg → Prop)
    (p : PackedIrProg) (t1 t2 : FastSlotTable) (vm : VmState) (h1 : FastSlotHolds P p t1 vm) :
    FastSlotHolds P p (fastSlotMeet t1 t2) vm := by
  unfold fastSlotMeet; split
  · exact fastSlotHolds_empty P p vm
  · dsimp only; split
    · exact fastSlotHolds_empty P p vm
    · exact fastSlotMeetLoop_left P p t1 t2 _ vm h1 16 0 false emptyFastSlot (by omega) (fastSlotHolds_empty P p vm)

private theorem fastSlotMeet_right (P : PackedIrProg → VmState → Int16 → Reg → Prop)
    (p : PackedIrProg) (t1 t2 : FastSlotTable) (vm : VmState) (h2 : FastSlotHolds P p t2 vm) :
    FastSlotHolds P p (fastSlotMeet t1 t2) vm := by
  unfold fastSlotMeet; split
  · exact fastSlotHolds_empty P p vm
  · dsimp only; split
    · exact fastSlotHolds_empty P p vm
    · exact fastSlotMeetLoop_right P p t1 t2 _ vm h2 16 0 false emptyFastSlot (by omega) (fastSlotHolds_empty P p vm)

/-! ### 3.4 Pass 3: Active-Masked Frame Spill-Forwarding (`fastSpillForwardSpec`) -/

private def fastSpillPred (p : PackedIrProg) (vm : VmState) (off : Int16) (reg : Reg) : Prop :=
  vm.mem.loadWithCfg p.cfg .b8 (vm.getReg 10 + sextInt64 off.toInt) = some (vm.getReg reg)

private def fastSpillHolds (p : PackedIrProg) (t : FastSlotTable) (vm : VmState) : Prop :=
  FastSlotHolds fastSpillPred p t vm

private theorem fastSpillHolds_sameState (p : PackedIrProg) (t : FastSlotTable) (vm1 vm2 : VmState)
    (hregs : vm2.regs = vm1.regs) (hmem : vm2.mem = vm1.mem) (h : fastSpillHolds p t vm1) :
    fastSpillHolds p t vm2 := by
  refine ⟨h.1, fun i hi hv => ?_⟩
  unfold fastSpillPred VmState.getReg
  rw [hregs, hmem]; exact h.2 i hi hv

private theorem fastSpillHolds_setReg_kill (p : PackedIrProg) (t : FastSlotTable) (vm : VmState)
    (dst : Reg) (v : UInt64) (hh : fastSpillHolds p t vm) :
    fastSpillHolds p (fastSlotKillReg t dst) (vm.setReg dst v) := by
  obtain ⟨h1, h2⟩ := fastSlotKillReg_spec fastSpillPred p t vm dst hh
  refine ⟨h1.1, fun i hi hv => ?_⟩
  obtain ⟨hne10, hneR⟩ := h2 i hi hv
  unfold fastSpillPred
  rw [vmState_getReg_setReg_ne vm dst 10 v (Ne.symm hne10),
      vmState_getReg_setReg_ne vm dst _ v hneR]
  exact h1.2 i hi hv

@[inline] private def fastSpillRewriteOp (_ : PackedIrProg) (t : FastSlotTable) (op : IrOpView) : IrOpView :=
  if baReadU32LE t 64 == 0 then op
  else
    match op with
    | .ldx .b8 dst src off =>
      if src == 10 then
        let r := fastSlotLookup t off
        if r.toNat < 11 then .alu64Reg .mov dst r else op
      else op
    | .fastFrameLoad .b8 dst off =>
      let r := fastSlotLookup t off
      if r.toNat < 11 then .alu64Reg .mov dst r else op
    | _ => op

@[inline] private def fastSpillTransferOp (_ : PackedIrProg) (t : FastSlotTable) (op : IrOpView) : FastSlotTable :=
  match op with
  | .stx w dst src off =>
    if dst == 10 then
      let t1 := fastSlotKillOverlap t off w
      if w == .b8 && src.toNat < 11 then fastSlotSet t1 (fastSlotIdx off) (fastSlotPack src off) else t1
    else emptyFastSlot
  | .fastFrameStoreReg w src off =>
    let t1 := fastSlotKillOverlap t off w
    if w == .b8 && src.toNat < 11 then fastSlotSet t1 (fastSlotIdx off) (fastSlotPack src off) else t1
  | .stImm w dst off _ =>
    if dst == 10 then fastSlotKillOverlap t off w else emptyFastSlot
  | .fastFrameStoreImm w off _ =>
    fastSlotKillOverlap t off w
  | .ldx w dst src off =>
    let t1 := fastSlotKillReg t dst
    if src == 10 && w == .b8 && dst.toNat < 10 then fastSlotSet t1 (fastSlotIdx off) (fastSlotPack dst off) else t1
  | .fastFrameLoad w dst off =>
    let t1 := fastSlotKillReg t dst
    if w == .b8 && dst.toNat < 10 then fastSlotSet t1 (fastSlotIdx off) (fastSlotPack dst off) else t1
  | .fastWinLoad _ _ dst _ _ _
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .lddw dst _ =>
    fastSlotKillReg t dst
  | .nop _ | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .checkedWindow _ _ _ _ _ => t
  | .fusedCmpBranch _ _ aop _ dst _ _ _ _ => if fusedWritesDst aop then fastSlotKillReg t dst else t
  | _ => emptyFastSlot

private theorem fastSpillRewriteOp_step (p' p : PackedIrProg) (sys : SyscallHandler)
    (t : FastSlotTable) (op : IrOpView) (st : PackedIrState)
    (hhdr : ProgHeaderEq p' p)
    (hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty))
    (hmprot : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, op = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
      p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3))
    (_ : RegsWf st.vm) (_ : ¬ st.vm.cu ≤ 0) (hholds : fastSpillHolds p t st.vm) :
    stepOpView p' sys (fastSpillRewriteOp p t op) st false = stepOpView p sys op st false := by
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  unfold fastSpillRewriteOp
  split
  · exact stepOpView_congr_prog p' p sys op st false hhdr hemp hmprot
  · cases op with
    | ldx w dst src off =>
      cases w with
      | b8 =>
        dsimp only
        by_cases hs10 : (src == 10) = true
        · simp only [hs10, ↓reduceIte]
          have h10 : src = 10 := beq_iff_eq.mp hs10; subst h10
          by_cases hit : (fastSlotLookup t off).toNat < 11
          · simp only [hit, ↓reduceIte]
            have hld := fastSlotLookup_spec hholds off hit
            unfold fastSpillPred at hld
            simp only [stepOpView, evalAlu64, IrOpView.slotSpan, Bool.false_and, hgr, hld]
          · simp only [hit, ↓reduceIte]
            exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
        · simp only [hs10, Bool.false_eq_true, ↓reduceIte]
          exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
      | _ =>
        exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    | fastFrameLoad w dst off =>
      cases w with
      | b8 =>
        dsimp only
        by_cases hit : (fastSlotLookup t off).toNat < 11
        · simp only [hit, ↓reduceIte]
          have hld := fastSlotLookup_spec hholds off hit
          unfold fastSpillPred at hld
          simp only [stepOpView, evalAlu64, IrOpView.slotSpan, Bool.false_and, hgr, hld]
        · simp only [hit, ↓reduceIte]
          exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
      | _ =>
        exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    | _ =>
      exact stepOpView_congr_prog p' p sys _ st false hhdr hemp hmprot

private theorem fastSpillTransferOp_sound (p : PackedIrProg) (sys : SyscallHandler)
    (t : FastSlotTable) (op : IrOpView) (st st' : PackedIrState)
    (hwf : RegsWf st.vm) (_ : ¬ st.vm.cu ≤ 0) (hholds : fastSpillHolds p t st.vm)
    (hni : ∀ tgt, op ≠ .callImm tgt) (hns : ∀ h, op ≠ .callSyscall h)
    (hnr : ∀ r, op ≠ .callReg r) (hnx : op ≠ .exit) :
    (stepOpView p sys op st false = .cont st' → fastSpillHolds p (fastSpillTransferOp p t op) st'.vm) ∧
    (∀ e sv, stepOpView p sys op st false = .contSpan e st' sv → fastSpillHolds p (fastSpillTransferOp p t op) st'.vm) := by
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  have hstoreR10 : ∀ (w : MemWidth) (off : Int16) (val : UInt64) (mem' : GuestMem),
      st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) val = some mem' →
      fastSpillHolds p (fastSlotKillOverlap t off w) { st.vm with mem := mem' } := by
    intro w off val mem' hst
    obtain ⟨hk1, hk2⟩ := fastSlotKillOverlap_spec fastSpillPred p t st.vm off w hholds
    refine ⟨hk1.1, fun i hi hv => ?_⟩
    exact guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 p.cfg st.vm.mem mem' (st.vm.getReg 10)
      (fastSlotOff (fastSlotWord (fastSlotKillOverlap t off w) i)) off w val _
      (hk1.2 i hi hv) hst (hk2 i hi hv)
  cases op with
  | empty => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | callImm tgt => exact absurd rfl (hni tgt)
  | callSyscall h => exact absurd rfl (hns h)
  | callReg r => exact absurd rfl (hnr r)
  | exit => exact absurd rfl hnx
  | macroOp _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨fun _ => fastSlotHolds_empty fastSpillPred p _, fun _ _ _ => fastSlotHolds_empty fastSpillPred p _⟩
  | frameBump _ =>
    exact ⟨fun _ => fastSlotHolds_empty fastSpillPred p _, fun _ _ _ => fastSlotHolds_empty fastSpillPred p _⟩
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    exact ⟨fun _ => fastSlotHolds_empty fastSpillPred p _, fun _ _ _ => fastSlotHolds_empty fastSpillPred p _⟩
  | stx w dst src off =>
    simp only [stepOpView, fastSpillTransferOp, hgr]
    by_cases hd10 : (dst == 10) = true
    · simp only [hd10, ↓reduceIte]
      have h10 : dst = 10 := beq_iff_eq.mp hd10; subst h10
      cases hst : st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg src) with
      | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      | some mem' =>
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        have hbase := hstoreR10 w off (st.vm.getReg src) mem' hst
        by_cases hc : (w == .b8 && src.toNat < 11) = true
        · simp only [hc, ↓reduceIte]
          cases w with
          | b8 =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨_, hsrcLt⟩ := hc
            obtain ⟨hvp, hrp, hop⟩ := fastSlotPack_unpack src hsrcLt off
            have hset := fastSlotSet_valid_holds fastSpillPred p _ { st.vm with mem := mem' }
              (fastSlotIdx off) (fastSlotPack src off) (Nat.mod_lt _ (by decide)) hvp hbase (by
                unfold fastSpillPred; rw [hrp, hop]
                exact guestMem_loadWithCfg_storeWithCfg_b8_self p.cfg st.vm.mem mem' _ _ hst)
            exact fastSpillHolds_sameState p _ _ _ rfl rfl hset
          | _ => cases hc
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact fastSpillHolds_sameState p _ _ _ rfl rfl hbase
    · simp only [hd10, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun _ => fastSlotHolds_empty fastSpillPred p _, fun _ _ _ => fastSlotHolds_empty fastSpillPred p _⟩
  | fastFrameStoreReg w src off =>
    simp only [stepOpView, fastSpillTransferOp, hgr]
    cases hst : st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg src) with
    | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | some mem' =>
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      have hbase := hstoreR10 w off (st.vm.getReg src) mem' hst
      by_cases hc : (w == .b8 && src.toNat < 11) = true
      · simp only [hc, ↓reduceIte]
        cases w with
        | b8 =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨_, hsrcLt⟩ := hc
          obtain ⟨hvp, hrp, hop⟩ := fastSlotPack_unpack src hsrcLt off
          have hset := fastSlotSet_valid_holds fastSpillPred p _ { st.vm with mem := mem' }
            (fastSlotIdx off) (fastSlotPack src off) (Nat.mod_lt _ (by decide)) hvp hbase (by
              unfold fastSpillPred; rw [hrp, hop]
              exact guestMem_loadWithCfg_storeWithCfg_b8_self p.cfg st.vm.mem mem' _ _ hst)
          exact fastSpillHolds_sameState p _ _ _ rfl rfl hset
        | _ => cases hc
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact fastSpillHolds_sameState p _ _ _ rfl rfl hbase
  | stImm w dst off imm =>
    simp only [stepOpView, fastSpillTransferOp, hgr]
    by_cases hd10 : (dst == 10) = true
    · simp only [hd10, ↓reduceIte]
      have h10 : dst = 10 := beq_iff_eq.mp hd10; subst h10
      cases hst : st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) with
      | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      | some mem' =>
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact fastSpillHolds_sameState p _ _ _ rfl rfl (hstoreR10 w off (sext32To64 imm) mem' hst)
    · simp only [hd10, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun _ => fastSlotHolds_empty fastSpillPred p _, fun _ _ _ => fastSlotHolds_empty fastSpillPred p _⟩
  | fastFrameStoreImm w off imm =>
    simp only [stepOpView, fastSpillTransferOp, hgr]
    cases hst : st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) with
    | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | some mem' =>
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact fastSpillHolds_sameState p _ _ _ rfl rfl (hstoreR10 w off (sext32To64 imm) mem' hst)
  | ldx w dst src off =>
    simp only [stepOpView, fastSpillTransferOp, hgr]
    cases hld : st.vm.mem.loadWithCfg p.cfg w (st.vm.getReg src + sextInt64 off.toInt) with
    | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | some v =>
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      have hbase := fastSpillHolds_setReg_kill p t st.vm dst v hholds
      by_cases hc : (src == 10 && w == .b8 && dst.toNat < 10) = true
      · simp only [hc, ↓reduceIte]
        cases w with
        | b8 =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨⟨hs10, _⟩, hdstLt⟩ := hc; subst hs10
          obtain ⟨hvp, hrp, hop⟩ := fastSlotPack_unpack dst (by omega) off
          have hne10 : dst ≠ 10 := fun h => by subst h; exact absurd hdstLt (by decide)
          have hset := fastSlotSet_valid_holds fastSpillPred p _ (st.vm.setReg dst v)
            (fastSlotIdx off) (fastSlotPack dst off) (Nat.mod_lt _ (by decide)) hvp hbase (by
              unfold fastSpillPred; rw [hrp, hop,
                vmState_getReg_setReg_ne st.vm dst 10 v (Ne.symm hne10),
                vmState_getReg_setReg_self st.vm dst v (show dst.toNat < st.vm.regs.size by unfold RegsWf at hwf; omega)]
              exact hld)
          exact fastSpillHolds_sameState p _ _ _ rfl rfl hset
        | _ => exact absurd ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hc).1).2 (by decide)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact fastSpillHolds_sameState p _ _ _ rfl rfl hbase
  | fastFrameLoad w dst off =>
    simp only [stepOpView, fastSpillTransferOp, hgr]
    cases hld : st.vm.mem.loadWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) with
    | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | some v =>
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      have hbase := fastSpillHolds_setReg_kill p t st.vm dst v hholds
      by_cases hc : (w == .b8 && dst.toNat < 10) = true
      · simp only [hc, ↓reduceIte]
        cases w with
        | b8 =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨_, hdstLt⟩ := hc
          obtain ⟨hvp, hrp, hop⟩ := fastSlotPack_unpack dst (by omega) off
          have hne10 : dst ≠ 10 := fun h => by subst h; exact absurd hdstLt (by decide)
          have hset := fastSlotSet_valid_holds fastSpillPred p _ (st.vm.setReg dst v)
            (fastSlotIdx off) (fastSlotPack dst off) (Nat.mod_lt _ (by decide)) hvp hbase (by
              unfold fastSpillPred; rw [hrp, hop,
                vmState_getReg_setReg_ne st.vm dst 10 v (Ne.symm hne10),
                vmState_getReg_setReg_self st.vm dst v (show dst.toNat < st.vm.regs.size by unfold RegsWf at hwf; omega)]
              exact hld)
          exact fastSpillHolds_sameState p _ _ _ rfl rfl hset
        | _ => cases hc
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact fastSpillHolds_sameState p _ _ _ rfl rfl hbase
  | alu64Imm _ dst _ | alu64Reg _ dst _ | alu32Imm _ dst _ | alu32Reg _ dst _
  | fastWinLoad _ _ dst _ _ _ =>
    simp only [stepOpView, fastSpillTransferOp]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact fastSpillHolds_sameState p _ _ _ rfl rfl (fastSpillHolds_setReg_kill p t st.vm dst _ hholds)
  | endian _ dst | lddw dst _ =>
    simp only [stepOpView, fastSpillTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact fastSpillHolds_sameState p _ _ _ rfl rfl (fastSpillHolds_setReg_kill p t st.vm dst _ hholds)
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView, fastSpillTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact fastSpillHolds_sameState p t st.vm _ rfl rfl hholds
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView, fastSpillTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    unfold PackedIrState.setWin; split <;> exact fastSpillHolds_sameState p t st.vm _ rfl rfl hholds
  | nop _ =>
    simp only [stepOpView, stepMacroFixed, fastSpillTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; exact fastSpillHolds_sameState p t st.vm _ rfl rfl hholds
      cases h
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h; exact fastSpillHolds_sameState p t st.vm _ rfl rfl hholds
  | fusedCmpBranch _ _ aop _ dst _ _ _ _ =>
    simp only [stepOpView, fastSpillTransferOp]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h
    cases fusedWritesDst aop
    · exact fastSpillHolds_sameState p t st.vm _ rfl rfl hholds
    · exact fastSpillHolds_sameState p _ (st.vm.setReg dst _) _ rfl rfl
        (fastSpillHolds_setReg_kill p t st.vm dst _ hholds)

/-- **Header-Invariant Transducer 3 (`fastSpillForwardSpec`):** Active-masked 68-byte spill forwarding. -/
def fastSpillForwardSpec : HeaderRpoSpec where
  name          := "fastSpillForward"
  State         := FastSlotTable
  empty         := emptyFastSlot
  holds         := fastSpillHolds
  holds_empty   := fastSlotHolds_empty fastSpillPred
  holds_hdr     := fun hhdr h => by
    refine ⟨h.1, fun i hi hv => ?_⟩
    unfold fastSpillPred; rw [hhdr.cfg_eq]; exact h.2 i hi hv
  meet          := fastSlotMeet
  meet_left     := fastSlotMeet_left fastSpillPred
  meet_right    := fastSlotMeet_right fastSpillPred
  rewriteOp     := fastSpillRewriteOp
  rewrite_hdr   := fun _ _ _ => rfl
  rewrite_wf    := fun _ t op hne => by
    unfold fastSpillRewriteOp at hne ⊢
    by_cases hm : (baReadU32LE t 64 == 0) = true
    · simp only [hm, ↓reduceIte] at hne; exact absurd rfl hne
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      cases op with
      | ldx w dst src off =>
        cases w with
        | b8 =>
          dsimp only at hne ⊢
          by_cases hs : (src == 10) = true
          · simp only [hs, ↓reduceIte] at hne ⊢
            by_cases hit : (fastSlotLookup t off).toNat < 11
            · simp only [hit, ↓reduceIte]; trivial
            · simp only [hit, ↓reduceIte] at hne; exact absurd rfl hne
          · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hne; exact absurd rfl hne
        | _ => exact absurd rfl hne
      | fastFrameLoad w dst off =>
        cases w with
        | b8 =>
          dsimp only at hne ⊢
          by_cases hit : (fastSlotLookup t off).toNat < 11
          · simp only [hit, ↓reduceIte]; trivial
          · simp only [hit, ↓reduceIte] at hne; exact absurd rfl hne
        | _ => exact absurd rfl hne
      | _ => exact absurd rfl hne
  rewrite_emp   := fun _ t op => by
    unfold fastSpillRewriteOp; split
    · rfl
    · cases op with
      | ldx w _ _ _ => cases w <;> dsimp only <;> (repeat split) <;> rfl
      | fastFrameLoad w _ _ => cases w <;> dsimp only <;> (repeat split) <;> rfl
      | _ => rfl
  rewrite_calls := fun _ t op => by
    unfold fastSpillRewriteOp; split
    · exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun _ _ _ _ _ _ _ _ _ _ h => h⟩
    · cases op with
      | ldx w _ _ _ =>
        cases w <;> dsimp only <;> (repeat split) <;>
          exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h), fun _ _ _ _ _ _ _ _ _ _ h => (by cases h)⟩
      | fastFrameLoad w _ _ =>
        cases w <;> dsimp only <;> (repeat split) <;>
          exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h), fun _ _ _ _ _ _ _ _ _ _ h => (by cases h)⟩
      | _ =>
        exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun _ _ _ _ _ _ _ _ _ _ h => h⟩
  rewrite_flow  := fun _ t op q dst h => by
    unfold fastSpillRewriteOp at h; split at h
    · exact h
    · cases op with
      | ldx w _ _ _ => cases w <;> dsimp only at h <;> (repeat split at h) <;> exact h
      | fastFrameLoad w _ _ => cases w <;> dsimp only at h <;> (repeat split at h) <;> exact h
      | _ => exact h
  rewrite_step  := fastSpillRewriteOp_step
  transferOp    := fastSpillTransferOp
  transfer_hdr  := fun _ _ _ => rfl
  transfer_sound := fastSpillTransferOp_sound
  stepOp        := fun p t op => (fastSpillRewriteOp p t op, fastSpillTransferOp p t op)
  stepOp_eq     := fun _ _ _ => rfl

/-! ### 3.5 Pass 4: Active-Masked Cross-Block Redundant Frame-Store Elimination (`fastRedStoreElimSpec`) -/

private def fastStorePred (p : PackedIrProg) (vm : VmState) (off : Int16) (reg : Reg) : Prop :=
  vm.mem.storeWithCfg p.cfg .b8 (vm.getReg 10 + sextInt64 off.toInt) (vm.getReg reg) = some vm.mem

private def fastStoreHolds (p : PackedIrProg) (t : FastSlotTable) (vm : VmState) : Prop :=
  FastSlotHolds fastStorePred p t vm

private theorem fastStoreHolds_sameState (p : PackedIrProg) (t : FastSlotTable) (vm1 vm2 : VmState)
    (hregs : vm2.regs = vm1.regs) (hmem : vm2.mem = vm1.mem) (h : fastStoreHolds p t vm1) :
    fastStoreHolds p t vm2 := by
  refine ⟨h.1, fun i hi hv => ?_⟩
  unfold fastStorePred VmState.getReg
  rw [hregs, hmem]; exact h.2 i hi hv

private theorem fastStoreHolds_setReg_kill (p : PackedIrProg) (t : FastSlotTable) (vm : VmState)
    (dst : Reg) (v : UInt64) (hh : fastStoreHolds p t vm) :
    fastStoreHolds p (fastSlotKillReg t dst) (vm.setReg dst v) := by
  obtain ⟨h1, h2⟩ := fastSlotKillReg_spec fastStorePred p t vm dst hh
  refine ⟨h1.1, fun i hi hv => ?_⟩
  obtain ⟨hne10, hneR⟩ := h2 i hi hv
  unfold fastStorePred
  rw [vmState_getReg_setReg_ne vm dst 10 v (Ne.symm hne10),
      vmState_getReg_setReg_ne vm dst _ v hneR]
  exact h1.2 i hi hv

@[inline] private def fastRedStoreRewriteOp (_ : PackedIrProg) (t : FastSlotTable) (op : IrOpView) : IrOpView :=
  if baReadU32LE t 64 == 0 then op
  else
    match op with
    | .stx .b8 dst src off =>
      if dst == 10 && src.toNat < 11 && fastSlotLookup t off == src then .nop 1 else op
    | .fastFrameStoreReg .b8 src off =>
      if src.toNat < 11 && fastSlotLookup t off == src then .nop 1 else op
    | _ => op

@[inline] private def fastRedStoreTransferOp (_ : PackedIrProg) (t : FastSlotTable) (op : IrOpView) : FastSlotTable :=
  match op with
  | .stx w dst src off =>
    if dst == 10 then
      let t1 := fastSlotKillOverlap t off w
      if w == .b8 && src.toNat < 11 then fastSlotSet t1 (fastSlotIdx off) (fastSlotPack src off) else t1
    else emptyFastSlot
  | .fastFrameStoreReg w src off =>
    let t1 := fastSlotKillOverlap t off w
    if w == .b8 && src.toNat < 11 then fastSlotSet t1 (fastSlotIdx off) (fastSlotPack src off) else t1
  | .stImm w dst off _ =>
    if dst == 10 then fastSlotKillOverlap t off w else emptyFastSlot
  | .fastFrameStoreImm w off _ =>
    fastSlotKillOverlap t off w
  | .ldx _ dst _ _ | .fastFrameLoad _ dst _ | .fastWinLoad _ _ dst _ _ _
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .lddw dst _ =>
    fastSlotKillReg t dst
  | .nop _ | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .checkedWindow _ _ _ _ _ => t
  | .fusedCmpBranch _ _ aop _ dst _ _ _ _ => if fusedWritesDst aop then fastSlotKillReg t dst else t
  | _ => emptyFastSlot

private theorem stepOpView_nop1_of_pos_cu (p' : PackedIrProg) (sys : SyscallHandler)
    (st : PackedIrState) (hcu : ¬ st.vm.cu ≤ 0) :
    stepOpView p' sys (.nop 1) st false =
      .cont { st with vm := { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 }, coldMidBlock := false } := by
  have hge1 : ¬ (st.vm.cu.toInt < ((1 : Nat) : Int)) := by
    have hgt : ¬ st.vm.cu.toInt ≤ 0 := fun h => hcu (Int64.le_iff_toInt_le.mpr h)
    omega
  have h1 : Int64.ofInt (1 : Nat) = (1 : Int64) := rfl
  have hmax1 : Nat.max 1 (1 : UInt8).toNat = 1 := rfl
  have hmax11 : Nat.max 1 1 = 1 := rfl
  unfold stepOpView stepMacroFixed stepMacroCond
  simp only [IrOpView.slotSpan, Bool.false_and, hmax1, hmax11, hge1, ↓reduceIte, Nat.le_refl, h1]

private theorem fastRedStoreRewriteOp_step (p' p : PackedIrProg) (sys : SyscallHandler)
    (t : FastSlotTable) (op : IrOpView) (st : PackedIrState)
    (hhdr : ProgHeaderEq p' p)
    (hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty))
    (hmprot : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, op = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
      p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3))
    (_ : RegsWf st.vm) (hcu : ¬ st.vm.cu ≤ 0) (hholds : fastStoreHolds p t st.vm) :
    stepOpView p' sys (fastRedStoreRewriteOp p t op) st false = stepOpView p sys op st false := by
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  unfold fastRedStoreRewriteOp
  split
  · exact stepOpView_congr_prog p' p sys op st false hhdr hemp hmprot
  · cases op with
    | stx w dst src off =>
      cases w with
      | b8 =>
        dsimp only
        by_cases hit : (dst == 10 && src.toNat < 11 && fastSlotLookup t off == src) = true
        · simp only [hit, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit
          obtain ⟨⟨hd10, hsrcLt⟩, hlk⟩ := hit; subst hd10
          have hst := fastSlotLookup_spec hholds off (by rw [hlk]; exact hsrcLt)
          rw [hlk] at hst; unfold fastStorePred at hst
          rw [stepOpView_nop1_of_pos_cu p' sys st hcu]
          simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hgr, hst]
        · simp only [hit, Bool.false_eq_true, ↓reduceIte]
          exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
      | _ =>
        exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    | fastFrameStoreReg w src off =>
      cases w with
      | b8 =>
        dsimp only
        by_cases hit : (src.toNat < 11 && fastSlotLookup t off == src) = true
        · simp only [hit, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit
          have hst := fastSlotLookup_spec hholds off (by rw [hit.2]; exact hit.1)
          rw [hit.2] at hst; unfold fastStorePred at hst
          rw [stepOpView_nop1_of_pos_cu p' sys st hcu]
          simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hgr, hst]
        · simp only [hit, Bool.false_eq_true, ↓reduceIte]
          exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
      | _ =>
        exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    | _ =>
      exact stepOpView_congr_prog p' p sys _ st false hhdr hemp hmprot

private theorem fastRedStoreTransferOp_sound (p : PackedIrProg) (sys : SyscallHandler)
    (t : FastSlotTable) (op : IrOpView) (st st' : PackedIrState)
    (_ : RegsWf st.vm) (_ : ¬ st.vm.cu ≤ 0) (hholds : fastStoreHolds p t st.vm)
    (hni : ∀ tgt, op ≠ .callImm tgt) (hns : ∀ h, op ≠ .callSyscall h)
    (hnr : ∀ r, op ≠ .callReg r) (hnx : op ≠ .exit) :
    (stepOpView p sys op st false = .cont st' → fastStoreHolds p (fastRedStoreTransferOp p t op) st'.vm) ∧
    (∀ e sv, stepOpView p sys op st false = .contSpan e st' sv → fastStoreHolds p (fastRedStoreTransferOp p t op) st'.vm) := by
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  have hstoreR10 : ∀ (w : MemWidth) (off : Int16) (val : UInt64) (mem' : GuestMem),
      st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) val = some mem' →
      fastStoreHolds p (fastSlotKillOverlap t off w) { st.vm with mem := mem' } := by
    intro w off val mem' hst
    obtain ⟨hk1, hk2⟩ := fastSlotKillOverlap_spec fastStorePred p t st.vm off w hholds
    refine ⟨hk1.1, fun i hi hv => ?_⟩
    exact guestMem_storeWithCfg_b8_disjoint_r10 p.cfg (st.vm.getReg 10)
      (fastSlotOff (fastSlotWord (fastSlotKillOverlap t off w) i)) off w val _
      (hk1.2 i hi hv) hst (hk2 i hi hv)
  cases op with
  | empty => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | callImm tgt => exact absurd rfl (hni tgt)
  | callSyscall h => exact absurd rfl (hns h)
  | callReg r => exact absurd rfl (hnr r)
  | exit => exact absurd rfl hnx
  | macroOp _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨fun _ => fastSlotHolds_empty fastStorePred p _, fun _ _ _ => fastSlotHolds_empty fastStorePred p _⟩
  | frameBump _ =>
    exact ⟨fun _ => fastSlotHolds_empty fastStorePred p _, fun _ _ _ => fastSlotHolds_empty fastStorePred p _⟩
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    exact ⟨fun _ => fastSlotHolds_empty fastStorePred p _, fun _ _ _ => fastSlotHolds_empty fastStorePred p _⟩
  | stx w dst src off =>
    simp only [stepOpView, fastRedStoreTransferOp, hgr]
    by_cases hd10 : (dst == 10) = true
    · simp only [hd10, ↓reduceIte]
      have h10 : dst = 10 := beq_iff_eq.mp hd10; subst h10
      cases hst : st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg src) with
      | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      | some mem' =>
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        have hbase := hstoreR10 w off (st.vm.getReg src) mem' hst
        by_cases hc : (w == .b8 && src.toNat < 11) = true
        · simp only [hc, ↓reduceIte]
          cases w with
          | b8 =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨_, hsrcLt⟩ := hc
            obtain ⟨hvp, hrp, hop⟩ := fastSlotPack_unpack src hsrcLt off
            have hset := fastSlotSet_valid_holds fastStorePred p _ { st.vm with mem := mem' }
              (fastSlotIdx off) (fastSlotPack src off) (Nat.mod_lt _ (by decide)) hvp hbase (by
                unfold fastStorePred; rw [hrp, hop]
                exact guestMem_storeWithCfg_b8_idempotent p.cfg _ _ hst)
            exact fastStoreHolds_sameState p _ _ _ rfl rfl hset
          | _ => cases hc
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact fastStoreHolds_sameState p _ _ _ rfl rfl hbase
    · simp only [hd10, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun _ => fastSlotHolds_empty fastStorePred p _, fun _ _ _ => fastSlotHolds_empty fastStorePred p _⟩
  | fastFrameStoreReg w src off =>
    simp only [stepOpView, fastRedStoreTransferOp, hgr]
    cases hst : st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg src) with
    | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | some mem' =>
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      have hbase := hstoreR10 w off (st.vm.getReg src) mem' hst
      by_cases hc : (w == .b8 && src.toNat < 11) = true
      · simp only [hc, ↓reduceIte]
        cases w with
        | b8 =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨_, hsrcLt⟩ := hc
          obtain ⟨hvp, hrp, hop⟩ := fastSlotPack_unpack src hsrcLt off
          have hset := fastSlotSet_valid_holds fastStorePred p _ { st.vm with mem := mem' }
            (fastSlotIdx off) (fastSlotPack src off) (Nat.mod_lt _ (by decide)) hvp hbase (by
              unfold fastStorePred; rw [hrp, hop]
              exact guestMem_storeWithCfg_b8_idempotent p.cfg _ _ hst)
          exact fastStoreHolds_sameState p _ _ _ rfl rfl hset
        | _ => cases hc
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact fastStoreHolds_sameState p _ _ _ rfl rfl hbase
  | stImm w dst off imm =>
    simp only [stepOpView, fastRedStoreTransferOp, hgr]
    by_cases hd10 : (dst == 10) = true
    · simp only [hd10, ↓reduceIte]
      have h10 : dst = 10 := beq_iff_eq.mp hd10; subst h10
      cases hst : st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) with
      | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      | some mem' =>
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact fastStoreHolds_sameState p _ _ _ rfl rfl (hstoreR10 w off (sext32To64 imm) mem' hst)
    · simp only [hd10, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun _ => fastSlotHolds_empty fastStorePred p _, fun _ _ _ => fastSlotHolds_empty fastStorePred p _⟩
  | fastFrameStoreImm w off imm =>
    simp only [stepOpView, fastRedStoreTransferOp, hgr]
    cases hst : st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) with
    | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | some mem' =>
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact fastStoreHolds_sameState p _ _ _ rfl rfl (hstoreR10 w off (sext32To64 imm) mem' hst)
  | ldx _ dst _ _ | fastFrameLoad _ dst _ | fastWinLoad _ _ dst _ _ _
  | alu64Imm _ dst _ | alu64Reg _ dst _ | alu32Imm _ dst _ | alu32Reg _ dst _ =>
    simp only [stepOpView, fastRedStoreTransferOp]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact fastStoreHolds_sameState p _ _ _ rfl rfl (fastStoreHolds_setReg_kill p t st.vm dst _ hholds)
  | endian _ dst | lddw dst _ =>
    simp only [stepOpView, fastRedStoreTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact fastStoreHolds_sameState p _ _ _ rfl rfl (fastStoreHolds_setReg_kill p t st.vm dst _ hholds)
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView, fastRedStoreTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact fastStoreHolds_sameState p t st.vm _ rfl rfl hholds
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView, fastRedStoreTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    unfold PackedIrState.setWin; split <;> exact fastStoreHolds_sameState p t st.vm _ rfl rfl hholds
  | nop _ =>
    simp only [stepOpView, stepMacroFixed, fastRedStoreTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; exact fastStoreHolds_sameState p t st.vm _ rfl rfl hholds
      cases h
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h; exact fastStoreHolds_sameState p t st.vm _ rfl rfl hholds
  | fusedCmpBranch _ _ aop _ dst _ _ _ _ =>
    simp only [stepOpView, fastRedStoreTransferOp]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h
    cases fusedWritesDst aop
    · exact fastStoreHolds_sameState p t st.vm _ rfl rfl hholds
    · exact fastStoreHolds_sameState p _ (st.vm.setReg dst _) _ rfl rfl
        (fastStoreHolds_setReg_kill p t st.vm dst _ hholds)

/-- **Header-Invariant Transducer 4 (`fastRedStoreElimSpec`):** Cross-block active-masked
    writable frame-store elimination (`stx .b8 [r10+off], src` / `fastFrameStoreReg .b8 src off` → `.nop 1`). -/
def fastRedStoreElimSpec : HeaderRpoSpec where
  name          := "fastRedStoreElim"
  State         := FastSlotTable
  empty         := emptyFastSlot
  holds         := fastStoreHolds
  holds_empty   := fastSlotHolds_empty fastStorePred
  holds_hdr     := fun hhdr h => by
    refine ⟨h.1, fun i hi hv => ?_⟩
    unfold fastStorePred; rw [hhdr.cfg_eq]; exact h.2 i hi hv
  meet          := fastSlotMeet
  meet_left     := fastSlotMeet_left fastStorePred
  meet_right    := fastSlotMeet_right fastStorePred
  rewriteOp     := fastRedStoreRewriteOp
  rewrite_hdr   := fun _ _ _ => rfl
  rewrite_wf    := fun _ t op hne => by
    unfold fastRedStoreRewriteOp at hne ⊢
    by_cases hm : (baReadU32LE t 64 == 0) = true
    · simp only [hm, ↓reduceIte] at hne; exact absurd rfl hne
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      cases op with
      | stx w dst src off =>
        cases w with
        | b8 =>
          dsimp only at hne ⊢
          by_cases hit : (dst == 10 && src.toNat < 11 && fastSlotLookup t off == src) = true
          · simp only [hit, ↓reduceIte]; trivial
          · simp only [hit, Bool.false_eq_true, ↓reduceIte] at hne; exact absurd rfl hne
        | _ => exact absurd rfl hne
      | fastFrameStoreReg w src off =>
        cases w with
        | b8 =>
          dsimp only at hne ⊢
          by_cases hit : (src.toNat < 11 && fastSlotLookup t off == src) = true
          · simp only [hit, ↓reduceIte]; trivial
          · simp only [hit, Bool.false_eq_true, ↓reduceIte] at hne; exact absurd rfl hne
        | _ => exact absurd rfl hne
      | _ => exact absurd rfl hne
  rewrite_emp   := fun _ t op => by
    unfold fastRedStoreRewriteOp; split
    · rfl
    · cases op with
      | stx w _ _ _ => cases w <;> dsimp only <;> (repeat split) <;> rfl
      | fastFrameStoreReg w _ _ => cases w <;> dsimp only <;> (repeat split) <;> rfl
      | _ => rfl
  rewrite_calls := fun _ t op => by
    unfold fastRedStoreRewriteOp; split
    · exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun _ _ _ _ _ _ _ _ _ _ h => h⟩
    · cases op with
      | stx w _ _ _ =>
        cases w <;> dsimp only <;> (repeat split) <;>
          exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h), fun _ _ _ _ _ _ _ _ _ _ h => (by cases h)⟩
      | fastFrameStoreReg w _ _ =>
        cases w <;> dsimp only <;> (repeat split) <;>
          exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h), fun _ _ _ _ _ _ _ _ _ _ h => (by cases h)⟩
      | _ =>
        exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun _ _ _ _ _ _ _ _ _ _ h => h⟩
  rewrite_flow  := fun _ t op q dst h => by
    unfold fastRedStoreRewriteOp at h; split at h
    · exact h
    · cases op with
      | stx w _ _ _ => cases w <;> dsimp only at h <;> (repeat split at h) <;> exact h
      | fastFrameStoreReg w _ _ => cases w <;> dsimp only at h <;> (repeat split at h) <;> exact h
      | _ => exact h
  rewrite_step  := fastRedStoreRewriteOp_step
  transferOp    := fastRedStoreTransferOp
  transfer_hdr  := fun _ _ _ => rfl
  transfer_sound := fastRedStoreTransferOp_sound
  stepOp        := fun p t op => (fastRedStoreRewriteOp p t op, fastRedStoreTransferOp p t op)
  stepOp_eq     := fun _ _ _ => rfl

/-! ### 3.6 4-Way Fused Product (`fusedForwardSpec`), Fast Single-Pass CFG/MacroProt Builders, & `mkHeaderRpoPassWith` -/

private abbrev ForwardState := FastCopyTable × FastOriginTable × FastSlotTable × FastSlotTable

@[inline] private def forwardStep (p : PackedIrProg) (s : ForwardState) (op : IrOpView) :
    IrOpView × ForwardState :=
  let a := fastCopyRewriteOp p s.1 op
  let b := fastOriginRewriteOp p s.2.1 a
  let c := fastSpillRewriteOp p s.2.2.1 b
  (fastRedStoreRewriteOp p s.2.2.2 c, fastCopyTransferOp p s.1 op,
    fastOriginTransferOp p s.2.1 a, fastSpillTransferOp p s.2.2.1 b,
    fastRedStoreTransferOp p s.2.2.2 c)

/-- **4-Way Fused Forward Mealy-Transducer Product (`fusedForwardSpec`):**
    Runs `fastCopyProp ⊗ fastAffineOrigins ⊗ fastSpillForward ⊗ fastRedStoreElim`
    in a single RPO walk (`1` `getSlot` decode per slot, `≤ 1` `setSlotLinear` write per slot,
    `0` empty-table allocations). -/
def fusedForwardSpec : HeaderRpoSpec :=
  let spec := fastCopyPropSpec.fuse (fastAffineOriginsSpec.fuse (fastSpillForwardSpec.fuse fastRedStoreElimSpec))
  -- Expose all four transformations to the specializer without materializing
  -- intermediate step results or dispatching through nested spec projections.
  { spec with
    stepOp := forwardStep
    stepOp_eq := fun _ _ _ => rfl }

/-- Calls and exits are unchanged by every component and clear all four
    tables. Their operands and upper word are immaterial to the walk. -/
@[inline] private def resetsForward (p : PackedIrProg) (pc : Nat) : Bool :=
  let pos := 16 * pc
  if pos + 16 ≤ p.slots.size then
    match IrOpView.byte0 (readU64LE p.slots pos) with
    | 15 | 16 | 17 | 18 => true
    | _ => false
  else false

private theorem resetsForward_spec (p : PackedIrProg) (pc : Nat) (s : ForwardState)
    (h : resetsForward p pc = true) :
    cfgOpIsTerminator (p.getSlot pc) = true ∧
    forwardStep p s (p.getSlot pc) = (p.getSlot pc, (0, emptyFastOrigin, emptyFastSlot, emptyFastSlot)) := by
  unfold resetsForward at h
  dsimp only at h
  split at h
  · rename_i hb
    simp only [PackedIrProg.getSlot, PackedIrProg.getSlotRaw, hb, ↓reduceIte, IrOpView.decodeSlot]
    generalize IrOpView.byte0 (readU64LE p.slots (16 * pc)) = tag at h ⊢
    split at h <;> try contradiction
    all_goals
      simp [cfgOpIsTerminator, IrOpView.isBlockTerminator, forwardStep, fastCopyRewriteOp,
        fastOriginRewriteOp, fastSpillRewriteOp, fastRedStoreRewriteOp, fastCopyTransferOp,
        fastOriginTransferOp, fastSpillTransferOp, fastRedStoreTransferOp]
  · contradiction

private theorem noChange {spec : HeaderRpoSpec} {p : PackedIrProg} {cfg : CfgSummary}
    {flow : ExactFlow} {mprot : BitSet}
    (acc : HeaderRpoAcc spec p cfg flow mprot) (pc : Nat) (old new : IrOpView)
    (hOld hNew hlt) (heq : new = old) :
    headerRpoMaybeWriteSlot acc pc old new hOld hNew hlt = acc := by
  cases heq
  unfold headerRpoMaybeWriteSlot headerRpoWriteSlot
  split <;> simp only [irOpView_beq_refl_fp, ↓reduceDIte]

/-- The four facts saved at a block exit. Keep the copy mask unboxed.
    The public product spec remains the reference for transfers and joins. -/
private structure ForwardSnapshot where
  copies : FastCopyTable
  origins : FastOriginTable
  spills : FastSlotTable
  stores : FastSlotTable

@[inline] private def ForwardSnapshot.view (s : ForwardSnapshot) : ForwardState :=
  (s.copies, s.origins, s.spills, s.stores)

@[inline] private def snapshot (s : ForwardState) : ForwardSnapshot :=
  ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩

@[inline] private def snapshotStep (p : PackedIrProg) (s : ForwardSnapshot) (op : IrOpView) :
    IrOpView × ForwardSnapshot :=
  let next := forwardStep p s.view op
  (next.1, snapshot next.2)

private def snapshotSpec : HeaderRpoSpec where
  name := fusedForwardSpec.name
  State := ForwardSnapshot
  instInhab := ⟨snapshot fusedForwardSpec.empty⟩
  empty := snapshot fusedForwardSpec.empty
  holds := fun p s => fusedForwardSpec.holds p s.view
  holds_empty := fusedForwardSpec.holds_empty
  holds_hdr := fun {p' p s vm} => fusedForwardSpec.holds_hdr (p' := p') (p := p) (s := s.view) (vm := vm)
  meet := fun s t => snapshot (fusedForwardSpec.meet s.view t.view)
  meet_left := fun p s t => fusedForwardSpec.meet_left p s.view t.view
  meet_right := fun p s t => fusedForwardSpec.meet_right p s.view t.view
  rewriteOp := fun p s => fusedForwardSpec.rewriteOp p s.view
  rewrite_hdr := fun s op h => fusedForwardSpec.rewrite_hdr s.view op h
  rewrite_wf := fun p s => fusedForwardSpec.rewrite_wf p s.view
  rewrite_emp := fun p s => fusedForwardSpec.rewrite_emp p s.view
  rewrite_calls := fun p s => fusedForwardSpec.rewrite_calls p s.view
  rewrite_flow := fun p s => fusedForwardSpec.rewrite_flow p s.view
  rewrite_step := fun p' p sys s => fusedForwardSpec.rewrite_step p' p sys s.view
  transferOp := fun p s op => snapshot (fusedForwardSpec.transferOp p s.view op)
  transfer_hdr := fun s op h => congrArg snapshot (fusedForwardSpec.transfer_hdr s.view op h)
  transfer_sound := fun p sys s => fusedForwardSpec.transfer_sound p sys s.view
  stepOp := snapshotStep
  stepOp_eq := fun _ _ _ => rfl

private theorem snapshotSpec_eq (p : PackedIrProg) (s t : ForwardState) (op : IrOpView) :
    (snapshotSpec.meet (snapshot s) (snapshot t) : ForwardSnapshot).view = fusedForwardSpec.meet s t ∧
    snapshotSpec.stepOp p (snapshot s) op =
      ((fusedForwardSpec.stepOp p s op).1, snapshot (fusedForwardSpec.stepOp p s op).2) :=
  ⟨rfl, rfl⟩

#trjitt_verify_axioms snapshotSpec
#trjitt_verify_axioms snapshotSpec_eq

/-- One temporary record per block. Only the four facts in the state are
    kept in the predecessor table. Inline the projection into the generic
    walker so it consumes the fields directly. -/
private structure ForwardResult (α : Type) where
  acc : α
  pc : Nat
  state : ForwardSnapshot
  complete : Bool

@[inline] private def ForwardResult.unpack {α : Type} (x : ForwardResult α) :
    α × Nat × ForwardSnapshot × Bool :=
  (x.acc, x.pc, x.state, x.complete)

-- A shared join point for the two successful exits. Keeping this call
-- out of line prevents the compiler from constructing the result state
-- before the terminator and end-of-block tests.
@[noinline] private def forwardExit {p : PackedIrProg} {cfg : CfgSummary}
    {flow : ExactFlow} {mp : BitSet} (acc : HeaderRpoAcc snapshotSpec p cfg flow mp)
    (pc : Nat) (c : FastCopyTable) (o : FastOriginTable) (l r : FastSlotTable) :
    ForwardResult (HeaderRpoAcc snapshotSpec p cfg flow mp) :=
  ⟨acc, pc, ⟨c, o, l, r⟩, true⟩

/-- Split the four tables at block entry. Only block exits materialize the
    snapshot used by the predecessor array. -/
private def walkForwardLoop (p : PackedIrProg) (cfg : CfgSummary)
    (flow : ExactFlow) (hflow : ExactFlowSound p cfg flow) (mprot : BitSet)
    (hszSlots : p.slots.size = 16 * p.numSlots) (endPc : Nat) (hend : endPc ≤ p.numSlots) :
    ∀ (_fuel cur : Nat) (acc : HeaderRpoAcc snapshotSpec p cfg flow mprot)
      (copy : FastCopyTable) (origin : FastOriginTable) (spill store : FastSlotTable),
      (cur < endPc → acc.specState.val cur = ⟨copy, origin, spill, store⟩ ∧ acc.prog.getSlot cur = p.getSlot cur) →
      (∀ x, cur < x → x < endPc → acc.specState.val x = snapshotSpec.empty ∧ acc.prog.getSlot x = p.getSlot x) →
      ForwardResult (HeaderRpoAcc snapshotSpec p cfg flow mprot)
  | 0, cur, acc, c, o, l, r, _, _ => ⟨acc, cur, ⟨c, o, l, r⟩, false⟩
  | fuel + 1, cur, acc, copy, origin, spill, store, hcurC, htailClean =>
    let curS : ForwardSnapshot := ⟨copy, origin, spill, store⟩
    if hlt : cur < endPc then
      if resetsForward acc.prog cur then
        ⟨acc, cur, ⟨0, emptyFastOrigin, emptyFastSlot, emptyFastSlot⟩, true⟩
      else
        have hcurN : cur < p.numSlots := Nat.lt_of_lt_of_le hlt hend
        have hcurS : acc.specState.val cur = curS := (hcurC hlt).1
        have hcurProg : acc.prog.getSlot cur = p.getSlot cur := (hcurC hlt).2
        let op := acc.prog.getSlot cur
        let stepPair : IrOpView × ForwardSnapshot := snapshotStep acc.prog curS op
        let newOp := stepPair.1
        let nextS := stepPair.2
        have hstepEq : stepPair = (snapshotSpec.rewriteOp p curS (p.getSlot cur), snapshotSpec.transferOp p curS (p.getSlot cur)) := by
          dsimp only [stepPair, op]
          change snapshotSpec.stepOp acc.prog curS (acc.prog.getSlot cur) = _
          erw [hcurProg, snapshotSpec.stepOp_hdr curS (p.getSlot cur) acc.inv.hdr, snapshotSpec.stepOp_eq]
        have hNew : newOp = snapshotSpec.rewriteOp p (acc.specState.val cur) op := by
          have h1 : newOp = snapshotSpec.rewriteOp p curS (p.getSlot cur) := congrArg Prod.fst hstepEq
          exact h1.trans (by dsimp only [op]; erw [hcurS, hcurProg])
        have hNext : nextS = snapshotSpec.transferOp p curS (p.getSlot cur) := congrArg Prod.snd hstepEq
        let acc1 := headerRpoMaybeWriteSlot acc cur op newOp hcurProg hNew (by erw [hszSlots]; omega)
        have hprops1 := headerRpoMaybeWriteSlot_props acc cur op newOp hcurProg hNew (by erw [hszSlots]; omega)
        have htail1 : ∀ x, cur < x → x < endPc → acc1.specState.val x = snapshotSpec.empty ∧ acc1.prog.getSlot x = p.getSlot x :=
          fun x hgt hxe => ⟨by erw [hprops1.1]; exact (htailClean x hgt hxe).1,
                            by erw [hprops1.2.2.2 x (by omega)]; exact (htailClean x hgt hxe).2⟩
        let stride := op.slotSpan
        let nextPc := cur + stride
        if hterm : cfgOpIsTerminator op = true then
          forwardExit acc1 cur nextS.copies nextS.origins nextS.spills nextS.stores
        else if hnextLt : nextPc < endPc then
          if hseqCond : isSeqFusedOp op = true ∧ flow.inDegOf nextPc = 1 ∧ acc1.prog.isLeader nextPc = false then
            have hcurLtNext : cur < nextPc := by dsimp only [nextPc, stride]; have := slotSpan_pos_fp op; omega
            have hnextClean := htail1 nextPc hcurLtNext hnextLt
            have hnextN : nextPc < p.numSlots := Nat.lt_of_lt_of_le hnextLt hend
            have hnextPcEq : nextPc = cur + (p.getSlot cur).slotSpan := by dsimp only [nextPc, stride, op]; erw [hcurProg]
            have hseqCondP : isSeqFusedOp (p.getSlot cur) = true ∧
                flow.inDegOf (cur + (p.getSlot cur).slotSpan) = 1 ∧
                p.isLeader (cur + (p.getSlot cur).slotSpan) = false :=
              ⟨hcurProg ▸ hseqCond.1, hnextPcEq ▸ hseqCond.2.1,
               by erw [← acc1.inv.hdr.isLeader_eq, ← hnextPcEq]; exact hseqCond.2.2⟩
            let acc2 := headerRpoStepSeqAcc hflow acc1 cur hcurN curS nextS
              (by erw [hprops1.1]; exact hcurS) hNext (hnextPcEq ▸ hnextN) hseqCondP (hnextPcEq ▸ hnextClean)
            walkForwardLoop p cfg flow hflow mprot hszSlots endPc hend fuel nextPc acc2
              nextS.copies nextS.origins nextS.spills nextS.stores
              (fun _ => ⟨by dsimp only [acc2, headerRpoStepSeqAcc]; erw [headerRpoSetSpecState_specState_val]; simp [hnextPcEq]; rfl,
                         by dsimp only [acc2, headerRpoStepSeqAcc]; erw [headerRpoSetSpecState_prog]; exact hnextClean.2⟩)
              (fun x hgx hxe => by
                have hne : (x == cur + (p.getSlot cur).slotSpan) = false := beq_false_of_ne (by omega)
                refine ⟨?_, ?_⟩
                · dsimp only [acc2, headerRpoStepSeqAcc]
                  erw [headerRpoSetSpecState_specState_val]
                  simp only [hne, Bool.false_eq_true, ↓reduceIte]
                  exact (htail1 x (by omega) hxe).1
                · dsimp only [acc2, headerRpoStepSeqAcc]
                  erw [headerRpoSetSpecState_prog]
                  exact (htail1 x (by omega) hxe).2)
          else
            have hcurLtNext : cur < nextPc := by dsimp only [nextPc, stride]; have := slotSpan_pos_fp op; omega
            walkForwardLoop p cfg flow hflow mprot hszSlots endPc hend fuel nextPc acc1
              0 emptyFastOrigin emptyFastSlot emptyFastSlot
              (fun _ => htail1 nextPc hcurLtNext hnextLt)
              (fun x hgx hxe => htail1 x (by omega) hxe)
        else
          forwardExit acc1 cur nextS.copies nextS.origins nextS.spills nextS.stores
    else
      ⟨acc, cur, curS, false⟩

@[inline] private def walkForward : BlockWalker snapshotSpec :=
  fun p cfg flow hf mp hs e he fuel cur acc s hc ht =>
    (walkForwardLoop p cfg flow hf mp hs e he fuel cur acc
      (ForwardSnapshot.copies s) (ForwardSnapshot.origins s) (ForwardSnapshot.spills s) (ForwardSnapshot.stores s) hc ht).unpack

private theorem walkForward_eq : walkForward = walkFusedRpoBlockLoop snapshotSpec := by
  funext p cfg flow hf mp hs e he fuel cur acc s hc ht
  induction fuel generalizing cur acc s with
  | zero => rfl
  | succ fuel ih =>
    unfold walkForward at ih ⊢
    erw [walkForwardLoop.eq_2, walkFusedRpoBlockLoop.eq_2]
    dsimp only
    split
    · by_cases hb : resetsForward acc.prog cur = true
      · obtain ⟨hterm, hs'⟩ := resetsForward_spec acc.prog cur (ForwardSnapshot.view s) hb
        have hs' : snapshotSpec.stepOp acc.prog s (acc.prog.getSlot cur) =
            (acc.prog.getSlot cur, snapshotSpec.empty) :=
          congrArg (fun x : IrOpView × ForwardState => (x.1, snapshot x.2)) hs'
        erw [ite_eq_left hb, dite_eq_left hterm]
        apply Prod.ext
        · exact (noChange _ _ _ _ _ _ _ (congrArg Prod.fst hs')).symm
        · exact congrArg (fun t => (cur, t, true)) (congrArg Prod.snd hs').symm
      · rw [ite_eq_right hb]
        split
        · rfl
        · split
          · split
            · rename_i hseq
              erw [dite_eq_left hseq]
              exact ih _ _ (snapshotStep acc.prog s (acc.prog.getSlot cur)).2 _ _
            · rename_i hseq
              erw [dite_eq_right hseq]
              exact ih _ _ snapshotSpec.empty _ _
          · rfl
    · rfl

#trjitt_verify_axioms walkForward_eq

/-- Tag-byte fast successor scanner for `buildFusedCfg`: skips decoding all sequential 1-slot
    and 2-slot (`lddw`) opcodes (tags `1..9`, `16..17`, `19..27`), only decoding branches, calls,
    exits, empty slots, and macros. -/
private def scanBlockSuccFast (p : PackedIrProg) (p2b : ByteArray) :
    Nat → Nat → Nat → UInt32 × UInt32 × UInt32
  | 0, _, _ => (noBlockId, noBlockId, noBlockId)
  | fuel + 1, cur, endPc =>
    if cur < endPc then
      let base := 16 * cur
      let tag := if base < p.slots.size then p.slots.get! base else 0
      if tag == 6 then
        let nextPc := cur + 2
        if nextPc < endPc then scanBlockSuccFast p p2b fuel nextPc endPc
        else
          let s0 := if nextPc < p.numSlots && 4 * nextPc + 4 ≤ p2b.size then baReadU32LE p2b (4 * nextPc) else noBlockId
          (s0, noBlockId, noBlockId)
      else if (1 ≤ tag && tag ≤ 9) || tag == 16 || tag == 17 || (19 ≤ tag && tag ≤ 27) then
        let nextPc := cur + 1
        if nextPc < endPc then scanBlockSuccFast p p2b fuel nextPc endPc
        else
          let s0 := if nextPc < p.numSlots && 4 * nextPc + 4 ≤ p2b.size then baReadU32LE p2b (4 * nextPc) else noBlockId
          (s0, noBlockId, noBlockId)
      else
        let op := p.getSlot cur
        let stride := cfgOpStride op
        let nextPc := cur + stride
        let blkOf := fun pc : Nat =>
          if pc < p.numSlots && 4 * pc + 4 ≤ p2b.size then baReadU32LE p2b (4 * pc) else noBlockId
        match op with
        | .ja off => (blkOf (jumpTargetPc cur off), noBlockId, noBlockId)
        | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
          (blkOf nextPc, blkOf (jumpTargetPc cur off), noBlockId)
        | .fusedCmpBranch _ _ _ _ _ _ off _ _ =>
          (blkOf nextPc, blkOf (jumpTargetPc cur off), noBlockId)
        | .macroOp .pubkeyEqBranch _ _ _ _ _ _ _ offU32 _ =>
          (blkOf nextPc, blkOf (jumpTargetPc cur (Int16.ofUInt16 offU32.toUInt16)), noBlockId)
        | .exit | .empty => (noBlockId, noBlockId, noBlockId)
        | .callImm tgt =>
          let cb := blkOf tgt.toNat
          if nextPc < endPc then
            let (s0, s1, _) := scanBlockSuccFast p p2b fuel nextPc endPc
            (s0, s1, cb)
          else (blkOf nextPc, noBlockId, cb)
        | _ =>
          if nextPc < endPc then scanBlockSuccFast p p2b fuel nextPc endPc
          else (blkOf nextPc, noBlockId, noBlockId)
    else (noBlockId, noBlockId, noBlockId)

/-- Structurally recursive (`0` `while`, 100% kernel-reducible) iterative RPO DFS loop
    using `RC = 1` `bitSetSetLinear` (`0` BitSet copies). -/
private def rpoDfsLoop (numBlocks : Nat) (succ0 succ1 calleeBlk : Array UInt32) :
    Nat → BitSet → Array UInt32 → Array UInt32 → BitSet × Array UInt32 × Array UInt32
  | 0, v, po, st => (v, po, st)
  | fuel + 1, v, po, st =>
    if st.size > 0 then
      let top := st.back!
      let st0 := st.pop
      let b := (top >>> 1).toNat
      if (top &&& 1) != 0 then
        rpoDfsLoop numBlocks succ0 succ1 calleeBlk fuel v (po.push b.toUInt32) st0
      else
        let st1 := st0.push (top ||| 1)
        let s1 := succ1[b]!
        let (v1, st2) :=
          if s1 != noBlockId && s1.toNat < numBlocks && !v.test s1.toNat then
            (bitSetSetLinear v s1.toNat, st1.push (s1 <<< 1))
          else (v, st1)
        let s0 := succ0[b]!
        let (v2, st3) :=
          if s0 != noBlockId && s0.toNat < numBlocks && !v1.test s0.toNat then
            (bitSetSetLinear v1 s0.toNat, st2.push (s0 <<< 1))
          else (v1, st2)
        let cb := calleeBlk[b]!
        let (v3, st4) :=
          if cb != noBlockId && cb.toNat < numBlocks && !v2.test cb.toNat then
            (bitSetSetLinear v2 cb.toNat, st3.push (cb <<< 1))
          else (v2, st3)
        rpoDfsLoop numBlocks succ0 succ1 calleeBlk fuel v3 po st4
    else (v, po, st)

private def revU32ArrayLoop (a : Array UInt32) : Nat → Array UInt32 → Array UInt32
  | 0, acc => acc
  | k + 1, acc => revU32ArrayLoop a k (acc.push a[k]!)

private def rpoAllRootsLoop (numBlocks dfsFuel : Nat) (succ0 succ1 calleeBlk : Array UInt32) :
    Nat → Nat → BitSet → Array UInt32 → Array UInt32 → Array UInt32
  | 0, _, _, post, _ => revU32ArrayLoop post post.size (Array.mkEmpty post.size)
  | rem + 1, b, vis, post, stack =>
    if !vis.test b then
      let v0 := bitSetSetLinear vis b
      let st0 := stack.push (b.toUInt32 <<< 1)
      let (v', po', st') := rpoDfsLoop numBlocks succ0 succ1 calleeBlk dfsFuel v0 post st0
      rpoAllRootsLoop numBlocks dfsFuel succ0 succ1 calleeBlk rem (b + 1) v' po' st'
    else
      rpoAllRootsLoop numBlocks dfsFuel succ0 succ1 calleeBlk rem (b + 1) vis post stack

/-- Iterative RPO ordering using `RC = 1` `bitSetSetLinear` (`0` BitSet copies, 100% kernel-reducible). -/
private def computeRpoOrderFused (numBlocks : Nat) (entryBlk : UInt32)
    (succ0 succ1 calleeBlk : Array UInt32) : Array UInt32 :=
  let vis0 := BitSet.empty numBlocks
  let post0 : Array UInt32 := Array.mkEmpty numBlocks
  let stack0 : Array UInt32 := Array.mkEmpty 64
  let dfsFuel := 2 * numBlocks + 2
  let (vis1, post1, stack1) :=
    if entryBlk != noBlockId && entryBlk.toNat < numBlocks then
      let v0 := bitSetSetLinear vis0 entryBlk.toNat
      let st0 := stack0.push (entryBlk <<< 1)
      rpoDfsLoop numBlocks succ0 succ1 calleeBlk dfsFuel v0 post0 st0
    else (vis0, post0, stack0)
  rpoAllRootsLoop numBlocks dfsFuel succ0 succ1 calleeBlk numBlocks 0 vis1 post1 stack1

/-- Each column is filled once in block order. Separate capacity parameters
    keep the compiler from sharing one empty allocation across three pushes. -/
@[noinline] private def successorBuffers (fallthrough branch callee : Nat) :
    Array UInt32 × Array UInt32 × Array UInt32 :=
  (Array.mkEmpty fallthrough, Array.mkEmpty branch, Array.mkEmpty callee)

private def scanAllBlockSuccLoop (p : PackedIrProg) (starts ends : Array UInt32) (p2b : ByteArray) :
    Nat → Nat → Array UInt32 → Array UInt32 → Array UInt32 →
    Array UInt32 × Array UInt32 × Array UInt32
  | 0, _, s0Arr, s1Arr, cbArr => (s0Arr, s1Arr, cbArr)
  | rem + 1, b, s0Arr, s1Arr, cbArr =>
    let sp := starts[b]!.toNat
    let ep := ends[b]!.toNat
    let (s0, s1, cb) := scanBlockSuccFast p p2b (ep - sp) sp ep
    scanAllBlockSuccLoop p starts ends p2b rem (b + 1) (s0Arr.push s0) (s1Arr.push s1) (cbArr.push cb)

/-- Single-CFG builder shared across the entire fused optimizer.
    Shares `partitionBlocksLoop` definitionally with `buildCfgSummary`, so `blocks_wf` and
    `blocks_disjoint` transfer by `rfl`, while skipping >85% of instruction decodes during
    successor scanning and using `RC = 1` linear `bitSetSetLinear` in RPO DFS. -/
private def buildFusedCfg (p : PackedIrProg) : CfgSummary :=
  let n := p.numSlots
  let (starts, ends, p2b) := partitionBlocksLoop (Reach.directView p) n 0 #[] #[] (zeroByteArray (4 * n))
  let numBlocks := starts.size
  let entryBlk : UInt32 :=
    let off := 4 * p.entryPc
    if off + 4 ≤ p2b.size then baReadU32LE p2b off else noBlockId
  let (s0, s1, cb) := successorBuffers numBlocks numBlocks numBlocks
  let (succ0, succ1, calleeBlk) := scanAllBlockSuccLoop p starts ends p2b numBlocks 0 s0 s1 cb
  let rpoOrder := computeRpoOrderFused numBlocks entryBlk succ0 succ1 calleeBlk
  { numBlocks        := numBlocks
    blockStart       := starts
    blockEnd         := ends
    pcToBlock        := p2b
    rpoOrder         := rpoOrder
    predCount        := ByteArray.empty
    singlePred       := ByteArray.empty
    liveIn           := ByteArray.empty
    liveOut          := ByteArray.empty
    hasInternalCalls := false
    hasSyscalls      := false
    hasCallReg       := false }

private theorem buildFusedCfg_blocks_wf (p : PackedIrProg) (hsmall : p.numSlots < 2 ^ 32) :
    let cfg := buildFusedCfg p
    cfg.blockStart.size = cfg.numBlocks ∧
    cfg.blockEnd.size = cfg.numBlocks ∧
    cfg.pcToBlock.size = 4 * p.numSlots ∧
    ∀ i, i < cfg.numBlocks →
      cfg.blockStart[i]!.toNat < cfg.blockEnd[i]!.toNat ∧
      cfg.blockEnd[i]!.toNat ≤ p.numSlots ∧
      (Reach.directView p).isLeader cfg.blockStart[i]!.toNat = true :=
  buildCfgSummary_blocks_wf (Reach.directView p) hsmall

private theorem buildFusedCfg_blocks_disjoint (p : PackedIrProg) (hsmall : p.numSlots < 2 ^ 32) :
    let cfg := buildFusedCfg p
    ∀ b1 b2, b1 < cfg.numBlocks → b2 < cfg.numBlocks → b1 ≠ b2 →
      cfg.blockEnd[b1]!.toNat ≤ cfg.blockStart[b2]!.toNat ∨
      cfg.blockEnd[b2]!.toNat ≤ cfg.blockStart[b1]!.toNat :=
  buildCfgSummary_blocks_disjoint (Reach.directView p) hsmall

/-- Raw tag-byte lemma: `p.getSlot pc = .macroOp ...` implies byte `16 * pc` of `p.slots` is `≥ 29`. -/
private theorem getSlot_macroOp_tag_ge29 (p : PackedIrProg) (pc : Nat)
    (hm : ∃ kind sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot pc = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) :
    16 * pc + 16 ≤ p.slots.size ∧ 29 ≤ (p.slots.get! (16 * pc)).toNat := by
  obtain ⟨kind, sp, ct, ca, r0, r1, r2, r3, a0, a1, hop⟩ := hm
  unfold PackedIrProg.getSlot PackedIrProg.getSlotRaw at hop
  dsimp only at hop
  by_cases hlt : 16 * pc + 16 ≤ p.slots.size
  · simp only [hlt, ↓reduceIte] at hop
    refine ⟨hlt, ?_⟩
    have hbyte0 : (readU64LE p.slots (16 * pc)).toUInt8 = p.slots.get! (16 * pc) := by
      unfold readU64LE readU32LE
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have htrunc : ∀ x : UInt64, x.toUInt8.toBitVec.getLsbD i = x.toBitVec.getLsbD i := fun x => by
        have hc : x.toUInt8.toBitVec = x.toBitVec.setWidth 8 := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
          change x.toUInt8.toNat = x.toNat % 2 ^ 8; rw [UInt64.toNat_toUInt8]
        rw [hc, BitVec.getLsbD_setWidth]; simp [hi]
      have hsh32 : ∀ x : UInt64, (x <<< 32).toBitVec.getLsbD i = false := fun x => by
        rw [UInt64.toBitVec_shiftLeft]
        have h32 : ((32 : UInt64).toBitVec % 64#64).toNat = 32 := by decide
        change (x.toBitVec <<< ((32 : UInt64).toBitVec % 64#64).toNat).getLsbD i = false
        rw [h32, BitVec.getLsbD_shiftLeft]; simp [show i < 64 by omega, show i < 32 by omega]
      have hsh32b : ∀ (x : UInt32) (s : UInt32), s.toNat = 8 ∨ s.toNat = 16 ∨ s.toNat = 24 →
          (x <<< s).toBitVec.getLsbD i = false := fun x s hs => by
        rw [UInt32.toBitVec_shiftLeft]
        have hsm : (s.toBitVec % 32#32).toNat = s.toNat := by
          rw [BitVec.toNat_umod]; change s.toNat % 32 = s.toNat
          rcases hs with h | h | h <;> simp [h]
        change (x.toBitVec <<< (s.toBitVec % 32#32).toNat).getLsbD i = false
        rw [hsm, BitVec.getLsbD_shiftLeft]
        rcases hs with h | h | h <;> simp [show i < 32 by omega, h, show i < 8 by omega, show i < 16 by omega, show i < 24 by omega]
      have hu32To64 : ∀ x : UInt32, x.toUInt64.toBitVec.getLsbD i = x.toBitVec.getLsbD i := fun x => by
        have hc : x.toUInt64.toBitVec = x.toBitVec.setWidth 64 := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
          change x.toUInt64.toNat = x.toNat % 2 ^ 64
          rw [UInt32.toNat_toUInt64]; exact (Nat.mod_eq_of_lt (Nat.lt_trans x.toBitVec.isLt (by decide))).symm
        rw [hc, BitVec.getLsbD_setWidth]; simp [show i < 64 by omega]
      have hu8To32 : ∀ x : UInt8, x.toUInt32.toBitVec.getLsbD i = x.toBitVec.getLsbD i := fun x => by
        have hc : x.toUInt32.toBitVec = x.toBitVec.setWidth 32 := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
          change x.toUInt32.toNat = x.toNat % 2 ^ 32
          rw [UInt8.toNat_toUInt32]; exact (Nat.mod_eq_of_lt (Nat.lt_trans x.toBitVec.isLt (by decide))).symm
        rw [hc, BitVec.getLsbD_setWidth]; simp [show i < 32 by omega]
      rw [htrunc, UInt64.toBitVec_or, BitVec.getLsbD_or, hsh32, Bool.or_false,
          hu32To64, UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_or, BitVec.getLsbD_or,
          UInt32.toBitVec_or, BitVec.getLsbD_or,
          hsh32b _ 8 (Or.inl rfl), hsh32b _ 16 (Or.inr (Or.inl rfl)), hsh32b _ 24 (Or.inr (Or.inr rfl)),
          hu8To32]
      simp
    unfold IrOpView.decodeSlot IrOpView.byte0 at hop
    rw [hbyte0] at hop
    match Nat.lt_or_ge (p.slots.get! (16 * pc)).toNat 29 with
    | Or.inr hge => exact hge
    | Or.inl hcases =>
      have hval : p.slots.get! (16 * pc) = (p.slots.get! (16 * pc)).toNat.toUInt8 := (uint8_ofNat_toNat_fp _).symm
      rw [hval] at hop
      match hnat : (p.slots.get! (16 * pc)).toNat, hcases with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
      | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
      | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ =>
        rw [hnat] at hop; cases hop
      | _ + 29, h => omega
  · simp only [hlt, ↓reduceIte] at hop; cases hop

private def hasAnyMacroTagLoop (slots : ByteArray) (n : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, pc =>
    if pc < n then
      if 16 * pc + 16 ≤ slots.size && 29 ≤ (slots.get! (16 * pc)).toNat then true
      else hasAnyMacroTagLoop slots n rem (pc + 1)
    else false

private theorem hasAnyMacroTagLoop_false (slots : ByteArray) (n : Nat) :
    ∀ rem pc, hasAnyMacroTagLoop slots n rem pc = false →
      ∀ q, pc ≤ q → q < pc + rem → q < n →
        ¬ (16 * q + 16 ≤ slots.size ∧ 29 ≤ (slots.get! (16 * q)).toNat)
  | 0, _, _, _, h1, h2, _ => by omega
  | rem + 1, pc, hf, q, h1, h2, hqn => by
    unfold hasAnyMacroTagLoop at hf
    have hpcn : pc < n := by omega
    simp only [hpcn, ↓reduceIte] at hf
    by_cases hhit : (16 * pc + 16 ≤ slots.size && 29 ≤ (slots.get! (16 * pc)).toNat) = true
    · simp only [hhit, ↓reduceIte] at hf; cases hf
    · simp only [hhit, Bool.false_eq_true, ↓reduceIte] at hf
      by_cases heq : q = pc
      · subst heq; intro ⟨hsz, h29⟩
        exact hhit (by simp [hsz, h29])
      · exact hasAnyMacroTagLoop_false slots n rem (pc + 1) hf q (by omega) (by omega) hqn

private def buildMacroProtLoop (slots : ByteArray) (n : Nat) : Nat → Nat → BitSet → BitSet
  | 0, _, bs => bs
  | rem + 1, pc, bs =>
    if pc < n then
      let bs' :=
        if 16 * pc + 16 ≤ slots.size && 29 ≤ (slots.get! (16 * pc)).toNat then
          let bs1 := if pc + 1 < n then bitSetSetLinear bs (pc + 1) else bs
          if pc + 3 < n then bitSetSetLinear bs1 (pc + 3) else bs1
        else bs
      buildMacroProtLoop slots n rem (pc + 1) bs'
    else bs

private theorem buildMacroProtLoop_spec (slots : ByteArray) (n : Nat) :
    ∀ rem pc bs, bs.bytes.size = (n + 7) / 8 →
      let out := buildMacroProtLoop slots n rem pc bs
      out.bytes.size = (n + 7) / 8 ∧
      (∀ idx, bs.test idx = true → out.test idx = true) ∧
      (∀ q, pc ≤ q → q < pc + rem → q < n →
        16 * q + 16 ≤ slots.size → 29 ≤ (slots.get! (16 * q)).toNat →
        (q + 1 < n → out.test (q + 1) = true) ∧ (q + 3 < n → out.test (q + 3) = true))
  | 0, _, bs, hsz => ⟨hsz, fun _ h => h, fun _ h1 h2 _ _ _ => by omega⟩
  | rem + 1, pc, bs, hsz => by
    unfold buildMacroProtLoop; dsimp only
    by_cases hpc : pc < n
    · simp only [hpc, ↓reduceIte]
      let bs' :=
        if 16 * pc + 16 ≤ slots.size && 29 ≤ (slots.get! (16 * pc)).toNat then
          let bs1 := if pc + 1 < n then bitSetSetLinear bs (pc + 1) else bs
          if pc + 3 < n then bitSetSetLinear bs1 (pc + 3) else bs1
        else bs
      have hbs'Sz : bs'.bytes.size = (n + 7) / 8 := by
        dsimp only [bs']; split
        · split <;> split <;> simp [bitSetSetLinear_eq_set, BitSet.size_set, hsz]
        · exact hsz
      have hbs'Mono : ∀ idx, bs.test idx = true → bs'.test idx = true := by
        intro idx hidx; dsimp only [bs']; split
        · split
          · rw [bitSetSetLinear_eq_set]
            apply BitSet.test_set_mono _ _ idx
            split
            · rw [bitSetSetLinear_eq_set]; exact BitSet.test_set_mono bs _ idx hidx
            · exact hidx
          · split
            · rw [bitSetSetLinear_eq_set]; exact BitSet.test_set_mono bs _ idx hidx
            · exact hidx
        · exact hidx
      have ih := buildMacroProtLoop_spec slots n rem (pc + 1) bs' hbs'Sz
      refine ⟨ih.1, fun idx hidx => ih.2.1 idx (hbs'Mono idx hidx), fun q h1 h2 hqn hlt h29 => ?_⟩
      by_cases he : q = pc
      · subst he
        have hhit : (16 * q + 16 ≤ slots.size && 29 ≤ (slots.get! (16 * q)).toNat) = true := by simp [hlt, h29]
        refine ⟨fun hq1 => ih.2.1 (q + 1) ?_, fun hq3 => ih.2.1 (q + 3) ?_⟩
        · dsimp only [bs']; simp only [hhit, ↓reduceIte, hq1]
          split
          · rw [bitSetSetLinear_eq_set]; apply BitSet.test_set_mono
            rw [bitSetSetLinear_eq_set]; exact BitSet.test_set_self bs (q + 1) (by omega)
          · rw [bitSetSetLinear_eq_set]; exact BitSet.test_set_self bs (q + 1) (by omega)
        · dsimp only [bs']; simp only [hhit, ↓reduceIte, hq3]
          rw [bitSetSetLinear_eq_set]
          have hsz1 : (if q + 1 < n then bitSetSetLinear bs (q + 1) else bs).bytes.size = (n + 7) / 8 := by
            split <;> simp [bitSetSetLinear_eq_set, BitSet.size_set, hsz]
          exact BitSet.test_set_self _ (q + 3) (by omega)
      · exact ih.2.2 q (by omega) (by omega) hqn hlt h29
    · simp only [hpc, ↓reduceIte]
      exact ⟨hsz, fun _ h => h, fun q h1 _ hqn _ _ => by omega⟩

/-- Fast 1-byte raw tag-scan macro-tail protector (`0` `IrOpView` decodes, `0` BitSet alloc when
    no macro slots exist — the common case before `macroAndBranchFusionPass`). -/
private def buildFusedMacroProt (p : PackedIrProg) : BitSet :=
  if hasAnyMacroTagLoop p.slots p.numSlots p.numSlots 0 then
    buildMacroProtLoop p.slots p.numSlots p.numSlots 0 (BitSet.empty p.numSlots)
  else
    BitSet.empty 0

private theorem buildFusedMacroProt_spec (p : PackedIrProg) :
    FusedMacroProtectedSpec p (buildFusedMacroProt p) := by
  unfold buildFusedMacroProt
  cases hhas : hasAnyMacroTagLoop p.slots p.numSlots p.numSlots 0 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro pc hpc hm
    obtain ⟨hlt, h29⟩ := getSlot_macroOp_tag_ge29 p pc hm
    exact absurd ⟨hlt, h29⟩ (hasAnyMacroTagLoop_false p.slots p.numSlots p.numSlots 0 hhas pc (Nat.zero_le _) (by omega) hpc)
  | true =>
    simp only [↓reduceIte]
    have hsz0 : (BitSet.empty p.numSlots).bytes.size = (p.numSlots + 7) / 8 := by
      unfold BitSet.empty; exact zeroByteArray_size _
    have hspec := buildMacroProtLoop_spec p.slots p.numSlots p.numSlots 0 (BitSet.empty p.numSlots) hsz0
    intro pc hpc hm
    obtain ⟨hlt, h29⟩ := getSlot_macroOp_tag_ge29 p pc hm
    exact hspec.2.2 pc (Nat.zero_le _) (by omega) hpc hlt h29

@[specialize spec walk] private def runHeaderRpoPass (spec : HeaderRpoSpec)
    (walk : BlockWalker spec) (hw : walk = walkFusedRpoBlockLoop spec) (p : PackedIrProg) : PackedIrProg :=
  if h : p.slots.size = 16 * p.numSlots ∧ p.numSlots < 2 ^ 32 then
    let cfg := buildFusedCfg p
    let flow := buildExactFlow p cfg
    let mprot := buildFusedMacroProt p
    have hbw := buildFusedCfg_blocks_wf p h.2
    have hdisj := buildFusedCfg_blocks_disjoint p h.2
    have hflow := buildExactFlow_sound p cfg
    (runHeaderRpoAccWith spec walk hw p cfg flow hflow mprot h.1 h.2 ⟨hbw.1, hbw.2.1, hbw.2.2.2⟩ hdisj).prog
  else p

private theorem runHeaderRpoPass_hdr (spec : HeaderRpoSpec)
    (walk : BlockWalker spec) (hw : walk = walkFusedRpoBlockLoop spec) (p : PackedIrProg) :
    ProgHeaderEq (runHeaderRpoPass spec walk hw p) p := by
  unfold runHeaderRpoPass; split
  · exact (runHeaderRpoAccWith spec walk hw p _ _ _ _ _ _ _ _).inv.hdr
  · exact ProgHeaderEq.refl p

/-- **Universal Verified Compiler for `HeaderRpoSpec` (`mkHeaderRpoPassWith`):**
    Compiles any single or fused `HeaderRpoSpec` transducer into a zero-validator
    `VerifiedPackedPass packedSemantics.runFuel`. -/
@[inline] private def mkHeaderRpoPassWith (spec : HeaderRpoSpec)
    (walk : BlockWalker spec) (hw : walk = walkFusedRpoBlockLoop spec) : VerifiedPackedPass packedSemantics.runFuel where
  name       := spec.name
  run        := runHeaderRpoPass spec walk hw
  entryPc_eq := fun p => (runHeaderRpoPass_hdr spec walk hw p).entryPc_eq
  wf         := fun p hwf => (runHeaderRpoPass_hdr spec walk hw p).wf hwf
  sound      := fun p sys hsys fuel vm hentry => by
    unfold runHeaderRpoPass; split
    · rename_i h
      exact headerRpoAcc_sound spec p (buildFusedCfg p) (buildExactFlow p (buildFusedCfg p))
        (buildExactFlow_sound p (buildFusedCfg p)) (buildFusedMacroProt p) (buildFusedMacroProt_spec p)
        h.1 (runHeaderRpoAccWith spec walk hw p _ _ _ _ _ _ _ _) sys hsys fuel vm hentry
    · exact OutcomeObsEq.refl _

/-- **Standalone 4-Way Fused Forward Pass (`fusedForwardPass`):**
    Runs `copyProp ⊗ affineOrigins ⊗ spillForward ⊗ redStoreElim` in ONE single RPO walk. -/
def fusedForwardPass : VerifiedPackedPass packedSemantics.runFuel :=
  mkHeaderRpoPassWith snapshotSpec walkForward walkForward_eq

theorem fusedForwardPass_numSlots_eq (p : PackedIrProg) :
    (fusedForwardPass.run p).numSlots = p.numSlots :=
  (runHeaderRpoPass_hdr snapshotSpec walkForward walkForward_eq p).numSlots_eq

/-! ## 4. Single-CFG Fused Pipeline (`runFusedFrameWinAccWith`, `optimizePackedFused`, `optimizePackedFusedFull`) -/

/-- Exact single-slot lowering relation for the fused `r10`-frame + dual-window lowering pass. -/
def FusedFrameWinSlotRel (op' op : IrOpView) : Prop :=
  op' = op ∨
  (∃ w dst off, op = .ldx w dst 10 off ∧ op' = .fastFrameLoad w dst off) ∨
  (∃ w src off, op = .stx w 10 src off ∧ op' = .fastFrameStoreReg w src off) ∨
  (∃ w off imm, op = .stImm w 10 off imm ∧ op' = .fastFrameStoreImm w off imm) ∨
  (∃ delta, op = .alu64Imm .add 10 delta ∧ op' = .frameBump delta) ∨
  (∃ ws w dst base off delta, ws.toNat < 2 ∧ op = .ldx w dst base off ∧ op' = .fastWinLoad ws w dst base off delta) ∨
  (∃ ws w base src off delta, ws.toNat < 2 ∧ op = .stx w base src off ∧ op' = .fastWinStoreReg ws w base src off delta) ∨
  (∃ ws w base off delta imm, ws.toNat < 2 ∧ op = .stImm w base off imm ∧ op' = .fastWinStoreImm ws w base off delta imm)

private theorem fusedFrameWinSlotRel_emp {op' op : IrOpView} (h : FusedFrameWinSlotRel op' op) :
    (op' == .empty) = (op == .empty) := by
  rcases h with rfl | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ |
    ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl, rfl⟩ <;> rfl

/-- Linearity inversion lemmas: whenever `acc.prog.getSlot pc` is an un-lowered `ldx`/`stx`/`stImm`
    or `alu64Imm .add 10`, it MUST equal the original `p.getSlot pc`!
    This allows `runFusedFrameWinAccWith` to read exclusively from `acc.prog` with zero `p`
    retention at runtime (`RC = 1` in-place mutation via `setSlotLinear`). -/
private theorem fusedFrameWinSlotRel_inv_ldx {w dst src off orig}
    (h : FusedFrameWinSlotRel (.ldx w dst src off) orig) : orig = .ldx w dst src off := by
  rcases h with h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩
  · exact h.symm
  all_goals cases h

private theorem fusedFrameWinSlotRel_inv_stx {w dst src off orig}
    (h : FusedFrameWinSlotRel (.stx w dst src off) orig) : orig = .stx w dst src off := by
  rcases h with h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩
  · exact h.symm
  all_goals cases h

private theorem fusedFrameWinSlotRel_inv_stImm {w dst off imm orig}
    (h : FusedFrameWinSlotRel (.stImm w dst off imm) orig) : orig = .stImm w dst off imm := by
  rcases h with h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩
  · exact h.symm
  all_goals cases h

private theorem fusedFrameWinSlotRel_inv_add10 {delta orig}
    (h : FusedFrameWinSlotRel (.alu64Imm .add 10 delta) orig) : orig = .alu64Imm .add 10 delta := by
  rcases h with h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩
  · exact h.symm
  all_goals cases h

@[inline] private def fusedIsFastFrameEligible (prog : PackedIrProg)
    (off : Int16) (w : MemWidth) : Bool :=
  !prog.version.manualStackFrameBump &&
  -(prog.cfg.stackFrameSize : Int) ≤ off.toInt && off.toInt + (w.bytes.toNat : Int) ≤ 0

private theorem fusedIsFastFrameEligible_bounds {q p : PackedIrProg} (h : ProgHeaderEq q p)
    {off : Int16} {w : MemWidth} (he : fusedIsFastFrameEligible q off w = true) :
    p.version.manualStackFrameBump = false ∧
    -(p.cfg.stackFrameSize : Int) ≤ off.toInt ∧ off.toInt + (w.bytes.toNat : Int) ≤ 0 := by
  simp only [fusedIsFastFrameEligible, h.version_eq, h.cfg_eq, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at he
  exact ⟨he.1.1, he.1.2, he.2⟩

/-- Erased-`Prop` accumulator for linear `RC = 1` frame & window lowering. -/
private structure FusedFrameWinAcc (p : PackedIrProg) (mprot : BitSet) where
  prog       : PackedIrProg
  hdr        : ProgHeaderEq prog p
  emptyEq    : ∀ q, (prog.getSlot q == .empty) = (p.getSlot q == .empty)
  macroTails : ∀ q, mprot.test q = true → prog.getSlot q = p.getSlot q
  slotRel    : ∀ q < p.numSlots, FusedFrameWinSlotRel (prog.getSlot q) (p.getSlot q)
  frameOk    : ∀ q, prog.getSlot q = p.getSlot q ∨ FrameOpOk p.version p.cfg (prog.getSlot q)

/-- Destructuring `RC = 1` slot writer for `FusedFrameWinAcc`. Inlined, so an operation that is written is never allocated. -/
@[inline] private def fusedFrameWinWrite {p : PackedIrProg} {mprot : BitSet}
    (acc : FusedFrameWinAcc p mprot) (pc : Nat) (op' : IrOpView)
    (hsz : 16 * pc + 16 ≤ p.slots.size) (hunp : mprot.test pc = false)
    (hwf : op'.WellFormed) (hrel : FusedFrameWinSlotRel op' (p.getSlot pc))
    (hfr : FrameOpOk p.version p.cfg op') :
    FusedFrameWinAcc p mprot :=
  match acc with
  | ⟨prog, hdr, emptyEq, macroTails, slotRel, frameOk⟩ =>
    let prog' := setSlotLinear prog pc op'
    have hprogEq : prog' = prog.setSlot pc op' := setSlotLinear_eq_setSlot prog pc op'
    have hlt' : 16 * pc + 16 ≤ prog.slots.size := by rw [hdr.slotsSz_eq]; exact hsz
    have hself : prog'.getSlot pc = op' := by
      rw [hprogEq]; exact PackedIrProg.getSlot_setSlot_self prog pc op' hlt' hwf
    ⟨prog', hprogEq ▸ hdr.setSlot pc op',
     fun q => by
       by_cases he : q = pc
       · subst he; rw [hself]; exact fusedFrameWinSlotRel_emp hrel
       · rw [hprogEq, PackedIrProg.getSlot_setSlot_ne prog pc q op' (Ne.symm he)]
         exact emptyEq q,
     fun q hq => by
       by_cases he : q = pc
       · subst he; rw [hunp] at hq; cases hq
       · rw [hprogEq, PackedIrProg.getSlot_setSlot_ne prog pc q op' (Ne.symm he)]
         exact macroTails q hq,
     fun q hq => by
       by_cases he : q = pc
       · subst he; rw [hself]; exact hrel
       · rw [hprogEq, PackedIrProg.getSlot_setSlot_ne prog pc q op' (Ne.symm he)]
         exact slotRel q hq,
     fun q => by
       by_cases he : q = pc
       · subst he; rw [hself]; exact Or.inr hfr
       · rw [hprogEq, PackedIrProg.getSlot_setSlot_ne prog pc q op' (Ne.symm he)]
         exact frameOk q⟩

/-! A memory operation by the first word of its slot: taking the slot apart would allocate it. -/

@[inline] private def fusedLo (q : PackedIrProg) (pc : Nat) : UInt64 := if 16 * pc + 16 ≤ q.slots.size then baReadU64LE q.slots (16 * pc) else 0
@[inline] private def fusedW (lo : UInt64) : MemWidth := memWidthOfU8 (IrOpView.byte1 lo)
@[inline] private def fusedOff (lo : UInt64) : Int16 := Int16.ofUInt16 (IrOpView.half2 lo)

private theorem fusedSlot (q : PackedIrProg) (pc : Nat) :
    q.getSlot pc = IrOpView.decodeSlot (fusedLo q pc) (if 16 * pc + 16 ≤ q.slots.size then baReadU64LE q.slots (16 * pc + 8) else 0) := by
  rw [Backend.Reach.getSlot_eq_words]
  unfold fusedLo
  split <;> rfl

private theorem fusedSlot_ldx {q : PackedIrProg} {pc : Nat} (h : IrOpView.byte0 (fusedLo q pc) = 7) :
    q.getSlot pc = .ldx (fusedW (fusedLo q pc)) (IrOpView.byte2 (fusedLo q pc)) (IrOpView.byte3 (fusedLo q pc)) (fusedOff (fusedLo q pc)) := by
  rw [fusedSlot]; unfold IrOpView.decodeSlot; rw [h]; rfl

private theorem fusedSlot_stx {q : PackedIrProg} {pc : Nat} (h : IrOpView.byte0 (fusedLo q pc) = 8) :
    q.getSlot pc = .stx (fusedW (fusedLo q pc)) (IrOpView.byte2 (fusedLo q pc)) (IrOpView.byte3 (fusedLo q pc)) (fusedOff (fusedLo q pc)) := by
  rw [fusedSlot]; unfold IrOpView.decodeSlot; rw [h]; rfl

private theorem fusedSlot_stImm {q : PackedIrProg} {pc : Nat} (h : IrOpView.byte0 (fusedLo q pc) = 9) :
    q.getSlot pc = .stImm (fusedW (fusedLo q pc)) (IrOpView.byte2 (fusedLo q pc)) (fusedOff (fusedLo q pc))
      (Int32.ofUInt32 (IrOpView.word0 (if 16 * pc + 16 ≤ q.slots.size then baReadU64LE q.slots (16 * pc + 8) else 0))) := by
  rw [fusedSlot]; unfold IrOpView.decodeSlot; rw [h]; rfl

/-- The access to the frame at `cur` becomes one of the frame. -/
@[inline] private def fusedLowerFrame {p : PackedIrProg} {mprot : BitSet} (hsz : p.slots.size = 16 * p.numSlots) (acc : FusedFrameWinAcc p mprot)
    (cur : Nat) (hunp : mprot.test cur = false) (hel : fusedIsFastFrameEligible acc.prog (fusedOff (fusedLo acc.prog cur)) (fusedW (fusedLo acc.prog cur)) = true) :
    FusedFrameWinAcc p mprot :=
  if hpc : cur < acc.prog.numSlots then
    have hpcP : cur < p.numSlots := by rw [← acc.hdr.numSlots_eq]; exact hpc
    have hslot : 16 * cur + 16 ≤ p.slots.size := by rw [hsz]; omega
    let lo := fusedLo acc.prog cur
    if h7 : IrOpView.byte0 lo = 7 then
     if hb : IrOpView.byte3 lo = 10 then
      have horig : p.getSlot cur = .ldx (fusedW lo) (IrOpView.byte2 lo) 10 (fusedOff lo) :=
        fusedFrameWinSlotRel_inv_ldx (hb ▸ fusedSlot_ldx h7 ▸ acc.slotRel cur hpcP)
      fusedFrameWinWrite acc cur (.fastFrameLoad (fusedW lo) (IrOpView.byte2 lo) (fusedOff lo)) hslot hunp trivial
        (Or.inr (Or.inl ⟨_, _, _, horig, rfl⟩)) (fusedIsFastFrameEligible_bounds acc.hdr hel)
     else acc
    else if h8 : IrOpView.byte0 lo = 8 then
     if hb : IrOpView.byte2 lo = 10 then
      have horig : p.getSlot cur = .stx (fusedW lo) 10 (IrOpView.byte3 lo) (fusedOff lo) :=
        fusedFrameWinSlotRel_inv_stx (hb ▸ fusedSlot_stx h8 ▸ acc.slotRel cur hpcP)
      fusedFrameWinWrite acc cur (.fastFrameStoreReg (fusedW lo) (IrOpView.byte3 lo) (fusedOff lo)) hslot hunp trivial
        (Or.inr (Or.inr (Or.inl ⟨_, _, _, horig, rfl⟩))) (fusedIsFastFrameEligible_bounds acc.hdr hel)
     else acc
    else if h9 : IrOpView.byte0 lo = 9 then
     if hb : IrOpView.byte2 lo = 10 then
      have horig : p.getSlot cur = .stImm (fusedW lo) 10 (fusedOff lo) _ :=
        fusedFrameWinSlotRel_inv_stImm (hb ▸ fusedSlot_stImm h9 ▸ acc.slotRel cur hpcP)
      fusedFrameWinWrite acc cur (.fastFrameStoreImm (fusedW lo) (fusedOff lo)
          (Int32.ofUInt32 (IrOpView.word0 (if 16 * cur + 16 ≤ acc.prog.slots.size then baReadU64LE acc.prog.slots (16 * cur + 8) else 0)))) hslot hunp trivial
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, horig, rfl⟩)))) (fusedIsFastFrameEligible_bounds acc.hdr hel)
     else acc
    else acc
  else acc

/-- The access at `pc` goes through window `ws`, whose run begins at `minOff`. -/
@[inline] private def fusedLowerWin {p : PackedIrProg} {mprot : BitSet} (hsz : p.slots.size = 16 * p.numSlots) (acc : FusedFrameWinAcc p mprot)
    (pc : Nat) (hunp : mprot.test pc = false) (ws : UInt8) (hws : ws.toNat < 2) (minOff : Int) : FusedFrameWinAcc p mprot :=
  if hpc : pc < acc.prog.numSlots then
    have hpcP : pc < p.numSlots := by rw [← acc.hdr.numSlots_eq]; exact hpc
    have hslot : 16 * pc + 16 ≤ p.slots.size := by rw [hsz]; omega
    let lo := fusedLo acc.prog pc
    let dInt := (fusedOff lo).toInt - minOff
    if 0 ≤ dInt && dInt < 65536 then
      let delta := dInt.toNat.toUInt16
      if h7 : IrOpView.byte0 lo = 7 then
        have horig := fusedFrameWinSlotRel_inv_ldx (fusedSlot_ldx h7 ▸ acc.slotRel pc hpcP)
        fusedFrameWinWrite acc pc (.fastWinLoad ws (fusedW lo) (IrOpView.byte2 lo) (IrOpView.byte3 lo) (fusedOff lo) delta) hslot hunp hws
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ws, _, _, _, _, _, hws, horig, rfl⟩)))))) trivial
      else if h8 : IrOpView.byte0 lo = 8 then
        have horig := fusedFrameWinSlotRel_inv_stx (fusedSlot_stx h8 ▸ acc.slotRel pc hpcP)
        fusedFrameWinWrite acc pc (.fastWinStoreReg ws (fusedW lo) (IrOpView.byte2 lo) (IrOpView.byte3 lo) (fusedOff lo) delta) hslot hunp hws
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ws, _, _, _, _, _, hws, horig, rfl⟩))))))) trivial
      else if h9 : IrOpView.byte0 lo = 9 then
        have horig := fusedFrameWinSlotRel_inv_stImm (fusedSlot_stImm h9 ▸ acc.slotRel pc hpcP)
        fusedFrameWinWrite acc pc (.fastWinStoreImm ws (fusedW lo) (IrOpView.byte2 lo) (fusedOff lo) delta
            (Int32.ofUInt32 (IrOpView.word0 (if 16 * pc + 16 ≤ acc.prog.slots.size then baReadU64LE acc.prog.slots (16 * pc + 8) else 0)))) hslot hunp hws
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ws, _, _, _, _, _, hws, horig, rfl⟩))))))) trivial
      else acc
    else acc
  else acc

private structure FusedWinRun where
  base    : Reg
  firstPc : UInt32
  lastPc  : UInt32
  minOff  : Int32
  maxEnd  : Int32
  count   : UInt32
  deriving Inhabited

@[inline] private def noFusedRunId : UInt32 := 0xFFFFFFFF

/-- A closed replicated array is persistent. Allocate on demand with a
    runtime length so the first recorded run owns all eleven entries. -/
@[noinline] private def ensureRunTable (runs : Array UInt32) (n : Nat) : Array UInt32 :=
  if runs.size == n then runs else Array.replicate n noFusedRunId

@[inline] private def fusedWinOpDefMask (op : IrOpView) : UInt16 :=
  match op with
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .lddw dst _ | .ldx _ dst _ _ | .fastFrameLoad _ dst _ | .fastWinLoad _ _ dst _ _ _
  | .fusedCmpBranch _ _ _ _ dst _ _ _ _ => regBit dst
  | .frameBump _ => regBit 10
  | .callImm _ | .callSyscall _ | .callReg _ => callClobberMask
  | .macroOp kind _ _ _ r0 r1 r2 _ _ _ =>
    match kind with
    | .u128Add | .u128Sub => regBit r0 ||| regBit r1
    | .winLoadPair64 => regBit r1 ||| regBit r2
    | .pubkeyEqBranch | .winStorePair64 => 0
    | _ => regBit r0
  | _ => 0

private def fusedCloseDefRunsLoop (defMask : UInt16) : Nat → Array UInt32 → Array UInt32
  | 0, rr => rr
  | r + 1, rr =>
    let rr1 := if (defMask &&& ((1 : UInt16) <<< r.toUInt16)) != 0 then rr.set! r noFusedRunId else rr
    fusedCloseDefRunsLoop defMask r rr1

@[inline] private def fusedCloseDefRuns (regRun : Array UInt32) (defMask : UInt16) : Array UInt32 :=
  if defMask != 0 && regRun.size == 11 then fusedCloseDefRunsLoop defMask 11 regRun else regRun

/-- A write to register `d` ends its run. -/
@[inline] private def fusedCloseReg (regRun : Array UInt32) (d : Reg) : Array UInt32 :=
  if regRun.size == 11 && d < 11 && regRun[d.toNat]! != noFusedRunId then regRun.set! d.toNat noFusedRunId else regRun

private def assignFusedRunWinsLoop (runs : Array FusedWinRun) :
    Nat → Nat → ByteArray →
    UInt32 → UInt32 → UInt32 → UInt32 →
    UInt32 → UInt32 → UInt32 → UInt32 → ByteArray
  | 0, _, runWin, _, _, _, _, _, _, _, _ => runWin
  | rem + 1, rid, runWin, w0Start, w0End, w0Cnt, w0Rid, w1Start, w1End, w1Cnt, w1Rid =>
    let r := runs[rid]!
    if r.count ≥ 1 then
      if w0Rid == noFusedRunId || w0End < r.firstPc then
        assignFusedRunWinsLoop runs rem (rid + 1) (runWin.set! rid 1)
          r.firstPc r.lastPc r.count rid.toUInt32 w1Start w1End w1Cnt w1Rid
      else if w1Rid == noFusedRunId || w1End < r.firstPc then
        assignFusedRunWinsLoop runs rem (rid + 1) (runWin.set! rid 2)
          w0Start w0End w0Cnt w0Rid r.firstPc r.lastPc r.count rid.toUInt32
      else if w0Cnt < w1Cnt || (w0Cnt == w1Cnt && w0Start ≤ w1Start) then
        assignFusedRunWinsLoop runs rem (rid + 1) (runWin.set! rid 1)
          r.firstPc r.lastPc r.count rid.toUInt32 w1Start w1End w1Cnt w1Rid
      else
        assignFusedRunWinsLoop runs rem (rid + 1) (runWin.set! rid 2)
          w0Start w0End w0Cnt w0Rid r.firstPc r.lastPc r.count rid.toUInt32
    else
      assignFusedRunWinsLoop runs rem (rid + 1) runWin
        w0Start w0End w0Cnt w0Rid w1Start w1End w1Cnt w1Rid

/-- Non-evicting count-aware LRU 2-slot (`win0`, `win1`) interval coloring over the group's
    `r0..r10` memory runs. Every run receives `1` (`win0`) or `2` (`win1`) without ever zeroing an
    earlier overlapping run back to slow `translateLoad`/`translateStore`; when both slots are live,
    the lower-count slot (tie-broken by older start PC) is displaced so short runs never starve
    hot multi-access runs. -/
private def assignFusedRunWins (runs : Array FusedWinRun) : ByteArray :=
  assignFusedRunWinsLoop runs runs.size 0 (zeroByteArray runs.size) 0 0 0 noFusedRunId 0 0 0 noFusedRunId

/-- Pass 2 (ONLY runs on the few candidate PCs `winPcs` when `runs.size > 0`):
    rewrites selected non-`r10` memory accesses to `.fastWin*` IN PLACE (`RC = 1`). -/
private def fusedRewriteWinCandsLoop {p : PackedIrProg} {mprot : BitSet}
    (hsz : p.slots.size = 16 * p.numSlots)
    (winPcs winRunIds : Array UInt32) (runs : Array FusedWinRun) (runWin : ByteArray) :
    Nat → Nat → FusedFrameWinAcc p mprot → FusedFrameWinAcc p mprot
  | 0, _, acc => acc
  | rem + 1, idx, acc =>
    if idx < winPcs.size && idx < winRunIds.size then
      let pc := winPcs[idx]!.toNat
      let rid := winRunIds[idx]!.toNat
      let tag := if rid < runs.size && rid < runWin.size then runWin.get! rid else 0
      let acc' :=
        if tag == 1 || tag == 2 then
          if hunp : mprot.test pc = false then
            let ws : UInt8 := if tag == 1 then 0 else 1
            fusedLowerWin hsz acc pc hunp ws (by dsimp only [ws]; split <;> decide) runs[rid]!.minOff.toInt
          else acc
        else acc
      fusedRewriteWinCandsLoop hsz winPcs winRunIds runs runWin rem (idx + 1) acc'
    else acc

/-- Consume a block's candidates at the end of its scan. Only the updated program
    crosses the block boundary, including for blocks without memory accesses. -/
@[inline] private def finishFusedBlock {p : PackedIrProg} {mprot : BitSet}
    (hsz : p.slots.size = 16 * p.numSlots) (acc : FusedFrameWinAcc p mprot)
    (runs : Array FusedWinRun) (winPcs winRunIds : Array UInt32) : FusedFrameWinAcc p mprot :=
  if runs.isEmpty then acc else
    let runWin := assignFusedRunWins runs
    fusedRewriteWinCandsLoop hsz winPcs winRunIds runs runWin winPcs.size 0 acc

/-- Pass 1 over one block or a group of fallthroughs `[cur, endPc)`:
    - Reads `acc.prog.getSlot cur` ONCE (`0` `p` retention at runtime!),
    - Lowers fixed-frame `r10` ops in `[-stackFrameSize, -w]` to `.fastFrame*` and `.frameBump` IN PLACE (`RC = 1`),
    - Coalesces all remaining `r0..r10` memory ops (including `[r10 + off >= 0]` caller stack-arg accesses
      and `v1`/`v2` dynamic-frame `[r10 + off]` accesses) into dual-window runs! -/
private def fusedScanAndLowerFrameLoop {p : PackedIrProg} {mprot : BitSet}
    (hsz : p.slots.size = 16 * p.numSlots) (endPc : Nat) :
    Nat → Nat → FusedFrameWinAcc p mprot →
    Array UInt32 → Array FusedWinRun → Array UInt32 → Array UInt32 →
    FusedFrameWinAcc p mprot
  | 0, _, acc, _, runs, winPcs, winRunIds => finishFusedBlock hsz acc runs winPcs winRunIds
  | rem + 1, cur, acc, regRun, runs, winPcs, winRunIds =>
    if cur < endPc then
      -- A conditional inside a group preserves all bases. Definitions
      -- still close the corresponding run, calls and jumps close all runs.
      let pos := 16 * cur
      let lo := if pos + 16 ≤ acc.prog.slots.size then baReadU64LE acc.prog.slots pos else 0
      let tag := IrOpView.byte0 lo
      let dst := IrOpView.byte2 lo
      if (tag == 1 && dst != 10) || (2 ≤ tag && tag ≤ 6) then
        let regRun := fusedCloseReg regRun dst
        let stride := if tag == 6 then 2 else 1
        fusedScanAndLowerFrameLoop hsz endPc rem (cur + stride) acc regRun runs winPcs winRunIds
      else if 10 ≤ tag && tag ≤ 18 then
        let keep := 11 ≤ tag && tag ≤ 14 && cur + 1 < endPc
        fusedScanAndLowerFrameLoop hsz endPc rem (cur + 1) acc (if keep then regRun else #[]) runs winPcs winRunIds
      else if 7 ≤ tag && tag ≤ 9 then
        let lo := fusedLo acc.prog cur
        let base := if tag == 7 then IrOpView.byte3 lo else dst
        let prot := mprot.test cur
        let inFrame := if base == 10 then fusedIsFastFrameEligible acc.prog (fusedOff lo) (fusedW lo) else false
        if hfr : (inFrame && !prot) = true then
          have hf := Bool.and_eq_true_iff.mp hfr
          have hp : mprot.test cur = false := by simpa using hf.2
          have he : fusedIsFastFrameEligible acc.prog (fusedOff (fusedLo acc.prog cur)) (fusedW (fusedLo acc.prog cur)) = true := by
            have := hf.1; dsimp only [inFrame] at this; split at this <;> first | exact this | cases this
          let regRun := if tag == 7 then fusedCloseReg regRun dst else regRun
          fusedScanAndLowerFrameLoop hsz endPc rem (cur + 1) (fusedLowerFrame hsz acc cur hp he) regRun runs winPcs winRunIds
        -- All remaining accesses are candidates for a window (`regRun` is made at the first one).
        -- When `enableStackFrameGaps = true` (legacy gapped `v0`), region 2 (`roTbl[2]`/`wrTbl[2]`) has
        -- `eff_len = 0`, so `r10` accesses stay raw `.ldx`/`.stx` rather than missing to `coldDeopt`.
        else if (if prot then false else if base == 10 then !acc.prog.cfg.enableStackFrameGaps else decide (base < 10)) then
          let regRun := ensureRunTable regRun 11
          let curRid := regRun[base.toNat]!
          let offI := (fusedOff lo).toInt
          let endI := offI + ((fusedW lo).bytes.toNat : Int)
          let r := if curRid != noFusedRunId && curRid.toNat < runs.size then runs[curRid.toNat]!
            else { base, firstPc := cur.toUInt32, lastPc := cur.toUInt32, minOff := 0, maxEnd := 0, count := 0 }
          let newMin := if r.count == 0 || offI < r.minOff.toInt then offI else r.minOff.toInt
          let newMax := if r.count == 0 || endI > r.maxEnd.toInt then endI else r.maxEnd.toInt
          if r.count != 0 && newMax - newMin ≤ maxCheckSpan then
            let runs := runs.set! curRid.toNat
              { r with lastPc := cur.toUInt32, minOff := Int32.ofInt newMin, maxEnd := Int32.ofInt newMax, count := r.count + 1 }
            fusedScanAndLowerFrameLoop hsz endPc rem (cur + 1) acc (if tag == 7 then fusedCloseReg regRun dst else regRun)
              runs (winPcs.push cur.toUInt32) (winRunIds.push curRid)
          else
            let rid := runs.size.toUInt32
            let runs := runs.push { base, firstPc := cur.toUInt32, lastPc := cur.toUInt32, minOff := Int32.ofInt offI, maxEnd := Int32.ofInt endI, count := 1 }
            let regRun := regRun.set! base.toNat rid
            fusedScanAndLowerFrameLoop hsz endPc rem (cur + 1) acc (if tag == 7 then fusedCloseReg regRun dst else regRun)
              runs (winPcs.push cur.toUInt32) (winRunIds.push rid)
        else
          fusedScanAndLowerFrameLoop hsz endPc rem (cur + 1) acc (if tag == 7 then fusedCloseReg regRun dst else regRun) runs winPcs winRunIds
      else
        let op := acc.prog.getSlot cur
        let stride := op.slotSpan
        let acc1 : FusedFrameWinAcc p mprot :=
          if hpc : cur < acc.prog.numSlots then
            if hunp : mprot.test cur = false then
              have hpcP : cur < p.numSlots := by rw [← acc.hdr.numSlots_eq]; exact hpc
              have hslot : 16 * cur + 16 ≤ p.slots.size := by rw [hsz]; omega
              match hop : op with
              | .alu64Imm .add 10 delta =>
                if hman : acc.prog.version.manualStackFrameBump then
                  have horig : p.getSlot cur = .alu64Imm .add 10 delta :=
                    fusedFrameWinSlotRel_inv_add10 (hop ▸ acc.slotRel cur hpcP)
                  fusedFrameWinWrite acc cur (.frameBump delta) hslot hunp trivial
                    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨delta, horig, rfl⟩))))) (acc.hdr.version_eq ▸ hman)
                else acc
              | _ => acc
            else acc
          else acc
        let regRun1 :=
          if regRun.size == 11 then
            if cfgOpIsTerminator op then #[] else fusedCloseDefRuns regRun (fusedWinOpDefMask op)
          else regRun
        fusedScanAndLowerFrameLoop hsz endPc rem (cur + stride) acc1 regRun1 runs winPcs winRunIds
    else
      finishFusedBlock hsz acc runs winPcs winRunIds

private def fusedFrameWinBlocksLoop {p : PackedIrProg} {mprot : BitSet}
    (starts ends : Array UInt32) (hsz : p.slots.size = 16 * p.numSlots) :
    Nat → Nat → FusedFrameWinAcc p mprot → FusedFrameWinAcc p mprot
  | 0, _, acc => acc
  | rem + 1, b, acc =>
    if b < starts.size && b < ends.size then
      let s := starts[b]!.toNat
      let e := ends[b]!.toNat
      let next := fusedScanAndLowerFrameLoop hsz e (e - s) s acc #[] #[] #[] #[]
      fusedFrameWinBlocksLoop starts ends hsz rem (b + 1) next
    else acc

@[inline] private def initialFrameWin (p : PackedIrProg) (mprot : BitSet) : FusedFrameWinAcc p mprot := {
    prog := p
    hdr := ProgHeaderEq.refl p
    emptyEq := fun _ => rfl
    macroTails := fun _ _ => rfl
    slotRel := fun _ _ => Or.inl rfl
    frameOk := fun _ => Or.inl rfl
  }

/-- Run linear `RC = 1` frame lowering + candidate-only dual-window coalescing reusing `(cfg, mprot)`. -/
@[noinline] private def lowerBlocks (p : PackedIrProg) (starts ends : Array UInt32)
    (count : Nat) (mprot : BitSet)
    (hsz : p.slots.size = 16 * p.numSlots) : FusedFrameWinAcc p mprot :=
  fusedFrameWinBlocksLoop starts ends hsz count 0 (initialFrameWin p mprot)

@[inline] private def runFusedFrameWinAccWith (p : PackedIrProg) (cfg : CfgSummary) (mprot : BitSet)
    (hsz : p.slots.size = 16 * p.numSlots) : FusedFrameWinAcc p mprot :=
  lowerBlocks p cfg.blockStart cfg.blockEnd cfg.numBlocks mprot hsz

private theorem stepOpView_fusedFrameWinRel (p' p : PackedIrProg) (sys : SyscallHandler)
    (op' op : IrOpView) (st : PackedIrState)
    (hhdr : ProgHeaderEq p' p)
    (hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty))
    (hmprot : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, op = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
      p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3))
    (hvalid : PackedIrStateValid st) (hrel : FusedFrameWinSlotRel op' op) :
    stepOpView p' sys op' st false = stepOpView p sys op st false := by
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  have hwinValid : ∀ ws lw, st.getWin ws = some lw → WinValid { st.vm with cu := st.vm.cu - 1 } lw := by
    intro ws lw hw
    unfold PackedIrState.getWin at hw
    have hv0 : WinValid st.vm lw := by
      split at hw
      · exact hvalid.1 lw hw
      · exact hvalid.2 lw hw
    exact winValid_of_memLayoutEq hv0 rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hrel with rfl | ⟨w, dst, off, rfl, rfl⟩ | ⟨w, src, off, rfl, rfl⟩ |
    ⟨w, off, imm, rfl, rfl⟩ | ⟨delta, rfl, rfl⟩ |
    ⟨ws, w, dst, base, off, delta, _, rfl, rfl⟩ |
    ⟨ws, w, base, src, off, delta, _, rfl, rfl⟩ |
    ⟨ws, w, base, off, delta, imm, _, rfl, rfl⟩
  · exact stepOpView_congr_prog p' p sys op' st false hhdr hemp hmprot
  · simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, Bool.false_and]
  · simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, Bool.false_and]
  · simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, Bool.false_and]
  · simp only [stepOpView, evalAlu64, IrOpView.slotSpan, Bool.false_and]
  · simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, hgr, Bool.false_and]
    cases hgap : p.cfg.enableStackFrameGaps with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hld : execFastWinLoad { st.vm with cu := st.vm.cu - 1 } (st.getWin ws) w base off delta =
          st.vm.mem.loadWithCfg p.cfg w (st.vm.getReg base + sextInt64 off.toInt) := by
        rw [execFastWinLoad_eq_load _ _ (hwinValid ws)]
        unfold GuestMem.loadWithCfg; simp [hgap, hgr]
      rw [hld]
  · simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, hgr, Bool.false_and]
    cases hgap : p.cfg.enableStackFrameGaps with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hst : execFastWinStore { st.vm with cu := st.vm.cu - 1 } (st.getWin ws) w base off delta (st.vm.getReg src) =
          st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg base + sextInt64 off.toInt) (st.vm.getReg src) := by
        rw [execFastWinStore_eq_store _ _ (hwinValid ws)]
        unfold GuestMem.storeWithCfg; simp [hgap, hgr]
      rw [hst]
  · simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, hgr, Bool.false_and]
    cases hgap : p.cfg.enableStackFrameGaps with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hst : execFastWinStore { st.vm with cu := st.vm.cu - 1 } (st.getWin ws) w base off delta (sext32To64 imm) =
          st.vm.mem.storeWithCfg p.cfg w (st.vm.getReg base + sextInt64 off.toInt) (sext32To64 imm) := by
        rw [execFastWinStore_eq_store _ _ (hwinValid ws)]
        unfold GuestMem.storeWithCfg; simp [hgap, hgr]
      rw [hst]

private theorem fusedFrameWinAcc_sound (p : PackedIrProg) (mprot : BitSet)
    (hmprot : FusedMacroProtectedSpec p mprot) (hsz : p.slots.size = 16 * p.numSlots)
    (acc : FusedFrameWinAcc p mprot) (sys : SyscallHandler) (fuel : Nat) (vm : VmState) :
    OutcomeObsEq (packedSemantics.runFuel acc.prog sys fuel vm)
                 (packedSemantics.runFuel p sys fuel vm) := by
  let p' := acc.prog
  let R : PackedIrState → PackedIrState → Prop := fun st1 st2 =>
    st1 = st2 ∧ PackedIrStateValid st2
  apply runFuel_obsEq_of_stepRel R (fun _ _ h => congrArg PackedIrState.vm h.1)
  · intro st st2 ⟨hstEq, hval⟩
    subst hstEq
    have hstepEq : stepPackedIr p' sys st = stepPackedIr p sys st := by
      unfold stepPackedIr
      rw [acc.hdr.numSlots_eq, acc.hdr.isLeader_eq, acc.emptyEq,
          acc.hdr.version_eq, acc.hdr.rawText_eq]
      split; · rfl
      split; · rfl
      rename_i hcu hpcGe
      have hpcLt : st.vm.pc < p.numSlots := by omega
      split
      · split; · rfl
        cases decodeAtWithMode p.version p.rawText st.vm.pc p.version.staticSyscalls with
        | error _ => rfl
        | ok insn =>
          exact stepOpView_congr_prog p' p sys (IrOpView.ofInsn insn) st true acc.hdr acc.emptyEq
            (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases insn <;> cases h)
      · have hval0 : PackedIrStateValid { st with coldMidBlock := false } := hval
        exact stepOpView_fusedFrameWinRel p' p sys (p'.getSlot st.vm.pc) (p.getSlot st.vm.pc)
          { st with coldMidBlock := false } acc.hdr acc.emptyEq
          (fun hm => by
            have hmp := hmprot st.vm.pc hpcLt hm
            have hslot : ∀ q, (q < p.numSlots → mprot.test q = true) → p'.getSlot q = p.getSlot q := fun q hq => by
              by_cases hltq : q < p.numSlots
              · exact acc.macroTails q (hq hltq)
              · unfold PackedIrProg.getSlot PackedIrProg.getSlotRaw
                rw [acc.hdr.slotsSz_eq]
                have hge : ¬ (16 * q + 16 ≤ p.slots.size) := by rw [hsz]; omega
                simp [hge]
            exact ⟨hslot _ hmp.1, hslot _ hmp.2⟩)
          hval0 (acc.slotRel st.vm.pc hpcLt)
    rw [hstepEq]
    cases hres : stepPackedIr p sys st with
    | halt c v => exact ⟨rfl, rfl⟩
    | haltSpan e c v sv => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
    | cont st' =>
      exact ⟨rfl, (stepPackedIr_preserves_valid p sys (st := st) (st' := st') hval).1 hres⟩
    | contSpan e st' sv =>
      exact ⟨rfl, ⟨rfl, ((stepPackedIr_preserves_valid p sys (st := st) (st' := st') hval).2.1 e sv hres).1⟩, fun _ => rfl⟩
  · exact ⟨rfl, ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩⟩

/-- Execute the single-CFG fused IR optimization pipeline:
    1. Compute `(cfg, flow, mprot)` **ONCE** (`buildFusedCfg`, `buildExactFlow`, `buildFusedMacroProt`).
    2. Run 4-way fused forward RPO transducer (`copyProp ⊗ affineOrigins ⊗ spillForward ⊗ redStoreElim`) in ONE walk.
    3. Run linear `RC = 1` `r10` frame lowering + candidate-only dual-window coalescing reusing `(cfg, mprot)`.
    4. Run `DomWindowHoist.rewriteDomWindowsWith` reusing the SAME `(cfg, flow)`.
    5. Run `DeadStoreAndCopyDce.deadDefElimPass` (`FastLiveness` sparse worklist). -/
private def runOptimizePackedFused (quick : Bool) (p : PackedIrProg) : PackedIrProg :=
  if h : p.slots.size = 16 * p.numSlots ∧ p.numSlots < 2 ^ 32 then
    let cfg := buildFusedCfg p
    let flow := buildExactFlow p cfg
    let mprot := buildFusedMacroProt p
    have hbw := buildFusedCfg_blocks_wf p h.2
    have hdisj := buildFusedCfg_blocks_disjoint p h.2
    have hflow := buildExactFlow_sound p cfg
    let acc1 := runHeaderRpoAccWith snapshotSpec walkForward walkForward_eq p cfg flow hflow mprot h.1 h.2
      ⟨hbw.1, hbw.2.1, hbw.2.2.2⟩ hdisj
    let p1 := acc1.prog
    have hhdr1 := acc1.inv.hdr
    have hsz1 : p1.slots.size = 16 * p1.numSlots := by rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
    -- Branch before lowering. Quick can release ExactFlow, the RPO
    -- order and the dense PC-to-block index at this ownership boundary.
    if quick then (runFusedFrameWinAccWith p1 cfg mprot hsz1).prog
    else
      let p2 := (runFusedFrameWinAccWith p1 cfg mprot hsz1).prog
      DeadStoreAndCopyDce.deadDefElimPass.run (rewriteDomWindowsWith p2 cfg flow)
  else p

/-- **Single-CFG Fused IR Optimization Pipeline (`optimizePackedFused`):**
    Verified zero-validator composition of all 7 IR optimization passes (`copyProp`,
    `affineOrigins`, `spillForward`, `redStoreElim`, `frameAndWindowRce`, `domWindowHoist`,
    `deadDefElim`) sharing ONE `(cfg, flow, mprot)` build and ONE fused 4-way RPO walk. -/
private def fusedPass (quick : Bool) : VerifiedPackedPass packedSemantics.runFuel where
  name       := if quick then "optimizePackedQuick" else "optimizePackedFused"
  run        := runOptimizePackedFused quick
  entryPc_eq := fun p => by
    unfold runOptimizePackedFused
    split
    · rename_i h
      dsimp only
      let cfg := buildFusedCfg p
      let flow := buildExactFlow p cfg
      let mprot := buildFusedMacroProt p
      have hbw := buildFusedCfg_blocks_wf p h.2
      have hdisj := buildFusedCfg_blocks_disjoint p h.2
      have hflow := buildExactFlow_sound p cfg
      let acc1 := runHeaderRpoAccWith snapshotSpec walkForward walkForward_eq p cfg flow hflow mprot h.1 h.2
        ⟨hbw.1, hbw.2.1, hbw.2.2.2⟩ hdisj
      have hhdr1 := acc1.inv.hdr
      have hsz1 : acc1.prog.slots.size = 16 * acc1.prog.numSlots := by rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
      let acc2 := runFusedFrameWinAccWith acc1.prog cfg mprot hsz1
      have hrel3 := rewriteDomWindowsWith_rel acc2.prog cfg flow
      split
      · exact acc2.hdr.entryPc_eq.trans hhdr1.entryPc_eq
      rw [DeadStoreAndCopyDce.deadDefElimPass.entryPc_eq, hrel3.hdr.entryPc_eq, acc2.hdr.entryPc_eq, hhdr1.entryPc_eq]
    · rfl
  wf         := fun p hwf => by
    unfold runOptimizePackedFused
    split
    · rename_i h
      dsimp only
      let cfg := buildFusedCfg p
      let flow := buildExactFlow p cfg
      let mprot := buildFusedMacroProt p
      have hbw := buildFusedCfg_blocks_wf p h.2
      have hdisj := buildFusedCfg_blocks_disjoint p h.2
      have hflow := buildExactFlow_sound p cfg
      let acc1 := runHeaderRpoAccWith snapshotSpec walkForward walkForward_eq p cfg flow hflow mprot h.1 h.2
        ⟨hbw.1, hbw.2.1, hbw.2.2.2⟩ hdisj
      have hhdr1 := acc1.inv.hdr
      have hsz1 : acc1.prog.slots.size = 16 * acc1.prog.numSlots := by rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
      let acc2 := runFusedFrameWinAccWith acc1.prog cfg mprot hsz1
      have hrel3 := rewriteDomWindowsWith_rel acc2.prog cfg flow
      split
      · exact acc2.hdr.wf (hhdr1.wf hwf)
      exact DeadStoreAndCopyDce.deadDefElimPass.wf _ (hrel3.wf (acc2.hdr.wf (hhdr1.wf hwf)))
    · exact hwf
  sound      := fun p sys hsys fuel vm hentry => by
    unfold runOptimizePackedFused
    split
    · rename_i h
      dsimp only
      let cfg := buildFusedCfg p
      let flow := buildExactFlow p cfg
      let mprot := buildFusedMacroProt p
      have hbw := buildFusedCfg_blocks_wf p h.2
      have hdisj := buildFusedCfg_blocks_disjoint p h.2
      have hflow := buildExactFlow_sound p cfg
      have hmprot := buildFusedMacroProt_spec p
      let acc1 := runHeaderRpoAccWith snapshotSpec walkForward walkForward_eq p cfg flow hflow mprot h.1 h.2
        ⟨hbw.1, hbw.2.1, hbw.2.2.2⟩ hdisj
      have hhdr1 := acc1.inv.hdr
      have hsz1 : acc1.prog.slots.size = 16 * acc1.prog.numSlots := by rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
      have hmprot1 : FusedMacroProtectedSpec acc1.prog mprot :=
        macroProtected_of_headerRpo snapshotSpec p cfg flow mprot acc1 hmprot
      let acc2 := runFusedFrameWinAccWith acc1.prog cfg mprot hsz1
      have hrel3 := rewriteDomWindowsWith_rel acc2.prog cfg flow
      have h1 := headerRpoAcc_sound snapshotSpec p cfg flow hflow mprot hmprot h.1 acc1 sys hsys fuel vm hentry
      have h2 := fusedFrameWinAcc_sound acc1.prog mprot hmprot1 hsz1 acc2 sys fuel vm
      split
      · exact OutcomeObsEq.trans h2 h1
      have h3 := winReindexRel_sound hrel3 sys fuel vm
      have hentry3 : EntryState (rewriteDomWindowsWith acc2.prog cfg flow) vm :=
        EntryState.transport (hrel3.hdr.entryPc_eq.trans (acc2.hdr.entryPc_eq.trans hhdr1.entryPc_eq)) hentry
      have h4 := DeadStoreAndCopyDce.deadDefElimPass.sound
        (rewriteDomWindowsWith acc2.prog cfg flow) sys hsys fuel vm hentry3
      exact OutcomeObsEq.trans h4 (OutcomeObsEq.trans h3 (OutcomeObsEq.trans h2 h1))
    · exact OutcomeObsEq.refl _

private theorem fusedPass_numSlots_eq (quick : Bool) (p : PackedIrProg) :
    ((fusedPass quick).run p).numSlots = p.numSlots := by
  change (runOptimizePackedFused quick p).numSlots = p.numSlots
  unfold runOptimizePackedFused
  split
  · rename_i h
    dsimp only
    let cfg := buildFusedCfg p
    let flow := buildExactFlow p cfg
    let mprot := buildFusedMacroProt p
    have hbw := buildFusedCfg_blocks_wf p h.2
    have hdisj := buildFusedCfg_blocks_disjoint p h.2
    have hflow := buildExactFlow_sound p cfg
    let acc1 := runHeaderRpoAccWith snapshotSpec walkForward walkForward_eq p cfg flow hflow mprot h.1 h.2
      ⟨hbw.1, hbw.2.1, hbw.2.2.2⟩ hdisj
    have hhdr1 := acc1.inv.hdr
    have hsz1 : acc1.prog.slots.size = 16 * acc1.prog.numSlots := by rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
    let acc2 := runFusedFrameWinAccWith acc1.prog cfg mprot hsz1
    have hrel3 := rewriteDomWindowsWith_rel acc2.prog cfg flow
    split
    · exact acc2.hdr.numSlots_eq.trans hhdr1.numSlots_eq
    rw [DeadStoreAndCopyDce.deadDefElimPass_numSlots_eq, hrel3.hdr.numSlots_eq, acc2.hdr.numSlots_eq, hhdr1.numSlots_eq]
  · rfl

/-- One fused forward RPO walk and local frame/window lowering (Stage 2 of `OptPreset.full`). -/
def optimizePackedForwardWin := fusedPass true

theorem optimizePackedForwardWin_numSlots_eq (p : PackedIrProg) :
    (optimizePackedForwardWin.run p).numSlots = p.numSlots :=
  fusedPass_numSlots_eq true p

/-- A compare group ends in a conditional or a return. Keep its one
    or two input pointers live until the branch. -/
@[inline] private def compareEnd (tag : UInt8) : Bool :=
  (11 ≤ tag && tag ≤ 14) || tag == 18

/-- Match complete load/compare groups. A shared minimum on an unrelated
    path can turn an exact singleton into a slow replay at a join. Public
    leaders stay in the program and the backend independently checks each
    private fallthrough before bypassing any probe. -/
@[inline] private def quickLoadContinuation (p : PackedIrProg) (pc : Nat) : Bool :=
  let i := 16 * pc
  let slots := p.slots
  if i < 32 || i + 32 > slots.size || slots.get! i != 7 then false else
  let branch := slots.get! (i - 16)
  let last := i - 32
  if branch < 11 || branch > 14 || slots.get! last != 7 then false else
  let a := slots.get! (last + 3)
  let b := slots.get! (i + 3)
  if a ≥ 10 || b ≥ 10 then false else
  if p.isLeader (pc - 2) then
    a == b && slots.get! (last + 2) != a && slots.get! (i + 2) != a &&
      compareEnd (slots.get! (i + 16))
  else
    let first := i - 48
    if i < 48 || i + 48 > slots.size || !p.isLeader (pc - 3) ||
        slots.get! first != 7 || slots.get! (i + 16) != 7 ||
        !compareEnd (slots.get! (i + 32)) then false else
    let c := slots.get! (first + 3)
    let d := slots.get! (i + 19)
    let keeps := fun (pos : Nat) => slots.get! (pos + 2) != a && slots.get! (pos + 2) != c
    c < 10 && c != a && ((c == b && a == d) || (a == b && c == d)) &&
      keeps first && keeps last && keeps i && keeps (i+16)

/-- Lower each group up to the next independent leader. The header invariant
    preserves the leader bitmap across all slot rewrites. A start of `n`
    means no leader has been seen, so a prefix before the first stays untouched. -/
private def quickLowerLoop {p : PackedIrProg} {mprot : BitSet}
    (hsz : p.slots.size = 16 * p.numSlots) (n : Nat) :
    Nat → Nat → Nat → FusedFrameWinAcc p mprot → FusedFrameWinAcc p mprot
  | 0, _, start, acc =>
    if start < n then fusedScanAndLowerFrameLoop hsz n (n - start) start acc #[] #[] #[] #[] else acc
  | rem + 1, pc, start, acc =>
    if acc.prog.isLeader pc && !quickLoadContinuation acc.prog pc then
      let acc := if start < pc then
          fusedScanAndLowerFrameLoop hsz pc (pc - start) start acc #[] #[] #[] #[]
        else acc
      quickLowerLoop hsz n rem (pc + 1) pc acc
    else quickLowerLoop hsz n rem (pc + 1) start acc

@[noinline] private def runQuickFrameWinAcc (p : PackedIrProg) (mprot : BitSet)
    (hsz : p.slots.size = 16 * p.numSlots) : FusedFrameWinAcc p mprot :=
  quickLowerLoop hsz p.numSlots p.numSlots 0 p.numSlots (initialFrameWin p mprot)

private theorem fusedFrameWin_barriersOk {p1 p2 : PackedIrProg} {barr : BitSet}
    (hhdr : ProgHeaderEq p2 p1)
    (hrel : ∀ q < p1.numSlots, FusedFrameWinSlotRel (p2.getSlot q) (p1.getSlot q))
    (h1 : (p1.entryPc < p1.numSlots → barr.test p1.entryPc = true) ∧
      ∀ q < p1.numSlots,
        (∀ k sp ct ca r0 r1 r2 r3 a0 a1, p1.getSlot q ≠ .macroOp k sp ct ca r0 r1 r2 r3 a0 a1) ∧
        (∀ off, p1.getSlot q = .ja off → jumpTargetPc q off < p1.numSlots → barr.test (jumpTargetPc q off) = true) ∧
        (∀ c d off i, p1.getSlot q = .jcc64Imm c d off i → jumpTargetPc q off < p1.numSlots → barr.test (jumpTargetPc q off) = true) ∧
        (∀ c d s off, p1.getSlot q = .jcc64Reg c d s off → jumpTargetPc q off < p1.numSlots → barr.test (jumpTargetPc q off) = true) ∧
        (∀ c d off i, p1.getSlot q = .jcc32Imm c d off i → jumpTargetPc q off < p1.numSlots → barr.test (jumpTargetPc q off) = true) ∧
        (∀ c d s off, p1.getSlot q = .jcc32Reg c d s off → jumpTargetPc q off < p1.numSlots → barr.test (jumpTargetPc q off) = true) ∧
        (∀ tgt, p1.getSlot q = .callImm tgt → tgt.toNat < p1.numSlots → barr.test tgt.toNat = true) ∧
        (∀ b1 b2 op c d s o i1 i2, p1.getSlot q = .fusedCmpBranch b1 b2 op c d s o i1 i2 →
          (jumpTargetPc (q + 1) o < p1.numSlots → barr.test (jumpTargetPc (q + 1) o) = true) ∧
          (q + 2 < p1.numSlots → barr.test (q + 2) = true))) :
    QuickMacroFusion.BarriersOk p2 barr := by
  have hkeep : ∀ q < p1.numSlots, ∀ op,
      (match op with | .fastFrameLoad .. | .fastFrameStoreReg .. | .fastFrameStoreImm .. | .frameBump .. |
                       .fastWinLoad .. | .fastWinStoreReg .. | .fastWinStoreImm .. => False | _ => True) →
      p2.getSlot q = op → p1.getSlot q = op := fun q hq op hok he => by
    have hr := hrel q hq
    rw [he] at hr
    rcases hr with hr | ⟨_, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩ | ⟨_, _, hr⟩ |
      ⟨_, _, _, _, _, _, _, _, hr⟩ | ⟨_, _, _, _, _, _, _, _, hr⟩ | ⟨_, _, _, _, _, _, _, _, hr⟩
    · exact hr.symm
    all_goals (subst hr; exact False.elim hok)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq k sp ct ca r0 r1 r2 r3 a0 a1 hop
    rw [hhdr.numSlots_eq] at hq
    exact (h1.2 q hq).1 k sp ct ca r0 r1 r2 r3 a0 a1 (hkeep q hq _ trivial hop)
  · intro hlt
    rw [hhdr.entryPc_eq, hhdr.numSlots_eq] at hlt
    rw [hhdr.entryPc_eq]; exact h1.1 hlt
  · intro q hq off hop hlt
    rw [hhdr.numSlots_eq] at hq hlt
    exact (h1.2 q hq).2.1 off (hkeep q hq _ trivial hop) hlt
  · intro q hq c d off i hop hlt
    rw [hhdr.numSlots_eq] at hq hlt
    exact (h1.2 q hq).2.2.1 c d off i (hkeep q hq _ trivial hop) hlt
  · intro q hq c d s off hop hlt
    rw [hhdr.numSlots_eq] at hq hlt
    exact (h1.2 q hq).2.2.2.1 c d s off (hkeep q hq _ trivial hop) hlt
  · intro q hq c d off i hop hlt
    rw [hhdr.numSlots_eq] at hq hlt
    exact (h1.2 q hq).2.2.2.2.1 c d off i (hkeep q hq _ trivial hop) hlt
  · intro q hq c d s off hop hlt
    rw [hhdr.numSlots_eq] at hq hlt
    exact (h1.2 q hq).2.2.2.2.2.1 c d s off (hkeep q hq _ trivial hop) hlt
  · intro q hq tgt hop hlt
    rw [hhdr.numSlots_eq] at hq hlt
    exact (h1.2 q hq).2.2.2.2.2.2.1 tgt (hkeep q hq _ trivial hop) hlt
  · intro q hq b1 b2 op c d s o i1 i2 hop
    rw [hhdr.numSlots_eq] at hq ⊢
    exact (h1.2 q hq).2.2.2.2.2.2.2 b1 b2 op c d s o i1 i2 (hkeep q hq _ trivial hop)

private theorem mprot_empty_of_noMacro {p : PackedIrProg}
    (hnoM : ∀ q < p.numSlots, ∀ k sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot q ≠ .macroOp k sp ct ca r0 r1 r2 r3 a0 a1) :
    FusedMacroProtectedSpec p (BitSet.empty 0) := fun q hq hm => by
  rcases hm with ⟨k, sp, ct, ca, r0, r1, r2, r3, a0, a1, hop⟩
  exact absurd hop (hnoM q hq k sp ct ca r0 r1 r2 r3 a0 a1)

private def runOptimizePackedQuickLinear (p : PackedIrProg) : PackedIrProg :=
  if h : p.slots.size = 16 * p.numSlots ∧ p.numSlots < 2 ^ 32 then
    let res := StackAliasFold.runStackAliasFoldWithBarriers p
    let p1 := res.1
    let barr := res.2.1
    let hasMacro := res.2.2
    have hp1 : p1 = StackAliasFold.runStackAliasFold p :=
      StackAliasFold.runStackAliasFoldWithBarriers_fst p
    have hhdr1 : ProgHeaderEq p1 p := hp1 ▸ StackAliasFold.runStackAliasFold_hdr p
    have hsz1 : p1.slots.size = 16 * p1.numSlots := by
      rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
    if hasMacro then
      let mprot := buildFusedMacroProt p1
      (runQuickFrameWinAcc p1 mprot hsz1).prog
    else
      let p2 := (runQuickFrameWinAcc p1 (BitSet.empty 0) hsz1).prog
      QuickMacroFusion.runWithBarriers p2 barr
  else p

/-- Single-pass linear `r10` stack-alias fold + frame/dual-window lowering + liveness-free
    single-destination macro fusion (`leaImm64`, `zextShift64`, `sextShift64`, `ubfx64`)
    for `OptPreset.quick`. Shares colors and minima across load/compare fallthroughs.
    Skips CFG construction, `ExactFlow`, forward RPO dataflow, dominator recoloring,
    backward liveness, and dead-definition removal. -/
def optimizePackedQuick : VerifiedPackedPass packedSemantics.runFuel where
  name       := "optimizePackedQuick"
  run        := runOptimizePackedQuickLinear
  entryPc_eq := fun p => by
    unfold runOptimizePackedQuickLinear
    split
    · rename_i h
      dsimp only
      let res := StackAliasFold.runStackAliasFoldWithBarriers p
      have hp1 : res.1 = StackAliasFold.runStackAliasFold p :=
        StackAliasFold.runStackAliasFoldWithBarriers_fst p
      have hhdr1 : ProgHeaderEq res.1 p := hp1 ▸ StackAliasFold.runStackAliasFold_hdr p
      have hsz1 : res.1.slots.size = 16 * res.1.numSlots := by
        rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
      split
      · exact (runQuickFrameWinAcc res.1 (buildFusedMacroProt res.1) hsz1).hdr.entryPc_eq.trans hhdr1.entryPc_eq
      · exact (QuickMacroFusion.runWithBarriers_hdr _ res.2.1).entryPc_eq.trans
          ((runQuickFrameWinAcc res.1 (BitSet.empty 0) hsz1).hdr.entryPc_eq.trans hhdr1.entryPc_eq)
    · rfl
  wf         := fun p hwf => by
    unfold runOptimizePackedQuickLinear
    split
    · rename_i h
      dsimp only
      let res := StackAliasFold.runStackAliasFoldWithBarriers p
      have hp1 : res.1 = StackAliasFold.runStackAliasFold p :=
        StackAliasFold.runStackAliasFoldWithBarriers_fst p
      have hhdr1 : ProgHeaderEq res.1 p := hp1 ▸ StackAliasFold.runStackAliasFold_hdr p
      have hsz1 : res.1.slots.size = 16 * res.1.numSlots := by
        rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
      split
      · exact (runQuickFrameWinAcc res.1 (buildFusedMacroProt res.1) hsz1).hdr.wf (hhdr1.wf hwf)
      · exact (QuickMacroFusion.runWithBarriers_hdr _ res.2.1).wf
          ((runQuickFrameWinAcc res.1 (BitSet.empty 0) hsz1).hdr.wf (hhdr1.wf hwf))
    · exact hwf
  sound      := fun p sys hsys fuel vm hentry => by
    unfold runOptimizePackedQuickLinear
    split
    · rename_i h
      dsimp only
      let res := StackAliasFold.runStackAliasFoldWithBarriers p
      have hp1 : res.1 = StackAliasFold.runStackAliasFold p :=
        StackAliasFold.runStackAliasFoldWithBarriers_fst p
      have hhdr1 : ProgHeaderEq res.1 p := hp1 ▸ StackAliasFold.runStackAliasFold_hdr p
      have hsz1 : res.1.slots.size = 16 * res.1.numSlots := by
        rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
      cases hm : res.2.2 with
      | true =>
        simp only [↓reduceIte]
        exact OutcomeObsEq.trans
          (fusedFrameWinAcc_sound res.1 (buildFusedMacroProt res.1) (buildFusedMacroProt_spec res.1) hsz1
            (runQuickFrameWinAcc res.1 (buildFusedMacroProt res.1) hsz1) sys fuel vm)
          (hp1 ▸ StackAliasFold.runStackAliasFold_sound p sys hsys fuel vm hentry)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hbar1 := StackAliasFold.runStackAliasFoldWithBarriers_barriers p hm
        have hmp1 := mprot_empty_of_noMacro (fun q hq => (hbar1.2 q hq).1)
        let acc2 := runQuickFrameWinAcc res.1 (BitSet.empty 0) hsz1
        have hbar2 := fusedFrameWin_barriersOk acc2.hdr acc2.slotRel hbar1
        have hentry2 : EntryState acc2.prog vm :=
          EntryState.transport (acc2.hdr.entryPc_eq.trans hhdr1.entryPc_eq) hentry
        exact OutcomeObsEq.trans
          (QuickMacroFusion.runWithBarriers_sound acc2.prog res.2.1 hbar2.noMacro sys hsys fuel vm hentry2)
          (OutcomeObsEq.trans
            (fusedFrameWinAcc_sound res.1 (BitSet.empty 0) hmp1 hsz1 acc2 sys fuel vm)
            (hp1 ▸ StackAliasFold.runStackAliasFold_sound p sys hsys fuel vm hentry))
    · exact OutcomeObsEq.refl _

theorem optimizePackedQuick_numSlots_eq (p : PackedIrProg) :
    (optimizePackedQuick.run p).numSlots = p.numSlots := by
  change (runOptimizePackedQuickLinear p).numSlots = p.numSlots
  unfold runOptimizePackedQuickLinear
  split
  · rename_i h
    dsimp only
    let res := StackAliasFold.runStackAliasFoldWithBarriers p
    have hp1 : res.1 = StackAliasFold.runStackAliasFold p :=
      StackAliasFold.runStackAliasFoldWithBarriers_fst p
    have hhdr1 : ProgHeaderEq res.1 p := hp1 ▸ StackAliasFold.runStackAliasFold_hdr p
    have hsz1 : res.1.slots.size = 16 * res.1.numSlots := by
      rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
    split
    · exact (runQuickFrameWinAcc res.1 (buildFusedMacroProt res.1) hsz1).hdr.numSlots_eq.trans hhdr1.numSlots_eq
    · exact (QuickMacroFusion.runWithBarriers_hdr _ res.2.1).numSlots_eq.trans
        ((runQuickFrameWinAcc res.1 (BitSet.empty 0) hsz1).hdr.numSlots_eq.trans hhdr1.numSlots_eq)
  · rfl

def optimizePackedFused := fusedPass false

theorem optimizePackedFused_numSlots_eq (p : PackedIrProg) :
    (optimizePackedFused.run p).numSlots = p.numSlots :=
  fusedPass_numSlots_eq false p

#trjitt_verify_axioms optimizePackedForwardWin
#trjitt_verify_axioms optimizePackedForwardWin_numSlots_eq
#trjitt_verify_axioms optimizePackedQuick
#trjitt_verify_axioms optimizePackedQuick_numSlots_eq

/-- The shared forward and window passes, exposed for timing independently of DCE. -/
def runOptimizePackedFusedPreDce (p : PackedIrProg)
    (h : p.slots.size = 16 * p.numSlots ∧ p.numSlots < 2 ^ 32) : PackedIrProg :=
  let cfg := buildFusedCfg p
  let flow := buildExactFlow p cfg
  let mprot := buildFusedMacroProt p
  have hbw := buildFusedCfg_blocks_wf p h.2
  have hdisj := buildFusedCfg_blocks_disjoint p h.2
  have hflow := buildExactFlow_sound p cfg
  let acc1 := runHeaderRpoAccWith snapshotSpec walkForward walkForward_eq p cfg flow hflow mprot h.1 h.2
    ⟨hbw.1, hbw.2.1, hbw.2.2.2⟩ hdisj
  let p1 := acc1.prog
  have hhdr1 := acc1.inv.hdr
  have hsz1 : p1.slots.size = 16 * p1.numSlots := by rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
  let acc2 := runFusedFrameWinAccWith p1 cfg mprot hsz1
  rewriteDomWindowsWith acc2.prog cfg flow

theorem runOptimizePackedFused_eq_deadDef (p : PackedIrProg)
    (h : p.slots.size = 16 * p.numSlots ∧ p.numSlots < 2 ^ 32) :
    optimizePackedFused.run p =
      DeadStoreAndCopyDce.deadDefElimPass.run (runOptimizePackedFusedPreDce p h) := by
  change runOptimizePackedFused false p = _
  unfold runOptimizePackedFused
  simp only [h]
  rfl

#trjitt_verify_axioms runOptimizePackedFused_eq_deadDef

open FastLiveness

/-- The fusion pass on a program whose liveness is known. The flow is built outside the scanner's closure. -/
private def scanWith (p : PackedIrProg) (fl : ProgFlags) (lv : UInt16 × ByteArray) : PackedIrProg :=
  let flow := buildExactFlow p (buildFlowBlocksOnlyCfg p)
  applyCertifiedScannerLoop p fl lv.1 lv.2 (scanMacroAt p fl lv.1 lv.2 flow) p.numSlots 0 (winScanState p 0) rfl p

private theorem scanWith_eq {p : PackedIrProg} {fl : ProgFlags} {lv : UInt16 × ByteArray} (hs : p.slots.size = 16 * p.numSlots)
    (hf : fl = scanProgFlags p) (hm : fl.hasMacroOp = false) (hl : lv = computeVerifiedLiveness p fl) :
    scanWith p fl lv = runMacroAndBranchFusion p := by
  subst hl hf
  unfold scanWith runMacroAndBranchFusion applyCertifiedScannerWithFlags
  simp only [hs, hm, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Remove dead definitions, then fuse. One solution of the liveness equations serves both (`sweepLive_live`). -/
def eliminateAndFuse (p : PackedIrProg) : PackedIrProg :=
  if h : p.slots.size = 16 * p.numSlots ∧ p.numSlots < 2 ^ 31 then
    let fl := scanProgFlags p
    if fl.hasMacroOp then p
    else
      let r := sweepLive p fl (dependencies p) rfl h.2
      scanWith r.1 fl r.2
  else runMacroAndBranchFusion p

theorem eliminateAndFuse_eq (p : PackedIrProg) : eliminateAndFuse p = runMacroAndBranchFusion (runDeadDefElim p) := by
  unfold eliminateAndFuse
  split
  · rename_i h
    dsimp only
    split
    · rename_i hm
      have e : runDeadDefElim p = p := by
        unfold runDeadDefElim
        rw [dite_eq_left h]
        exact ite_eq_left hm
      rw [e]
      unfold runMacroAndBranchFusion applyCertifiedScannerWithFlags
      simp only [h.1, hm, ↓reduceIte]
    · rename_i hm
      have hm : (scanProgFlags p).hasMacroOp = false := by simpa using hm
      obtain ⟨hdr, -, hf⟩ := deadDef_structure p
      rw [sweepLive_prog rfl rfl h.1 h.2 hm]
      exact scanWith_eq (by rw [hdr.slotsSz_eq, hdr.numSlots_eq]; exact h.1) hf.symm hm (sweepLive_live rfl rfl h.1 h.2 hm)
  · rename_i h
    have e : runDeadDefElim p = p := by unfold runDeadDefElim; exact dite_eq_right h
    rw [e]

#trjitt_verify_axioms scanWith_eq
#trjitt_verify_axioms eliminateAndFuse_eq

/-- Keep the local interval coloring. Dominator reindexing can split a live
    run when a second base dies, and can widen a singleton across disjoint
    input regions. The standalone hoisting pass remains available for clients
    with different entry and mapping policies. -/
def fullWindows := VerifiedPackedPass.compose optimizePackedForwardWin chainWindowPass

private def fullSpec :=
  VerifiedPackedPass.compose
    (VerifiedPackedPass.compose fullWindows deadDefElimPass) macroAndBranchFusionPass

private def runFull (p : PackedIrProg) : PackedIrProg := fullSpec.run p

private def runFullShared (p : PackedIrProg) : PackedIrProg :=
  eliminateAndFuse (fullWindows.run p)

@[csimp] private theorem runFull_eq_shared : runFull = runFullShared := by
  funext p
  simp only [runFull, fullSpec, VerifiedPackedPass.compose, runFullShared, eliminateAndFuse_eq,
    macroAndBranchFusionPass, deadDefElimPass]

def optimizePackedFusedFull : VerifiedPackedPass packedSemantics.runFuel :=
  VerifiedPackedPass.compose DirectEntries.specialize { fullSpec with run := runFull }

theorem optimizePackedFusedFull_numSlots_eq (p : PackedIrProg) :
    (optimizePackedFusedFull.run p).numSlots = p.numSlots := by
  dsimp only [optimizePackedFusedFull, runFull, fullSpec, fullWindows, VerifiedPackedPass.compose]
  rw [macroAndBranchFusionPass_numSlots_eq, deadDefElimPass_numSlots_eq,
    chainWindowPass_numSlots_eq, optimizePackedForwardWin_numSlots_eq]
  rfl

#trjitt_verify_axioms runFull_eq_shared

/-! ## 4a. Per-Slot Shape of the Forward Transducer, the Lowering Pass & the Full Pipeline -/

/-- `r'` is `r` itself or an architectural register `r0..r10`. -/
def RegSub (r' r : Reg) : Prop := r' = r ∨ r'.toNat < 11

/-- One slot of copy propagation: read operands replaced by architectural registers. -/
inductive CopySlotRel : IrOpView → IrOpView → Prop
  | refl (op : IrOpView) : CopySlotRel op op
  | alu64Reg (aop : AluOp) (dst src r : Reg) : RegSub r src →
      CopySlotRel (.alu64Reg aop dst r) (.alu64Reg aop dst src)
  | alu32Reg (aop : AluOp) (dst src r : Reg) : RegSub r src →
      CopySlotRel (.alu32Reg aop dst r) (.alu32Reg aop dst src)
  | jcc64Imm (c : JmpCond) (dst : Reg) (off : Int16) (imm : Int32) (r : Reg) : RegSub r dst →
      CopySlotRel (.jcc64Imm c r off imm) (.jcc64Imm c dst off imm)
  | jcc64Reg (c : JmpCond) (dst src : Reg) (off : Int16) (r1 r2 : Reg) : RegSub r1 dst → RegSub r2 src →
      CopySlotRel (.jcc64Reg c r1 r2 off) (.jcc64Reg c dst src off)
  | jcc32Imm (c : JmpCond) (dst : Reg) (off : Int16) (imm : Int32) (r : Reg) : RegSub r dst →
      CopySlotRel (.jcc32Imm c r off imm) (.jcc32Imm c dst off imm)
  | jcc32Reg (c : JmpCond) (dst src : Reg) (off : Int16) (r1 r2 : Reg) : RegSub r1 dst → RegSub r2 src →
      CopySlotRel (.jcc32Reg c r1 r2 off) (.jcc32Reg c dst src off)
  | ldx (w : MemWidth) (dst src : Reg) (off : Int16) (r : Reg) : RegSub r src →
      CopySlotRel (.ldx w dst r off) (.ldx w dst src off)
  | stx (w : MemWidth) (dst src : Reg) (off : Int16) (r1 r2 : Reg) : RegSub r1 dst → RegSub r2 src →
      CopySlotRel (.stx w r1 r2 off) (.stx w dst src off)
  | stImm (w : MemWidth) (dst : Reg) (off : Int16) (imm : Int32) (r : Reg) : RegSub r dst →
      CopySlotRel (.stImm w r off imm) (.stImm w dst off imm)
  | fastFrameStoreReg (w : MemWidth) (src : Reg) (off : Int16) (r : Reg) : RegSub r src →
      CopySlotRel (.fastFrameStoreReg w r off) (.fastFrameStoreReg w src off)
  | fastWinStoreReg (ws : UInt8) (w : MemWidth) (base src : Reg) (off : Int16) (d : UInt16) (r : Reg) :
      RegSub r src →
      CopySlotRel (.fastWinStoreReg ws w base r off d) (.fastWinStoreReg ws w base src off d)

/-- One slot of affine-origin propagation: a memory access rebased onto an architectural root
    register with a folded displacement. -/
inductive OriginSlotRel : IrOpView → IrOpView → Prop
  | refl (op : IrOpView) : OriginSlotRel op op
  | ldx (w : MemWidth) (dst src : Reg) (off : Int16) (r : Reg) (off' : Int16) : r.toNat < 11 →
      OriginSlotRel (.ldx w dst r off') (.ldx w dst src off)
  | stx (w : MemWidth) (dst src : Reg) (off : Int16) (r : Reg) (off' : Int16) : r.toNat < 11 →
      OriginSlotRel (.stx w r src off') (.stx w dst src off)
  | stImm (w : MemWidth) (dst : Reg) (off : Int16) (imm : Int32) (r : Reg) (off' : Int16) : r.toNat < 11 →
      OriginSlotRel (.stImm w r off' imm) (.stImm w dst off imm)

/-- One slot of spill forwarding: an 8-byte frame reload replaced by a register move. -/
inductive SpillSlotRel : IrOpView → IrOpView → Prop
  | refl (op : IrOpView) : SpillSlotRel op op
  | ldx (dst : Reg) (off : Int16) (r : Reg) : r.toNat < 11 →
      SpillSlotRel (.alu64Reg .mov dst r) (.ldx .b8 dst 10 off)
  | fastFrameLoad (dst : Reg) (off : Int16) (r : Reg) : r.toNat < 11 →
      SpillSlotRel (.alu64Reg .mov dst r) (.fastFrameLoad .b8 dst off)

/-- One slot of redundant frame-store elimination: an 8-byte frame store replaced by `.nop 1`. -/
inductive RedStoreSlotRel : IrOpView → IrOpView → Prop
  | refl (op : IrOpView) : RedStoreSlotRel op op
  | stx (src : Reg) (off : Int16) : RedStoreSlotRel (.nop 1) (.stx .b8 10 src off)
  | fastFrameStoreReg (src : Reg) (off : Int16) :
      RedStoreSlotRel (.nop 1) (.fastFrameStoreReg .b8 src off)

/-- One slot of the fused forward transducer: the four component rewrites in pipeline order. -/
def ForwardSlotRel (op' op : IrOpView) : Prop :=
  ∃ a b c, CopySlotRel a op ∧ OriginSlotRel b a ∧ SpillSlotRel c b ∧ RedStoreSlotRel op' c

theorem ForwardSlotRel.refl (op : IrOpView) : ForwardSlotRel op op :=
  ⟨op, op, op, .refl op, .refl op, .refl op, .refl op⟩

private theorem fastCopyOf_regSub (t : FastCopyTable) (r : Reg) : RegSub (fastCopyOf t r) r := by
  unfold fastCopyOf
  by_cases hz : (t == 0) = true
  · simp only [hz, ↓reduceIte]; exact Or.inl rfl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : (1 ≤ fastCopyNibble t r.toNat && fastCopyNibble t r.toNat ≤ 11) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine Or.inr ?_
      have h1 : 1 ≤ (fastCopyNibble t r.toNat).toNat := hc.1
      have h11 : (fastCopyNibble t r.toNat).toNat ≤ 11 := hc.2
      rw [UInt64.toNat_toUInt8, UInt64.toNat_sub_of_le _ _ hc.1]
      change ((fastCopyNibble t r.toNat).toNat - 1) % 256 < 11
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact Or.inl rfl

theorem fastCopyPropSpec_rewriteOp_rel (p : PackedIrProg) (t : FastCopyTable) (op : IrOpView) :
    CopySlotRel (fastCopyPropSpec.rewriteOp p t op) op := by
  change CopySlotRel (fastCopyRewriteOp p t op) op
  unfold fastCopyRewriteOp
  by_cases hz : (t == 0) = true
  · simp only [hz, ↓reduceIte]; exact .refl _
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    cases op with
    | alu64Reg aop dst src => exact .alu64Reg _ _ _ _ (fastCopyOf_regSub t src)
    | alu32Reg aop dst src => exact .alu32Reg _ _ _ _ (fastCopyOf_regSub t src)
    | jcc64Imm c dst off imm => exact .jcc64Imm _ _ _ _ _ (fastCopyOf_regSub t dst)
    | jcc64Reg c dst src off =>
      exact .jcc64Reg _ _ _ _ _ _ (fastCopyOf_regSub t dst) (fastCopyOf_regSub t src)
    | jcc32Imm c dst off imm => exact .jcc32Imm _ _ _ _ _ (fastCopyOf_regSub t dst)
    | jcc32Reg c dst src off =>
      exact .jcc32Reg _ _ _ _ _ _ (fastCopyOf_regSub t dst) (fastCopyOf_regSub t src)
    | ldx w dst src off => exact .ldx _ _ _ _ _ (fastCopyOf_regSub t src)
    | stx w dst src off =>
      exact .stx _ _ _ _ _ _ (fastCopyOf_regSub t dst) (fastCopyOf_regSub t src)
    | stImm w dst off imm => exact .stImm _ _ _ _ _ (fastCopyOf_regSub t dst)
    | fastFrameStoreReg w src off => exact .fastFrameStoreReg _ _ _ _ (fastCopyOf_regSub t src)
    | fastWinStoreReg ws w base src off d =>
      dsimp only
      split
      · exact .fastWinStoreReg _ _ _ _ _ _ _ (fastCopyOf_regSub t src)
      · exact .refl _
    | _ => exact .refl _

theorem fastAffineOriginsSpec_rewriteOp_rel (p : PackedIrProg) (t : FastOriginTable)
    (op : IrOpView) : OriginSlotRel (fastAffineOriginsSpec.rewriteOp p t op) op := by
  change OriginSlotRel (fastOriginRewriteOp p t op) op
  unfold fastOriginRewriteOp
  split
  · exact .refl _
  · cases op with
    | ldx w dst src off =>
      dsimp only
      split
      · rename_i hv
        split
        · exact .ldx _ _ _ _ _ _ (fastOriginValid_root_lt _ hv)
        · exact .refl _
      · exact .refl _
    | stx w dst src off =>
      dsimp only
      split
      · rename_i hv
        split
        · exact .stx _ _ _ _ _ _ (fastOriginValid_root_lt _ hv)
        · exact .refl _
      · exact .refl _
    | stImm w dst off imm =>
      dsimp only
      split
      · rename_i hv
        split
        · exact .stImm _ _ _ _ _ _ (fastOriginValid_root_lt _ hv)
        · exact .refl _
      · exact .refl _
    | _ => exact .refl _

theorem fastSpillForwardSpec_rewriteOp_rel (p : PackedIrProg) (t : FastSlotTable)
    (op : IrOpView) : SpillSlotRel (fastSpillForwardSpec.rewriteOp p t op) op := by
  change SpillSlotRel (fastSpillRewriteOp p t op) op
  unfold fastSpillRewriteOp
  split
  · exact .refl _
  · cases op with
    | ldx w dst src off =>
      cases w
      case b8 =>
        dsimp only
        split
        · rename_i hs
          have hs' := beq_iff_eq.mp hs
          subst hs'
          split
          · rename_i hr; exact .ldx _ _ _ hr
          · exact .refl _
        · exact .refl _
      all_goals exact .refl _
    | fastFrameLoad w dst off =>
      cases w
      case b8 =>
        dsimp only
        split
        · rename_i hr; exact .fastFrameLoad _ _ _ hr
        · exact .refl _
      all_goals exact .refl _
    | _ => exact .refl _

theorem fastRedStoreElimSpec_rewriteOp_rel (p : PackedIrProg) (t : FastSlotTable)
    (op : IrOpView) : RedStoreSlotRel (fastRedStoreElimSpec.rewriteOp p t op) op := by
  change RedStoreSlotRel (fastRedStoreRewriteOp p t op) op
  unfold fastRedStoreRewriteOp
  split
  · exact .refl _
  · cases op with
    | stx w dst src off =>
      cases w
      case b8 =>
        dsimp only
        split
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨⟨hd, _⟩, _⟩ := hc
          subst hd
          exact .stx _ _
        · exact .refl _
      all_goals exact .refl _
    | fastFrameStoreReg w src off =>
      cases w
      case b8 =>
        dsimp only
        split
        · exact .fastFrameStoreReg _ _
        · exact .refl _
      all_goals exact .refl _
    | _ => exact .refl _

theorem fusedForwardSpec_rewriteOp_rel (p : PackedIrProg) (s : fusedForwardSpec.State)
    (op : IrOpView) : ForwardSlotRel (fusedForwardSpec.rewriteOp p s op) op :=
  ⟨_, _, _, fastCopyPropSpec_rewriteOp_rel p s.1 op,
    fastAffineOriginsSpec_rewriteOp_rel p s.2.1 _,
    fastSpillForwardSpec_rewriteOp_rel p s.2.2.1 _,
    fastRedStoreElimSpec_rewriteOp_rel p s.2.2.2 _⟩

private theorem runOptimizePackedFused_quick_spec (quick : Bool) (hquick : quick = true)
    (p : PackedIrProg) :
    (runOptimizePackedFused quick p).version = p.version ∧
    ∀ q < p.numSlots, ∃ mid, ForwardSlotRel mid (p.getSlot q) ∧
      FusedFrameWinSlotRel ((runOptimizePackedFused quick p).getSlot q) mid := by
  unfold runOptimizePackedFused
  split
  · rename_i h
    dsimp only
    let cfg := buildFusedCfg p
    let flow := buildExactFlow p cfg
    let mprot := buildFusedMacroProt p
    have hbw := buildFusedCfg_blocks_wf p h.2
    have hdisj := buildFusedCfg_blocks_disjoint p h.2
    have hflow := buildExactFlow_sound p cfg
    let acc1 := runHeaderRpoAccWith snapshotSpec walkForward walkForward_eq p cfg flow hflow mprot h.1 h.2
      ⟨hbw.1, hbw.2.1, hbw.2.2.2⟩ hdisj
    have hhdr1 := acc1.inv.hdr
    have hsz1 : acc1.prog.slots.size = 16 * acc1.prog.numSlots := by
      rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
    let acc2 := runFusedFrameWinAccWith acc1.prog cfg mprot hsz1
    split
    · refine ⟨acc2.hdr.version_eq.trans hhdr1.version_eq, fun q hq => ⟨acc1.prog.getSlot q, ?_, ?_⟩⟩
      · rcases acc1.inv.slotRewritten q hq with h1 | h1
        · rw [h1]; exact ForwardSlotRel.refl _
        · rw [h1]; exact fusedForwardSpec_rewriteOp_rel p (ForwardSnapshot.view (acc1.specState.val q)) _
      · exact acc2.slotRel q (by rw [hhdr1.numSlots_eq]; exact hq)
    · rename_i hnq; exact absurd hquick hnq
  · exact ⟨rfl, fun q _ => ⟨_, ForwardSlotRel.refl _, Or.inl rfl⟩⟩

private theorem forwardSlotRel_frameOp {op' op : IrOpView} (h : ForwardSlotRel op' op)
    {ver : Version} {cfg : AgaveConfig} (hf : FrameOpOk ver cfg op) :
    FrameOpOk ver cfg op' := by
  obtain ⟨a, b, c, h1, h2, h3, h4⟩ := h
  have ha : FrameOpOk ver cfg a := by cases h1 <;> exact hf
  have hb : FrameOpOk ver cfg b := by cases h2 <;> first | exact ha | trivial
  have hc : FrameOpOk ver cfg c := by cases h3 <;> first | exact hb | trivial
  cases h4 <;> first | exact hc | trivial

private theorem runOptimizePackedFused_quick_frame (p : PackedIrProg)
    (q : Nat) (hq : q < p.numSlots)
    (hf : FrameOpOk p.version p.cfg (p.getSlot q)) :
    FrameOpOk p.version p.cfg ((runOptimizePackedFused true p).getSlot q) := by
  unfold runOptimizePackedFused
  split
  · rename_i h
    dsimp only
    let cfg := buildFusedCfg p
    let flow := buildExactFlow p cfg
    let mprot := buildFusedMacroProt p
    have hbw := buildFusedCfg_blocks_wf p h.2
    have hdisj := buildFusedCfg_blocks_disjoint p h.2
    have hflow := buildExactFlow_sound p cfg
    let acc1 := runHeaderRpoAccWith snapshotSpec walkForward walkForward_eq p cfg flow hflow mprot h.1 h.2
      ⟨hbw.1, hbw.2.1, hbw.2.2.2⟩ hdisj
    have hhdr1 := acc1.inv.hdr
    have hsz1 : acc1.prog.slots.size = 16 * acc1.prog.numSlots := by
      rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
    let acc2 := runFusedFrameWinAccWith acc1.prog cfg mprot hsz1
    have h1 : FrameOpOk p.version p.cfg (acc1.prog.getSlot q) := by
      rcases acc1.inv.slotRewritten q hq with h1 | h1
      · rw [h1]; exact hf
      · rw [h1]; exact forwardSlotRel_frameOp (fusedForwardSpec_rewriteOp_rel p (ForwardSnapshot.view (acc1.specState.val q)) _) hf
    change FrameOpOk p.version p.cfg (acc2.prog.getSlot q)
    rcases acc2.frameOk q with h2 | h2
    · rw [h2]; exact h1
    · rw [hhdr1.version_eq, hhdr1.cfg_eq] at h2; exact h2
  · exact hf

private theorem runOptimizePackedFused_quick_hdr (p : PackedIrProg) :
    ProgHeaderEq (runOptimizePackedFused true p) p := by
  unfold runOptimizePackedFused
  split
  · rename_i h
    dsimp only
    let cfg := buildFusedCfg p
    let flow := buildExactFlow p cfg
    let mprot := buildFusedMacroProt p
    have hbw := buildFusedCfg_blocks_wf p h.2
    have hdisj := buildFusedCfg_blocks_disjoint p h.2
    have hflow := buildExactFlow_sound p cfg
    let acc1 := runHeaderRpoAccWith snapshotSpec walkForward walkForward_eq p cfg flow hflow mprot h.1 h.2
      ⟨hbw.1, hbw.2.1, hbw.2.2.2⟩ hdisj
    have hhdr1 := acc1.inv.hdr
    have hsz1 : acc1.prog.slots.size = 16 * acc1.prog.numSlots := by
      rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
    let acc2 := runFusedFrameWinAccWith acc1.prog cfg mprot hsz1
    change ProgHeaderEq acc2.prog p
    exact ⟨acc2.hdr.version_eq.trans hhdr1.version_eq, acc2.hdr.cfg_eq.trans hhdr1.cfg_eq,
      acc2.hdr.entryPc_eq.trans hhdr1.entryPc_eq, acc2.hdr.numSlots_eq.trans hhdr1.numSlots_eq,
      acc2.hdr.leaders_eq.trans hhdr1.leaders_eq, acc2.hdr.rawText_eq.trans hhdr1.rawText_eq,
      acc2.hdr.slotsSz_eq.trans hhdr1.slotsSz_eq⟩
  · exact ProgHeaderEq.refl p

theorem optimizePackedForwardWin_hdr (p : PackedIrProg) :
    ProgHeaderEq (optimizePackedForwardWin.run p) p :=
  runOptimizePackedFused_quick_hdr p

theorem optimizePackedForwardWin_frameOps (p : PackedIrProg)
    (q : Nat) (hq : q < p.numSlots)
    (hf : FrameOpOk p.version p.cfg (p.getSlot q)) :
    FrameOpOk p.version p.cfg ((optimizePackedForwardWin.run p).getSlot q) :=
  runOptimizePackedFused_quick_frame p q hq hf

theorem optimizePackedForwardWin_version_eq (p : PackedIrProg) :
    (optimizePackedForwardWin.run p).version = p.version :=
  (runOptimizePackedFused_quick_spec true rfl p).1

theorem optimizePackedForwardWin_slotRel (p : PackedIrProg) (q : Nat) (hq : q < p.numSlots) :
    ∃ mid, ForwardSlotRel mid (p.getSlot q) ∧
      FusedFrameWinSlotRel ((optimizePackedForwardWin.run p).getSlot q) mid :=
  (runOptimizePackedFused_quick_spec true rfl p).2 q hq

theorem optimizePackedQuick_hdr (p : PackedIrProg) : ProgHeaderEq (optimizePackedQuick.run p) p := by
  change ProgHeaderEq (runOptimizePackedQuickLinear p) p
  unfold runOptimizePackedQuickLinear
  split
  · rename_i h
    dsimp only
    let res := StackAliasFold.runStackAliasFoldWithBarriers p
    have hp1 : res.1 = StackAliasFold.runStackAliasFold p :=
      StackAliasFold.runStackAliasFoldWithBarriers_fst p
    have h1 : ProgHeaderEq res.1 p := hp1 ▸ StackAliasFold.runStackAliasFold_hdr p
    have hsz1 : res.1.slots.size = 16 * res.1.numSlots := by
      rw [h1.slotsSz_eq, h1.numSlots_eq]; exact h.1
    split
    · have h2 := (runQuickFrameWinAcc res.1 (buildFusedMacroProt res.1) hsz1).hdr
      exact ⟨h2.version_eq.trans h1.version_eq, h2.cfg_eq.trans h1.cfg_eq,
        h2.entryPc_eq.trans h1.entryPc_eq, h2.numSlots_eq.trans h1.numSlots_eq,
        h2.leaders_eq.trans h1.leaders_eq, h2.rawText_eq.trans h1.rawText_eq,
        h2.slotsSz_eq.trans h1.slotsSz_eq⟩
    · have h2 := (runQuickFrameWinAcc res.1 (BitSet.empty 0) hsz1).hdr
      have h3 := QuickMacroFusion.runWithBarriers_hdr (runQuickFrameWinAcc res.1 (BitSet.empty 0) hsz1).prog res.2.1
      exact ⟨h3.version_eq.trans (h2.version_eq.trans h1.version_eq),
        h3.cfg_eq.trans (h2.cfg_eq.trans h1.cfg_eq),
        h3.entryPc_eq.trans (h2.entryPc_eq.trans h1.entryPc_eq),
        h3.numSlots_eq.trans (h2.numSlots_eq.trans h1.numSlots_eq),
        h3.leaders_eq.trans (h2.leaders_eq.trans h1.leaders_eq),
        h3.rawText_eq.trans (h2.rawText_eq.trans h1.rawText_eq),
        h3.slotsSz_eq.trans (h2.slotsSz_eq.trans h1.slotsSz_eq)⟩
  · exact ProgHeaderEq.refl p

private theorem stackAliasSlotRel_frameOps {ver : Version} {cfg : AgaveConfig} {op' op : IrOpView}
    (h : StackAliasFold.StackAliasSlotRel op' op) (hf : FrameOpOk ver cfg op) :
    FrameOpOk ver cfg op' := by
  cases h with
  | refl => exact hf
  | ldx _ _ _ _ _ => trivial
  | stx _ _ _ _ _ => trivial
  | stImm _ _ _ _ _ => trivial

/-- The quick pipeline emits unchecked frame accesses only for fixed-frame programs and only
    inside the current frame. -/
theorem optimizePackedQuick_frameOps (p : PackedIrProg)
    (q : Nat)
    (hf : FrameOpOk p.version p.cfg (p.getSlot q)) :
    FrameOpOk p.version p.cfg ((optimizePackedQuick.run p).getSlot q) := by
  change FrameOpOk p.version p.cfg ((runOptimizePackedQuickLinear p).getSlot q)
  unfold runOptimizePackedQuickLinear
  split
  · rename_i h
    dsimp only
    let res := StackAliasFold.runStackAliasFoldWithBarriers p
    have hp1 : res.1 = StackAliasFold.runStackAliasFold p :=
      StackAliasFold.runStackAliasFoldWithBarriers_fst p
    have hhdr1 : ProgHeaderEq res.1 p := hp1 ▸ StackAliasFold.runStackAliasFold_hdr p
    have hsz1 : res.1.slots.size = 16 * res.1.numSlots := by
      rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
    have h1 : FrameOpOk p.version p.cfg (res.1.getSlot q) :=
      stackAliasSlotRel_frameOps (hp1 ▸ StackAliasFold.runStackAliasFold_slotRel p q) hf
    split
    · let acc := runQuickFrameWinAcc res.1 (buildFusedMacroProt res.1) hsz1
      rcases acc.frameOk q with h2 | h2
      · rw [h2]; exact h1
      · rw [hhdr1.version_eq, hhdr1.cfg_eq] at h2; exact h2
    · let acc := runQuickFrameWinAcc res.1 (BitSet.empty 0) hsz1
      have h2 : FrameOpOk acc.prog.version acc.prog.cfg (acc.prog.getSlot q) := by
        rw [acc.hdr.version_eq, acc.hdr.cfg_eq, hhdr1.version_eq, hhdr1.cfg_eq]
        rcases acc.frameOk q with h2 | h2
        · rw [h2]; exact h1
        · rw [hhdr1.version_eq, hhdr1.cfg_eq] at h2; exact h2
      have h3 := QuickMacroFusion.runWithBarriers_frameOps acc.prog res.2.1 q h2
      rwa [acc.hdr.version_eq, acc.hdr.cfg_eq, hhdr1.version_eq, hhdr1.cfg_eq] at h3
  · exact hf

theorem optimizePackedQuick_version_eq (p : PackedIrProg) :
    (optimizePackedQuick.run p).version = p.version :=
  (optimizePackedQuick_hdr p).version_eq

private theorem stackAliasSlotRel_to_forward {op' op : IrOpView}
    (h : StackAliasFold.StackAliasSlotRel op' op) : ForwardSlotRel op' op := by
  refine ⟨op, op', op', CopySlotRel.refl op, ?_, SpillSlotRel.refl op', RedStoreSlotRel.refl op'⟩
  cases h with
  | refl => exact OriginSlotRel.refl _
  | ldx w dst base off off' => exact OriginSlotRel.ldx w dst base off 10 off' (by decide)
  | stx w base src off off' => exact OriginSlotRel.stx w base src off 10 off' (by decide)
  | stImm w base off off' imm => exact OriginSlotRel.stImm w base off imm 10 off' (by decide)

/-- Structural decomposition of `optimizePackedQuick`: either `r10`-alias folding + frame/window
    lowering followed by liveness-free `QuickMacroFusion.runWithBarriers`, or (when the input
    already had macros or failed the slab bound) `r10`-alias folding + frame/window lowering alone. -/
theorem optimizePackedQuick_decomp (p : PackedIrProg) :
    (∃ pMid barr,
      ProgHeaderEq pMid p ∧
      (∀ q < p.numSlots, ∃ mid, ForwardSlotRel mid (p.getSlot q) ∧ FusedFrameWinSlotRel (pMid.getSlot q) mid) ∧
      QuickMacroFusion.BarriersOk pMid barr ∧
      optimizePackedQuick.run p = QuickMacroFusion.runWithBarriers pMid barr) ∨
    (ProgHeaderEq (optimizePackedQuick.run p) p ∧
      ∀ q < p.numSlots, ∃ mid, ForwardSlotRel mid (p.getSlot q) ∧
        FusedFrameWinSlotRel ((optimizePackedQuick.run p).getSlot q) mid) := by
  dsimp only [optimizePackedQuick]
  unfold runOptimizePackedQuickLinear
  split
  · rename_i h
    dsimp only
    let res := StackAliasFold.runStackAliasFoldWithBarriers p
    have hp1 : res.1 = StackAliasFold.runStackAliasFold p :=
      StackAliasFold.runStackAliasFoldWithBarriers_fst p
    have hhdr1 : ProgHeaderEq res.1 p := hp1 ▸ StackAliasFold.runStackAliasFold_hdr p
    have hsz1 : res.1.slots.size = 16 * res.1.numSlots := by
      rw [hhdr1.slotsSz_eq, hhdr1.numSlots_eq]; exact h.1
    cases hm : res.2.2 with
    | true =>
      right
      simp only [↓reduceIte]
      let acc := runQuickFrameWinAcc res.1 (buildFusedMacroProt res.1) hsz1
      exact ⟨⟨acc.hdr.version_eq.trans hhdr1.version_eq, acc.hdr.cfg_eq.trans hhdr1.cfg_eq,
          acc.hdr.entryPc_eq.trans hhdr1.entryPc_eq, acc.hdr.numSlots_eq.trans hhdr1.numSlots_eq,
          acc.hdr.leaders_eq.trans hhdr1.leaders_eq, acc.hdr.rawText_eq.trans hhdr1.rawText_eq,
          acc.hdr.slotsSz_eq.trans hhdr1.slotsSz_eq⟩,
        fun q hq => ⟨res.1.getSlot q,
          stackAliasSlotRel_to_forward (hp1 ▸ StackAliasFold.runStackAliasFold_slotRel p q),
          acc.slotRel q (by rw [hhdr1.numSlots_eq]; exact hq)⟩⟩
    | false =>
      left
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hbar1 := StackAliasFold.runStackAliasFoldWithBarriers_barriers p hm
      let acc := runQuickFrameWinAcc res.1 (BitSet.empty 0) hsz1
      refine ⟨acc.prog, res.2.1,
        ⟨acc.hdr.version_eq.trans hhdr1.version_eq, acc.hdr.cfg_eq.trans hhdr1.cfg_eq,
         acc.hdr.entryPc_eq.trans hhdr1.entryPc_eq, acc.hdr.numSlots_eq.trans hhdr1.numSlots_eq,
         acc.hdr.leaders_eq.trans hhdr1.leaders_eq, acc.hdr.rawText_eq.trans hhdr1.rawText_eq,
         acc.hdr.slotsSz_eq.trans hhdr1.slotsSz_eq⟩,
        fun q hq => ⟨res.1.getSlot q,
          stackAliasSlotRel_to_forward (hp1 ▸ StackAliasFold.runStackAliasFold_slotRel p q),
          acc.slotRel q (by rw [hhdr1.numSlots_eq]; exact hq)⟩,
        fusedFrameWin_barriersOk acc.hdr acc.slotRel hbar1, rfl⟩
  · right
    exact ⟨ProgHeaderEq.refl p, fun q _ => ⟨p.getSlot q, ForwardSlotRel.refl _, Or.inl rfl⟩⟩

theorem optimizePackedQuick_empty (p : PackedIrProg) (q : Nat) (hq : q < p.numSlots) :
    ((optimizePackedQuick.run p).getSlot q == .empty) = (p.getSlot q == .empty) := by
  have hfEmp : ∀ {a b : IrOpView}, ForwardSlotRel a b → (a == .empty) = (b == .empty) := by
    intro a b ⟨x, y, z, h1, h2, h3, h4⟩
    have hx : (x == .empty) = (b == .empty) := by cases h1 <;> rfl
    have hy : (y == .empty) = (x == .empty) := by cases h2 <;> rfl
    have hz : (z == .empty) = (y == .empty) := by cases h3 <;> rfl
    have ha : (a == .empty) = (z == .empty) := by cases h4 <;> rfl
    exact ha.trans (hz.trans (hy.trans hx))
  rcases optimizePackedQuick_decomp p with ⟨pMid, barr, _, hrel, _, heq⟩ | ⟨_, hrel⟩
  · rw [heq, (QuickMacroFusion.runWithBarriers_out pMid barr).emptyEq q]
    obtain ⟨mid, h1, h2⟩ := hrel q hq
    exact (fusedFrameWinSlotRel_emp h2).trans (hfEmp h1)
  · obtain ⟨mid, h1, h2⟩ := hrel q hq
    exact (fusedFrameWinSlotRel_emp h2).trans (hfEmp h1)

/-- The full pipeline is its five stages in order. -/
theorem optimizePackedFusedFull_run_eq (p : PackedIrProg) :
    optimizePackedFusedFull.run p =
      macroAndBranchFusionPass.run (deadDefElimPass.run
        (chainWindowPass.run (optimizePackedForwardWin.run (DirectEntries.specialize.run p)))) := by
  (dsimp only [optimizePackedFusedFull, runFull, fullSpec, fullWindows, VerifiedPackedPass.compose]) <;> rfl

#trjitt_verify_axioms fusedForwardSpec_rewriteOp_rel
#trjitt_verify_axioms optimizePackedForwardWin_version_eq
#trjitt_verify_axioms optimizePackedForwardWin_frameOps
#trjitt_verify_axioms optimizePackedForwardWin_slotRel
#trjitt_verify_axioms optimizePackedQuick_version_eq
#trjitt_verify_axioms optimizePackedQuick_frameOps
#trjitt_verify_axioms optimizePackedQuick_decomp
#trjitt_verify_axioms optimizePackedQuick_empty
#trjitt_verify_axioms optimizePackedFusedFull_run_eq

/-! ## 5. Concrete Kernel-Checked Non-Vacuity Witnesses & Axiom-Purity Gates -/

section NonVacuityWitnesses

private def mkFusedWitnessProg (ops : List IrOpView) (leadPcs : List Nat := [0]) : PackedIrProg :=
  let n := ops.length
  let baseProg : PackedIrProg := {
    version  := .v0
    cfg      := {}
    entryPc  := 0
    numSlots := n
    slots    := zeroByteArray (16 * n)
    leaders  := leadPcs.foldl (fun bs pc => bitSetSetLinear bs pc) (bitSetSetLinear (BitSet.empty n) 0)
    rawText  := zeroByteArray (8 * n)
  }
  (ops.zipIdx).foldl (fun acc (op, pc) => setSlotLinear acc pc op) baseProg

/-- **Witness 1 (All 7 Passes Firing Together in One `optimizePackedFused.run` Call):**
    - `pc 0`: `mov64 r2, r1` → dead after `copyProp` rewrites `pc 3` & `pc 5` → `.nop 1` (`deadDefElim`)
    - `pc 1`: `mov64 r3, r10` → dead after `affineOrigins` rewrites `pc 3, 4, 5` → `.nop 1` (`deadDefElim`)
    - `pc 2`: `add64 r3, -16` → dead after `affineOrigins` → `.nop 1` (`deadDefElim`)
    - `pc 3`: `stx .b8 [r3 + 8], r2` → `copyProp` (`r2→r1`) + `affineOrigins` (`[r10-8]`) + `frameWin` → `.fastFrameStoreReg .b8 1 (-8)`
    - `pc 4`: `ldx .b8 r4, [r3 + 8]` → `affineOrigins` (`[r10-8]`) + `spillForward` → `.alu64Reg .mov 4 1`
    - `pc 5`: `stx .b8 [r3 + 8], r2` → `copyProp` + `affineOrigins` + `redStoreElim` → `.nop 1`
    - `pc 6`, `pc 9`, `pc 12`: non-`r10` `[r6+24]`, `[r6+0]`, dominated `[r6+40]` across 4-block diamond →
      `frameWin` + `domWindowHoist` unifies all 3 onto `(ws = 0, minOff = 0)`! -/
private def witnessAll7Prog : PackedIrProg :=
  mkFusedWitnessProg [
    .alu64Reg .mov 2 1,
    .alu64Reg .mov 3 10,
    .alu64Imm .add 3 (-16),
    .stx .b8 3 2 8,
    .ldx .b8 4 3 8,
    .stx .b8 3 2 8,
    .ldx .b8 5 6 24,
    .alu64Reg .add 4 5,
    .jcc64Imm .eq 4 2 0,
    .ldx .b8 5 6 0,
    .ja 1,
    .alu64Imm .add 4 7,
    .ldx .b8 0 6 40,
    .alu64Reg .add 0 4,
    .exit
  ] [0, 9, 11, 12]

private theorem runOptimizePackedFusedPreDce_slots_eq (p : PackedIrProg)
    (h : p.slots.size = 16 * p.numSlots ∧ p.numSlots < 2 ^ 32) :
    (runOptimizePackedFusedPreDce p h).slots.size = 16 * (runOptimizePackedFusedPreDce p h).numSlots := by
  unfold runOptimizePackedFusedPreDce
  dsimp only
  let cfg := buildFusedCfg p
  let flow := buildExactFlow p cfg
  let mprot := buildFusedMacroProt p
  have hbw := buildFusedCfg_blocks_wf p h.2
  have hdisj := buildFusedCfg_blocks_disjoint p h.2
  have hflow := buildExactFlow_sound p cfg
  let acc1 := runHeaderRpoAccWith snapshotSpec walkForward walkForward_eq p cfg flow hflow mprot h.1 h.2
    ⟨hbw.1, hbw.2.1, hbw.2.2.2⟩ hdisj
  have hsz1 : acc1.prog.slots.size = 16 * acc1.prog.numSlots := by
    rw [acc1.inv.hdr.slotsSz_eq, acc1.inv.hdr.numSlots_eq]; exact h.1
  let acc2 := runFusedFrameWinAccWith acc1.prog cfg mprot hsz1
  have hrel3 := rewriteDomWindowsWith_rel acc2.prog cfg flow
  rw [hrel3.hdr.slotsSz_eq, hrel3.hdr.numSlots_eq, acc2.hdr.slotsSz_eq, acc2.hdr.numSlots_eq]
  exact hsz1

set_option maxRecDepth 4096 in
private theorem witnessAll7Ok :
    witnessAll7Prog.slots.size = 16 * witnessAll7Prog.numSlots ∧ witnessAll7Prog.numSlots < 2 ^ 32 := by
  decide +kernel

private def witnessAll7PreDce : PackedIrProg :=
  runOptimizePackedFusedPreDce witnessAll7Prog witnessAll7Ok

private def witnessAll7Opt : PackedIrProg :=
  optimizePackedFused.run witnessAll7Prog

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem witness_fused_all_passes_fire :
    witnessAll7Opt.getSlot 0 = .nop 1 ∧
    witnessAll7Opt.getSlot 2 = .nop 1 ∧
    witnessAll7Opt.getSlot 3 = .fastFrameStoreReg .b8 1 (-8) ∧
    witnessAll7Opt.getSlot 4 = .alu64Reg .mov 4 1 ∧
    witnessAll7Opt.getSlot 5 = .nop 1 ∧
    witnessAll7Opt.getSlot 6 = .fastWinLoad 0 .b8 5 6 24 24 ∧
    witnessAll7Opt.getSlot 9 = .fastWinLoad 0 .b8 5 6 0 0 ∧
    witnessAll7Opt.getSlot 12 = .fastWinLoad 0 .b8 0 6 40 40 := by
  have hrun : witnessAll7Opt = DeadStoreAndCopyDce.deadDefElimPass.run witnessAll7PreDce :=
    runOptimizePackedFused_eq_deadDef witnessAll7Prog witnessAll7Ok
  rw [hrun]
  change (runDeadDefElim witnessAll7PreDce).getSlot 0 = _ ∧ (runDeadDefElim witnessAll7PreDce).getSlot 2 = _ ∧
    (runDeadDefElim witnessAll7PreDce).getSlot 3 = _ ∧ (runDeadDefElim witnessAll7PreDce).getSlot 4 = _ ∧
    (runDeadDefElim witnessAll7PreDce).getSlot 5 = _ ∧ (runDeadDefElim witnessAll7PreDce).getSlot 6 = _ ∧
    (runDeadDefElim witnessAll7PreDce).getSlot 9 = _ ∧ (runDeadDefElim witnessAll7PreDce).getSlot 12 = _
  have hsz3 : witnessAll7PreDce.slots.size = 16 * witnessAll7PreDce.numSlots :=
    runOptimizePackedFusedPreDce_slots_eq witnessAll7Prog witnessAll7Ok
  have hmac3 : (scanProgFlags witnessAll7PreDce).hasMacroOp = false := by decide +kernel
  rw [runDeadDefElim_straight hsz3 (by decide) hmac3 (m := exitUseMask) (by decide) (by decide)]
  decide +kernel

/-- **Witness 2 (Cross-Block 2-Predecessor Diamond Meet in `fusedForwardPass`):**
    4-block diamond `B0 -> {B1, B2} -> B3` where `B0` establishes copy `r2 = r1`, affine
    origin `r3 = r10 - 16`, and writable frame store `[r10 - 8] = r1`. Neither `B1` nor `B2`
    clobbers `r1, r2, r3, [r10 - 8]`, so all 4 forward facts survive the `meet` at `B3`! -/
private def witnessDiamondMeetProg : PackedIrProg :=
  mkFusedWitnessProg [
    .alu64Reg .mov 2 1,
    .alu64Reg .mov 3 10,
    .alu64Imm .add 3 (-16),
    .stx .b8 3 2 8,
    .jcc64Imm .eq 1 2 0,
    .alu64Imm .add 7 1,
    .ja 1,
    .alu64Imm .add 7 2,
    .ldx .b8 4 3 8,
    .stx .b8 3 2 8,
    .alu64Reg .add 0 4,
    .exit
  ] [0, 5, 7, 8]

private def witnessDiamondMeetOpt : PackedIrProg :=
  fusedForwardPass.run witnessDiamondMeetProg

set_option maxRecDepth 4096 in
theorem witness_fused_diamond_meet :
    witnessDiamondMeetOpt.getSlot 3 = .stx .b8 10 1 (-8) ∧
    witnessDiamondMeetOpt.getSlot 8 = .alu64Reg .mov 4 1 ∧
    witnessDiamondMeetOpt.getSlot 9 = .nop 1 := by
  decide +kernel

/-- A live spill reaches a join through both predecessors. Overwriting
    either the source register or part of the stored word on just one arm
    must prevent the forwarding at the join. -/
private def forwardJoinLoad (arm : IrOpView) : IrOpView :=
  let p := mkFusedWitnessProg [
    .stx .b8 10 1 (-8), .jcc64Imm .eq 3 2 0,
    .alu64Imm .add 7 1, .ja 1, arm, .ldx .b8 4 10 (-8), .exit
  ] [0, 2, 4, 5]
  (fusedForwardPass.run p).getSlot 5

set_option maxRecDepth 8192 in
private theorem witness_forward_join :
    forwardJoinLoad (.alu64Imm .add 7 2) = .alu64Reg .mov 4 1 ∧
    forwardJoinLoad (.alu64Imm .add 1 2) = .ldx .b8 4 10 (-8) ∧
    forwardJoinLoad (.stImm .b4 10 (-6) 0) = .ldx .b8 4 10 (-8) := by
  decide +kernel

#trjitt_verify_axioms witness_forward_join

/-- **Witness 3 (`optimizePackedFusedFull` Composes Fused IR + Macro Fusion):**
    Spill-forwarded `mov64 r0, r1` followed by `add64 r0, 16` fuses into `.macroOp .leaImm64`! -/
private def witnessFullMacroProg : PackedIrProg :=
  mkFusedWitnessProg [
    .stx .b8 10 1 (-8),
    .ldx .b8 0 10 (-8),
    .alu64Imm .add 0 16,
    .exit
  ] [0]

private def witnessFullMacroPreDce : PackedIrProg :=
  fullWindows.run (DirectEntries.specialize.run witnessFullMacroProg)

private def witnessFullMacroOpt : PackedIrProg :=
  optimizePackedFusedFull.run witnessFullMacroProg

private theorem program_eq_of_slots {p q : PackedIrProg}
    (h : ProgHeaderEq p q) (hs : p.slots.data = q.slots.data) : p = q := by
  cases p
  cases q
  exact PackedIrProg.mk.injEq .. |>.mpr
    ⟨h.version_eq, h.cfg_eq, h.entryPc_eq, h.numSlots_eq, ByteArray.ext hs, h.leaders_eq, h.rawText_eq⟩

#trjitt_verify_axioms program_eq_of_slots

/-- `r2` is read by a move whose own result nobody reads. -/
private def cascadeInput := mkFusedWitnessProg
  [.alu64Reg .mov 2 1, .alu64Reg .mov 3 2, .exit]

set_option maxRecDepth 4096 in
/-- One sweep removes a chain of dead definitions. -/
theorem witness_cascading_moves :
    (runDeadDefElim cascadeInput).getSlot 0 = .nop 1 ∧ (runDeadDefElim cascadeInput).getSlot 1 = .nop 1 := by
  rw [runDeadDefElim_straight (by decide) (by decide) (by decide) (m := exitUseMask) (by decide) (by decide)]
  decide +kernel

#trjitt_verify_axioms witness_cascading_moves

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem witness_fused_full_macro :
    witnessFullMacroOpt.getSlot 0 = .fastFrameStoreReg .b8 1 (-8) ∧
    witnessFullMacroOpt.getSlot 1 = .macroOp .leaImm64 2 2 2 0 1 0 0 16 0 := by
  have hrun : witnessFullMacroOpt =
      macroAndBranchFusionPass.run (deadDefElimPass.run witnessFullMacroPreDce) := by
    rfl
  have hfirst : deadDefElimPass.run witnessFullMacroPreDce = witnessFullMacroPreDce := by
    apply program_eq_of_slots (deadDef_structure witnessFullMacroPreDce).1
    change (runDeadDefElim witnessFullMacroPreDce).slots.data = _
    rw [runDeadDefElim_straight (by decide) (by decide) (by decide) (m := exitUseMask) (by decide) (by decide)]
    decide +kernel
  rw [hrun, hfirst]
  decide +kernel

/-- **Witness 4 (`[r10 + off >= 0]` Caller-Stack-Arg & 3-Pointer Non-Evicting Window Lowering):**
    - `[r10 - 8]` stays `.fastFrameStoreReg .b8 1 (-8)`,
    - `[r10 + 0]` and affine-folded `r3 = r10 + 8; [r3 + 0]` coalesce into `.fastWinStoreReg` on `r10`,
    - 3 overlapping pointer runs (`r6`, `r7`, `r10+0`) in one block ALL lower to `.fastWin*` (`0` runs evicted)! -/
private def witnessR10StackArgAnd3WayProg : PackedIrProg :=
  mkFusedWitnessProg [
    .stx .b8 10 1 (-8),
    .ldx .b8 4 6 0,
    .ldx .b8 5 7 0,
    .stx .b8 10 4 0,
    .alu64Reg .mov 3 10,
    .alu64Imm .add 3 8,
    .stx .b8 3 5 0,
    .ldx .b8 8 6 8,
    .ldx .b8 9 7 8,
    .alu64Reg .add 8 9,
    .alu64Reg .mov 0 8,
    .exit
  ] [0]

private def witnessR10StackArgAnd3WayFwd : PackedIrProg :=
  optimizePackedForwardWin.run witnessR10StackArgAnd3WayProg

private def witnessR10StackArgLinearQuick : PackedIrProg :=
  optimizePackedQuick.run witnessR10StackArgAnd3WayProg

set_option maxRecDepth 8192 in
theorem witness_r10_stack_arg_and_3way_wins :
    witnessR10StackArgAnd3WayFwd.getSlot 0 = .fastFrameStoreReg .b8 1 (-8) ∧
    witnessR10StackArgAnd3WayFwd.getSlot 1 = .fastWinLoad 0 .b8 4 6 0 0 ∧
    witnessR10StackArgAnd3WayFwd.getSlot 2 = .fastWinLoad 1 .b8 5 7 0 0 ∧
    witnessR10StackArgAnd3WayFwd.getSlot 3 = .fastWinStoreReg 0 .b8 10 4 0 0 ∧
    witnessR10StackArgAnd3WayFwd.getSlot 6 = .fastWinStoreReg 0 .b8 10 5 8 8 ∧
    witnessR10StackArgAnd3WayFwd.getSlot 7 = .fastWinLoad 0 .b8 8 6 8 8 ∧
    witnessR10StackArgAnd3WayFwd.getSlot 8 = .fastWinLoad 1 .b8 9 7 8 8 ∧
    witnessR10StackArgLinearQuick.getSlot 0 = .fastFrameStoreReg .b8 1 (-8) ∧
    witnessR10StackArgLinearQuick.getSlot 3 = .fastWinStoreReg 0 .b8 10 4 0 0 := by
  decide +kernel

/-- **Witness 5 (`v1`/`v2` Dynamic Stack Frame `[r10 + off]` Coalescing Across `.frameBump`):**
    On `Version.v1` (`manualStackFrameBump = true`), `add64 r10, -64` (the verifier wants a multiple of 64) lowers to `.frameBump (-64)`
    (closing any prior `r10` run), `[r10 + 0]` spill-forwards to `mov64 r0, r1`, and `[r10 + 0]`,
    `[r10 + 8]`, `[r10 + 16]` coalesce into `.fastWin*`! -/
private def witnessV1DynStackWinProg : PackedIrProg :=
  { (mkFusedWitnessProg [
      .alu64Imm .add 10 (-64),
      .stx .b8 10 1 0,
      .stx .b8 10 2 8,
      .ldx .b8 0 10 0,
      .ldx .b8 4 10 16,
      .alu64Reg .add 0 4,
      .alu64Imm .add 10 64,
      .exit
    ] [0]) with version := .v1 }

private def witnessV1DynStackWinFwd : PackedIrProg :=
  optimizePackedForwardWin.run witnessV1DynStackWinProg

private def witnessV1DynStackWinQuick : PackedIrProg :=
  optimizePackedQuick.run witnessV1DynStackWinProg

set_option maxRecDepth 8192 in
theorem witness_v1_dyn_stack_win :
    witnessV1DynStackWinFwd.getSlot 0 = .frameBump (-64) ∧
    witnessV1DynStackWinFwd.getSlot 1 = .fastWinStoreReg 0 .b8 10 1 0 0 ∧
    witnessV1DynStackWinFwd.getSlot 2 = .fastWinStoreReg 0 .b8 10 2 8 8 ∧
    witnessV1DynStackWinFwd.getSlot 3 = .alu64Reg .mov 0 1 ∧
    witnessV1DynStackWinFwd.getSlot 4 = .fastWinLoad 0 .b8 4 10 16 16 ∧
    witnessV1DynStackWinFwd.getSlot 6 = .frameBump 64 ∧
    witnessV1DynStackWinQuick.getSlot 0 = .frameBump (-64) ∧
    witnessV1DynStackWinQuick.getSlot 3 = .fastWinLoad 0 .b8 0 10 0 0 ∧
    witnessV1DynStackWinQuick.getSlot 4 = .fastWinLoad 0 .b8 4 10 16 16 ∧
    witnessV1DynStackWinQuick.getSlot 6 = .frameBump 64 := by
  decide +kernel

/-- **Witness 6 (`r1 = r10 - 96; [r1 + 8]` Lowers to `.fastFrameLoad` in BOTH `quick` & `full`):**
    `r1 = r10; r1 += -96; r0 = *(u64 *)(r1 + 8); exit` folds to `.fastFrameLoad .b8 0 (-88)`
    in `optimizePackedQuick` (via `StackAliasFold`) AND in `optimizePackedFusedFull`
    (via `fastAffineOriginsSpec`, with dead `r1 = r10; r1 += -96` eliminated to `.nop 1` by DCE)! -/
private def witnessStackAliasPipeProg : PackedIrProg :=
  mkFusedWitnessProg [
    .alu64Reg .mov 1 10,
    .alu64Imm .add 1 (-96),
    .ldx .b8 0 1 8,
    .exit
  ] [0]

private def witnessStackAliasQuickOpt : PackedIrProg :=
  optimizePackedQuick.run witnessStackAliasPipeProg

private def witnessStackAliasFullPreDce : PackedIrProg :=
  fullWindows.run (DirectEntries.specialize.run witnessStackAliasPipeProg)

private def witnessStackAliasFullOpt : PackedIrProg :=
  optimizePackedFusedFull.run witnessStackAliasPipeProg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem witness_stack_alias_in_quick_and_full :
    witnessStackAliasQuickOpt.getSlot 2 = .fastFrameLoad .b8 0 (-88) ∧
    witnessStackAliasFullOpt.getSlot 0 = .nop 1 ∧
    witnessStackAliasFullOpt.getSlot 1 = .nop 1 ∧
    witnessStackAliasFullOpt.getSlot 2 = .fastFrameLoad .b8 0 (-88) := by
  have hquick : witnessStackAliasQuickOpt.getSlot 2 = .fastFrameLoad .b8 0 (-88) := by decide +kernel
  have hfullEq : witnessStackAliasFullOpt =
      macroAndBranchFusionPass.run (runDeadDefElim witnessStackAliasFullPreDce) := rfl
  rw [hfullEq, runDeadDefElim_straight (p := witnessStackAliasFullPreDce)
    (by decide) (by decide) (by decide) (m := exitUseMask) (by decide) (by decide)]
  exact ⟨hquick, by decide⟩

/-- **Witness 7 (Liveness-Free Quick Macro Fusion):**
    Exercises all 7 cold-replay-certified liveness-free quick macro rules: `leaImm64` (`mov+add`),
    `zextShift64` (3-slot & 2-slot), `sextShift64` (3-slot & 2-slot), and `ubfx64` (3-slot &
    2-slot), plus verifies that a direct branch target into slot 19 prevents fusing `(18, 19)` in
    `optimizePackedQuick`. -/
private def witnessQuickMacrosProg : PackedIrProg :=
  mkFusedWitnessProg [
    .alu64Reg .mov 1 2,        -- 0..1: leaImm64 add
    .alu64Imm .add 1 24,
    .alu64Reg .mov 5 6,        -- 2..4: zextShift64 3-slot (u32)
    .alu64Imm .lsh 5 32,
    .alu64Imm .rsh 5 32,
    .alu64Imm .lsh 6 48,       -- 5..6: zextShift64 2-slot (u16)
    .alu64Imm .rsh 6 48,
    .alu64Reg .mov 7 8,        -- 7..9: sextShift64 3-slot (i32)
    .alu64Imm .lsh 7 32,
    .alu64Imm .arsh 7 32,
    .alu64Imm .lsh 8 56,       -- 10..11: sextShift64 2-slot (i8)
    .alu64Imm .arsh 8 56,
    .alu64Reg .mov 2 1,        -- 12..14: ubfx64 3-slot (lsb=4, w=8)
    .alu64Imm .rsh 2 4,
    .alu64Imm .and 2 0xFF,
    .alu64Imm .rsh 3 8,        -- 15..16: ubfx64 2-slot (lsb=8, w=4)
    .alu64Imm .and 3 0xF,
    .jcc64Imm .eq 0 1 0,       -- 17: jumps to 19 (blocks fusing 18..19!)
    .alu64Reg .mov 1 2,        -- 18: must NOT fuse because 19 is a branch target
    .alu64Imm .add 1 16,       -- 19: target of pc 17
    .exit                      -- 20
  ] [0, 18, 19]

private def witnessQuickMacrosOpt : PackedIrProg :=
  optimizePackedQuick.run witnessQuickMacrosProg

set_option maxRecDepth 8192 in
theorem witness_quick_macro_fusion :
    witnessQuickMacrosOpt.getSlot 0  = .macroOp .leaImm64 2 2 2 1 2 0 0 24 0 ∧
    witnessQuickMacrosOpt.getSlot 2  = .macroOp .zextShift64 3 3 3 5 6 0 0 32 0 ∧
    witnessQuickMacrosOpt.getSlot 5  = .macroOp .zextShift64 2 2 2 6 6 0 0 16 0 ∧
    witnessQuickMacrosOpt.getSlot 7  = .macroOp .sextShift64 3 3 3 7 8 0 0 32 0 ∧
    witnessQuickMacrosOpt.getSlot 10 = .macroOp .sextShift64 2 2 2 8 8 0 0 8 0 ∧
    witnessQuickMacrosOpt.getSlot 12 = .macroOp .ubfx64 3 3 3 2 1 0 0 4 8 ∧
    witnessQuickMacrosOpt.getSlot 15 = .macroOp .ubfx64 2 2 2 3 3 0 0 8 4 ∧
    witnessQuickMacrosOpt.getSlot 18 = .alu64Reg .mov 1 2 := by
  decide +kernel

end NonVacuityWitnesses

/-! ## 6. Axiom-Purity Gates (`[propext, Classical.choice, Quot.sound]` Only) -/

#trjitt_verify_axioms setSlotLinear
#trjitt_verify_axioms setSlotLinear_eq_setSlot
#trjitt_verify_axioms bitSetSetLinear
#trjitt_verify_axioms bitSetSetLinear_eq_set
#trjitt_verify_axioms HeaderRpoSpec.stepOp_hdr
#trjitt_verify_axioms HeaderRpoSpec.fuse
#trjitt_verify_axioms fastCopyPropSpec
#trjitt_verify_axioms fastAffineOriginsSpec
#trjitt_verify_axioms fastSpillForwardSpec
#trjitt_verify_axioms fastRedStoreElimSpec
#trjitt_verify_axioms fusedForwardSpec
#trjitt_verify_axioms fusedForwardPass
#trjitt_verify_axioms fusedForwardPass_numSlots_eq
#trjitt_verify_axioms optimizePackedFused
#trjitt_verify_axioms optimizePackedFused_numSlots_eq
#trjitt_verify_axioms optimizePackedFusedFull
#trjitt_verify_axioms optimizePackedFusedFull_numSlots_eq
#trjitt_verify_axioms witness_fused_all_passes_fire
#trjitt_verify_axioms witness_fused_diamond_meet
#trjitt_verify_axioms witness_fused_full_macro
#trjitt_verify_axioms witness_r10_stack_arg_and_3way_wins
#trjitt_verify_axioms witness_v1_dyn_stack_win
#trjitt_verify_axioms witness_stack_alias_in_quick_and_full
#trjitt_verify_axioms witness_quick_macro_fusion


/-- Run a forward transducer before macro fusion. A macro can impose extra
    shape constraints on any of its tail slots, even ones it never executes. -/
@[inline] def HeaderRpoSpec.beforeMacros (s : HeaderRpoSpec) :
    VerifiedPackedPass packedSemantics.runFuel :=
  let pass := mkHeaderRpoPassWith s (walkFusedRpoBlockLoop s) rfl
  { name := s.name
    run := fun p => if hasAnyMacroTagLoop p.slots p.numSlots p.numSlots 0 then p else pass.run p
    entryPc_eq := fun p => by split <;> first | rfl | exact pass.entryPc_eq p
    wf := fun p h => by split <;> first | exact h | exact pass.wf p h
    sound := fun p sys hs fuel vm he => by
      split
      · exact OutcomeObsEq.refl _
      · exact pass.sound p sys hs fuel vm he }

theorem HeaderRpoSpec.beforeMacros_hdr (s : HeaderRpoSpec) (p : PackedIrProg) :
    ProgHeaderEq (s.beforeMacros.run p) p := by
  unfold beforeMacros
  dsimp only
  split
  · exact .refl _
  · exact runHeaderRpoPass_hdr s _ rfl p

theorem HeaderRpoSpec.beforeMacros_slots (s : HeaderRpoSpec) (p : PackedIrProg) :
    s.beforeMacros.run p = p ∨
      ∀ q < p.numSlots,
        (∀ k sp ct ca a b c d x y, p.getSlot q ≠ .macroOp k sp ct ca a b c d x y) ∧
        ((s.beforeMacros.run p).getSlot q = p.getSlot q ∨
          ∃ t, (s.beforeMacros.run p).getSlot q = s.rewriteOp p t (p.getSlot q)) := by
  unfold beforeMacros
  dsimp only
  split
  · exact .inl rfl
  rename_i hm
  simp only [mkHeaderRpoPassWith, runHeaderRpoPass]
  split
  · refine .inr fun q hq => ⟨?_, ?_⟩
    · intro k sp ct ca a b c d x y he
      exact hasAnyMacroTagLoop_false p.slots p.numSlots p.numSlots 0 (Bool.eq_false_iff.mpr hm)
        q (Nat.zero_le _) (by omega) hq
        (getSlot_macroOp_tag_ge29 p q ⟨_, _, _, _, _, _, _, _, _, _, he⟩)
    · exact ((runHeaderRpoAccWith s (walkFusedRpoBlockLoop s) rfl p _ _ _ _ _ _ _ _).inv.slotRewritten q hq).imp_right
        fun h => ⟨_, h⟩
  · exact .inl rfl

#trjitt_verify_axioms HeaderRpoSpec.beforeMacros
#trjitt_verify_axioms HeaderRpoSpec.beforeMacros_slots

end Trjitt.Ir.FusedPipeline
