import Trjitt.Ir.PackedIr
import Trjitt.Ir.OpMeta

/-!
# Target-Independent `CfgSummary`, Iterative RPO, & `UInt16` Liveness Fixpoint (`Trjitt.Ir.CfgSummary`)

Computes the canonical CSR basic-block layout, Reverse Post-Order (`rpoOrder`), predecessor summary
(`predCount`, `singlePred`), and ABI-accurate iterative `UInt16` register-liveness fixpoint
(`liveIn`, `liveOut`) once per compile in unboxed flat `ByteArray` / `Array UInt32` storage:

- **Strict Call Classification:** `hasInternalCalls` is set ONLY by `.callImm` / `.callReg`;
  `.callSyscall` sets `hasSyscalls := true` and NEVER poisons `hasInternalCalls`.
- **Exact sBPF Calling-Convention Liveness:**
  * `.exit` reads `r0` (`0x0001`) ONLY (preserving `r6..r10` via `CallFrame`, never marking `r1..r5`/`r10` live).
  * `.callSyscall` reads `r1..r5` (`0x003E`), clobbers `r0..r5` (`0x003F`), and preserves `r6..r10`.
  * `.callImm tgt` reads `0x003E &&& liveIn[callee]` when `tgt` is a leader block, clobbers `r0..r5` (`0x003F`),
    and preserves `r6..r10`.
- **Zero Exponential Recursion:** `regLiveAfter` performs a strictly linear straight-line scan within
  the enclosing basic block plus an `O(1)` `blockLiveOut` bit-test (zero `O(2^32)` CFG tree DFS), and
  `computeBlockSlotLiveAfter` produces exact per-slot `UInt16` live-after masks for a basic block in `O(B)`.

Zero `sorry`, zero `bv_decide`, zero `native_decide`, zero `Array (Option ...)`, zero runtime validators.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf

/-! ## 1. Unboxed Little-Endian `UInt16` / `UInt32` Storage Helpers & `CfgSummary` Accessors -/

/-- Sentinel block ID denoting "none / non-leader / multiple predecessors". -/
abbrev noBlockId : UInt32 := 0xFFFFFFFF

/-- Write a 16-bit little-endian `UInt16` in place at byte offset `off` of `buf`. -/
@[inline] def writeU16LE (buf : ByteArray) (off : Nat) (v : UInt16) : ByteArray :=
  writeBytesLE buf off .b2 v.toUInt64

/-- Write a 32-bit little-endian `UInt32` in place at byte offset `off` of `buf`. -/
@[inline] def writeU32LE (buf : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  writeBytesLE buf off .b4 v.toUInt64

@[simp] theorem writeU16LE_size (buf : ByteArray) (off : Nat) (v : UInt16) :
    (writeU16LE buf off v).size = buf.size :=
  writeBytesLE_size buf off .b2 v.toUInt64

@[simp] theorem writeU32LE_size (buf : ByteArray) (off : Nat) (v : UInt32) :
    (writeU32LE buf off v).size = buf.size :=
  writeBytesLE_size buf off .b4 v.toUInt64

/-- Fast 1-instruction C-backed `writeU16LE` (`trjitt_ba_write_u16_le` on in-bounds writes). -/
@[inline] def writeU16LEFast (buf : ByteArray) (off : Nat) (v : UInt16) : ByteArray :=
  if off + 2 ≤ buf.size then FastByteSlab.baWriteU16LE buf off v
  else
    let b := buf.set! off (v.toUInt64 &&& 0xFF).toUInt8
    b.set! (off + 1) ((v.toUInt64 >>> 8) &&& 0xFF).toUInt8

/-- Fast 1-instruction C-backed `writeU32LE` (`trjitt_ba_write_u32_le` on in-bounds writes). -/
@[inline] def writeU32LEFast (buf : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  if off + 4 ≤ buf.size then FastByteSlab.baWriteU32LE buf off v
  else
    let b := buf.set! off (v.toUInt64 &&& 0xFF).toUInt8
    let b := b.set! (off + 1) ((v.toUInt64 >>> 8) &&& 0xFF).toUInt8
    let b := b.set! (off + 2) ((v.toUInt64 >>> 16) &&& 0xFF).toUInt8
    b.set! (off + 3) ((v.toUInt64 >>> 24) &&& 0xFF).toUInt8

private theorem u16_toUInt64_toUInt16 (v : UInt16) : v.toUInt64.toUInt16 = v := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change v.toUInt64.toUInt16.toNat = v.toNat
  rw [UInt64.toNat_toUInt16, UInt16.toNat_toUInt64]
  exact Nat.mod_eq_of_lt v.toBitVec.isLt

private theorem u32_toUInt64_toUInt32 (v : UInt32) : v.toUInt64.toUInt32 = v := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change v.toUInt64.toUInt32.toNat = v.toNat
  rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64]
  exact Nat.mod_eq_of_lt v.toBitVec.isLt

@[csimp] theorem writeU16LE_eq_fast : @writeU16LE = @writeU16LEFast := by
  funext buf off v
  unfold writeU16LE writeBytesLE writeU16LEFast FastByteSlab.baWriteU16LE
  by_cases h : off + 2 ≤ buf.size
  · have b0 := FastByteSlab.u64_toUInt16_byte0 v.toUInt64
    have b1 := FastByteSlab.u64_toUInt16_byte1 v.toUInt64
    rw [u16_toUInt64_toUInt16] at b0 b1
    simp only [h, ↓reduceIte, b0, b1]
  · simp only [h, ↓reduceIte]

@[csimp] theorem writeU32LE_eq_fast : @writeU32LE = @writeU32LEFast := by
  funext buf off v
  unfold writeU32LE writeBytesLE writeU32LEFast FastByteSlab.baWriteU32LE
  by_cases h : off + 4 ≤ buf.size
  · have b0 : (v &&& 0xFF).toUInt8 = (v.toUInt64 &&& 0xFF).toUInt8 := by
      have h0 := FastByteSlab.u64_toUInt32_byte0 v.toUInt64
      rwa [u32_toUInt64_toUInt32] at h0
    have b1 : ((v >>> 8) &&& 0xFF).toUInt8 = ((v.toUInt64 >>> 8) &&& 0xFF).toUInt8 := by
      have h1 : ((v.toUInt64.toUInt32 >>> 8) &&& 0xFF).toUInt8 = ((v.toUInt64 >>> 8) &&& 0xFF).toUInt8 :=
        FastByteSlab.u64_toUInt32_byte_sh v.toUInt64 8 (by decide)
      rwa [u32_toUInt64_toUInt32] at h1
    have b2 : ((v >>> 16) &&& 0xFF).toUInt8 = ((v.toUInt64 >>> 16) &&& 0xFF).toUInt8 := by
      have h2 : ((v.toUInt64.toUInt32 >>> 16) &&& 0xFF).toUInt8 = ((v.toUInt64 >>> 16) &&& 0xFF).toUInt8 :=
        FastByteSlab.u64_toUInt32_byte_sh v.toUInt64 16 (by decide)
      rwa [u32_toUInt64_toUInt32] at h2
    have b3 : ((v >>> 24) &&& 0xFF).toUInt8 = ((v.toUInt64 >>> 24) &&& 0xFF).toUInt8 := by
      have h3 : ((v.toUInt64.toUInt32 >>> 24) &&& 0xFF).toUInt8 = ((v.toUInt64 >>> 24) &&& 0xFF).toUInt8 :=
        FastByteSlab.u64_toUInt32_byte_sh v.toUInt64 24 (by decide)
      rwa [u32_toUInt64_toUInt32] at h3
    simp only [h, ↓reduceIte, b0, b1, b2, b3]
  · simp only [h, ↓reduceIte]

namespace CfgSummary

/-- `O(1)` lookup of basic-block ID starting at `pc` (`0xFFFFFFFF` if `pc` is not a leader). -/
@[inline] def blockOfPc (cfg : CfgSummary) (pc : Nat) : UInt32 :=
  let off := 4 * pc
  if off + 4 ≤ cfg.pcToBlock.size then readU32LE cfg.pcToBlock off else noBlockId

/-- `O(1)` predecessor count of block `b`. -/
@[inline] def getPredCount (cfg : CfgSummary) (b : Nat) : UInt16 :=
  let off := 2 * b
  if off + 2 ≤ cfg.predCount.size then readU16LE cfg.predCount off else 0

/-- `O(1)` unique intra-function predecessor block ID (`0xFFFFFFFF` unless `predCount == 1`
    and block is neither `entryPc` nor a `callImm` target). -/
@[inline] def getSinglePred (cfg : CfgSummary) (b : Nat) : UInt32 :=
  let off := 4 * b
  if off + 4 ≤ cfg.singlePred.size then readU32LE cfg.singlePred off else noBlockId

/-- `O(1)` `UInt16` register bitmask (`bits 0..10`) live at entry of block `b`. -/
@[inline] def blockLiveIn (cfg : CfgSummary) (b : Nat) : UInt16 :=
  let off := 2 * b
  if off + 2 ≤ cfg.liveIn.size then readU16LE cfg.liveIn off else 0x07FF

/-- `O(1)` `UInt16` register bitmask (`bits 0..10`) live at exit of block `b`. -/
@[inline] def blockLiveOut (cfg : CfgSummary) (b : Nat) : UInt16 :=
  let off := 2 * b
  if off + 2 ≤ cfg.liveOut.size then readU16LE cfg.liveOut off else 0x07FF

end CfgSummary

/-- Top-level `O(1)` accessor for `cfg.liveIn[b]`. -/
@[inline] def blockLiveIn (cfg : CfgSummary) (b : Nat) : UInt16 :=
  cfg.blockLiveIn b

/-- Top-level `O(1)` accessor for `cfg.liveOut[b]`. -/
@[inline] def blockLiveOut (cfg : CfgSummary) (b : Nat) : UInt16 :=
  cfg.blockLiveOut b

/-! ## 2. Exact `UInt16` Register Bitmasks & Per-Op Transfer Functions -/

/-- Bit mask for architectural sBPF register `r ∈ 0..10` (`0` if out of range), routed through `OpMeta`. -/
@[inline] def regBit (r : Reg) : UInt16 :=
  IrOpView.regBit r

/-- All 11 sBPF registers (`r0..r10`). -/
abbrev allRegsMask : UInt16 := 0x07FF

/-- `.exit` reads `r0` ONLY (`0x0001`). -/
abbrev exitUseMask : UInt16 := 0x0001

/-- sBPF argument registers `r1..r5` (`0x003E`). -/
abbrev callArgMask : UInt16 := 0x003E

/-- sBPF caller-clobbered registers `r0..r5` (`0x003F`). -/
abbrev callClobberMask : UInt16 := 0x003F

/-- sBPF callee-saved registers `r6..r10` (`0x07C0`). -/
abbrev calleeSavedMask : UInt16 := 0x07C0

/-- Number of 16-byte `PackedIrProg` slots spanned by an `IrOpView` (`≥ 1`), routed through `OpMeta`. -/
@[inline] def cfgOpStride (op : IrOpView) : Nat :=
  op.slotStride

theorem cfgOpStride_pos (op : IrOpView) : 0 < cfgOpStride op :=
  op.slotStride_pos

/-- Canonical `OpMeta` agreement: `IrOpView.slotStride` agrees identically with `cfgOpStride`. -/
theorem slotStride_eq_cfgOpStride (op : IrOpView) : op.slotStride = cfgOpStride op := rfl

/-- Whether an `IrOpView` terminates a basic block, routed through `OpMeta`. -/
@[inline] def cfgOpIsTerminator (op : IrOpView) : Bool :=
  op.isBlockTerminator

/-- Canonical `OpMeta` agreement: `IrOpView.isBlockTerminator` agrees identically with `cfgOpIsTerminator`. -/
theorem isBlockTerminator_eq_cfgOpIsTerminator (op : IrOpView) :
    op.isBlockTerminator = cfgOpIsTerminator op := rfl

/-- Exact `(useMask, defMask)` register bitmasks for a single `IrOpView` at `pc`.
    `defMask` is routed directly through canonical `IrOpView.defRegMask` (except `.exit`,
    which kills `allRegsMask` for backward liveness) so `CfgSummary` and `MachPlan` can never drift.
    Note: for `.callImm`, `useMask` here is the conservative `0x003E`; `buildCfgSummary`
    refines `.callImm tgt` using `0x003E &&& liveIn[callee]` when `tgt` is a leader block. -/
def opUseDefMasks (p : PackedIrProg) (pc : Nat) (op : IrOpView) : UInt16 × UInt16 :=
  match op with
  | .exit => (exitUseMask, allRegsMask)
  | _ =>
    let u : UInt16 :=
      match op with
      | .empty | .nop _ | .ja _ | .lddw _ _ | .exit => 0
      | .alu64Imm aop dst _ | .alu32Imm aop dst _ =>
        if aop == .mov then 0 else regBit dst
      | .alu64Reg aop dst src | .alu32Reg aop dst src =>
        if aop == .mov then regBit src
        else if aop == .neg then regBit dst
        else regBit dst ||| regBit src
      | .endian _ dst => regBit dst
      | .ldx _ _ src _ => regBit src
      | .stx _ dst src _ => regBit dst ||| regBit src
      | .stImm _ dst _ _ => regBit dst
      | .jcc64Imm _ dst _ _ | .jcc32Imm _ dst _ _ => regBit dst
      | .jcc64Reg _ dst src _ | .jcc32Reg _ dst src _ => regBit dst ||| regBit src
      | .callImm _ | .callSyscall _ => callArgMask
      | .callReg reg => callArgMask ||| regBit reg
      | .frameBump _ | .fastFrameLoad _ _ _ | .fastFrameStoreImm _ _ _ => regBit 10
      | .fastFrameStoreReg _ src _ => regBit 10 ||| regBit src
      | .checkedWindow _ _ base _ _ | .fastWinLoad _ _ _ base _ _ | .fastWinStoreImm _ _ base _ _ _ =>
        regBit base
      | .fastWinStoreReg _ _ base src _ _ => regBit base ||| regBit src
      | .fusedCmpBranch _ isImm aop _ dst src _ _ _ =>
        let uDst := if aop == .mov then 0 else regBit dst
        let uSrc := if isImm then 0 else regBit src
        uDst ||| uSrc
      | .macroOp kind _ _ _ r0 r1 r2 r3 arg0 _ =>
        match kind with
        | .rot64Imm | .rot32Imm | .zextShift64 | .sextShift64 | .ubfx64 | .leaImm64 =>
          regBit r1
        | .csel64 =>
          let isImmCmp := ((arg0 >>> 8) &&& 1) == 1
          let cmpRhs := ((arg0 >>> 16) &&& 0xFF).toUInt8
          let uCmp := if isImmCmp then 0 else regBit cmpRhs
          regBit r1 ||| regBit r2 ||| regBit r3 ||| uCmp
        | .boolCset64 =>
          let isImmCmp := ((arg0 >>> 8) &&& 1) == 1
          let uCmp := if isImmCmp then 0 else regBit r2
          regBit r1 ||| uCmp
        | .satSub64 | .uMin64 | .uMax64 | .shiftAdd64 =>
          regBit r1 ||| regBit r2
        | .u128Add | .u128Sub =>
          regBit r0 ||| regBit r1 ||| regBit r2 ||| regBit r3
        | .constUdiv64 | .constUdiv32 =>
          regBit r0
        | .pubkeyEqBranch =>
          let uA := match p.getSlot (pc + 3) with
            | .fastWinLoad _ _ _ baseA _ _ => regBit baseA
            | _ => allRegsMask
          let uB := match p.getSlot (pc + 1) with
            | .fastWinLoad _ _ _ baseB _ _ => regBit baseB
            | _ => allRegsMask
          uA ||| uB
        | .winLoadPair64 =>
          match p.getSlot (pc + 1) with
          | .fastWinLoad _ _ _ base _ _ => regBit base
          | _ => allRegsMask
        | .winStorePair64 =>
          let uBase := match p.getSlot (pc + 1) with
            | .fastWinStoreReg _ _ base _ _ _ => regBit base
            | _ => allRegsMask
          uBase ||| regBit r1 ||| regBit r2
    (u, op.defRegMask)

/-- Canonical `OpMeta` agreement: for every non-`.exit` op, `(opUseDefMasks p pc op).2 = op.defRegMask`. -/
theorem opUseDefMasks_snd_eq_defRegMask (p : PackedIrProg) (pc : Nat) (op : IrOpView)
    (hne : op ≠ .exit) : (opUseDefMasks p pc op).2 = op.defRegMask := by
  cases op <;> first | rfl | exact absurd rfl hne

/-- Backward single-op liveness transfer `liveBefore = use ||| (liveAfter &&& ~~~def)`. -/
@[inline] def stepOpLiveBack (p : PackedIrProg) (pc : Nat) (op : IrOpView)
    (liveAfter : UInt16) : UInt16 :=
  match op with
  | .exit => exitUseMask
  | _ =>
    let (u, d) := opUseDefMasks p pc op
    u ||| (liveAfter &&& (~~~d))

/-- Callee-aware backward single-op liveness transfer using `cfg.liveIn[callee]` on `.callImm`. -/
@[inline] def stepOpLiveBackWithCfg (p : PackedIrProg) (cfg : CfgSummary) (pc : Nat)
    (op : IrOpView) (liveAfter : UInt16) : UInt16 :=
  match op with
  | .exit => exitUseMask
  | .callImm tgt =>
    let cb := cfg.blockOfPc tgt.toNat
    let argMask :=
      if cb.toNat < cfg.numBlocks then callArgMask &&& cfg.blockLiveIn cb.toNat
      else callArgMask
    argMask ||| (liveAfter &&& (~~~callClobberMask))
  | _ => stepOpLiveBack p pc op liveAfter

/-! ## 3. Single Linear Leader Partition (`partitionBlocksLoop`) & Structural Proofs -/

/-- Single linear pass over `0 .. p.numSlots - 1` partitioning `p.isLeader` into contiguous
    basic-block ranges `[blockStart[b], blockEnd[b])` and filling `pcToBlock` (`UInt32` LE). -/
def partitionBlocksLoop (p : PackedIrProg) :
    Nat → Nat → Array UInt32 → Array UInt32 → ByteArray →
    Array UInt32 × Array UInt32 × ByteArray
  | 0, _, starts, ends, p2b => (starts, ends, p2b)
  | rem + 1, pc, starts, ends, p2b =>
    if p.isLeader pc then
      let ends1 :=
        if starts.size > 0 then ends.set! (starts.size - 1) pc.toUInt32
        else ends
      let bid := starts.size.toUInt32
      let starts' := starts.push pc.toUInt32
      let ends' := ends1.push p.numSlots.toUInt32
      let p2b' := writeU32LE p2b (4 * pc) bid
      partitionBlocksLoop p rem (pc + 1) starts' ends' p2b'
    else
      let p2b' := writeU32LE p2b (4 * pc) noBlockId
      partitionBlocksLoop p rem (pc + 1) starts ends p2b'

private theorem array_push_get!_lt {α : Type} [Inhabited α] (a : Array α) (v : α) (i : Nat)
    (hi : i < a.size) : (a.push v)[i]! = a[i]! := by
  have hi' : i < (a.push v).size := by rw [Array.size_push]; omega
  rw [getElem!_pos (a.push v) i hi', getElem!_pos a i hi, Array.getElem_push_lt hi]

private theorem array_push_get!_eq {α : Type} [Inhabited α] (a : Array α) (v : α) :
    (a.push v)[a.size]! = v := by
  have hi' : a.size < (a.push v).size := by rw [Array.size_push]; omega
  rw [getElem!_pos (a.push v) a.size hi', Array.getElem_push_eq]

private structure PartitionInv (p : PackedIrProg) (pc : Nat)
    (starts ends : Array UInt32) (p2b : ByteArray) : Prop where
  sizeEq   : starts.size = ends.size
  p2bSize  : p2b.size = 4 * p.numSlots
  bounds   : ∀ i, i < starts.size →
    starts[i]!.toNat < ends[i]!.toNat ∧
    ends[i]!.toNat ≤ p.numSlots ∧
    p.isLeader starts[i]!.toNat = true
  lastEnd  : starts.size > 0 →
    starts[starts.size - 1]!.toNat < pc ∧ ends[starts.size - 1]!.toNat = p.numSlots
  sorted   : ∀ i, i + 1 < starts.size → starts[i]!.toNat < starts[i + 1]!.toNat
  adj      : ∀ i, i + 1 < starts.size → ends[i]!.toNat = starts[i + 1]!.toNat

private theorem partitionBlocksLoop_inv (p : PackedIrProg) (hsmall : p.numSlots < 2 ^ 32) :
    ∀ rem pc starts ends p2b,
      pc + rem ≤ p.numSlots →
      PartitionInv p pc starts ends p2b →
      let r := partitionBlocksLoop p rem pc starts ends p2b
      PartitionInv p (pc + rem) r.1 r.2.1 r.2.2
  | 0, pc, starts, ends, p2b, _, hinv => by
    simpa [partitionBlocksLoop] using hinv
  | rem + 1, pc, starts, ends, p2b, hle, hinv => by
    unfold partitionBlocksLoop
    have hpcU32 : pc.toUInt32.toNat = pc := by
      simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show pc < 2 ^ 32 by omega)]
    have hnU32 : p.numSlots.toUInt32.toNat = p.numSlots := by
      simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hsmall]
    by_cases hlead : p.isLeader pc = true
    · simp only [hlead, ↓reduceIte]
      let ends1 := if starts.size > 0 then ends.set! (starts.size - 1) pc.toUInt32 else ends
      have hends1Sz : ends1.size = starts.size := by
        show (if starts.size > 0 then ends.set! (starts.size - 1) pc.toUInt32 else ends).size = starts.size
        split
        · rw [array_set_bang_size, hinv.sizeEq]
        · exact hinv.sizeEq.symm
      have hstep : PartitionInv p (pc + 1)
          (starts.push pc.toUInt32) (ends1.push p.numSlots.toUInt32)
          (writeU32LE p2b (4 * pc) starts.size.toUInt32) :=
        { sizeEq  := by rw [Array.size_push, Array.size_push, hends1Sz]
          p2bSize := by rw [writeU32LE_size]; exact hinv.p2bSize
          bounds  := fun i hi => by
            rw [Array.size_push] at hi
            by_cases hlt : i < starts.size
            · rw [array_push_get!_lt starts pc.toUInt32 i hlt,
                  array_push_get!_lt ends1 p.numSlots.toUInt32 i (by omega)]
              have hpos : starts.size > 0 := by omega
              change starts[i]!.toNat < (if starts.size > 0 then ends.set! (starts.size - 1) pc.toUInt32 else ends)[i]!.toNat ∧
                     (if starts.size > 0 then ends.set! (starts.size - 1) pc.toUInt32 else ends)[i]!.toNat ≤ p.numSlots ∧
                     p.isLeader starts[i]!.toNat = true
              simp only [hpos, ↓reduceIte]
              by_cases hlast : i = starts.size - 1
              · subst hlast
                rw [getElem_bang_set_bang_self ends (starts.size - 1) pc.toUInt32 (by rw [← hinv.sizeEq]; omega), hpcU32]
                exact ⟨(hinv.lastEnd hpos).1, by omega, (hinv.bounds _ hlt).2.2⟩
              · rw [getElem_bang_set_bang_ne ends (starts.size - 1) i pc.toUInt32 (by omega)]
                exact hinv.bounds i hlt
            · have heq : i = starts.size := by omega
              subst heq
              rw [array_push_get!_eq starts pc.toUInt32, ← hends1Sz,
                  array_push_get!_eq ends1 p.numSlots.toUInt32, hpcU32, hnU32]
              exact ⟨by omega, Nat.le_refl _, hlead⟩
          lastEnd := fun _ => by
            have hidx : (starts.push pc.toUInt32).size - 1 = starts.size := by
              rw [Array.size_push]; omega
            rw [hidx, array_push_get!_eq starts pc.toUInt32, ← hends1Sz,
                array_push_get!_eq ends1 p.numSlots.toUInt32, hpcU32, hnU32]
            exact ⟨by omega, rfl⟩
          sorted := fun i hi => by
            rw [Array.size_push] at hi
            rw [array_push_get!_lt starts pc.toUInt32 i (by omega)]
            by_cases hlt : i + 1 < starts.size
            · rw [array_push_get!_lt starts pc.toUInt32 (i + 1) hlt]
              exact hinv.sorted i hlt
            · have heq : i + 1 = starts.size := by omega
              have hpos : starts.size > 0 := by omega
              have hiLast : i = starts.size - 1 := by omega
              rw [heq, array_push_get!_eq starts pc.toUInt32, hiLast, hpcU32]
              exact (hinv.lastEnd hpos).1
          adj := fun i hi => by
            rw [Array.size_push] at hi
            have hilt : i < starts.size := by omega
            have hpos : starts.size > 0 := by omega
            rw [array_push_get!_lt ends1 p.numSlots.toUInt32 i (by omega)]
            change (if starts.size > 0 then ends.set! (starts.size - 1) pc.toUInt32 else ends)[i]!.toNat =
              (starts.push pc.toUInt32)[i + 1]!.toNat
            simp only [hpos, ↓reduceIte]
            by_cases hlt : i + 1 < starts.size
            · rw [getElem_bang_set_bang_ne ends (starts.size - 1) i pc.toUInt32 (by omega),
                  array_push_get!_lt starts pc.toUInt32 (i + 1) hlt]
              exact hinv.adj i hlt
            · have heq : i + 1 = starts.size := by omega
              have hiLast : i = starts.size - 1 := by omega
              rw [heq, array_push_get!_eq starts pc.toUInt32, hiLast,
                  getElem_bang_set_bang_self ends (starts.size - 1) pc.toUInt32 (by rw [← hinv.sizeEq]; omega)] }
      have ih := partitionBlocksLoop_inv p hsmall rem (pc + 1) _ _ _ (by omega) hstep
      rw [show pc + (rem + 1) = pc + 1 + rem by omega]
      exact ih
    · simp only [hlead, Bool.false_eq_true, ↓reduceIte]
      have hstep : PartitionInv p (pc + 1) starts ends (writeU32LE p2b (4 * pc) noBlockId) :=
        { sizeEq  := hinv.sizeEq
          p2bSize := by rw [writeU32LE_size]; exact hinv.p2bSize
          bounds  := hinv.bounds
          lastEnd := fun h => ⟨Nat.lt_trans (hinv.lastEnd h).1 (Nat.lt_succ_self pc), (hinv.lastEnd h).2⟩
          sorted  := hinv.sorted
          adj     := hinv.adj }
      have ih := partitionBlocksLoop_inv p hsmall rem (pc + 1) _ _ _ (by omega) hstep
      rw [show pc + (rem + 1) = pc + 1 + rem by omega]
      exact ih

/-! ## 4. Per-Block CFG Edge + `(gen, kill)` Scanner, Iterative RPO, & `UInt16` Liveness Fixpoint -/

/-- Auxiliary per-block CFG summary computed in one linear pass over all slots. -/
private structure BlockCfgAux where
  succ0            : Array UInt32
  succ1            : Array UInt32
  calleeBlk        : Array UInt32 -- `blockId` of `.callImm` target if leader, else `0xFFFFFFFF`
  genMask          : ByteArray    -- `UInt16` LE per block (pre-call if `calleeBlk != 0xFFFFFFFF`)
  killMask         : ByteArray    -- `UInt16` LE per block (pre-call if `calleeBlk != 0xFFFFFFFF`)
  predCount        : ByteArray    -- `UInt16` LE per block
  singlePred       : ByteArray    -- `UInt32` LE per block (`0xFFFFFFFF` unless unique intra-fn pred)
  hasInternalCalls : Bool
  hasSyscalls      : Bool
  hasCallReg       : Bool

@[inline] private def p2bLookup (p2b : ByteArray) (pc : Nat) : UInt32 :=
  let off := 4 * pc
  if off + 4 ≤ p2b.size then readU32LE p2b off else noBlockId

/-- Record a static intra-function CFG edge `srcBlk -> dstBlk` into `predCount`/`singlePred`. -/
@[inline] private def addPredEdge (predCount singlePred : ByteArray) (entryBlk : UInt32)
    (srcBlk dstBlk : UInt32) : ByteArray × ByteArray :=
  if dstBlk == noBlockId then (predCount, singlePred)
  else
    let b := dstBlk.toNat
    let pOff := 2 * b
    let sOff := 4 * b
    if pOff + 2 ≤ predCount.size && sOff + 4 ≤ singlePred.size then
      let oldCnt := readU16LE predCount pOff
      let newCnt : UInt16 := if oldCnt < 0xFFFF then oldCnt + 1 else 0xFFFF
      let pc' := writeU16LE predCount pOff newCnt
      let sp' :=
        if newCnt == 1 && dstBlk != entryBlk then writeU32LE singlePred sOff srcBlk
        else writeU32LE singlePred sOff noBlockId
      (pc', sp')
    else
      (predCount, singlePred)

/-- Mark `tgtBlk` as a `callImm` entry (blocks cross-call `singlePred` propagation). -/
@[inline] private def markCallTarget (predCount singlePred : ByteArray) (tgtBlk : UInt32) :
    ByteArray × ByteArray :=
  if tgtBlk == noBlockId then (predCount, singlePred)
  else
    let b := tgtBlk.toNat
    let pOff := 2 * b
    let sOff := 4 * b
    if pOff + 2 ≤ predCount.size && sOff + 4 ≤ singlePred.size then
      let oldCnt := readU16LE predCount pOff
      let newCnt : UInt16 := if oldCnt ≤ 0xFFFD then oldCnt + 2 else 0xFFFF
      (writeU16LE predCount pOff newCnt, writeU32LE singlePred sOff noBlockId)
    else
      (predCount, singlePred)

/-- Scan one basic block `[cur, endPc)` forward, accumulating `(gen, kill)`, call flags,
    terminator successors `(s0, s1)`, and optional `callImm` callee block ID. -/
private def scanOneBlock (p : PackedIrProg) (p2b : ByteArray) :
    Nat → Nat → Nat → UInt16 → UInt16 → Bool → Bool → Bool →
    UInt16 × UInt16 × UInt32 × UInt32 × UInt32 × Bool × Bool × Bool
  | 0, _, endPc, gen, kill, hInt, hSys, hCReg =>
    (gen, kill, p2bLookup p2b endPc, noBlockId, noBlockId, hInt, hSys, hCReg)
  | fuel + 1, cur, endPc, gen, kill, hInt, hSys, hCReg =>
    if cur < endPc then
      let op := p.getSlot cur
      let stride := cfgOpStride op
      let nextPc := cur + stride
      match op with
      | .ja off =>
        let s0 := p2bLookup p2b (jumpTargetPc cur off)
        (gen, kill, s0, noBlockId, noBlockId, hInt, hSys, hCReg)
      | .jcc64Imm _ dst off _ | .jcc32Imm _ dst off _ =>
        let gen' := gen ||| (regBit dst &&& (~~~kill))
        let s0 := p2bLookup p2b (jumpTargetPc cur off)
        let ft := p2bLookup p2b nextPc
        let s1 := if ft == s0 then noBlockId else ft
        (gen', kill, s0, s1, noBlockId, hInt, hSys, hCReg)
      | .jcc64Reg _ dst src off | .jcc32Reg _ dst src off =>
        let gen' := gen ||| ((regBit dst ||| regBit src) &&& (~~~kill))
        let s0 := p2bLookup p2b (jumpTargetPc cur off)
        let ft := p2bLookup p2b nextPc
        let s1 := if ft == s0 then noBlockId else ft
        (gen', kill, s0, s1, noBlockId, hInt, hSys, hCReg)
      | .fusedCmpBranch _ isImm aop _ dst src brOff _ _ =>
        let u := (if aop == .mov then 0 else regBit dst) ||| (if isImm then 0 else regBit src)
        let gen' := gen ||| (u &&& (~~~kill))
        let s0 := p2bLookup p2b (jumpTargetPc (cur + 1) brOff)
        let ft := p2bLookup p2b nextPc
        let s1 := if ft == s0 then noBlockId else ft
        (gen', kill, s0, s1, noBlockId, hInt, hSys, hCReg)
      | .macroOp .pubkeyEqBranch _ _ _ _ _ _ _ _ arg1 =>
        let (u, _) := opUseDefMasks p cur op
        let gen' := gen ||| (u &&& (~~~kill))
        let off := Int16.ofUInt16 arg1.toUInt16
        let tgt := ((cur : Int) + (stride : Int) + off.toInt).toNat
        let s0 := p2bLookup p2b tgt
        let ft := p2bLookup p2b nextPc
        let s1 := if ft == s0 then noBlockId else ft
        (gen', kill, s0, s1, noBlockId, hInt, hSys, hCReg)
      | .callImm tgt =>
        let cb := p2bLookup p2b tgt.toNat
        let ft := p2bLookup p2b nextPc
        if cb != noBlockId then
          -- Keep pre-call `(gen, kill)` separate so liveness fixpoint refines `0x003E &&& liveIn[cb]`.
          (gen, kill, ft, noBlockId, cb, true, hSys, hCReg)
        else
          let gen' := gen ||| (callArgMask &&& (~~~kill))
          let kill' := kill ||| callClobberMask
          (gen', kill', ft, noBlockId, noBlockId, true, hSys, hCReg)
      | .callSyscall _ =>
        -- `callSyscall` sets `hasSyscalls := true` and NEVER sets `hasInternalCalls`!
        let gen' := gen ||| (callArgMask &&& (~~~kill))
        let kill' := kill ||| callClobberMask
        let ft := p2bLookup p2b nextPc
        (gen', kill', ft, noBlockId, noBlockId, hInt, true, hCReg)
      | .callReg r =>
        let gen' := gen ||| ((callArgMask ||| regBit r) &&& (~~~kill))
        let kill' := kill ||| callClobberMask
        let ft := p2bLookup p2b nextPc
        (gen', kill', ft, noBlockId, noBlockId, true, hSys, true)
      | .exit =>
        let gen' := gen ||| (exitUseMask &&& (~~~kill))
        (gen', allRegsMask, noBlockId, noBlockId, noBlockId, hInt, hSys, hCReg)
      | _ =>
        let (u, d) := opUseDefMasks p cur op
        let gen' := gen ||| (u &&& (~~~kill))
        let kill' := kill ||| d
        scanOneBlock p p2b fuel nextPc endPc gen' kill' hInt hSys hCReg
    else
      let ft := p2bLookup p2b endPc
      (gen, kill, ft, noBlockId, noBlockId, hInt, hSys, hCReg)

/-- Fill `singlePred` with `0xFFFFFFFF` for `numBlocks` entries. -/
private def initSinglePredLoop : Nat → Nat → ByteArray → ByteArray
  | 0, _, buf => buf
  | rem + 1, i, buf => initSinglePredLoop rem (i + 1) (writeU32LE buf (4 * i) noBlockId)

private theorem initSinglePredLoop_size :
    ∀ rem i buf, (initSinglePredLoop rem i buf).size = buf.size
  | 0, _, _ => rfl
  | rem + 1, i, buf => by
    unfold initSinglePredLoop
    rw [initSinglePredLoop_size, writeU32LE_size]

/-- Scan all basic blocks `0 .. numBlocks - 1` once to populate edges, `(gen, kill)`,
    predecessor counts, and call classification flags. -/
private def scanAllBlocks (p : PackedIrProg) (starts ends : Array UInt32) (p2b : ByteArray)
    (entryBlk : UInt32) : BlockCfgAux :=
  let nBlks := starts.size
  Id.run do
    let mut succ0 := Array.replicate nBlks noBlockId
    let mut succ1 := Array.replicate nBlks noBlockId
    let mut calleeBlk := Array.replicate nBlks noBlockId
    let mut genMask := zeroByteArray (2 * nBlks)
    let mut killMask := zeroByteArray (2 * nBlks)
    let mut predCount := zeroByteArray (2 * nBlks)
    let mut singlePred := initSinglePredLoop nBlks 0 (zeroByteArray (4 * nBlks))
    let mut hInt := false
    let mut hSys := false
    let mut hCReg := false
    for b in [0 : nBlks] do
      let sp := starts[b]!.toNat
      let ep := ends[b]!.toNat
      let (g, k, s0, s1, cb, hi, hs, hr) :=
        scanOneBlock p p2b (ep - sp) sp ep 0 0 hInt hSys hCReg
      hInt := hi
      hSys := hs
      hCReg := hr
      genMask := writeU16LE genMask (2 * b) g
      killMask := writeU16LE killMask (2 * b) k
      succ0 := succ0.set! b s0
      succ1 := succ1.set! b s1
      calleeBlk := calleeBlk.set! b cb
      let bu := b.toUInt32
      let (pc1, sp1) := addPredEdge predCount singlePred entryBlk bu s0
      let (pc2, sp2) := addPredEdge pc1 sp1 entryBlk bu s1
      let (pc3, sp3) := markCallTarget pc2 sp2 cb
      predCount := pc3
      singlePred := sp3
    return {
      succ0, succ1, calleeBlk, genMask, killMask, predCount, singlePred,
      hasInternalCalls := hInt, hasSyscalls := hSys, hasCallReg := hCReg
    }

/-- Iterative explicit-stack Reverse Post-Order (`rpoOrder`) over `0 .. numBlocks - 1`.
    Zero recursion; visits every block (`entryBlk` first, then any disconnected/callee blocks). -/
private def computeRpoOrder (numBlocks : Nat) (entryBlk : UInt32)
    (succ0 succ1 calleeBlk : Array UInt32) : Array UInt32 :=
  if numBlocks == 0 then #[]
  else
    Id.run do
      let mut vis := BitSet.empty numBlocks
      let mut post : Array UInt32 := Array.mkEmpty numBlocks
      let mut stack : Array UInt32 := Array.mkEmpty (min numBlocks 64 + 16)
      -- Helper macro-like loop to drain DFS from a root block `root`
      let runRoot (root : Nat) (visIn : BitSet) (postIn stackIn : Array UInt32) :
          BitSet × Array UInt32 × Array UInt32 := Id.run do
        if root ≥ numBlocks || visIn.test root then
          return (visIn, postIn, stackIn)
        let mut v := visIn.set root
        let mut po := postIn
        let mut st := stackIn.push (root.toUInt32 <<< 1)
        -- Fuel bounded strictly by `2 * numBlocks + 4` (each block pushed at most twice: pre & post)
        let mut fuel := 2 * numBlocks + 4
        while !st.isEmpty && fuel > 0 do
          fuel := fuel - 1
          let top := st.back!
          st := st.pop
          let bid := (top >>> 1).toNat
          if (top &&& 1) == 1 then
            po := po.push bid.toUInt32
          else
            st := st.push (top ||| 1)
            -- Push unvisited children (callee, succ1, succ0) so succ0 is explored first
            let cb := if bid < calleeBlk.size then calleeBlk[bid]! else noBlockId
            if cb != noBlockId && cb.toNat < numBlocks && !v.test cb.toNat then
              v := v.set cb.toNat
              st := st.push (cb <<< 1)
            let s1 := if bid < succ1.size then succ1[bid]! else noBlockId
            if s1 != noBlockId && s1.toNat < numBlocks && !v.test s1.toNat then
              v := v.set s1.toNat
              st := st.push (s1 <<< 1)
            let s0 := if bid < succ0.size then succ0[bid]! else noBlockId
            if s0 != noBlockId && s0.toNat < numBlocks && !v.test s0.toNat then
              v := v.set s0.toNat
              st := st.push (s0 <<< 1)
        return (v, po, st)
      if entryBlk != noBlockId && entryBlk.toNat < numBlocks then
        let (v', po', st') := runRoot entryBlk.toNat vis post stack
        vis := v'; post := po'; stack := st'
      for b in [0 : numBlocks] do
        if !vis.test b then
          let (v', po', st') := runRoot b vis post stack
          vis := v'; post := po'; stack := st'
      return post.reverse

/-- Bounded iterative backward `UInt16` register-liveness fixpoint (`≤ numBlocks + 1` sweeps
    in reverse RPO order, terminating immediately when `changed == false`; zero runtime fallback). -/
private def computeLivenessFixpoint (numBlocks : Nat) (rpoOrder : Array UInt32)
    (aux : BlockCfgAux) : ByteArray × ByteArray :=
  if numBlocks == 0 then (ByteArray.empty, ByteArray.empty)
  else
    Id.run do
      let mut liveIn := zeroByteArray (2 * numBlocks)
      let mut liveOut := zeroByteArray (2 * numBlocks)
      let rpoLen := rpoOrder.size
      let maxIters := numBlocks + 1
      let mut iter := 0
      let mut changed := true
      while changed && iter < maxIters do
        iter := iter + 1
        changed := false
        -- Sweep in reverse RPO (post-order) for rapid convergence (`2-3` passes on real CFGs)
        let mut idx := rpoLen
        while idx > 0 do
          idx := idx - 1
          let b := rpoOrder[idx]!.toNat
          if b < numBlocks then
            let s0 := aux.succ0[b]!
            let s1 := aux.succ1[b]!
            let m0 : UInt16 :=
              if s0 != noBlockId && s0.toNat < numBlocks then readU16LE liveIn (2 * s0.toNat) else 0
            let m1 : UInt16 :=
              if s1 != noBlockId && s1.toNat < numBlocks then readU16LE liveIn (2 * s1.toNat) else 0
            let oldOut := readU16LE liveOut (2 * b)
            let newOut := oldOut ||| m0 ||| m1
            let g := readU16LE aux.genMask (2 * b)
            let k := readU16LE aux.killMask (2 * b)
            let cb := aux.calleeBlk[b]!
            let newInRaw : UInt16 :=
              if cb != noBlockId && cb.toNat < numBlocks then
                let calleeIn := readU16LE liveIn (2 * cb.toNat)
                let afterPre := (newOut &&& (~~~callClobberMask)) ||| (callArgMask &&& calleeIn)
                g ||| (afterPre &&& (~~~k))
              else
                g ||| (newOut &&& (~~~k))
            let oldIn := readU16LE liveIn (2 * b)
            let newIn := oldIn ||| newInRaw
            if newOut != oldOut then
              liveOut := writeU16LE liveOut (2 * b) newOut
              changed := true
            if newIn != oldIn then
              liveIn := writeU16LE liveIn (2 * b) newIn
              changed := true
      return (liveIn, liveOut)

/-- **Build Canonical `CfgSummary` in `O(N)`:**
    Partitions `p.isLeader` into contiguous basic blocks, computes CSR edge/predecessor summary,
    strictly separates `hasInternalCalls` from `hasSyscalls`, builds iterative `rpoOrder`, and
    solves ABI-accurate backward `UInt16` register liveness (`liveIn`, `liveOut`). -/
def buildCfgSummary (p : PackedIrProg) : CfgSummary :=
  let n := p.numSlots
  let (starts, ends, p2b) := partitionBlocksLoop p n 0 #[] #[] (zeroByteArray (4 * n))
  let numBlocks := starts.size
  let entryBlk := p2bLookup p2b p.entryPc
  let aux := scanAllBlocks p starts ends p2b entryBlk
  let rpoOrder := computeRpoOrder numBlocks entryBlk aux.succ0 aux.succ1 aux.calleeBlk
  let (liveIn, liveOut) := computeLivenessFixpoint numBlocks rpoOrder aux
  { numBlocks        := numBlocks
    blockStart       := starts
    blockEnd         := ends
    pcToBlock        := p2b
    rpoOrder         := rpoOrder
    predCount        := aux.predCount
    singlePred       := aux.singlePred
    liveIn           := liveIn
    liveOut          := liveOut
    hasInternalCalls := aux.hasInternalCalls
    hasSyscalls      := aux.hasSyscalls
    hasCallReg       := aux.hasCallReg }

/-! ## 5. Single-Block Per-Slot Liveness & `O(1)` Non-Recursive `regLiveAfter` -/

/-- Collect valid op start PCs inside `[cur, endPc)` in linear `O(endPc - cur)` time. -/
private def collectBlockOpPcs (p : PackedIrProg) (cur endPc : Nat) (acc : Array Nat) : Array Nat :=
  if h : cur < endPc then
    let op := p.getSlot cur
    let stride := cfgOpStride op
    let acc' := acc.push cur
    if cfgOpIsTerminator op then acc'
    else
      have : endPc - (cur + stride) < endPc - cur := by have := cfgOpStride_pos op; omega
      collectBlockOpPcs p (cur + stride) endPc acc'
  else acc
termination_by endPc - cur

/-- Compute exact per-slot `UInt16` live-after masks for all slots in `[startPc, endPc)`
    in a single linear backward sweep (`O(endPc - startPc)` time, zero CFG recursion).
    Entry `res[pc - startPc]` is the exact mask of registers live immediately AFTER `pc`. -/
def computeBlockSlotLiveAfter (p : PackedIrProg) (startPc endPc : Nat) (outMask : UInt16) :
    Array UInt16 :=
  if endPc ≤ startPc then #[]
  else
    let len := endPc - startPc
    let opPcs := collectBlockOpPcs p startPc endPc (Array.mkEmpty len)
    Id.run do
      let mut res := Array.replicate len outMask
      let mut live := outMask
      let mut i := opPcs.size
      while i > 0 do
        i := i - 1
        let pc := opPcs[i]!
        if pc ≥ startPc && pc - startPc < len then
          res := res.set! (pc - startPc) live
        live := stepOpLiveBack p pc (p.getSlot pc) live
      return res

/-- Callee-aware version of `computeBlockSlotLiveAfter` for block `b` using `cfg.blockLiveOut b`
    and `cfg.blockLiveIn callee` on `.callImm`. -/
def computeBlockSlotLiveAfterWithCfg (p : PackedIrProg) (cfg : CfgSummary) (b : Nat) :
    Array UInt16 :=
  if b ≥ cfg.numBlocks || b ≥ cfg.blockStart.size || b ≥ cfg.blockEnd.size then #[]
  else
    let startPc := cfg.blockStart[b]!.toNat
    let endPc := cfg.blockEnd[b]!.toNat
    let outMask := cfg.blockLiveOut b
    if endPc ≤ startPc then #[]
    else
      let len := endPc - startPc
      let opPcs := collectBlockOpPcs p startPc endPc (Array.mkEmpty len)
      Id.run do
        let mut res := Array.replicate len outMask
        let mut live := outMask
        let mut i := opPcs.size
        while i > 0 do
          i := i - 1
          let pc := opPcs[i]!
          if pc ≥ startPc && pc - startPc < len then
            res := res.set! (pc - startPc) live
          live := stepOpLiveBackWithCfg p cfg pc (p.getSlot pc) live
        return res

/-- Binary-search `cfg.blockStart` to find the enclosing basic-block ID for `pc` (`O(log B)`). -/
def findEnclosingBlock (cfg : CfgSummary) (pc : Nat) : UInt32 :=
  let direct := cfg.blockOfPc pc
  if direct != noBlockId then direct
  else
    let n := min cfg.blockStart.size cfg.blockEnd.size
    if n == 0 then noBlockId
    else
      Id.run do
        let mut lo : Nat := 0
        let mut hi : Nat := n
        let mut fuel := n + 1
        while lo + 1 < hi && fuel > 0 do
          fuel := fuel - 1
          let mid := (lo + hi) / 2
          if cfg.blockStart[mid]!.toNat ≤ pc then
            lo := mid
          else
            hi := mid
        if lo < n && cfg.blockStart[lo]!.toNat ≤ pc && pc < cfg.blockEnd[lo]!.toNat then
          return lo.toUInt32
        else
          return noBlockId

/-- Straight-line forward liveness probe inside a single basic block `[cur, endPc)` for register `r`. -/
private def regLiveForwardInBlock (p : PackedIrProg) (cfg : CfgSummary)
    (cur endPc : Nat) (outMask : UInt16) (rBit : UInt16) : Bool :=
  if h : cur < endPc then
    let op := p.getSlot cur
    match op with
    | .exit => (exitUseMask &&& rBit) != 0
    | .callImm tgt =>
      let cb := cfg.blockOfPc tgt.toNat
      let argMask :=
        if cb.toNat < cfg.numBlocks then callArgMask &&& cfg.blockLiveIn cb.toNat
        else callArgMask
      if (argMask &&& rBit) != 0 then true
      else if (callClobberMask &&& rBit) != 0 then false
      else (outMask &&& rBit) != 0
    | _ =>
      let (u, d) := opUseDefMasks p cur op
      if (u &&& rBit) != 0 then true
      else if (d &&& rBit) != 0 then false
      else if cfgOpIsTerminator op then (outMask &&& rBit) != 0
      else
        let stride := cfgOpStride op
        have : endPc - (cur + stride) < endPc - cur := by have := cfgOpStride_pos op; omega
        regLiveForwardInBlock p cfg (cur + stride) endPc outMask rBit
  else
    (outMask &&& rBit) != 0
termination_by endPc - cur

/-- **Fast Non-Recursive Register Liveness Query (`regLiveAfter`):**
    Returns `true` iff register `r` may be live immediately after executing the op at `pc`.
    Zero CFG recursion (`O(1)` at block-tail ops via `blockLiveOut`; strictly linear straight-line
    inside the enclosing block otherwise, with zero heap allocations). -/
def regLiveAfter (p : PackedIrProg) (cfg : CfgSummary) (pc : Nat) (r : Reg) : Bool :=
  let rBit := regBit r
  if rBit == 0 then false
  else
    let bid := findEnclosingBlock cfg pc
    if bid == noBlockId || bid.toNat ≥ cfg.blockEnd.size then true
    else
      let op := p.getSlot pc
      if op == .exit then false
      else
        let endPc := cfg.blockEnd[bid.toNat]!.toNat
        let outMask := cfg.blockLiveOut bid.toNat
        if cfgOpIsTerminator op then
          (outMask &&& rBit) != 0
        else
          let nextPc := pc + cfgOpStride op
          regLiveForwardInBlock p cfg nextPc endPc outMask rBit

/-! ## 6. Structural Coherence & ABI Hygiene Theorems -/

theorem exitUseMask_r0_only :
    (exitUseMask &&& regBit 0) ≠ 0 ∧
    ∀ r : Reg, r ≠ 0 → (exitUseMask &&& regBit r) = 0 := by
  refine ⟨by decide, fun r hr => ?_⟩
  unfold regBit IrOpView.regBit exitUseMask
  split
  · rename_i hlt
    have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by
      have hne : r.toNat ≠ 0 := fun h0 => hr (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0))
      have : r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 ∨ r.toNat = 4 ∨ r.toNat = 5 ∨
             r.toNat = 6 ∨ r.toNat = 7 ∨ r.toNat = 8 ∨ r.toNat = 9 ∨ r.toNat = 10 := by omega
      rcases this with h | h | h | h | h | h | h | h | h | h
      · exact Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))
      · exact Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))))))))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · decide

theorem callClobberMask_preserves_callee_saved :
    ∀ r : Reg, 6 ≤ r.toNat → r.toNat < 11 → (callClobberMask &&& regBit r) = 0 := by
  intro r hlo hhi
  unfold regBit IrOpView.regBit callClobberMask
  simp only [hhi, ↓reduceIte]
  have : r.toNat = 6 ∨ r.toNat = 7 ∨ r.toNat = 8 ∨ r.toNat = 9 ∨ r.toNat = 10 := by omega
  rcases this with h | h | h | h | h
  · have : r = 6 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h); subst this; decide
  · have : r = 7 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h); subst this; decide
  · have : r = 8 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h); subst this; decide
  · have : r = 9 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h); subst this; decide
  · have : r = 10 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h); subst this; decide

theorem buildCfgSummary_blocks_wf (p : PackedIrProg) (hsmall : p.numSlots < 2 ^ 32) :
    let cfg := buildCfgSummary p
    cfg.blockStart.size = cfg.numBlocks ∧
    cfg.blockEnd.size = cfg.numBlocks ∧
    cfg.pcToBlock.size = 4 * p.numSlots ∧
    ∀ i, i < cfg.numBlocks →
      cfg.blockStart[i]!.toNat < cfg.blockEnd[i]!.toNat ∧
      cfg.blockEnd[i]!.toNat ≤ p.numSlots ∧
      p.isLeader cfg.blockStart[i]!.toNat = true := by
  have hinit : PartitionInv p 0 #[] #[] (zeroByteArray (4 * p.numSlots)) :=
    { sizeEq  := rfl
      p2bSize := zeroByteArray_size (4 * p.numSlots)
      bounds  := fun _ h => by simp at h
      lastEnd := fun h => by simp at h
      sorted  := fun _ h => by simp at h
      adj     := fun _ h => by simp at h }
  have hres := partitionBlocksLoop_inv p hsmall p.numSlots 0 #[] #[]
    (zeroByteArray (4 * p.numSlots)) (by omega) hinit
  refine ⟨rfl, hres.sizeEq.symm, hres.p2bSize, hres.bounds⟩

theorem buildCfgSummary_blocks_disjoint (p : PackedIrProg) (hsmall : p.numSlots < 2 ^ 32) :
    let cfg := buildCfgSummary p
    ∀ b1 b2, b1 < cfg.numBlocks → b2 < cfg.numBlocks → b1 ≠ b2 →
      cfg.blockEnd[b1]!.toNat ≤ cfg.blockStart[b2]!.toNat ∨
      cfg.blockEnd[b2]!.toNat ≤ cfg.blockStart[b1]!.toNat := by
  have hinit : PartitionInv p 0 #[] #[] (zeroByteArray (4 * p.numSlots)) :=
    { sizeEq  := rfl
      p2bSize := zeroByteArray_size (4 * p.numSlots)
      bounds  := fun _ h => by simp at h
      lastEnd := fun h => by simp at h
      sorted  := fun _ h => by simp at h
      adj     := fun _ h => by simp at h }
  have hres := partitionBlocksLoop_inv p hsmall p.numSlots 0 #[] #[]
    (zeroByteArray (4 * p.numSlots)) (by omega) hinit
  have hmono : ∀ a k, a + k + 1 < (buildCfgSummary p).numBlocks →
      (buildCfgSummary p).blockEnd[a]!.toNat ≤ (buildCfgSummary p).blockStart[a + k + 1]!.toNat := by
    intro a k
    induction k with
    | zero =>
      intro hlt
      exact Nat.le_of_eq (hres.adj a hlt)
    | succ k ih =>
      intro hlt
      have h1 := ih (by omega)
      have hnum : (buildCfgSummary p).numBlocks =
          (partitionBlocksLoop p p.numSlots 0 #[] #[] (zeroByteArray (4 * p.numSlots))).fst.size := rfl
      have h2 := (hres.bounds (a + k + 1) (by omega)).1
      have h3 := hres.adj (a + k + 1) (by omega)
      change (partitionBlocksLoop p p.numSlots 0 #[] #[] (zeroByteArray (4 * p.numSlots))).snd.fst[a]!.toNat ≤
        (partitionBlocksLoop p p.numSlots 0 #[] #[] (zeroByteArray (4 * p.numSlots))).fst[a + (k + 1) + 1]!.toNat
      change (partitionBlocksLoop p p.numSlots 0 #[] #[] (zeroByteArray (4 * p.numSlots))).snd.fst[a]!.toNat ≤
        (partitionBlocksLoop p p.numSlots 0 #[] #[] (zeroByteArray (4 * p.numSlots))).fst[a + k + 1]!.toNat at h1
      rw [show a + (k + 1) + 1 = a + k + 1 + 1 by omega]
      omega
  dsimp only
  intro b1 b2 hb1 hb2 hne
  by_cases hlt : b1 < b2
  · left
    have hk := hmono b1 (b2 - b1 - 1) (by omega)
    rwa [show b1 + (b2 - b1 - 1) + 1 = b2 by omega] at hk
  · right
    have hk := hmono b2 (b1 - b2 - 1) (by omega)
    rwa [show b2 + (b1 - b2 - 1) + 1 = b1 by omega] at hk

#trjitt_verify_axioms writeU16LE_eq_fast
#trjitt_verify_axioms writeU32LE_eq_fast
#trjitt_verify_axioms cfgOpStride_pos
#trjitt_verify_axioms slotStride_eq_cfgOpStride
#trjitt_verify_axioms isBlockTerminator_eq_cfgOpIsTerminator
#trjitt_verify_axioms opUseDefMasks_snd_eq_defRegMask
#trjitt_verify_axioms exitUseMask_r0_only
#trjitt_verify_axioms callClobberMask_preserves_callee_saved
#trjitt_verify_axioms buildCfgSummary_blocks_wf
#trjitt_verify_axioms buildCfgSummary_blocks_disjoint

end Trjitt.Ir
