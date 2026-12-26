-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.Ir.SkewMeter
import Trjitt.Backend.X64Emit
import Trjitt.Backend.X64LazyMeterProofs

/-!
# Verified x86-64 Spanning-Tree Chord Metering Lowering (`Trjitt.Backend.X64SkewMeterPlan`)

Lowers target-independent Knuth spanning-tree chord metering certificates (`MeterAt`,
`planMeter`, `checkMeter`, `checkedMeter`, `checkedMeter_sound` in `Trjitt.Ir.SkewMeter`)
directly into Zen 5 x86-64 machine code on `x64Cu` (`r15`) via `CodeBuf` / `X64Encoder`,
and proves real `ZellicX86` ISA machine-step soundness over `BitVec 64` `r15`:

1. **Exact x86-64 `MeterAt` Code Generation & Refund Algebra:**
   - `emitX64BlockMeterHeader`:
     * `m.test = false ∧ m.charge = 0` (spanning-tree edge): **0 bytes, 0 instructions, 0 branches**.
     * `m.test = false ∧ m.charge < 0` (refund chord): single `ADD r15, (-m.charge)` (`4`/`7` B, **0 branches**).
     * `m.test = false ∧ m.charge > 0` (forward adjust): single `SUB r15, m.charge` (`4`/`7` B, **0 branches**).
     * `m.test = true` (tested header): `SUB r15, m.charge; JL coldTargetId` (`X64Emit` convention).
   - `emitX64ColdPhiFlush`: out-of-line cold potential flush `ADD r15, (m.charge - m.phi); JMP coldTargetId`
     restoring exact `r15 = vm.cu` (`pot = 0` at `Skew.ObservePt`) before entering `X64ColdStepper`.
   - `skewRefund`, `skewFaultRefund`, `skewExitRefund`, `emitX64SkewRefund`:
     exact mid-block trap & exit refunds (`m.charge - m.phi - consumed`), proved non-negative for all
     `consumed ≤ blockCost` under `BlockMeterOk` and **identically `0` (`0` refund bytes)** at every
     `.callSyscall`, `.callImm`, `.callReg`, and `.exit` block end (`skewRefund_at_zero_behind`).
2. **Real `ZellicX86` ISA Machine-Step Soundness (`ExecSteps`, `RegStep`, `BitVec 64`):**
   - `emitX64BlockMeterHeader_untested_sound` & `emitX64BlockMeterHeader_untested_blockOk`:
     `0` steps (`0` bytes) on tree blocks, `1` branchless `ADD`/`SUB` step on chord blocks,
     discharging `blockCost ≤ vm.cu.toInt` from pre-funding and establishing `SkewX64BodyInv`.
   - `emitX64BlockMeterHeader_tested_funded_sound` & `emitX64BlockMeterHeader_tested_underfunded_sound`:
     exact 2-step `SUB + JL` execution on `ZellicX86` (both `rel32` and relaxed `rel8`), falling
     through when `m.charge ≤ vm.cu + m.phi` and branching to the cold flush stub when underfunded.
   - `emitX64ColdPhiFlush_sound` & `emitX64BlockMeterHeader_to_coldPhiFlush_sound`:
     exact `r15 = BitVec.ofInt 64 vm.cu.toInt` (`vm.cu.toBitVec`, `pot = 0`) restoration into
     `X64ColdStepper`.
   - `emitX64SkewRefund_sound`, `emitX64MacroSlackRefund_sound`, `skewChordTransition_preserve_inv`,
     `skewChordEdge_preserve_inv`, and `skewChordBoundary_exact_cu`: full inductive preservation of
     `SkewX64HeadInv` across CFG edges with `0` edge instructions and exact `pot = 0` at boundaries.
3. **Concrete Multi-Block Tick-Walk Loop + Diamond Code-Size & Branch-Elimination Witnesses:**
   - 5-block tick-walk loop with diamond body + exit (`tickWalkIr`, `tickWalkPlan`, `tickWalkMeter`):
     reduces headers from `5` `SUB+JL` (`50 B`, `5` conditional OOC branches, `3` on the hot heavy loop
     path) to **`1` tested header** (`18 B` total, **64% smaller**, **80% fewer OOC branches**, and
     **`0` bytes / `0` branches** on the interior diamond tree blocks `B1` and `B2`), plus a second
     witness over `SkewMeter.witnessIr` (7-block loop + diamond + `.callSyscall` + `.exit`).
     These figures are bytes of block heads alone, from the folds `emitAllPlainHeaders` and `emitAllSkewHeaders`
     into an empty buffer; they are not sizes of a compiled image.
4. **The Same Plans in the Compiler (`witness_tickWalk_x64_production_meter`, `witness_skewMeter_syscall_x64_production_meter`):**
   - the compiler's checker `X64Emit.Meter.check` accepts both chord plans, and its emitter `X64Emit.Meter.emit`
     (what `emitOrdinaryBlock` calls at every block) writes the same head bytes for them and for its own fallback
     `Meter.plain`: `50` against `18` and `70` against `44`, with one out-of-line second look for the tested loop head.
     Which plan `Meter.checked` picks for a program is the production planner's business and is not stated here.
-/

set_option autoImplicit false

namespace Trjitt.Backend.X64SkewMeterPlan

open BitVec
open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Ir.SkewMeter
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64Proofs
open Trjitt.Backend.IndexedWinGuard
open Trjitt.Backend.X64Lazy
open X64IsaLemmas X64Emit X64EmitOps

/-! ## 1. Exact x86-64 Emitters & Refund Algebra for `MeterAt` -/

/-- Exact x86-64 block-entry metering header for a `MeterAt` certificate into `CodeBuf`:
    - `m.test = true`: `SUB r15, m.charge; JL coldTargetId` (`X64Emit` convention).
    - `m.test = false ∧ m.charge = 0`: **0 bytes, 0 instructions, 0 branches** (`b`).
    - `m.test = false ∧ m.charge < 0`: `ADD r15, (-m.charge)` (`4` or `7` bytes, `0` branches).
    - `m.test = false ∧ m.charge > 0`: `SUB r15, m.charge` (`4` or `7` bytes, `0` branches). -/
def emitX64BlockMeterHeader (b : CodeBuf) (m : MeterAt) (coldTargetId : UInt32) : CodeBuf :=
  if m.test then
    let b := emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)
    emitJccRelaxFixup b .l coldTargetId
  else if m.charge == 0 then
    b
  else if m.charge < 0 then
    emitAlu64ri32 b .add x64Cu (Int32.ofInt (-m.charge))
  else
    emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)

/-- Baseline per-block `X64Emit.emitOrdinaryBlock` header (`SUB r15, blockMaxCu; JL coldTargetId`). -/
def emitX64PlainBlockMeterHeader (b : CodeBuf) (blk : MachBlock) (coldTargetId : UInt32) : CodeBuf :=
  if blk.blockMaxCu.toNat > 0 then
    let b := emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 blk.blockMaxCu)
    emitJccRelaxFixup b .l coldTargetId
  else
    b

/-- Fixup-free prefix of the out-of-line cold potential flush stub:
    adds `m.paid = m.charge - m.phi` to `r15`, restoring exact `r15 = vm.cu` (`pot = 0`). -/
def emitX64ColdPhiFlushPrefix (b : CodeBuf) (m : MeterAt) : CodeBuf :=
  let flush := m.paid
  if flush == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt flush)

/-- Complete out-of-line cold potential flush stub entered on the taken `JL` edge of a tested block:
    restores `r15 := r15 + (m.charge - m.phi) = vm.cu` (`pot = 0`) and jumps to `coldTargetId`. -/
def emitX64ColdPhiFlush (b : CodeBuf) (m : MeterAt) (coldTargetId : UInt32) : CodeBuf :=
  emitJmpFixup (emitX64ColdPhiFlushPrefix b m) coldTargetId

/-- Exact CU refund to add to `r15` inside a block with meter `m` after consuming `consumed` CUs
    of the block, restoring exact `r15 = vm_entry.cu - consumed` (`pot = 0`). -/
@[inline] def skewRefund (m : MeterAt) (consumed : Nat) : Int :=
  m.charge - m.phi - (consumed : Int)

/-- Exact mid-block fault/trap CU refund for a faulting op after `cuBefore` prior CUs
    (`cuBefore + 1` CUs consumed up to and including the faulting op). -/
@[inline] def skewFaultRefund (m : MeterAt) (cuBefore : Nat) : Int :=
  skewRefund m (cuBefore + 1)

/-- Exact exit/call CU refund for an op after `cuBefore` prior CUs consuming `opCu` CUs (default `1`). -/
@[inline] def skewExitRefund (m : MeterAt) (cuBefore : Nat) (opCu : Nat := 1) : Int :=
  skewRefund m (cuBefore + opCu)

/-- Emit an x86-64 CU refund adjustment on `x64Cu` (`r15`): **0 bytes** when `refund = 0`,
    otherwise a single `ADD r15, refund` instruction. -/
def emitX64SkewRefund (b : CodeBuf) (refund : Int) : CodeBuf :=
  if refund == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt refund)

/-- Emit a variable-cost macro slack refund `(blockCost - actualCost)` on `x64Cu` (`r15`):
    **0 bytes** on every fixed-cost block (`actualCost = blockCost`). -/
def emitX64MacroSlackRefund (b : CodeBuf) (slack : Nat) : CodeBuf :=
  if slack == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt (slack : Int))

/-! ### 1.1 Exact Byte-Size & Branch-Fixup Characterization -/

/-- Exact unrelaxed byte length emitted by `emitX64BlockMeterHeader`. -/
def meterHeaderByteCount (m : MeterAt) : Nat :=
  if m.test then
    (if fitsInt8 (Int32.ofInt m.charge) then 4 else 7) + 6
  else if m.charge == 0 then
    0
  else if m.charge < 0 then
    if fitsInt8 (Int32.ofInt (-m.charge)) then 4 else 7
  else
    if fitsInt8 (Int32.ofInt m.charge) then 4 else 7

/-- Exact byte length emitted by `emitX64BlockMeterHeader` after `rel8` branch relaxation (`6 B → 2 B`). -/
def meterHeaderByteCountRelaxed (m : MeterAt) : Nat :=
  if m.test then
    (if fitsInt8 (Int32.ofInt m.charge) then 4 else 7) + 2
  else
    meterHeaderByteCount m

/-- Number of conditional OOC branch fixups emitted by `emitX64BlockMeterHeader` (`1` iff `m.test`). -/
@[inline] def meterHeaderBranchCount (m : MeterAt) : Nat :=
  if m.test then 1 else 0

/-- Exact unrelaxed byte length emitted by baseline `emitX64PlainBlockMeterHeader`. -/
def plainHeaderByteCount (blk : MachBlock) : Nat :=
  if blk.blockMaxCu.toNat > 0 then
    (if fitsInt8 (Int32.ofUInt32 blk.blockMaxCu) then 4 else 7) + 6
  else
    0

/-- Number of conditional OOC branch fixups emitted by baseline `emitX64PlainBlockMeterHeader`. -/
@[inline] def plainHeaderBranchCount (blk : MachBlock) : Nat :=
  if blk.blockMaxCu.toNat > 0 then 1 else 0

theorem alu64ri32_len (op : X64AluOp) (dst : X64Reg) (imm : Int32) :
    (alu64ri32 op dst imm).length = if fitsInt8 imm then 4 else 7 := by
  unfold alu64ri32
  split
  · rfl
  · simp [le32i, le32]

theorem emitAlu64ri32_bytes_size (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32) :
    (emitAlu64ri32 b op dst imm).bytes.size = b.bytes.size + (if fitsInt8 imm then 4 else 7) := by
  rw [emitAlu64ri32_bytes, CodeBuf.pushBytes_size, List.length_map, alu64ri32_len]

theorem emitAlu64ri32_fixupCount (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32) :
    (emitAlu64ri32 b op dst imm).fixupCount = b.fixupCount := rfl

theorem emitRel32Fixup_bytes_size (b : CodeBuf) (tid : UInt32) (kind : UInt8) :
    (b.emitRel32Fixup tid kind).bytes.size = b.bytes.size + 4 := by
  cases b with
  | mk bytes pcOffs fixups =>
    simp [CodeBuf.emitRel32Fixup, CodeBuf.emitU32LE, CodeBuf.size_appendWord]

theorem emitRel32Fixup_fixupCount (b : CodeBuf) (tid : UInt32) (kind : UInt8) :
    (b.emitRel32Fixup tid kind).fixupCount = b.fixupCount + 1 := by
  cases b with
  | mk bytes pcOffs fixups =>
    simp only [CodeBuf.emitRel32Fixup, CodeBuf.emitU32LE, CodeBuf.fixupCount,
      CodeBuf.fixups, FixupSlab.toArray, Array.size_ofFn, FixupSlab.size,
      CodeBuf.pushFixup, CodeBuf.appendFixup, CodeBuf.pushWord, ByteArray.size_push]
    have := fixups.aligned
    omega

theorem emitJccRelaxFixup_bytes_size (b : CodeBuf) (cc : X64Cond) (tid : UInt32) :
    (emitJccRelaxFixup b cc tid).bytes.size = b.bytes.size + 6 := by
  unfold emitJccRelaxFixup
  rw [emitRel32Fixup_bytes_size]
  cases b
  simp only [CodeBuf.emitU8, ByteArray.size_push]

theorem emitJccRelaxFixup_fixupCount (b : CodeBuf) (cc : X64Cond) (tid : UInt32) :
    (emitJccRelaxFixup b cc tid).fixupCount = b.fixupCount + 1 := by
  unfold emitJccRelaxFixup
  rw [emitRel32Fixup_fixupCount]
  cases b
  rfl

theorem emitX64BlockMeterHeader_tree_eq (b : CodeBuf) (m : MeterAt) (tid : UInt32)
    (ht : m.test = false) (hc : m.charge = 0) :
    emitX64BlockMeterHeader b m tid = b := by
  simp [emitX64BlockMeterHeader, ht, hc]

theorem emitX64BlockMeterHeader_refund_bytes (b : CodeBuf) (m : MeterAt) (tid : UInt32)
    (ht : m.test = false) (hc : m.charge < 0) :
    (emitX64BlockMeterHeader b m tid).bytes =
      CodeBuf.pushBytes b.bytes ((alu64ri32 .add x64Cu (Int32.ofInt (-m.charge))).map byteToU8) := by
  have hne : (m.charge == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [emitX64BlockMeterHeader, ht, Bool.false_eq_true, ↓reduceIte, hne, hc]
  exact emitAlu64ri32_bytes b .add x64Cu (Int32.ofInt (-m.charge))

theorem emitX64BlockMeterHeader_adjust_bytes (b : CodeBuf) (m : MeterAt) (tid : UInt32)
    (ht : m.test = false) (hc : 0 < m.charge) :
    (emitX64BlockMeterHeader b m tid).bytes =
      CodeBuf.pushBytes b.bytes ((alu64ri32 .sub x64Cu (Int32.ofInt m.charge)).map byteToU8) := by
  have hne : (m.charge == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hnlt : ¬ (m.charge < 0) := by omega
  simp only [emitX64BlockMeterHeader, ht, Bool.false_eq_true, ↓reduceIte, hne, hnlt]
  exact emitAlu64ri32_bytes b .sub x64Cu (Int32.ofInt m.charge)

theorem emitX64BlockMeterHeader_tested_eq (b : CodeBuf) (m : MeterAt) (tid : UInt32)
    (ht : m.test = true) :
    emitX64BlockMeterHeader b m tid =
      emitJccRelaxFixup (emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)) .l tid := by
  simp [emitX64BlockMeterHeader, ht]

theorem emitX64BlockMeterHeader_bytes_size (b : CodeBuf) (m : MeterAt) (tid : UInt32) :
    (emitX64BlockMeterHeader b m tid).bytes.size = b.bytes.size + meterHeaderByteCount m := by
  unfold emitX64BlockMeterHeader meterHeaderByteCount
  split
  · rw [emitJccRelaxFixup_bytes_size, emitAlu64ri32_bytes_size]; omega
  · split
    · omega
    · split
      · exact emitAlu64ri32_bytes_size b .add x64Cu (Int32.ofInt (-m.charge))
      · exact emitAlu64ri32_bytes_size b .sub x64Cu (Int32.ofInt m.charge)

theorem emitX64BlockMeterHeader_fixupCount (b : CodeBuf) (m : MeterAt) (tid : UInt32) :
    (emitX64BlockMeterHeader b m tid).fixupCount = b.fixupCount + meterHeaderBranchCount m := by
  unfold emitX64BlockMeterHeader meterHeaderBranchCount
  split
  · rw [emitJccRelaxFixup_fixupCount, emitAlu64ri32_fixupCount]
  · split
    · omega
    · split <;> rw [emitAlu64ri32_fixupCount] <;> omega

theorem emitX64PlainBlockMeterHeader_bytes_size (b : CodeBuf) (blk : MachBlock) (tid : UInt32) :
    (emitX64PlainBlockMeterHeader b blk tid).bytes.size = b.bytes.size + plainHeaderByteCount blk := by
  unfold emitX64PlainBlockMeterHeader plainHeaderByteCount
  split
  · rw [emitJccRelaxFixup_bytes_size, emitAlu64ri32_bytes_size]; omega
  · omega

theorem emitX64PlainBlockMeterHeader_fixupCount (b : CodeBuf) (blk : MachBlock) (tid : UInt32) :
    (emitX64PlainBlockMeterHeader b blk tid).fixupCount = b.fixupCount + plainHeaderBranchCount blk := by
  unfold emitX64PlainBlockMeterHeader plainHeaderBranchCount
  split
  · rw [emitJccRelaxFixup_fixupCount, emitAlu64ri32_fixupCount]
  · omega

/-! ### 1.2 Exact Refund Algebra & Zero-Refund Theorems at Boundary Blocks -/

theorem skewRefund_eq_paid_sub (m : MeterAt) (consumed : Nat) :
    skewRefund m consumed = m.paid - (consumed : Int) := rfl

theorem skewRefund_at_cost (m : MeterAt) (blockCost : Nat) :
    skewRefund m blockCost = -(m.behind blockCost) := by
  unfold skewRefund MeterAt.behind
  omega

/-- **Zero-refund theorem at every `behind = 0` boundary (`skewRefund_at_zero_behind`):**
    When `m.behind blockCost = 0` (guaranteed at every `.callSyscall`, `.callImm`, `.callReg`,
    and `.exit` block under `BlockMeterOk`), `r15_body` ALREADY equals `vm.cu - blockCost` at
    block end, so `skewRefund m blockCost = 0` and `emitX64SkewRefund` emits **0 bytes**! -/
theorem skewRefund_at_zero_behind (m : MeterAt) (blockCost : Nat)
    (h : m.behind blockCost = 0) :
    skewRefund m blockCost = 0 := by
  rw [skewRefund_at_cost, h]; rfl

theorem skewExitRefund_at_zero_behind (m : MeterAt) (blockCost cuBefore opCu : Nat)
    (hbeh : m.behind blockCost = 0) (hsum : cuBefore + opCu = blockCost) :
    skewExitRefund m cuBefore opCu = 0 := by
  unfold skewExitRefund
  rw [hsum]
  exact skewRefund_at_zero_behind m blockCost hbeh

theorem emitX64SkewRefund_zero (b : CodeBuf) :
    emitX64SkewRefund b 0 = b := rfl

theorem blockMeterOk_paid_ge_cost {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {i : Nat}
    (h : BlockMeterOk ir blocks callee ms i) :
    (blocks[i]!.blockMaxCu.toNat : Int) ≤ ms[i]!.paid := by
  have hbeh := h.behind_nonpos
  unfold MeterAt.paid
  omega

theorem blockMeterOk_paid_pos {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {i : Nat}
    (h : BlockMeterOk ir blocks callee ms i) :
    0 < ms[i]!.paid := by
  have hc := h.cost_pos
  have hp := blockMeterOk_paid_ge_cost h
  omega

/-- Every mid-block refund for `consumed ≤ blockMaxCu` is non-negative under `BlockMeterOk`,
    so it fits natively in `X64Emit`'s unsigned `FaultDesc`/`ExitStubTask` refund fields. -/
theorem skewRefund_nonneg_of_blockMeterOk {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {i consumed : Nat}
    (h : BlockMeterOk ir blocks callee ms i) (hle : consumed ≤ blocks[i]!.blockMaxCu.toNat) :
    0 ≤ skewRefund ms[i]! consumed := by
  have hp := blockMeterOk_paid_ge_cost h
  unfold skewRefund MeterAt.paid at *
  omega

theorem skewRefund_zero_at_host {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {i r : Nat}
    (h : BlockMeterOk ir blocks callee ms i) (he : (scanBlock ir blocks[i]!).1 = .host r) :
    skewRefund ms[i]! blocks[i]!.blockMaxCu.toNat = 0 ∧
    ∀ b : CodeBuf, emitX64SkewRefund b (skewRefund ms[i]! blocks[i]!.blockMaxCu.toNat) = b := by
  have hz := skewRefund_at_zero_behind _ _ (h.host_behind_zero he)
  exact ⟨hz, fun b => by rw [hz]; rfl⟩

theorem skewRefund_zero_at_call {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {i t r : Nat}
    (h : BlockMeterOk ir blocks callee ms i) (he : (scanBlock ir blocks[i]!).1 = .call t r) :
    skewRefund ms[i]! blocks[i]!.blockMaxCu.toNat = 0 ∧
    ∀ b : CodeBuf, emitX64SkewRefund b (skewRefund ms[i]! blocks[i]!.blockMaxCu.toNat) = b := by
  have hz := skewRefund_at_zero_behind _ _ (h.call_behind_zero he)
  exact ⟨hz, fun b => by rw [hz]; rfl⟩

theorem skewRefund_zero_at_callx {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {i r : Nat}
    (h : BlockMeterOk ir blocks callee ms i) (he : (scanBlock ir blocks[i]!).1 = .callx r) :
    skewRefund ms[i]! blocks[i]!.blockMaxCu.toNat = 0 ∧
    ∀ b : CodeBuf, emitX64SkewRefund b (skewRefund ms[i]! blocks[i]!.blockMaxCu.toNat) = b := by
  have hz := skewRefund_at_zero_behind _ _ (h.callx_behind_zero he)
  exact ⟨hz, fun b => by rw [hz]; rfl⟩

theorem skewRefund_zero_at_exit {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {i : Nat}
    (h : BlockMeterOk ir blocks callee ms i) (he : (scanBlock ir blocks[i]!).1 = .exit) :
    skewRefund ms[i]! blocks[i]!.blockMaxCu.toNat = 0 ∧
    ∀ b : CodeBuf, emitX64SkewRefund b (skewRefund ms[i]! blocks[i]!.blockMaxCu.toNat) = b := by
  have hz := skewRefund_at_zero_behind _ _ (h.exit_behind_zero he)
  exact ⟨hz, fun b => by rw [hz]; rfl⟩

/-! ## 2. Signed `Int32`/`BitVec 64` Arithmetic Bridges & `BlockMeterOk` Bounds -/

theorem bv64_ofInt_toInt (n : Int) (hlo : -(2 ^ 63 : Int) ≤ n) (hhi : n < 2 ^ 63) :
    (BitVec.ofInt 64 n).toInt = n := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le hlo (by omega)

theorem bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  have h : BitVec.ofInt 64 (a - b) + BitVec.ofInt 64 b = BitVec.ofInt 64 a := by
    rw [← BitVec.ofInt_add]
    congr 1
    omega
  rw [← h, BitVec.add_sub_cancel]

theorem int32_ofInt_sext64 (n : Int) (hlo : -(2 ^ 31 : Int) ≤ n) (hhi : n < 2 ^ 31) :
    (Int32.ofInt n).toBitVec.signExtend 64 = BitVec.ofInt 64 n := by
  have h32 : (Int32.ofInt n).toBitVec.toInt = n := by
    change (BitVec.ofInt 32 n).toInt = n
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le hlo (by omega)
  rw [← BitVec.ofInt_toInt (x := (Int32.ofInt n).toBitVec.signExtend 64),
      BitVec.toInt_signExtend_of_le (by omega), h32]

theorem int32_ofInt_sext64_toInt (n : Int) (hlo : -(2 ^ 31 : Int) ≤ n) (hhi : n < 2 ^ 31) :
    ((Int32.ofInt n).toBitVec.signExtend 64).toInt = n := by
  rw [int32_ofInt_sext64 n hlo hhi]
  exact bv64_ofInt_toInt n (by omega) (by omega)

theorem blockMeterOk_charge_int32_bounds {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {i : Nat}
    (h : BlockMeterOk ir blocks callee ms i) (hcost : blocks[i]!.blockMaxCu.toNat < 2 ^ 30) :
    -(2 ^ 31 : Int) < ms[i]!.charge ∧ ms[i]!.charge < 2 ^ 31 := by
  have hcb := h.charge_bound
  have hge := h.charge_ge
  have hreach : reach = 2 ^ 20 := rfl
  have hmax : max reach blocks[i]!.blockMaxCu.toNat < 2 ^ 30 := by
    rw [hreach]; omega
  have habs : ms[i]!.charge.natAbs < 2 ^ 30 := Nat.lt_of_le_of_lt hcb hmax
  omega

theorem blockMeterOk_paid_int32_bounds {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {i : Nat}
    (h : BlockMeterOk ir blocks callee ms i) (hcost : blocks[i]!.blockMaxCu.toNat < 2 ^ 30) :
    1 ≤ ms[i]!.paid ∧ ms[i]!.paid < 2 ^ 31 := by
  have hpos := blockMeterOk_paid_pos h
  have hpb := h.phi_bound
  have hcb := h.charge_bound
  have hreach : reach = 2 ^ 20 := rfl
  have hmax : max reach blocks[i]!.blockMaxCu.toNat < 2 ^ 30 := by
    rw [hreach]; omega
  have habsC : ms[i]!.charge.natAbs < 2 ^ 30 := Nat.lt_of_le_of_lt hcb hmax
  have habsP : ms[i]!.phi.natAbs ≤ 2 ^ 20 := by rw [← hreach]; exact hpb
  unfold MeterAt.paid at *
  omega

theorem blockMeterOk_skewRefund_int32_bounds {ir : PackedIrProg} {blocks : Array MachBlock}
    {callee : Nat → Bool} {ms : Array MeterAt} {i consumed : Nat}
    (h : BlockMeterOk ir blocks callee ms i) (hcost : blocks[i]!.blockMaxCu.toNat < 2 ^ 30)
    (hle : consumed ≤ blocks[i]!.blockMaxCu.toNat) :
    0 ≤ skewRefund ms[i]! consumed ∧ skewRefund ms[i]! consumed < 2 ^ 31 := by
  have hnn := skewRefund_nonneg_of_blockMeterOk h hle
  have hpb := blockMeterOk_paid_int32_bounds h hcost
  rw [skewRefund_eq_paid_sub] at hnn ⊢
  omega

/-! ## 3. Real `ZellicX86` ISA Machine-Step Soundness Theorems -/

/-- Exact x86-64 block-head potential invariant: `r15` (`x64Cu`) holds `vm.cu + m.phi` in signed
    64-bit range, and every untested block (`m.test = false`) arrives with non-negative pre-funded
    potential (`0 ≤ vm.cu + m.phi`). -/
def SkewX64HeadInv (vm : VmState) (m : MeterAt) (s : State) : Prop :=
  s.cpu.gpr.get x64Cu = BitVec.ofInt 64 (vm.cu.toInt + m.phi) ∧
  -(2 ^ 63 : Int) ≤ vm.cu.toInt + m.phi ∧
  vm.cu.toInt + m.phi < 2 ^ 63 ∧
  (m.test = false → 0 ≤ vm.cu.toInt + m.phi)

/-- Exact x86-64 in-block body invariant right after `emitX64BlockMeterHeader`:
    `r15` holds `vm.cu + m.phi - m.charge`, with `0 ≤ vm.cu + m.phi - m.charge`. -/
def SkewX64BodyInv (vm : VmState) (m : MeterAt) (s : State) : Prop :=
  s.cpu.gpr.get x64Cu = BitVec.ofInt 64 (vm.cu.toInt + m.phi - m.charge) ∧
  0 ≤ vm.cu.toInt + m.phi - m.charge

/-- Exact `pot = 0` (`Skew.ObservePt`) invariant for `X64ColdStepper`, syscalls, faults, and exits:
    `r15` equals the exact guest compute counter `BitVec.ofInt 64 cu`. -/
def SkewX64ExactCu (cu : Int) (s : State) : Prop :=
  s.cpu.gpr.get x64Cu = BitVec.ofInt 64 cu

theorem skewX64ExactCu_vm_eq_toBitVec (vm : VmState) (s : State) :
    SkewX64ExactCu vm.cu.toInt s ↔ s.cpu.gpr.get x64Cu = vm.cu.toBitVec := by
  unfold SkewX64ExactCu
  have h : BitVec.ofInt 64 vm.cu.toInt = vm.cu.toBitVec := BitVec.ofInt_toInt
  rw [h]

/-- Linked placement of a tested `emitX64BlockMeterHeader` (`SUB r15, m.charge; JL coldFlushOff`,
    supporting both unrelaxed `rel32` and relaxed `rel8` `JL`) inside mapped image `buf`. -/
structure SkewTestedHeaderLoaded (buf : ByteArray) (base : Addr) (feat : Features)
    (b : CodeBuf) (m : MeterAt) (off jccLen coldFlushOff : Nat) : Prop where
  sub : EmittedAt b (emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)) buf off
  jcc : X64JccResolved buf base feat
          (off + (alu64ri32 .sub x64Cu (Int32.ofInt m.charge)).length) jccLen coldFlushOff .l

/-- Linked placement of an out-of-line `emitX64ColdPhiFlush` (`ADD r15, m.paid; JMP coldTarget`)
    at offset `flushOff` inside mapped image `buf`. -/
structure SkewColdPhiFlushLoaded (buf : ByteArray) (base : Addr) (feat : Features)
    (b : CodeBuf) (m : MeterAt) (flushOff : Nat) (coldTarget : Addr) : Prop where
  pfx : EmittedAt b (emitX64ColdPhiFlushPrefix b m) buf flushOff
  jmp : X64JmpResolved buf base feat
          (flushOff + ((emitX64ColdPhiFlushPrefix b m).bytes.size - b.bytes.size)) coldTarget

private theorem regStep_refl (s : State) (htf : s.cpu.rflags.tf = false) :
    RegStep s s s.cpu.rip s.cpu.gpr :=
  ⟨rfl, rfl, rfl, rfl, htf, rfl, rfl⟩

/-- **Untested block-header soundness (`emitX64BlockMeterHeader_untested_sound`):**
    On ANY `m.test = false` block (`m.charge = 0` tree edge, `m.charge < 0` refund chord, or
    `m.charge > 0` forward adjust), `emitX64BlockMeterHeader` steps deterministically over
    unmodified `ZellicX86` with **0 branches taken**:
    - `0` machine steps (`0` bytes) when `m.charge = 0`;
    - `1` branchless `ADD` / `SUB` step when `m.charge ≠ 0`;
    updating `r15 := BitVec.ofInt 64 (vm.cu.toInt + m.phi - m.charge)` and preserving all other
    registers and memory untouched. -/
theorem emitX64BlockMeterHeader_untested_sound (prof : Profile) (s : State)
    (buf : ByteArray) (base : Addr) (b : CodeBuf) (vm : VmState) (m : MeterAt)
    (coldTargetId : UInt32) (off : Nat)
    (htest : m.test = false)
    (hlo : -(2 ^ 31 : Int) < m.charge) (hhi : m.charge < 2 ^ 31)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hem : EmittedAt b (emitX64BlockMeterHeader b m coldTargetId) buf off)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hcu : s.cpu.gpr.get x64Cu = BitVec.ofInt 64 (vm.cu.toInt + m.phi)) :
    ExecSteps prof (if m.charge == 0 then 0 else 1) s (fun s' =>
      RegStep s s'
        (Addr.add base (off + ((emitX64BlockMeterHeader b m coldTargetId).bytes.size - b.bytes.size)))
        (s.cpu.gpr.set x64Cu (BitVec.ofInt 64 (vm.cu.toInt + m.phi - m.charge)))) := by
  by_cases h0 : m.charge = 0
  · have hbeq : (m.charge == 0) = true := beq_iff_eq.mpr h0
    simp only [hbeq, ↓reduceIte]
    refine ExecSteps.zero ?_
    have heq : emitX64BlockMeterHeader b m coldTargetId = b :=
      emitX64BlockMeterHeader_tree_eq b m coldTargetId htest h0
    rw [heq, Nat.sub_self, Nat.add_zero, h0, Int.sub_zero, ← hcu, gprs_set_get_self, ← hrip]
    exact regStep_refl s htf
  · have hbeq : (m.charge == 0) = false := beq_eq_false_iff_ne.mpr h0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hneg : m.charge < 0
    · obtain ⟨hB, hsz⟩ := hem.to_bytesAt hload
        (emitX64BlockMeterHeader_refund_bytes b m coldTargetId htest hneg)
      have hsext : (Int32.ofInt (-m.charge)).toBitVec.signExtend 64 = BitVec.ofInt 64 (-m.charge) :=
        int32_ofInt_sext64 (-m.charge) (by omega) (by omega)
      refine (rstep_alu64ri32 prof s .add (by decide) x64Cu (Int32.ofInt (-m.charge)) htf
        (by rw [hrip]; exact hB)).mono fun s' hst => ?_
      refine (hst.rip_eq ?_).gpr_eq ?_
      · rw [hrip, addr_add_add, hsz]
      · rw [evalX64Alu, hcu, hsext, ← BitVec.ofInt_add]
        have hsub : vm.cu.toInt + m.phi + -m.charge = vm.cu.toInt + m.phi - m.charge := by omega
        rw [hsub]
    · have hpos : 0 < m.charge := by omega
      obtain ⟨hB, hsz⟩ := hem.to_bytesAt hload
        (emitX64BlockMeterHeader_adjust_bytes b m coldTargetId htest hpos)
      have hsext : (Int32.ofInt m.charge).toBitVec.signExtend 64 = BitVec.ofInt 64 m.charge :=
        int32_ofInt_sext64 m.charge (by omega) hhi
      refine (rstep_alu64ri32 prof s .sub (by decide) x64Cu (Int32.ofInt m.charge) htf
        (by rw [hrip]; exact hB)).mono fun s' hst => ?_
      refine (hst.rip_eq ?_).gpr_eq ?_
      · rw [hrip, addr_add_add, hsz]
      · rw [evalX64Alu, hcu, hsext, bv64_ofInt_sub]

/-- **Pre-funded `BlockMeterOk` specialization of `emitX64BlockMeterHeader_untested_sound`:**
    Under `MeterOk` (e.g. from `checkMeter = true` / `checkedMeter_sound`), any untested block `i`
    entered in `SkewX64HeadInv` is guaranteed pre-funded for its full worst-case cost
    (`blockMaxCu ≤ vm.cu.toInt`), steps with `0` branches taken, and establishes `SkewX64BodyInv`. -/
theorem emitX64BlockMeterHeader_untested_blockOk (prof : Profile) (s : State)
    (ir : PackedIrProg) (blocks : Array MachBlock) (callee : Nat → Bool) (ms : Array MeterAt)
    (buf : ByteArray) (base : Addr) (b : CodeBuf) (vm : VmState) (i : Nat)
    (coldTargetId : UInt32) (off : Nat)
    (hmok : MeterOk ir blocks callee ms) (hi : i < blocks.size)
    (hcost : blocks[i]!.blockMaxCu.toNat < 2 ^ 30)
    (htest : ms[i]!.test = false)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hem : EmittedAt b (emitX64BlockMeterHeader b ms[i]! coldTargetId) buf off)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hinv : SkewX64HeadInv vm ms[i]! s) :
    (blocks[i]!.blockMaxCu.toNat : Int) ≤ vm.cu.toInt ∧
    ExecSteps prof (if ms[i]!.charge == 0 then 0 else 1) s (fun s' =>
      RegStep s s'
        (Addr.add base (off + ((emitX64BlockMeterHeader b ms[i]! coldTargetId).bytes.size - b.bytes.size)))
        (s.cpu.gpr.set x64Cu (BitVec.ofInt 64 (vm.cu.toInt + ms[i]!.phi - ms[i]!.charge))) ∧
      SkewX64BodyInv vm ms[i]! s') := by
  have hbi := hmok.block i hi
  have hprefund : 0 ≤ vm.cu.toInt + ms[i]!.phi := hinv.2.2.2 htest
  have hchgNonpos : ms[i]!.charge ≤ 0 := by
    rcases hbi.untested_charge_nonpos with ht | hle
    · rw [htest] at ht; cases ht
    · exact hle
  have hbeh := hbi.behind_nonpos
  have hcuGe : (blocks[i]!.blockMaxCu.toNat : Int) ≤ vm.cu.toInt := by omega
  have hbnds := blockMeterOk_charge_int32_bounds hbi hcost
  refine ⟨hcuGe, ?_⟩
  refine (emitX64BlockMeterHeader_untested_sound prof s buf base b vm ms[i]! coldTargetId off
    htest hbnds.1 hbnds.2 hload hem htf hrip hinv.1).mono fun s' hst => ?_
  refine ⟨hst, ?_, by omega⟩
  rw [hst.gpr, gprs_get_set_self]

/-- **Tested block-header funded fast path (`emitX64BlockMeterHeader_tested_funded_sound`):**
    On a tested block (`m.test = true`) with `m.charge ≤ vm.cu + m.phi` (pre-funded!),
    executing `SUB r15, m.charge; JL coldFlushOff` takes `2` `ZellicX86` steps, does NOT take
    `JL`, falls through to the block body, and establishes `SkewX64BodyInv`. -/
theorem emitX64BlockMeterHeader_tested_funded_sound (prof : Profile) (s : State)
    (buf : ByteArray) (base : Addr) (b : CodeBuf) (vm : VmState) (m : MeterAt)
    (off jccLen coldFlushOff : Nat)
    (hlo : -(2 ^ 31 : Int) ≤ m.charge) (hhi : m.charge < 2 ^ 31)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hL : SkewTestedHeaderLoaded buf base prof.feat b m off jccLen coldFlushOff)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hinv : SkewX64HeadInv vm m s)
    (hfund : m.charge ≤ vm.cu.toInt + m.phi) :
    ExecSteps prof 2 s (fun s' =>
      RegStep s s'
        (Addr.add base (off + (alu64ri32 .sub x64Cu (Int32.ofInt m.charge)).length + jccLen))
        (s.cpu.gpr.set x64Cu (BitVec.ofInt 64 (vm.cu.toInt + m.phi - m.charge))) ∧
      SkewX64BodyInv vm m s') := by
  obtain ⟨hBSub, _⟩ := hL.sub.to_bytesAt hload (emitAlu64ri32_bytes b .sub x64Cu (Int32.ofInt m.charge))
  have hy : (Int32.ofInt m.charge).toBitVec.signExtend 64 = BitVec.ofInt 64 m.charge :=
    int32_ofInt_sext64 m.charge hlo hhi
  have hxToInt : (s.cpu.gpr.get x64Cu).toInt = vm.cu.toInt + m.phi := by
    rw [hinv.1]
    exact bv64_ofInt_toInt _ hinv.2.1 hinv.2.2.1
  have hyToInt : ((Int32.ofInt m.charge).toBitVec.signExtend 64).toInt = m.charge :=
    int32_ofInt_sext64_toInt m.charge hlo hhi
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (rstep_sub64ri32_flags prof s x64Cu (Int32.ofInt m.charge) htf (by rw [hrip]; exact hBSub))
    fun s1 ⟨h1, hfl1⟩ => ?_
  have hrip1 : s1.cpu.rip =
      Addr.add base (off + (alu64ri32 .sub x64Cu (Int32.ofInt m.charge)).length) := by
    rw [h1.rip, hrip, addr_add_add]
  have hcond : ({ s1.cpu.rflags with rf := false } : Rflags).cond X64Cond.l.code = false := by
    rw [rflags_cond_rf_false, hfl1]
    change (Rflags.arith _ _ _ _ _).cond 12 = false
    rw [rflags_cond_l_sub (by decide : 0 < 64), hxToInt, hyToInt]
    exact decide_eq_false (by omega)
  refine (rstep_jccResolved prof s1 buf base _ jccLen coldFlushOff .l
    (h1.loaded hload) h1.tf hrip1 hL.jcc).mono fun s2 h2 => ?_
  have h2' : RegStep s1 s2
      (Addr.add base (off + (alu64ri32 .sub x64Cu (Int32.ofInt m.charge)).length + jccLen))
      s1.cpu.gpr := by
    simpa only [hcond, Bool.false_eq_true, ↓reduceIte] using h2
  have h12 : RegStep s s2
      (Addr.add base (off + (alu64ri32 .sub x64Cu (Int32.ofInt m.charge)).length + jccLen))
      (s.cpu.gpr.set x64Cu (BitVec.ofInt 64 (vm.cu.toInt + m.phi - m.charge))) :=
    (h1.trans h2').gpr_eq (by rw [h1.gpr, hinv.1, hy, bv64_ofInt_sub])
  refine ⟨h12, ?_, by omega⟩
  rw [h12.gpr, gprs_get_set_self]

/-- **Tested block-header underfunded cold branch (`emitX64BlockMeterHeader_tested_underfunded_sound`):**
    On a tested block (`m.test = true`) with `vm.cu + m.phi < m.charge`, executing
    `SUB r15, m.charge; JL coldFlushOff` takes `2` `ZellicX86` steps and TAKES `JL` to
    `Addr.add base coldFlushOff` with `r15 = BitVec.ofInt 64 (vm.cu + m.phi - m.charge)`. -/
theorem emitX64BlockMeterHeader_tested_underfunded_sound (prof : Profile) (s : State)
    (buf : ByteArray) (base : Addr) (b : CodeBuf) (vm : VmState) (m : MeterAt)
    (off jccLen coldFlushOff : Nat)
    (hlo : -(2 ^ 31 : Int) ≤ m.charge) (hhi : m.charge < 2 ^ 31)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hL : SkewTestedHeaderLoaded buf base prof.feat b m off jccLen coldFlushOff)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hinv : SkewX64HeadInv vm m s)
    (hunder : vm.cu.toInt + m.phi < m.charge) :
    ExecSteps prof 2 s (fun s' =>
      RegStep s s' (Addr.add base coldFlushOff)
        (s.cpu.gpr.set x64Cu (BitVec.ofInt 64 (vm.cu.toInt + m.phi - m.charge)))) := by
  obtain ⟨hBSub, _⟩ := hL.sub.to_bytesAt hload (emitAlu64ri32_bytes b .sub x64Cu (Int32.ofInt m.charge))
  have hy : (Int32.ofInt m.charge).toBitVec.signExtend 64 = BitVec.ofInt 64 m.charge :=
    int32_ofInt_sext64 m.charge hlo hhi
  have hxToInt : (s.cpu.gpr.get x64Cu).toInt = vm.cu.toInt + m.phi := by
    rw [hinv.1]
    exact bv64_ofInt_toInt _ hinv.2.1 hinv.2.2.1
  have hyToInt : ((Int32.ofInt m.charge).toBitVec.signExtend 64).toInt = m.charge :=
    int32_ofInt_sext64_toInt m.charge hlo hhi
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (rstep_sub64ri32_flags prof s x64Cu (Int32.ofInt m.charge) htf (by rw [hrip]; exact hBSub))
    fun s1 ⟨h1, hfl1⟩ => ?_
  have hrip1 : s1.cpu.rip =
      Addr.add base (off + (alu64ri32 .sub x64Cu (Int32.ofInt m.charge)).length) := by
    rw [h1.rip, hrip, addr_add_add]
  have hcond : ({ s1.cpu.rflags with rf := false } : Rflags).cond X64Cond.l.code = true := by
    rw [rflags_cond_rf_false, hfl1]
    change (Rflags.arith _ _ _ _ _).cond 12 = true
    rw [rflags_cond_l_sub (by decide : 0 < 64), hxToInt, hyToInt]
    exact decide_eq_true hunder
  refine (rstep_jccResolved prof s1 buf base _ jccLen coldFlushOff .l
    (h1.loaded hload) h1.tf hrip1 hL.jcc).mono fun s2 h2 => ?_
  have h2' : RegStep s1 s2 (Addr.add base coldFlushOff) s1.cpu.gpr := by
    simpa only [hcond, ↓reduceIte] using h2
  exact (h1.trans h2').gpr_eq (by rw [h1.gpr, hinv.1, hy, bv64_ofInt_sub])

/-- **Out-of-line cold potential flush soundness (`emitX64ColdPhiFlush_sound`):**
    Entered from the taken `JL` edge with `r15 = BitVec.ofInt 64 (vm.cu + m.phi - m.charge)`,
    `emitX64ColdPhiFlush` adds `m.paid = m.charge - m.phi` to `r15` and jumps to `coldTarget`,
    restoring **exact** `r15 = BitVec.ofInt 64 vm.cu.toInt` (`vm.cu.toBitVec`, `pot = 0` at
    `Skew.ObservePt`) for `X64ColdStepper` with all other registers and memory untouched. -/
theorem emitX64ColdPhiFlush_sound (prof : Profile) (s : State)
    (buf : ByteArray) (base : Addr) (b : CodeBuf) (vm : VmState) (m : MeterAt)
    (flushOff : Nat) (coldTarget : Addr)
    (hlo : -(2 ^ 31 : Int) ≤ m.paid) (hhi : m.paid < 2 ^ 31)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hL : SkewColdPhiFlushLoaded buf base prof.feat b m flushOff coldTarget)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base flushOff)
    (hcu : s.cpu.gpr.get x64Cu = BitVec.ofInt 64 (vm.cu.toInt + m.phi - m.charge)) :
    ExecSteps prof (if m.paid == 0 then 1 else 2) s (fun s' =>
      RegStep s s' coldTarget (s.cpu.gpr.set x64Cu (BitVec.ofInt 64 vm.cu.toInt)) ∧
      SkewX64ExactCu vm.cu.toInt s') := by
  by_cases hp0 : m.paid = 0
  · have hbeq : (m.paid == 0) = true := beq_iff_eq.mpr hp0
    simp only [hbeq, ↓reduceIte]
    have hpfx : emitX64ColdPhiFlushPrefix b m = b := by
      simp [emitX64ColdPhiFlushPrefix, hbeq]
    have hjmp := hL.jmp
    rw [hpfx, Nat.sub_self, Nat.add_zero] at hjmp
    have hcuEq : s.cpu.gpr.get x64Cu = BitVec.ofInt 64 vm.cu.toInt := by
      rw [hcu]
      congr 1
      unfold MeterAt.paid at hp0
      omega
    refine (rstep_jmpResolved prof s buf base flushOff coldTarget hload htf hrip hjmp).mono fun s' h1 => ?_
    have h1' : RegStep s s' coldTarget (s.cpu.gpr.set x64Cu (BitVec.ofInt 64 vm.cu.toInt)) :=
      h1.gpr_eq (by rw [← hcuEq, gprs_set_get_self])
    refine ⟨h1', ?_⟩
    unfold SkewX64ExactCu
    rw [h1'.gpr, gprs_get_set_self]
  · have hbeq : (m.paid == 0) = false := beq_eq_false_iff_ne.mpr hp0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hpfxBytes : (emitX64ColdPhiFlushPrefix b m).bytes =
        CodeBuf.pushBytes b.bytes ((alu64ri32 .add x64Cu (Int32.ofInt m.paid)).map byteToU8) := by
      simp only [emitX64ColdPhiFlushPrefix, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact emitAlu64ri32_bytes b .add x64Cu (Int32.ofInt m.paid)
    obtain ⟨hBAdd, hsz⟩ := hL.pfx.to_bytesAt hload hpfxBytes
    have hsext : (Int32.ofInt m.paid).toBitVec.signExtend 64 = BitVec.ofInt 64 m.paid :=
      int32_ofInt_sext64 m.paid hlo hhi
    refine ExecSteps.trans (n1 := 1) (n2 := 1)
      (rstep_alu64ri32 prof s .add (by decide) x64Cu (Int32.ofInt m.paid) htf
        (by rw [hrip]; exact hBAdd)) fun s1 h1 => ?_
    have hrip1 : s1.cpu.rip =
        Addr.add base (flushOff + ((emitX64ColdPhiFlushPrefix b m).bytes.size - b.bytes.size)) := by
      rw [h1.rip, hrip, addr_add_add, hsz]
    refine (rstep_jmpResolved prof s1 buf base _ coldTarget
      (h1.loaded hload) h1.tf hrip1 hL.jmp).mono fun s2 h2 => ?_
    have h12 : RegStep s s2 coldTarget (s.cpu.gpr.set x64Cu (BitVec.ofInt 64 vm.cu.toInt)) := by
      refine (h1.trans h2).gpr_eq ?_
      rw [h1.gpr, evalX64Alu, hcu, hsext, ← BitVec.ofInt_add]
      congr 2
      unfold MeterAt.paid
      omega
    refine ⟨h12, ?_⟩
    unfold SkewX64ExactCu
    rw [h12.gpr, gprs_get_set_self]

/-- **End-to-end tested underfunded header + cold potential flush handover (`emitX64BlockMeterHeader_to_coldPhiFlush_sound`):**
    Composes `SUB r15, m.charge; JL coldFlushOff` with `emitX64ColdPhiFlush` (`ADD r15, m.paid; JMP coldTarget`):
    on `vm.cu + m.phi < m.charge`, `ZellicX86` steps cleanly to `coldTarget` (`X64ColdStepper`)
    with **exact** `r15 = BitVec.ofInt 64 vm.cu.toInt` (`= vm.cu.toBitVec`, `pot = 0` at `Skew.ObservePt`)! -/
theorem emitX64BlockMeterHeader_to_coldPhiFlush_sound (prof : Profile) (s : State)
    (buf : ByteArray) (base : Addr) (bHdr bFlush : CodeBuf) (vm : VmState) (m : MeterAt)
    (off jccLen flushOff : Nat) (coldTarget : Addr)
    (hclo : -(2 ^ 31 : Int) ≤ m.charge) (hchi : m.charge < 2 ^ 31)
    (hplo : -(2 ^ 31 : Int) ≤ m.paid) (hphi : m.paid < 2 ^ 31)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hHdr : SkewTestedHeaderLoaded buf base prof.feat bHdr m off jccLen flushOff)
    (hFlush : SkewColdPhiFlushLoaded buf base prof.feat bFlush m flushOff coldTarget)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hinv : SkewX64HeadInv vm m s)
    (hunder : vm.cu.toInt + m.phi < m.charge) :
    ExecSteps prof (2 + if m.paid == 0 then 1 else 2) s (fun s' =>
      RegStep s s' coldTarget (s.cpu.gpr.set x64Cu (BitVec.ofInt 64 vm.cu.toInt)) ∧
      SkewX64ExactCu vm.cu.toInt s' ∧
      s'.cpu.gpr.get x64Cu = vm.cu.toBitVec) := by
  refine ExecSteps.trans (n1 := 2) (n2 := if m.paid == 0 then 1 else 2)
    (emitX64BlockMeterHeader_tested_underfunded_sound prof s buf base bHdr vm m off jccLen flushOff
      hclo hchi hload hHdr htf hrip hinv hunder) fun s1 h1 => ?_
  have hcu1 : s1.cpu.gpr.get x64Cu = BitVec.ofInt 64 (vm.cu.toInt + m.phi - m.charge) := by
    rw [h1.gpr, gprs_get_set_self]
  refine (emitX64ColdPhiFlush_sound prof s1 buf base bFlush vm m flushOff coldTarget
    hplo hphi (h1.loaded hload) hFlush h1.tf h1.rip hcu1).mono fun s2 ⟨h2, hex⟩ => ?_
  have h12 : RegStep s s2 coldTarget (s.cpu.gpr.set x64Cu (BitVec.ofInt 64 vm.cu.toInt)) := by
    refine (h1.trans h2).gpr_eq ?_
    rw [h1.gpr, gprs_set_set_self]
  exact ⟨h12, hex, (skewX64ExactCu_vm_eq_toBitVec vm s2).mp hex⟩

/-- **Exact `ZellicX86` step soundness of mid-block fault & exit refunds (`emitX64SkewRefund_sound`):**
    Inside a block body (`r15 = BitVec.ofInt 64 (vm.cu + m.phi - m.charge)`), executing
    `emitX64SkewRefund b (skewRefund m consumed)` takes `0` steps (`0` bytes) when
    `skewRefund m consumed = 0` (e.g. every `.exit`/`.callSyscall`/`.callImm`/`.callReg` block end!)
    or `1` `ADD` step otherwise, restoring exact `r15 = BitVec.ofInt 64 (vm.cu - consumed)`. -/
theorem emitX64SkewRefund_sound (prof : Profile) (s : State)
    (buf : ByteArray) (base : Addr) (b : CodeBuf) (vm : VmState) (m : MeterAt)
    (consumed off : Nat)
    (hlo : -(2 ^ 31 : Int) ≤ skewRefund m consumed) (hhi : skewRefund m consumed < 2 ^ 31)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hem : EmittedAt b (emitX64SkewRefund b (skewRefund m consumed)) buf off)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hcu : s.cpu.gpr.get x64Cu = BitVec.ofInt 64 (vm.cu.toInt + m.phi - m.charge)) :
    ExecSteps prof (if skewRefund m consumed == 0 then 0 else 1) s (fun s' =>
      RegStep s s'
        (Addr.add base (off + ((emitX64SkewRefund b (skewRefund m consumed)).bytes.size - b.bytes.size)))
        (s.cpu.gpr.set x64Cu (BitVec.ofInt 64 (vm.cu.toInt - (consumed : Int)))) ∧
      SkewX64ExactCu (vm.cu.toInt - (consumed : Int)) s') := by
  by_cases hz : skewRefund m consumed = 0
  · have hbeq : (skewRefund m consumed == 0) = true := beq_iff_eq.mpr hz
    simp only [hbeq, ↓reduceIte]
    refine ExecSteps.zero ?_
    have heq : emitX64SkewRefund b (skewRefund m consumed) = b := by
      simp [emitX64SkewRefund, hbeq]
    have hcuEq : s.cpu.gpr.get x64Cu = BitVec.ofInt 64 (vm.cu.toInt - (consumed : Int)) := by
      rw [hcu]
      congr 1
      unfold skewRefund at hz
      omega
    refine ⟨?_, hcuEq⟩
    rw [heq, Nat.sub_self, Nat.add_zero, ← hcuEq, gprs_set_get_self, ← hrip]
    exact regStep_refl s htf
  · have hbeq : (skewRefund m consumed == 0) = false := beq_eq_false_iff_ne.mpr hz
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hbytes : (emitX64SkewRefund b (skewRefund m consumed)).bytes =
        CodeBuf.pushBytes b.bytes ((alu64ri32 .add x64Cu (Int32.ofInt (skewRefund m consumed))).map byteToU8) := by
      simp only [emitX64SkewRefund, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact emitAlu64ri32_bytes b .add x64Cu (Int32.ofInt (skewRefund m consumed))
    obtain ⟨hB, hsz⟩ := hem.to_bytesAt hload hbytes
    have hsext : (Int32.ofInt (skewRefund m consumed)).toBitVec.signExtend 64 =
        BitVec.ofInt 64 (skewRefund m consumed) :=
      int32_ofInt_sext64 (skewRefund m consumed) hlo hhi
    refine (rstep_alu64ri32 prof s .add (by decide) x64Cu (Int32.ofInt (skewRefund m consumed)) htf
      (by rw [hrip]; exact hB)).mono fun s' hst => ?_
    have hst' : RegStep s s'
        (Addr.add base (off + ((emitX64SkewRefund b (skewRefund m consumed)).bytes.size - b.bytes.size)))
        (s.cpu.gpr.set x64Cu (BitVec.ofInt 64 (vm.cu.toInt - (consumed : Int)))) := by
      refine (hst.rip_eq ?_).gpr_eq ?_
      · rw [hrip, addr_add_add, hsz]
      · rw [evalX64Alu, hcu, hsext, ← BitVec.ofInt_add]
        congr 2
        unfold skewRefund
        omega
    refine ⟨hst', ?_⟩
    unfold SkewX64ExactCu
    rw [hst'.gpr, gprs_get_set_self]

/-- **Exact `ZellicX86` step soundness for variable-cost macro slack refunds (`emitX64MacroSlackRefund_sound`):**
    On fixed-cost blocks (`slack = 0`), takes `0` steps (`0` bytes); on variable-cost macros taking
    a shorter path (`slack = blockCost - actualCost > 0`), takes `1` `ADD r15, slack` step. -/
theorem emitX64MacroSlackRefund_sound (prof : Profile) (s : State)
    (buf : ByteArray) (base : Addr) (b : CodeBuf) (slack off : Nat)
    (hslack : slack < 2 ^ 31)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hem : EmittedAt b (emitX64MacroSlackRefund b slack) buf off)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off) :
    ExecSteps prof (if slack == 0 then 0 else 1) s (fun s' =>
      RegStep s s'
        (Addr.add base (off + ((emitX64MacroSlackRefund b slack).bytes.size - b.bytes.size)))
        (s.cpu.gpr.set x64Cu (s.cpu.gpr.get x64Cu + BitVec.ofNat 64 slack))) := by
  by_cases hz : slack = 0
  · subst hz
    simp only [beq_self_eq_true, ↓reduceIte]
    refine ExecSteps.zero ?_
    have heq : emitX64MacroSlackRefund b 0 = b := rfl
    have h0 : BitVec.ofNat 64 0 = 0#64 := rfl
    rw [heq, Nat.sub_self, Nat.add_zero, h0, BitVec.add_zero, gprs_set_get_self, ← hrip]
    exact regStep_refl s htf
  · have hbeq : (slack == 0) = false := beq_eq_false_iff_ne.mpr hz
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hbytes : (emitX64MacroSlackRefund b slack).bytes =
        CodeBuf.pushBytes b.bytes ((alu64ri32 .add x64Cu (Int32.ofInt (slack : Int))).map byteToU8) := by
      simp only [emitX64MacroSlackRefund, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact emitAlu64ri32_bytes b .add x64Cu (Int32.ofInt (slack : Int))
    obtain ⟨hB, hsz⟩ := hem.to_bytesAt hload hbytes
    have hsext : (Int32.ofInt (slack : Int)).toBitVec.signExtend 64 = BitVec.ofNat 64 slack :=
      int32_ofNat_lt31_sext64 slack hslack
    refine (rstep_alu64ri32 prof s .add (by decide) x64Cu (Int32.ofInt (slack : Int)) htf
      (by rw [hrip]; exact hB)).mono fun s' hst => ?_
    refine (hst.rip_eq ?_).gpr_eq ?_
    · rw [hrip, addr_add_add, hsz]
    · rw [evalX64Alu, hsext]

/-! ### 3.1 Cross-Block CFG Edge Invariant Preservation (`0` Edge Instructions!) -/

/-- **Single-edge potential invariant preservation (`skewChordTransition_preserve_inv`):**
    After executing a block of static cost `blockCost` with actual guest cost `actualCost ≤ blockCost`
    (so `vm'.cu.toInt = vm.cu.toInt - actualCost`) and adding any macro slack `(blockCost - actualCost)`
    to `r15` (`0` instructions when `actualCost = blockCost`), whenever `m.behind blockCost = m'.phi`,
    the target block-head invariant `SkewX64HeadInv vm' m' sEnd` holds with **0 edge instructions**! -/
theorem skewChordTransition_preserve_inv (vm vm' : VmState) (m m' : MeterAt)
    (blockCost actualCost : Nat) (sBody sEnd : State)
    (hbody : SkewX64BodyInv vm m sBody)
    (hle : actualCost ≤ blockCost)
    (hvmCu : vm'.cu.toInt = vm.cu.toInt - (actualCost : Int))
    (hslack : sEnd.cpu.gpr.get x64Cu =
      sBody.cpu.gpr.get x64Cu + BitVec.ofNat 64 (blockCost - actualCost))
    (hphiEq : m.behind blockCost = m'.phi)
    (hhi : vm'.cu.toInt + m'.phi < 2 ^ 63) :
    SkewX64HeadInv vm' m' sEnd := by
  have hsum : (vm.cu.toInt + m.phi - m.charge) + ((blockCost - actualCost : Nat) : Int) =
      vm'.cu.toInt + m'.phi := by
    rw [← hphiEq, hvmCu]
    unfold MeterAt.behind
    omega
  have hr15 : sEnd.cpu.gpr.get x64Cu = BitVec.ofInt 64 (vm'.cu.toInt + m'.phi) := by
    rw [hslack, hbody.1, ← BitVec.ofInt_natCast (w := 64), ← BitVec.ofInt_add, hsum]
  have hnn : 0 ≤ vm'.cu.toInt + m'.phi := by
    have := hbody.2
    omega
  exact ⟨hr15, by omega, hhi, fun _ => hnn⟩

/-- **CFG-edge transition soundness directly from `MeterOk` / `checkMeter = true` (`skewChordEdge_preserve_inv`):**
    For any intra-function `.jump` or `.cond` block `i` and any successor block `j` with
    `blocks[j]!.startPc.toNat ∈ (scanBlock ir blocks[i]!).1.succs`, `MeterOk` supplies
    `ms[i]!.behind blockCost = ms[j]!.phi` automatically, establishing `SkewX64HeadInv vm' ms[j]! sEnd`
    with **0 edge instructions**! -/
theorem skewChordEdge_preserve_inv (ir : PackedIrProg) (blocks : Array MachBlock)
    (callee : Nat → Bool) (ms : Array MeterAt)
    (hmok : MeterOk ir blocks callee ms)
    {i j : Nat} (hi : i < blocks.size) (hj : j < blocks.size)
    (hintra : (∃ t, (scanBlock ir blocks[i]!).1 = .jump t) ∨
              (∃ t e, (scanBlock ir blocks[i]!).1 = .cond t e))
    (hsucc : blocks[j]!.startPc.toNat ∈ (scanBlock ir blocks[i]!).1.succs)
    {vm vm' : VmState} {actualCost : Nat} {sBody sEnd : State}
    (hbody : SkewX64BodyInv vm ms[i]! sBody)
    (hle : actualCost ≤ blocks[i]!.blockMaxCu.toNat)
    (hvmCu : vm'.cu.toInt = vm.cu.toInt - (actualCost : Int))
    (hslack : sEnd.cpu.gpr.get x64Cu =
      sBody.cpu.gpr.get x64Cu + BitVec.ofNat 64 (blocks[i]!.blockMaxCu.toNat - actualCost))
    (hhi : vm'.cu.toInt + ms[j]!.phi < 2 ^ 63) :
    SkewX64HeadInv vm' ms[j]! sEnd := by
  have hbi := hmok.block i hi
  have hend := hbi.end_ok
  dsimp only at hend
  have hphiEq : ms[i]!.behind blocks[i]!.blockMaxCu.toNat = ms[j]!.phi := by
    rcases hintra with ⟨t, he⟩ | ⟨t, e, he⟩
    · rw [he] at hend hsucc
      simp only [MeterEnd.succs, List.mem_singleton] at hsucc
      exact (hend.1 j hj hsucc).1.symm
    · rw [he] at hend hsucc
      simp only [MeterEnd.succs, List.mem_cons, List.not_mem_nil, or_false] at hsucc
      rcases hsucc with ht | he'
      · exact (hend.1.1 j hj ht).1.symm
      · exact (hend.2.1 j hj he').1.symm
  exact skewChordTransition_preserve_inv vm vm' ms[i]! ms[j]!
    blocks[i]!.blockMaxCu.toNat actualCost sBody sEnd hbody hle hvmCu hslack hphiEq hhi

/-- **Boundary exactness (`skewChordBoundary_exact_cu`):**
    At every `.callSyscall`, `.callImm`, `.callReg`, or `.exit` block under `MeterOk`, after
    consuming `actualCost ≤ blockCost` CUs and applying any macro slack (`0` instructions when
    `actualCost = blockCost`), `r15` ALREADY equals `vm'.cu.toBitVec` (`pot = 0`) with **0**
    boundary refund instructions! -/
theorem skewChordBoundary_exact_cu (ir : PackedIrProg) (blocks : Array MachBlock)
    (callee : Nat → Bool) (ms : Array MeterAt)
    (hmok : MeterOk ir blocks callee ms)
    {i : Nat} (hi : i < blocks.size)
    (hbnd : (∃ r, (scanBlock ir blocks[i]!).1 = .host r) ∨
            (∃ t r, (scanBlock ir blocks[i]!).1 = .call t r) ∨
            (∃ r, (scanBlock ir blocks[i]!).1 = .callx r) ∨
            (scanBlock ir blocks[i]!).1 = .exit)
    {vm vm' : VmState} {actualCost : Nat} {sBody sEnd : State}
    (hbody : SkewX64BodyInv vm ms[i]! sBody)
    (hle : actualCost ≤ blocks[i]!.blockMaxCu.toNat)
    (hvmCu : vm'.cu.toInt = vm.cu.toInt - (actualCost : Int))
    (hslack : sEnd.cpu.gpr.get x64Cu =
      sBody.cpu.gpr.get x64Cu + BitVec.ofNat 64 (blocks[i]!.blockMaxCu.toNat - actualCost)) :
    SkewX64ExactCu vm'.cu.toInt sEnd ∧
    sEnd.cpu.gpr.get x64Cu = vm'.cu.toBitVec ∧
    0 ≤ vm'.cu.toInt := by
  have hbi := hmok.block i hi
  have hbeh0 : ms[i]!.behind blocks[i]!.blockMaxCu.toNat = 0 := by
    rcases hbnd with ⟨r, he⟩ | ⟨t, r, he⟩ | ⟨r, he⟩ | he
    · exact hbi.host_behind_zero he
    · exact hbi.call_behind_zero he
    · exact hbi.callx_behind_zero he
    · exact hbi.exit_behind_zero he
  have hsum : (vm.cu.toInt + ms[i]!.phi - ms[i]!.charge) +
      ((blocks[i]!.blockMaxCu.toNat - actualCost : Nat) : Int) = vm'.cu.toInt := by
    rw [hvmCu]
    unfold MeterAt.behind at hbeh0
    omega
  have hr15 : sEnd.cpu.gpr.get x64Cu = BitVec.ofInt 64 vm'.cu.toInt := by
    rw [hslack, hbody.1, ← BitVec.ofInt_natCast (w := 64), ← BitVec.ofInt_add, hsum]
  have hnn : 0 ≤ vm'.cu.toInt := by
    have := hbody.2
    omega
  exact ⟨hr15, (skewX64ExactCu_vm_eq_toBitVec vm' sEnd).mp hr15, hnn⟩

/-! ## 4. Whole-Program Header Emission Folds & Concrete Loop + Diamond Witnesses -/

/-- Emit spanning-tree chord metering headers for all blocks of a program into a fresh `CodeBuf`. -/
def emitAllSkewHeaders (ms : Array MeterAt) (coldBase : UInt32) : CodeBuf :=
  Nat.fold ms.size
    (fun i _ b => emitX64BlockMeterHeader b ms[i]! (coldBase + i.toUInt32))
    (default : CodeBuf)

/-- Emit baseline per-block `X64Emit` headers for all blocks of a program into a fresh `CodeBuf`. -/
def emitAllPlainHeaders (blocks : Array MachBlock) (coldBase : UInt32) : CodeBuf :=
  Nat.fold blocks.size
    (fun i _ b => emitX64PlainBlockMeterHeader b blocks[i]! (coldBase + i.toUInt32))
    (default : CodeBuf)

/-- Total unrelaxed header bytes emitted by `emitAllSkewHeaders`. -/
def totalMeterHeaderBytes (ms : Array MeterAt) : Nat :=
  Nat.fold ms.size (fun i _ acc => acc + meterHeaderByteCount ms[i]!) 0

/-- Total relaxed (`rel8`) header bytes for a chord-metered program. -/
def totalMeterHeaderBytesRelaxed (ms : Array MeterAt) : Nat :=
  Nat.fold ms.size (fun i _ acc => acc + meterHeaderByteCountRelaxed ms[i]!) 0

/-- Total conditional OOC branches emitted by `emitAllSkewHeaders`. -/
def totalMeterHeaderBranches (ms : Array MeterAt) : Nat :=
  Nat.fold ms.size (fun i _ acc => acc + meterHeaderBranchCount ms[i]!) 0

/-- Total unrelaxed header bytes emitted by baseline `emitAllPlainHeaders`. -/
def totalPlainHeaderBytes (blocks : Array MachBlock) : Nat :=
  Nat.fold blocks.size (fun i _ acc => acc + plainHeaderByteCount blocks[i]!) 0

/-- Total conditional OOC branches emitted by baseline `emitAllPlainHeaders`. -/
def totalPlainHeaderBranches (blocks : Array MachBlock) : Nat :=
  Nat.fold blocks.size (fun i _ acc => acc + plainHeaderBranchCount blocks[i]!) 0

private theorem default_codeBuf_fixupCount : (default : CodeBuf).fixupCount = 0 := by
  rw [CodeBuf.fixupCount, CodeBuf.fixups, FixupSlab.toArray, Array.size_ofFn]
  rfl

private theorem default_codeBuf_bytes_size : (default : CodeBuf).bytes.size = 0 := rfl

private theorem emitAllSkewHeaders_go (ms : Array MeterAt) (coldBase : UInt32) :
    ∀ (k : Nat), k ≤ ms.size →
      let b := Nat.fold k
        (fun i _ b => emitX64BlockMeterHeader b ms[i]! (coldBase + i.toUInt32)) (default : CodeBuf)
      b.bytes.size = Nat.fold k (fun i _ acc => acc + meterHeaderByteCount ms[i]!) 0 ∧
      b.fixupCount = Nat.fold k (fun i _ acc => acc + meterHeaderBranchCount ms[i]!) 0
  | 0, _ => ⟨default_codeBuf_bytes_size, default_codeBuf_fixupCount⟩
  | k + 1, hk => by
    have ih := emitAllSkewHeaders_go ms coldBase k (by omega)
    dsimp only [Nat.fold] at ih ⊢
    rw [emitX64BlockMeterHeader_bytes_size, emitX64BlockMeterHeader_fixupCount, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

private theorem emitAllPlainHeaders_go (blocks : Array MachBlock) (coldBase : UInt32) :
    ∀ (k : Nat), k ≤ blocks.size →
      let b := Nat.fold k
        (fun i _ b => emitX64PlainBlockMeterHeader b blocks[i]! (coldBase + i.toUInt32)) (default : CodeBuf)
      b.bytes.size = Nat.fold k (fun i _ acc => acc + plainHeaderByteCount blocks[i]!) 0 ∧
      b.fixupCount = Nat.fold k (fun i _ acc => acc + plainHeaderBranchCount blocks[i]!) 0
  | 0, _ => ⟨default_codeBuf_bytes_size, default_codeBuf_fixupCount⟩
  | k + 1, hk => by
    have ih := emitAllPlainHeaders_go blocks coldBase k (by omega)
    dsimp only [Nat.fold] at ih ⊢
    rw [emitX64PlainBlockMeterHeader_bytes_size, emitX64PlainBlockMeterHeader_fixupCount, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem emitAllSkewHeaders_stats (ms : Array MeterAt) (coldBase : UInt32) :
    (emitAllSkewHeaders ms coldBase).bytes.size = totalMeterHeaderBytes ms ∧
    (emitAllSkewHeaders ms coldBase).fixupCount = totalMeterHeaderBranches ms :=
  emitAllSkewHeaders_go ms coldBase ms.size (Nat.le_refl _)

theorem emitAllPlainHeaders_stats (blocks : Array MachBlock) (coldBase : UInt32) :
    (emitAllPlainHeaders blocks coldBase).bytes.size = totalPlainHeaderBytes blocks ∧
    (emitAllPlainHeaders blocks coldBase).fixupCount = totalPlainHeaderBranches blocks :=
  emitAllPlainHeaders_go blocks coldBase blocks.size (Nat.le_refl _)

/-! ### 4.1 Concrete 5-Block Tick-Walk Loop + Diamond + Exit Witness -/

private def writeSlots (ops : Array IrOpView) : Nat → PackedIrProg → PackedIrProg
  | 0, p => p
  | i + 1, p => (writeSlots ops i p).setSlot i ops[i]!

private def setLeaders : List Nat → BitSet → BitSet
  | [], bs => bs
  | l :: ls, bs => setLeaders ls (bs.set l)

/-- 8-slot, 5-block tick-walk loop with diamond body + exit:
    - `B0` (`pc 0..1`, `cost = 1`): loop header `if r2 == 0 goto B4 (pc 7) else B1 (pc 1)` — **ONLY tested block (`charge = 5, test = true`)**
    - `B1` (`pc 1..2`, `cost = 1`): diamond split `if r1 != 0 goto B3 (pc 5) else B2 (pc 2)` — **spanning-tree edge (`charge = 0, test = false`, `0 B`)**
    - `B2` (`pc 2..5`, `cost = 3`): heavy tick-walk arm (`r0 += 10; r2 -= 1; goto B0`) — **spanning-tree edge (`charge = 0, test = false`, `0 B`)**
    - `B3` (`pc 5..7`, `cost = 2`): light fast-skip arm (`r2 -= 1; goto B0`) — **refund chord (`charge = -1, test = false`, `ADD r15, 1`, `4 B`, `0` branches)**
    - `B4` (`pc 7..8`, `cost = 1`): `.exit` — **exit refund chord (`charge = -3, test = false, behind = 0`, `ADD r15, 3`, `4 B`, `0` branches, `0` exit refund bytes)** -/
def tickWalkOps : Array IrOpView := #[
  .jcc64Imm .eq 2 6 0,
  .jcc64Imm .ne 1 3 0,
  .alu64Imm .add 0 10,
  .alu64Imm .add 2 (-1),
  .ja (-5),
  .alu64Imm .add 2 (-1),
  .ja (-7),
  .exit
]

def tickWalkIr : PackedIrProg :=
  let base : PackedIrProg := {
    version  := .v2
    cfg      := {}
    entryPc  := 0
    numSlots := 8
    slots    := zeroByteArray (16 * 8)
    leaders  := setLeaders [0, 1, 2, 5, 7] (BitSet.empty 8)
    rawText  := zeroByteArray (8 * 8)
  }
  writeSlots tickWalkOps tickWalkOps.size base

private def mkBlk (bid sp ep cu : UInt32) : MachBlock :=
  { blockId := bid, startPc := sp, endPc := ep, blockMaxCu := cu,
    liveIn := 0x07FF, liveOut := 0x07FF, slices := #[] }

def tickWalkPlan : MachPlan where
  version          := .v2
  cfg              := {}
  entryPc          := 0
  entryBlockId     := 0
  numSlots         := 8
  hasInternalCalls := false
  hasSyscalls      := false
  hasCallReg       := false
  blocks           := #[
    mkBlk 0 0 1 1,
    mkBlk 1 1 2 1,
    mkBlk 2 2 5 3,
    mkBlk 3 5 7 2,
    mkBlk 4 7 8 1
  ]
  coldOocDescs     := #[]
  faultDescs       := #[]
  callxTable       := #[]

def tickWalkMeter : Array MeterAt :=
  checkedMeter tickWalkIr tickWalkPlan.blocks (fun _ => false)

set_option maxRecDepth 16384 in
/-- **Non-vacuous 5-block tick-walk loop + diamond x86-64 code-size & branch-elimination theorem:**
    Proved purely by kernel reduction (`decide`/`rfl`, `0` `native_decide`, `0` `bv_decide`):
    1. `checkMeter` accepts `planMeter` on `tickWalkIr` / `tickWalkPlan`, yielding `MeterOk`;
    2. Standard per-block `X64Emit` emits **`5` `SUB+JL` headers (`50` bytes, `5` conditional OOC branches,
       `3` along the hot heavy-arm loop path `B0 → B1 → B2`)**;
    3. `emitX64BlockMeterHeader` with `planMeter` emits **only `1` tested header** (`B0`, loop header),
       **`0` bytes (`0` instructions, `0` branches)** on BOTH interior diamond tree blocks `B1` and `B2`,
       `4` bytes (`ADD r15, 1`, `0` branches) on chord arm `B3`, and `4` bytes (`ADD r15, 3`, `0` branches,
       `behind = 0`, `skewExitRefund = 0`) on exit `B4` — **`18` total header bytes (`14` relaxed) vs `50`
       bytes (64% reduction) and `1` OOC branch vs `5` (80% elimination)**!
    The byte counts are those of the block heads alone, written by the folds `emitAllPlainHeaders` and
    `emitAllSkewHeaders` into an empty buffer: no body, no cold path, no image. The `14` counts the one branch as
    short (`rel8`), which a compiled image decides by its layout. The compiler's own checker and emitter on these
    plans are in `witness_tickWalk_x64_production_meter`. -/
theorem witness_tickWalk_x64_skewMeter_elim :
    checkMeter tickWalkIr tickWalkPlan.blocks (fun _ => false)
      (planMeter tickWalkIr tickWalkPlan.blocks (fun _ => false)) = true ∧
    MeterOk tickWalkIr tickWalkPlan.blocks (fun _ => false) tickWalkMeter ∧
    -- Exact `MeterAt` certificates across all 5 blocks:
    tickWalkMeter[0]!.phi = 0 ∧ tickWalkMeter[0]!.charge = 5 ∧ tickWalkMeter[0]!.test = true ∧
    tickWalkMeter[1]!.phi = -4 ∧ tickWalkMeter[1]!.charge = 0 ∧ tickWalkMeter[1]!.test = false ∧
    tickWalkMeter[2]!.phi = -3 ∧ tickWalkMeter[2]!.charge = 0 ∧ tickWalkMeter[2]!.test = false ∧
    tickWalkMeter[3]!.phi = -3 ∧ tickWalkMeter[3]!.charge = -1 ∧ tickWalkMeter[3]!.test = false ∧
    tickWalkMeter[4]!.phi = -4 ∧ tickWalkMeter[4]!.charge = -3 ∧ tickWalkMeter[4]!.test = false ∧
    tickWalkMeter[4]!.behind tickWalkPlan.blocks[4]!.blockMaxCu.toNat = 0 ∧
    skewExitRefund tickWalkMeter[4]! 0 1 = 0 ∧
    -- Interior diamond tree blocks `B1` and `B2` emit literally `0` bytes into ANY `CodeBuf`:
    (∀ b : CodeBuf, ∀ tid : UInt32,
      emitX64BlockMeterHeader b tickWalkMeter[1]! tid = b ∧
      emitX64BlockMeterHeader b tickWalkMeter[2]! tid = b) ∧
    -- Standard per-block `X64Emit`: `50` header bytes, `5` conditional OOC branches (`3` on hot `B0→B1→B2`):
    (emitAllPlainHeaders tickWalkPlan.blocks 100).bytes.size = 50 ∧
    (emitAllPlainHeaders tickWalkPlan.blocks 100).fixupCount = 5 ∧
    (plainHeaderBranchCount tickWalkPlan.blocks[0]! +
     plainHeaderBranchCount tickWalkPlan.blocks[1]! +
     plainHeaderBranchCount tickWalkPlan.blocks[2]!) = 3 ∧
    -- Spanning-tree chord lowering: `18` total bytes (`14` relaxed), ONLY `1` OOC branch (total AND on hot `B0→B1→B2`):
    (emitAllSkewHeaders tickWalkMeter 100).bytes.size = 18 ∧
    totalMeterHeaderBytesRelaxed tickWalkMeter = 14 ∧
    (emitAllSkewHeaders tickWalkMeter 100).fixupCount = 1 ∧
    (meterHeaderBranchCount tickWalkMeter[0]! +
     meterHeaderBranchCount tickWalkMeter[1]! +
     meterHeaderBranchCount tickWalkMeter[2]!) = 1 := by
  have hchk : checkMeter tickWalkIr tickWalkPlan.blocks (fun _ => false)
      (planMeter tickWalkIr tickWalkPlan.blocks (fun _ => false)) = true := by decide
  have hmok : MeterOk tickWalkIr tickWalkPlan.blocks (fun _ => false) tickWalkMeter := by
    unfold tickWalkMeter checkedMeter
    simp only [hchk, ↓reduceIte]
    exact checkMeter_ok _ _ _ _ hchk
  have hB1t : tickWalkMeter[1]!.test = false := by decide
  have hB1c : tickWalkMeter[1]!.charge = 0 := by decide
  have hB2t : tickWalkMeter[2]!.test = false := by decide
  have hB2c : tickWalkMeter[2]!.charge = 0 := by decide
  have hPlain := emitAllPlainHeaders_stats tickWalkPlan.blocks 100
  have hSkew := emitAllSkewHeaders_stats tickWalkMeter 100
  refine ⟨hchk, hmok,
    by decide, by decide, by decide,
    by decide, hB1c, hB1t,
    by decide, hB2c, hB2t,
    by decide, by decide, by decide,
    by decide, by decide, by decide,
    by decide, by decide,
    fun b tid => ⟨emitX64BlockMeterHeader_tree_eq b _ tid hB1t hB1c,
                  emitX64BlockMeterHeader_tree_eq b _ tid hB2t hB2c⟩,
    ?_, ?_, by decide, ?_, by decide, ?_, by decide⟩
  · rw [hPlain.1]; decide
  · rw [hPlain.2]; decide
  · rw [hSkew.1]; decide
  · rw [hSkew.2]; decide

set_option maxRecDepth 16384 in
/-- **Second witness (`SkewMeter.witnessIr`, 7-block loop + diamond + `.callSyscall` + `.exit`):**
    Standard per-block `X64Emit` emits `70` header bytes and `7` conditional OOC branches (`3` on
    the hot loop path `B1 → B2 → B4`), whereas `emitX64BlockMeterHeader` emits `44` bytes, `4` OOC
    branches total, **only `1` OOC branch on the hot loop path**, **`0` bytes** on tree blocks `B2`
    and `B4`, and **`0` refund bytes** before `.callSyscall` (`B5`) and `.exit` (`B6`).
    As in `witness_tickWalk_x64_skewMeter_elim` these are bytes of block heads from the two folds, with the
    baseline a `SUB` and a `JL` at every block; the compiler's own checker and emitter on this program are in
    `witness_skewMeter_syscall_x64_production_meter`. -/
theorem witness_skewMeter_syscall_x64_elim :
    (emitAllPlainHeaders SkewMeter.witnessBlocks 200).bytes.size = 70 ∧
    (emitAllPlainHeaders SkewMeter.witnessBlocks 200).fixupCount = 7 ∧
    (emitAllSkewHeaders SkewMeter.witnessMeter 200).bytes.size = 44 ∧
    (emitAllSkewHeaders SkewMeter.witnessMeter 200).fixupCount = 4 ∧
    (∀ b : CodeBuf, ∀ tid : UInt32,
      emitX64BlockMeterHeader b SkewMeter.witnessMeter[2]! tid = b ∧
      emitX64BlockMeterHeader b SkewMeter.witnessMeter[4]! tid = b) ∧
    (meterHeaderBranchCount SkewMeter.witnessMeter[1]! +
     meterHeaderBranchCount SkewMeter.witnessMeter[2]! +
     meterHeaderBranchCount SkewMeter.witnessMeter[4]!) = 1 ∧
    skewRefund SkewMeter.witnessMeter[5]! SkewMeter.witnessBlocks[5]!.blockMaxCu.toNat = 0 ∧
    skewRefund SkewMeter.witnessMeter[6]! SkewMeter.witnessBlocks[6]!.blockMaxCu.toNat = 0 := by
  have hB2t : SkewMeter.witnessMeter[2]!.test = false := by decide
  have hB2c : SkewMeter.witnessMeter[2]!.charge = 0 := by decide
  have hB4t : SkewMeter.witnessMeter[4]!.test = false := by decide
  have hB4c : SkewMeter.witnessMeter[4]!.charge = 0 := by decide
  have hPlain := emitAllPlainHeaders_stats SkewMeter.witnessBlocks 200
  have hSkew := emitAllSkewHeaders_stats SkewMeter.witnessMeter 200
  refine ⟨?_, ?_, ?_, ?_,
    fun b tid => ⟨emitX64BlockMeterHeader_tree_eq b _ tid hB2t hB2c,
                  emitX64BlockMeterHeader_tree_eq b _ tid hB4t hB4c⟩,
    by decide, by decide, by decide⟩
  · rw [hPlain.1]; decide
  · rw [hPlain.2]; decide
  · rw [hSkew.1]; decide
  · rw [hSkew.2]; decide

/-! ### 4.2 The Same Plans Through the Compiler's Checker and Emitter -/

/-- A chord certificate as the compiler's record (`X64Emit.Meter.At`): the same seven fields. -/
def toProductionMeter (m : MeterAt) : Meter.At :=
  { phi := m.phi, charge := m.charge, test := m.test, sure := m.sure, run := m.run, out := m.out, leaf := m.leaf }

/-- The blocks of a plan as the compiler's meter reads them. -/
def productionHeaders (blocks : Array MachBlock) : Array X64Stream.Header :=
  blocks.map X64Stream.header

/-- The state in which `X64Emit.layout` begins to emit: the fixed targets of a program of `numSlots` slots, no task
    and an empty buffer. -/
def productionEmitStart (numSlots : Nat) : EmitState :=
  { targets := mkFixedTargets numSlots, targetOffs := #[], faultDescs := #[], faultStubs := #[], exitStubs := #[],
    coldDeopts := #[], cb := default }

/-- **The heads of all blocks as the compiler writes them**: `X64Emit.Meter.emit`, which `emitOrdinaryBlock` calls at
    every block, block after block. -/
def emitAllProductionHeads (numSlots : Nat) (ms : Array Meter.At) : EmitState :=
  Nat.fold ms.size (fun i _ st => Meter.emit st ms[i]!) (productionEmitStart numSlots)

/-- A block that takes nothing and does not test has no head in the compiler's output. -/
theorem meterEmit_tree_eq (st : EmitState) (m : Meter.At) (ht : m.test = false) (hc : m.charge = 0) :
    Meter.emit st m = st := by
  unfold Meter.emit
  simp [ht, hc]

set_option maxRecDepth 16384 in
/-- **The tick-walk plan in the compiler.** With no function entered by a direct call, as in this program:
    1. the compiler's checker `Meter.check` accepts the chord plan, so it is a plan the compiler may emit;
    2. `Meter.emit` on the compiler's fallback `Meter.plain` writes `50` bytes of heads with `5` branches and no
       second look, which is what the fold `emitAllPlainHeaders` counts;
    3. `Meter.emit` on the chord plan writes `18` bytes with `1` branch, and for the tested loop head, whose guest
       may still meet a fault before it runs out, one second look out of line (`coldDeopts`);
    4. the two blocks inside the diamond have no head at all, whatever was emitted before them. -/
theorem witness_tickWalk_x64_production_meter :
    Meter.check tickWalkIr (productionHeaders tickWalkPlan.blocks) (fun _ => false)
      ((productionHeaders tickWalkPlan.blocks).map (Meter.scanOf tickWalkIr))
      (tickWalkMeter.map toProductionMeter) = true ∧
    (emitAllProductionHeads 8 (Meter.plain tickWalkIr (productionHeaders tickWalkPlan.blocks))).cb.bytes.size = 50 ∧
    (emitAllProductionHeads 8 (Meter.plain tickWalkIr (productionHeaders tickWalkPlan.blocks))).cb.fixupCount = 5 ∧
    (emitAllProductionHeads 8 (Meter.plain tickWalkIr (productionHeaders tickWalkPlan.blocks))).coldDeopts.size = 0 ∧
    (emitAllProductionHeads 8 (tickWalkMeter.map toProductionMeter)).cb.bytes.size = 18 ∧
    (emitAllProductionHeads 8 (tickWalkMeter.map toProductionMeter)).cb.fixupCount = 1 ∧
    (emitAllProductionHeads 8 (tickWalkMeter.map toProductionMeter)).coldDeopts.size = 1 ∧
    (∀ st : EmitState,
      Meter.emit st (toProductionMeter tickWalkMeter[1]!) = st ∧
      Meter.emit st (toProductionMeter tickWalkMeter[2]!) = st) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun st => ⟨?_, ?_⟩⟩
  · exact meterEmit_tree_eq st _ (by decide) (by decide)
  · exact meterEmit_tree_eq st _ (by decide) (by decide)

set_option maxRecDepth 16384 in
/-- **The loop, diamond, syscall and exit plan in the compiler**, likewise: `Meter.check` accepts the chord plan;
    `Meter.emit` writes `70` bytes and `7` branches for the fallback `Meter.plain` and `44` bytes and `4` branches for
    the chord plan, with one second look out of line; the blocks `B2` and `B4` of the loop have no head. -/
theorem witness_skewMeter_syscall_x64_production_meter :
    Meter.check SkewMeter.witnessIr (productionHeaders SkewMeter.witnessBlocks) (fun _ => false)
      ((productionHeaders SkewMeter.witnessBlocks).map (Meter.scanOf SkewMeter.witnessIr))
      (SkewMeter.witnessMeter.map toProductionMeter) = true ∧
    (emitAllProductionHeads 10 (Meter.plain SkewMeter.witnessIr (productionHeaders SkewMeter.witnessBlocks))).cb.bytes.size = 70 ∧
    (emitAllProductionHeads 10 (Meter.plain SkewMeter.witnessIr (productionHeaders SkewMeter.witnessBlocks))).cb.fixupCount = 7 ∧
    (emitAllProductionHeads 10 (Meter.plain SkewMeter.witnessIr (productionHeaders SkewMeter.witnessBlocks))).coldDeopts.size = 0 ∧
    (emitAllProductionHeads 10 (SkewMeter.witnessMeter.map toProductionMeter)).cb.bytes.size = 44 ∧
    (emitAllProductionHeads 10 (SkewMeter.witnessMeter.map toProductionMeter)).cb.fixupCount = 4 ∧
    (emitAllProductionHeads 10 (SkewMeter.witnessMeter.map toProductionMeter)).coldDeopts.size = 1 ∧
    (∀ st : EmitState,
      Meter.emit st (toProductionMeter SkewMeter.witnessMeter[2]!) = st ∧
      Meter.emit st (toProductionMeter SkewMeter.witnessMeter[4]!) = st) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun st => ⟨?_, ?_⟩⟩
  · exact meterEmit_tree_eq st _ (by decide) (by decide)
  · exact meterEmit_tree_eq st _ (by decide) (by decide)

#trjitt_verify_axioms emitX64BlockMeterHeader_tree_eq
#trjitt_verify_axioms emitX64BlockMeterHeader_bytes_size
#trjitt_verify_axioms emitX64BlockMeterHeader_fixupCount
#trjitt_verify_axioms emitX64PlainBlockMeterHeader_bytes_size
#trjitt_verify_axioms emitX64PlainBlockMeterHeader_fixupCount
#trjitt_verify_axioms skewRefund_at_zero_behind
#trjitt_verify_axioms skewExitRefund_at_zero_behind
#trjitt_verify_axioms skewRefund_nonneg_of_blockMeterOk
#trjitt_verify_axioms skewRefund_zero_at_host
#trjitt_verify_axioms skewRefund_zero_at_call
#trjitt_verify_axioms skewRefund_zero_at_callx
#trjitt_verify_axioms skewRefund_zero_at_exit
#trjitt_verify_axioms emitX64BlockMeterHeader_untested_sound
#trjitt_verify_axioms emitX64BlockMeterHeader_untested_blockOk
#trjitt_verify_axioms emitX64BlockMeterHeader_tested_funded_sound
#trjitt_verify_axioms emitX64BlockMeterHeader_tested_underfunded_sound
#trjitt_verify_axioms emitX64ColdPhiFlush_sound
#trjitt_verify_axioms emitX64BlockMeterHeader_to_coldPhiFlush_sound
#trjitt_verify_axioms emitX64SkewRefund_sound
#trjitt_verify_axioms emitX64MacroSlackRefund_sound
#trjitt_verify_axioms skewChordTransition_preserve_inv
#trjitt_verify_axioms skewChordEdge_preserve_inv
#trjitt_verify_axioms skewChordBoundary_exact_cu
#trjitt_verify_axioms emitAllSkewHeaders_stats
#trjitt_verify_axioms emitAllPlainHeaders_stats
#trjitt_verify_axioms witness_tickWalk_x64_skewMeter_elim
#trjitt_verify_axioms witness_skewMeter_syscall_x64_elim
#trjitt_verify_axioms meterEmit_tree_eq
#trjitt_verify_axioms witness_tickWalk_x64_production_meter
#trjitt_verify_axioms witness_skewMeter_syscall_x64_production_meter

end Trjitt.Backend.X64SkewMeterPlan
