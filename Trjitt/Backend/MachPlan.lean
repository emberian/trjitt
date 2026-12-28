import Trjitt.AxiomGate
import Trjitt.Ir.PackedIr
import Trjitt.Ir.OpMeta
import Trjitt.Backend.Reach
import Trjitt.Backend.BlockOrder
import Trjitt.Backend.ParallelEmit

/-!
# Target-Independent Machine Lowering Plan (`Trjitt.Backend.MachPlan`)

Solves all five target-divergence and machine-code bloat sins in one shared, target-independent
lowering plan consumed identically by `X64Target` (Zen 5) and `Arm64Target` (ARMv8-A):

1. **Function-Wide Zero-Check `r10` (`rFrameTop`):**
   - Stack accesses `[r10 + off]` in `[-cfg.stackFrameSize, -w]` lower to `.fastFrameLoad` /
     `.fastFrameStore*` (`1` native `[rFrameTop + off]` instruction, `0` runtime range checks,
     and `0` eviction of `win0`/`win1` heap/account windows!).
2. **Dual-Window (`win0`, `win1`) 1-Branch Straight-Line Slice Versioning (`MachSlice`):**
   - Each `WindowGuardPlan` branches **once** on `xWin == 0 → coldSliceDeoptId`; the entire
     dominated straight-line slice freely interleaves ALU, `MacroOp`s, `fastFrame*`, and
     `fastWin*` with **zero** per-op `test rcx, rcx; je` or `CBZ xWin` instructions!
   - `clobbersWin0` / `clobbersWin1` are computed statically per slice so `X64Target` keeps
     `win0` in `rdx` and `win1` in `rcx` with zero `[rsp+8]` memory reloads in 99% of slices
     (reloading from `[rsp+8]`/`[rsp+16]` *only* after an interleaved `MUL`/`DIV` or `CL`-shift!).
3. **Zero Basic-Block Duplication (`FaultDesc` & `ColdOocBlockDesc` — `< 18 B/insn`):**
   - Hot blocks coalesce `sub rCu, blockMaxCu; jl .cold_ooc_block`.
   - Instead of emitting a full second slow-path copy of every basic block, `.cold_ooc_block`
     refunds `blockMaxCu` and steps the single terminal OOC block via its compact `ColdOocBlockDesc`,
     while per-op traps jump to a tiny index push / `FaultDesc` `(haltPc, cuRefund, exitCode)` stub!
4. **`.pc_table` Leader-Direct / Cold Mid-Block `callx` Dispatch (`CallxEntryKind`):**
   - Leaders (`isLeader = true`) resolve directly to the optimized `MachBlock` entry (`0` overhead).
   - Non-leader interior targets (`isLeader = false`) resolve to a cold trampoline executing
     unoptimized `rawText[pc .. nextLeaderPc)` before jumping to `nextLeaderPc`, keeping every
     block-entry-valid pass 100% sound (`∀ prog`) even on programs with indirect `callReg` (`callx`)!
-/

namespace Trjitt.Backend

open Trjitt.Sbpf
open Trjitt.Ir

/-- Static plan for a single 1-branch `checkedWindow` guard at the entry of a `MachSlice`. -/
structure WindowGuardPlan where
  winSlot          : UInt8    -- `0` (`xWin0`) or `1` (`xWin1`)
  writable         : Bool     -- `false` checks `*_ptr/*_len` (allowing `.rodata` & RO slices!); `true` checks `*_wptr/*_wlen`
  baseReg          : Reg
  minOff           : Int32
  span             : UInt32
  clobbersHostReg  : Bool     -- true iff an op inside this slice clobbers `rdx` (`winSlot=0`) or `rcx` (`winSlot=1`) on x86-64
  coldDeoptSliceId : UInt32   -- cold fallback slice ID when range/region check misses
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Window-versioning regime of a straight-line `MachSlice` inside a basic block. -/
inductive SliceKind where
  | plain
  | guarded1 (g0 : WindowGuardPlan)
  | guarded2 (g0 g1 : WindowGuardPlan)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A contiguous straight-line slice `[startPc, endPc)` inside one `MachBlock`:
    - `cuConsumedBefore` is the exact sum of CU costs of earlier ops in the enclosing `MachBlock`,
      so any trap at slot `pc` inside this slice knows its exact CU refund
      `blockMaxCu - (cuConsumedBefore + cuBeforeInSlice)`. -/
structure MachSlice where
  startPc          : UInt32
  endPc            : UInt32
  cuConsumedBefore : UInt32
  sliceCu          : UInt32
  kind             : SliceKind
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Compact 8-byte cold fault descriptor (`halt_pc`, `cu_refund`, `exit_code`, `mem_width_or_flag`),
    eliminating per-op inline `halt_pc` + CU-refund code duplication on the hot path. -/
structure FaultDesc where
  haltPc    : UInt32
  cuRefund  : UInt16   -- CUs to add back to `rCu` (since `blockMaxCu` was pre-deducted at block entry)
  exitCode  : UInt8    -- canonical `ExitCode` ordinal
  auxInfo   : UInt8    -- width / `isStore` bit for `AccessViolation(vaddr, len, isStore)` reporting
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Cold out-of-compute block descriptor: reached at most once per failing execution when
    `rCu - blockMaxCu < 0` at block entry; refunds `blockMaxCu` and steps original slots `[startPc, endPc)`
    to report the exact `halt_pc` where `rCu` hits `0`. -/
structure ColdOocBlockDesc where
  blockId    : UInt32
  startPc    : UInt32
  endPc      : UInt32
  blockMaxCu : UInt32
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Indirect `callReg` (`callx`) `.pc_table[pc]` resolution entry. -/
inductive CallxEntryKind where
  | invalidTarget                                   -- out-of-bounds or `lddw` 2nd slot -> `UnsupportedInstruction` / `InvalidCallTarget`
  | directLeader (blockId : UInt32)                 -- `isLeader pc = true`: 0-overhead direct jump to optimized `MachBlock`
  | coldMidBlock (pc nextLeaderPc : UInt32)         -- `isLeader pc = false`: cold unoptimized `rawText[pc..nextLeaderPc)` landing pad
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Target-independent planned basic block ready for 1-pass `CodeBuf` emission. -/
structure MachBlock where
  blockId    : UInt32
  startPc    : UInt32
  endPc      : UInt32
  blockMaxCu : UInt32
  liveIn     : UInt16
  liveOut    : UInt16
  slices     : Array MachSlice
  deriving Repr, Inhabited

/-- Complete target-independent lowering plan for a `PackedIrProg`. -/
structure MachPlan where
  version          : Version
  cfg              : AgaveConfig
  entryPc          : UInt32
  entryBlockId     : UInt32
  numSlots         : UInt32
  hasInternalCalls : Bool
  hasSyscalls      : Bool
  hasCallReg       : Bool
  blocks           : Array MachBlock
  coldOocDescs     : Array ColdOocBlockDesc
  faultDescs       : Array FaultDesc
  callxTable       : Array CallxEntryKind
  deriving Repr, Inhabited

/-- Structural coherence between a `PackedIrProg` and its target-independent `MachPlan`. -/
structure MachPlanWf (ir : PackedIrProg) (plan : MachPlan) : Prop where
  version_eq  : plan.version = ir.version
  cfg_eq      : plan.cfg = ir.cfg
  entryPc_eq  : plan.entryPc.toNat = ir.entryPc
  numSlots_eq : plan.numSlots.toNat = ir.numSlots
  blocks_cov  : ∀ b ∈ plan.blocks.toList,
    b.startPc.toNat < b.endPc.toNat ∧
    b.endPc.toNat ≤ ir.numSlots ∧
    (Reach.directView ir).isLeader b.startPc.toNat = true

/-! ## Target-Independent `buildMachPlan` & `buildMachPlan_wf` -/

/-- Slot stride of an `IrOpView` (`2` for `lddw` / `fusedCmpBranch`, `max 1 span` for `macroOp`, else `1`),
    routed through canonical `Trjitt.Ir.OpMeta`. -/
@[inline] def machOpStride (op : IrOpView) : Nat :=
  op.slotStride

theorem machOpStride_pos (op : IrOpView) : 0 < machOpStride op :=
  op.slotStride_pos

/-- Decode 4-bit macro CU cost (`0` encodes `16` for 16-slot `pubkeyEqBranch`), routed through `OpMeta`. -/
@[inline] def machDecodeMacroCu (raw : UInt8) : Nat :=
  IrOpView.decodeMacroCu raw

/-- Maximum compute-unit cost charged by a single `IrOpView`, routed through `OpMeta`. -/
@[inline] def machOpMaxCu (op : IrOpView) : Nat :=
  op.maxCu

/-- Whether an `IrOpView` clobbers x86-64 `rdx` (`winSlot = 0`), routed through `OpMeta`. -/
@[inline] def machOpClobbersWin0 (op : IrOpView) : Bool :=
  op.clobbersX64Rdx

/-- Whether an `IrOpView` clobbers x86-64 `rcx` (`winSlot = 1`), routed through `OpMeta`. -/
@[inline] def machOpClobbersWin1 (op : IrOpView) : Bool :=
  op.clobbersX64Rcx

/-- Bitmask of guest registers `0..10` written by `op`, routed through `OpMeta`. -/
@[inline] def machOpDefMask (op : IrOpView) : UInt16 :=
  op.defRegMask

/-- Canonical `OpMeta` agreement theorems (single-source guarantee against table drift). -/
theorem slotStride_eq_machOpStride (op : IrOpView) : op.slotStride = machOpStride op := rfl
theorem maxCu_eq_machOpMaxCu (op : IrOpView) : op.maxCu = machOpMaxCu op := rfl
theorem defRegMask_eq_machOpDefMask (op : IrOpView) : op.defRegMask = machOpDefMask op := rfl
theorem clobbersX64Rdx_eq_machOpClobbersWin0 (op : IrOpView) :
    op.clobbersX64Rdx = machOpClobbersWin0 op := rfl
theorem clobbersX64Rcx_eq_machOpClobbersWin1 (op : IrOpView) :
    op.clobbersX64Rcx = machOpClobbersWin1 op := rfl

@[inline] private def machMaskHasReg (mask : UInt16) (r : Reg) : Bool :=
  r.toNat < 11 && ((mask &&& ((1 : UInt16) <<< r.toUInt16)) != 0)

/-- Whether `op` is a non-window terminator that closes any active guarded slice before it,
    routed through canonical `Trjitt.Ir.OpMeta`. -/
@[inline] private def machOpClosesBeforeSlice (op : IrOpView) : Bool :=
  op.closesWindowSlice

/-! ### Zero-Allocation Raw Slot Metadata & Tail-Recursive Slice/Fault Planners -/

@[inline] def rawLoAt (ir : PackedIrProg) (pc : Nat) : UInt64 :=
  let b := 16 * pc
  if b + 16 ≤ ir.slots.size then FastByteSlab.baReadU64LE ir.slots b else 0

@[inline] private def rawHiAt (ir : PackedIrProg) (pc : Nat) : UInt64 :=
  let b := 16 * pc
  if b + 16 ≤ ir.slots.size then FastByteSlab.baReadU64LE ir.slots (b + 8) else 0

@[inline] def rawStrideOf (lo : UInt64) : Nat :=
  let tag := IrOpView.byte0 lo
  if tag == 6 || tag == 28 then 2
  else if tag ≥ 29 then
    let sp := IrOpView.byte2 lo
    if sp.toNat == 0 then 1 else sp.toNat
  else 1

@[inline] def rawMaxCuOf (lo : UInt64) : Nat :=
  let tag := IrOpView.byte0 lo
  if tag == 19 then
    let c := IrOpView.byte1 lo
    if c == 0 then 1 else c.toNat
  else if tag == 28 then 2
  else if tag ≥ 29 then
    let cp := IrOpView.byte3 lo
    max (machDecodeMacroCu (cp &&& 0x0F)) (machDecodeMacroCu (cp >>> 4))
  else 1

@[inline] private def rawClosesBeforeSlice (lo : UInt64) : Bool :=
  let tag := IrOpView.byte0 lo
  tag == 0 || (10 ≤ tag && tag ≤ 18) || tag == 28

/-- **The operations the simulation carries checked windows and copies of frame slots across.** The others end a guarded slice and every such
    copy: transfers that do not fall through, calls, raw stores (the host may move a region to serve one), moves of the frame pointer, and the
    macros the backends compute without regard to the window registers, or not from the frame pointer. -/
def carries : IrOpView → Bool
  | .alu64Imm _ d _ => d != 10
  | .alu64Reg .. | .alu32Imm .. | .alu32Reg .. | .endian .. | .lddw .. | .ldx .. | .nop _
  | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .fusedCmpBranch ..
  | .fastFrameLoad .. | .fastFrameStoreReg .. | .fastFrameStoreImm .. | .fastWinLoad .. | .fastWinStoreReg .. | .fastWinStoreImm .. => true
  | .macroOp k _ _ _ _ r1 r2 r3 a0 _ => match k with
    | .leaImm64 | .constUdiv64 | .constUdiv32 | .winLoadPair64 | .winStorePair64 => true
    | .rot64Imm | .zextShift64 | .sextShift64 | .ubfx64 => r1 != 10
    | .shiftAdd64 | .boolCset64 | .uMin64 | .uMax64 => r1 != 10 && r2 != 10
    | .csel64 => r1 != 10 && r2 != 10 && r3 != 10 && (((a0 >>> 8) &&& 1) == 1 || (a0 >>> 16).toUInt8 != 10)
    | _ => false
  | _ => false

@[inline] private def rawDefMaskOf (lo : UInt64) : UInt16 :=
  let tag := IrOpView.byte0 lo
  if (1 ≤ tag && tag ≤ 7) || tag == 21 || tag == 25 then
    IrOpView.regBit (IrOpView.byte2 lo)
  else if tag == 20 then
    (1 : UInt16) <<< 10
  else if 15 ≤ tag && tag ≤ 17 then
    0x003F
  else if tag ≥ 29 then
    let r01 := IrOpView.half2 lo
    let r23 := IrOpView.half3 lo
    let r0 := r01.toUInt8
    let r1 := (r01 >>> 8).toUInt8
    let r2 := r23.toUInt8
    match MacroKind.ofU8 (IrOpView.byte1 lo) with
    | .u128Add | .u128Sub => IrOpView.regBit r0 ||| IrOpView.regBit r1
    | .winLoadPair64 => IrOpView.regBit r1 ||| IrOpView.regBit r2
    | .pubkeyEqBranch | .winStorePair64 => 0
    | _ => IrOpView.regBit r0
  else 0

@[inline] private def rawClobbersWin0Of (lo : UInt64) : Bool :=
  let tag := IrOpView.byte0 lo
  if (1 ≤ tag && tag ≤ 4) || tag == 28 then
    match aluOpOfU8 (IrOpView.byte1 lo) with
    | .div | .mod | .sdiv | .smod | .uhmul | .shmul => true
    | _ => false
  else if tag ≥ 29 then
    match MacroKind.ofU8 (IrOpView.byte1 lo) with
    | .constUdiv64 | .constUdiv32 => true
    | _ => false
  else false

@[inline] private def rawClobbersWin1Of (lo : UInt64) : Bool :=
  let tag := IrOpView.byte0 lo
  if tag == 2 || tag == 4 then
    let src := IrOpView.byte3 lo
    match aluOpOfU8 (IrOpView.byte1 lo) with
    | .lsh | .rsh | .arsh => true
    | .div | .mod | .sdiv | .smod | .uhmul | .shmul => src.toNat ≥ 10
    | _ => false
  else if tag == 1 || tag == 3 then
    match aluOpOfU8 (IrOpView.byte1 lo) with
    | .div | .mod | .sdiv | .smod => true
    | _ => false
  else if tag == 28 then
    let f := IrOpView.byte2 lo
    let isImm := ((f >>> 1) &&& 1) == 1
    let aop := aluOpOfU8 (IrOpView.byte1 lo)
    let src := (IrOpView.half3 lo >>> 8).toUInt8
    if isImm then
      match aop with
      | .div | .mod | .sdiv | .smod => true
      | _ => false
    else
      match aop with
      | .lsh | .rsh | .arsh => true
      | .div | .mod | .sdiv | .smod | .uhmul | .shmul => src.toNat ≥ 10
      | _ => false
  else if tag ≥ 29 then
    let r2 := (IrOpView.half3 lo).toUInt8
    match MacroKind.ofU8 (IrOpView.byte1 lo) with
    | .u128Add | .u128Sub => r2.toNat ≥ 10
    | _ => false
  else false

/-- Pure scalar pass computing `blockMaxCu` for `[cur, endPc)` (`0` heap allocations). -/
def sumBlockMaxCuLoop (ir : PackedIrProg) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, cuAcc => cuAcc
  | fuel + 1, cur, endPc, cuAcc =>
    if cur < endPc then
      let lo := rawLoAt ir cur
      sumBlockMaxCuLoop ir fuel (cur + rawStrideOf lo) endPc (cuAcc + rawMaxCuOf lo)
    else
      cuAcc

/-- One slot, one unit, and no window: one test for what `rawStrideOf`, `rawMaxCuOf` and the window classifier find out in a chain of them. -/
@[inline] private def unitTag (lo : UInt64) : Bool := lo.toUInt8 < 19 && lo.toUInt8 != 6

private theorem unitTag_facts {lo : UInt64} (h : unitTag lo = true) :
    IrOpView.byte0 lo < 19 ∧ rawStrideOf lo = 1 ∧ rawMaxCuOf lo = 1 := by
  have e : IrOpView.byte0 lo = lo.toUInt8 := rfl
  unfold unitTag at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  have hn : lo.toUInt8.toNat < 19 := UInt8.lt_iff_toNat_lt.mp h.1
  have ne : ∀ k : UInt8, 19 ≤ k.toNat → (lo.toUInt8 == k) = false := fun k hk =>
    beq_false_of_ne fun x => by rw [x] at hn; omega
  have h29 : ¬ lo.toUInt8 ≥ 29 := fun x => by
    have : 29 ≤ lo.toUInt8.toNat := UInt8.le_iff_toNat_le.mp x
    omega
  refine ⟨h.1, ?_, ?_⟩
  · unfold rawStrideOf
    simp only [e, beq_false_of_ne h.2, ne 28 (by decide), h29, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  · unfold rawMaxCuOf
    simp only [e, ne 19 (by decide), ne 28 (by decide), h29, Bool.false_eq_true, ↓reduceIte]

private theorem slot_off {c n : UInt64} (h : c < n) (hn : n.toNat ≤ 2 ^ 32) : (16 * c).toNat = 16 * c.toNat := by
  have := UInt64.lt_iff_toNat_lt.mp h
  rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by show 16 * c.toNat < 2 ^ 64; omega)

private theorem rawLoAt_slab {ir : PackedIrProg} {c n : UInt64} (h : c < n) (hn : n.toNat ≤ 2 ^ 32) (hs : 16 * n.toNat ≤ ir.slots.size) :
    FastByteSlab.baReadU64LE ir.slots (16 * c).toNat = rawLoAt ir c.toNat := by
  have h' := UInt64.lt_iff_toNat_lt.mp h
  rw [slot_off h hn]
  unfold rawLoAt
  dsimp only
  rw [ite_eq_left (show 16 * c.toNat + 16 ≤ ir.slots.size by omega)]

private theorem step_toNat {c n k : UInt64} (h : c < n) (hn : n.toNat ≤ 2 ^ 32) (hk : k.toNat < 2 ^ 32) : (c + k).toNat = c.toNat + k.toNat := by
  have := UInt64.lt_iff_toNat_lt.mp h
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)

private theorem small_toNat {n : Nat} (h : n < 2 ^ 32) : n.toUInt64.toNat = n := Nat.mod_eq_of_lt (by omega)

/-- `sumBlockMaxCuLoop` on machine words. On `Nat` each step tests both operands of every sum and product for a big number. -/
private def sumCuWords (ir : PackedIrProg) (e : UInt64) : Nat → UInt64 → UInt32 → UInt32
  | 0, _, cu => cu
  | fuel + 1, c, cu =>
    if c < e then
      let lo := FastByteSlab.baReadU64LE ir.slots (16 * c).toNat
      if unitTag lo then sumCuWords ir e fuel (c + 1) (cu + 1)
      else if lo.toUInt8 ≥ 20 && lo.toUInt8 < 28 then sumCuWords ir e fuel (c + 1) (cu + 1)
      else sumCuWords ir e fuel (c + (rawStrideOf lo).toUInt64) (cu + (rawMaxCuOf lo).toUInt32)
    else cu

private theorem stride_lt (lo : UInt64) : rawStrideOf lo < 256 := by
  unfold rawStrideOf
  dsimp only
  have := (IrOpView.byte2 lo).toNat_lt
  repeat' split
  all_goals omega

private theorem maxCu_lt (lo : UInt64) : rawMaxCuOf lo < 256 := by
  have hm : ∀ x : UInt8, machDecodeMacroCu x < 256 := fun x => by
    have := x.toNat_lt
    unfold machDecodeMacroCu IrOpView.decodeMacroCu
    split <;> omega
  unfold rawMaxCuOf
  dsimp only
  have := (IrOpView.byte1 lo).toNat_lt
  have h1 := hm (IrOpView.byte3 lo &&& 15)
  have h2 := hm (IrOpView.byte3 lo >>> 4)
  repeat' split
  all_goals omega

/-- Frame and window operations too are one slot and one unit. -/
private theorem winTag_facts {lo : UInt64} (h : (lo.toUInt8 ≥ 20 && lo.toUInt8 < 28) = true) : rawStrideOf lo = 1 ∧ rawMaxCuOf lo = 1 := by
  have e : IrOpView.byte0 lo = lo.toUInt8 := rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : 20 ≤ lo.toUInt8.toNat := UInt8.le_iff_toNat_le.mp h.1
  have h2 : lo.toUInt8.toNat < 28 := UInt8.lt_iff_toNat_lt.mp h.2
  have ne : ∀ k : UInt8, k.toNat < 20 ∨ 28 ≤ k.toNat → (lo.toUInt8 == k) = false := fun k hk =>
    beq_false_of_ne fun x => by rw [x] at h1 h2; omega
  have h29 : ¬ lo.toUInt8 ≥ 29 := fun x => by
    have : 29 ≤ lo.toUInt8.toNat := UInt8.le_iff_toNat_le.mp x
    omega
  constructor
  · unfold rawStrideOf
    simp only [e, ne 6 (by decide), ne 28 (by decide), h29, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  · unfold rawMaxCuOf
    simp only [e, ne 19 (by decide), ne 28 (by decide), h29, Bool.false_eq_true, ↓reduceIte]

private theorem sumCuWords_eq (ir : PackedIrProg) (e : UInt64) (hn : e.toNat ≤ 2 ^ 32) (hs : 16 * e.toNat ≤ ir.slots.size) :
    ∀ (fuel : Nat) (c : UInt64) (cu : UInt32), cu.toNat + 256 * fuel < 2 ^ 32 →
      (sumCuWords ir e fuel c cu).toNat = sumBlockMaxCuLoop ir fuel c.toNat e.toNat cu.toNat
  | 0, _, _, _ => rfl
  | fuel + 1, c, cu, hc => by
    rw [sumCuWords, sumBlockMaxCuLoop]
    by_cases h : c < e
    · rw [ite_eq_left h, ite_eq_left (UInt64.lt_iff_toNat_lt.mp h)]
      dsimp only
      rw [rawLoAt_slab h hn hs]
      generalize rawLoAt ir c.toNat = lo
      have h1 := stride_lt lo
      have h2 := maxCu_lt lo
      have h3 : ∀ x : UInt32, x.toNat < 256 → (cu + x).toNat = cu.toNat + x.toNat := fun x hx => by
        rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      split
      · rename_i hu
        rw [sumCuWords_eq ir e hn hs fuel _ _ (by rw [h3 1 (by decide)]; show cu.toNat + 1 + _ < _; omega), step_toNat h hn (by decide),
          h3 1 (by decide), (unitTag_facts hu).2.1, (unitTag_facts hu).2.2]
        rfl
      split
      · rename_i hu
        rw [sumCuWords_eq ir e hn hs fuel _ _ (by rw [h3 1 (by decide)]; show cu.toNat + 1 + _ < _; omega), step_toNat h hn (by decide),
          h3 1 (by decide), (winTag_facts hu).1, (winTag_facts hu).2]
        rfl
      · have e1 : (rawStrideOf lo).toUInt64.toNat = rawStrideOf lo := small_toNat (by omega)
        have e2 : (rawMaxCuOf lo).toUInt32.toNat = rawMaxCuOf lo := Nat.mod_eq_of_lt (by omega)
        have h4 := h3 (rawMaxCuOf lo).toUInt32 (by omega)
        rw [sumCuWords_eq ir e hn hs fuel _ _ (by omega), step_toNat h hn (by omega), h4, e1, e2]
    · rw [ite_eq_right h, ite_eq_right fun x => h (UInt64.lt_iff_toNat_lt.mpr x)]

private def sumBlockMaxCuLoopSlow (ir : PackedIrProg) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, cuAcc => cuAcc
  | fuel + 1, cur, endPc, cuAcc =>
    if cur < endPc then
      let lo := rawLoAt ir cur
      sumBlockMaxCuLoopSlow ir fuel (cur + rawStrideOf lo) endPc (cuAcc + rawMaxCuOf lo)
    else cuAcc

private theorem sumSlow_eq (ir : PackedIrProg) : ∀ fuel cur endPc cu,
    sumBlockMaxCuLoop ir fuel cur endPc cu = sumBlockMaxCuLoopSlow ir fuel cur endPc cu
  | 0, _, _, _ => rfl
  | fuel + 1, cur, endPc, cu => by
    rw [sumBlockMaxCuLoop, sumBlockMaxCuLoopSlow]
    dsimp only
    rw [sumSlow_eq ir fuel]

private def sumBlockMaxCuLoopFast (ir : PackedIrProg) (fuel cur endPc cuAcc : Nat) : Nat :=
  if fuel < 0x800000 && cur < 0x80000000 && endPc < 0x80000000 && 16 * endPc ≤ ir.slots.size && cuAcc == 0 then
    (sumCuWords ir endPc.toUInt64 fuel cur.toUInt64 0).toNat
  else sumBlockMaxCuLoopSlow ir fuel cur endPc cuAcc

@[csimp] private theorem sumBlockMaxCuLoop_eq_fast : sumBlockMaxCuLoop = sumBlockMaxCuLoopFast := by
  funext ir fuel cur endPc cu
  unfold sumBlockMaxCuLoopFast
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have e1 : endPc.toUInt64.toNat = endPc := small_toNat (by omega)
    rw [sumCuWords_eq ir _ (by omega) (by omega) fuel _ 0 (by show 0 + _ < _; omega), e1, small_toNat (by omega), h5]
    rfl
  · exact sumSlow_eq ir fuel cur endPc cu

#trjitt_verify_axioms sumBlockMaxCuLoop_eq_fast

/-- Record compact `FaultDesc` entries directly from raw slot words (`0` `IrOpView` boxes). -/
@[inline] private def appendOpFaultDescsRaw (ir : PackedIrProg) (faults : Array FaultDesc)
    (pc blockMaxCu cuUsed : Nat) (lo : UInt64) : Array FaultDesc :=
  let tag := IrOpView.byte0 lo
  if (1 ≤ tag && tag ≤ 4) || tag == 28 then
    match aluOpOfU8 (IrOpView.byte1 lo) with
    | .div | .mod | .sdiv | .smod =>
      let refundNat := if blockMaxCu ≥ cuUsed then blockMaxCu - cuUsed else 0
      let cuRefund : UInt16 := (if refundNat < 0xFFFF then refundNat else 0xFFFF).toUInt16
      faults.push {
        haltPc := pc.toUInt32, cuRefund,
        exitCode := ExitCode.divByZeroOrOverflow.toUInt32.toUInt8, auxInfo := 0
      }
    | _ => faults
  else if tag == 7 then
    let refundNat := if blockMaxCu ≥ cuUsed then blockMaxCu - cuUsed else 0
    let cuRefund : UInt16 := (if refundNat < 0xFFFF then refundNat else 0xFFFF).toUInt16
    let w := memWidthOfU8 (IrOpView.byte1 lo)
    faults.push {
      haltPc := pc.toUInt32, cuRefund,
      exitCode := ExitCode.accessViolation.toUInt32.toUInt8, auxInfo := w.bytes.toUInt8
    }
  else if tag == 8 || tag == 9 then
    let refundNat := if blockMaxCu ≥ cuUsed then blockMaxCu - cuUsed else 0
    let cuRefund : UInt16 := (if refundNat < 0xFFFF then refundNat else 0xFFFF).toUInt16
    let w := memWidthOfU8 (IrOpView.byte1 lo)
    faults.push {
      haltPc := pc.toUInt32, cuRefund,
      exitCode := ExitCode.accessViolation.toUInt32.toUInt8,
      auxInfo := w.bytes.toUInt8 ||| 0x80
    }
  else if tag == 15 then
    let refundNat := if blockMaxCu ≥ cuUsed then blockMaxCu - cuUsed else 0
    let cuRefund : UInt16 := (if refundNat < 0xFFFF then refundNat else 0xFFFF).toUInt16
    let tgtPc := IrOpView.word0 (rawHiAt ir pc)
    if tgtPc.toNat ≥ ir.numSlots || IrOpView.byte0 (rawLoAt ir tgtPc.toNat) == 0 then
      faults.push {
        haltPc := pc.toUInt32, cuRefund,
        exitCode := ExitCode.invalidCallTarget.toUInt32.toUInt8, auxInfo := 0
      }
    else
      faults.push {
        haltPc := pc.toUInt32, cuRefund,
        exitCode := ExitCode.callDepthExceeded.toUInt32.toUInt8, auxInfo := 0
      }
  else if tag == 17 then
    let refundNat := if blockMaxCu ≥ cuUsed then blockMaxCu - cuUsed else 0
    let cuRefund : UInt16 := (if refundNat < 0xFFFF then refundNat else 0xFFFF).toUInt16
    let hpc := pc.toUInt32
    let f1 := faults.push {
      haltPc := hpc, cuRefund,
      exitCode := ExitCode.callDepthExceeded.toUInt32.toUInt8, auxInfo := 0
    }
    f1.push {
      haltPc := hpc, cuRefund,
      exitCode := ExitCode.invalidCallTarget.toUInt32.toUInt8, auxInfo := 0
    }
  else if tag == 16 then
    let refundNat := if blockMaxCu ≥ cuUsed then blockMaxCu - cuUsed else 0
    let cuRefund : UInt16 := (if refundNat < 0xFFFF then refundNat else 0xFFFF).toUInt16
    faults.push {
      haltPc := pc.toUInt32, cuRefund,
      exitCode := ExitCode.syscallAbort.toUInt32.toUInt8, auxInfo := 0
    }
  else if tag == 0 then
    let refundNat := if blockMaxCu ≥ cuUsed then blockMaxCu - cuUsed else 0
    let cuRefund : UInt16 := (if refundNat < 0xFFFF then refundNat else 0xFFFF).toUInt16
    faults.push {
      haltPc := pc.toUInt32, cuRefund,
      exitCode := ExitCode.invalidCallTarget.toUInt32.toUInt8, auxInfo := 0
    }
  else faults

/-- Tail-recursive fault-collection pass over `[cur, endPc)` (`0` `forIn'_loop` `MProd`s). -/
private def collectBlockFaultsLoop (ir : PackedIrProg) :
    Nat → Nat → Nat → Nat → Nat → Array FaultDesc → Array FaultDesc
  | 0, _, _, _, _, faults => faults
  | fuel + 1, cur, endPc, blockMaxCu, cuAcc, faults =>
    if cur < endPc then
      let lo := rawLoAt ir cur
      let stride := rawStrideOf lo
      let c := rawMaxCuOf lo
      let cuUsed := cuAcc + c
      let faults' := appendOpFaultDescsRaw ir faults cur blockMaxCu cuUsed lo
      collectBlockFaultsLoop ir fuel (cur + stride) endPc blockMaxCu cuUsed faults'
    else
      faults

/-- Reconstruct the native guard from the retained scalar tail. For
    pairs the second access ends at delta + 16. Pubkey comparison uses
    slot 3 (A + 8) and slot 1 (B) and requires both complete 32-byte spans. -/
def spanGuard (id : UInt32) (ws : UInt8) (wr : Bool) (base : Reg)
    (off : Int16) (skip : Nat) (d : UInt16) (bytes : Nat) : WindowGuardPlan :=
  { winSlot := ws, writable := wr, baseReg := base
    minOff := Int32.ofInt (off.toInt - skip - d.toNat)
    span := (d.toNat + bytes).toUInt32
    clobbersHostReg := false, coldDeoptSliceId := id }

theorem spanGuard_covers (id : UInt32) (ws : UInt8) (wr : Bool) (base : Reg)
    (off : Int16) (skip : Nat) (d : UInt16) (bytes : Nat)
    (hs : skip ≤ 8) (hb : bytes ≤ 32) :
    let g := spanGuard id ws wr base off skip d bytes
    g.baseReg = base ∧ g.winSlot = ws ∧ g.writable = wr ∧
    g.minOff.toInt + d.toNat + skip = off.toInt ∧ g.span.toNat = d.toNat + bytes := by
  have hd : d.toNat < 65536 := d.toNat_lt
  have hlo := off.le_toInt
  have hhi := off.toInt_lt
  dsimp only [spanGuard]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · rw [Int32.toInt_ofInt_of_le (by omega) (by omega)]
    omega
  · change (d.toNat + bytes) % 4294967296 = _
    exact Nat.mod_eq_of_lt (by omega)

/-- Only the fixed 4 KiB ABI uses biased native frame pointers. Guest r10
    and all cold virtual addresses stay in guest coordinates. -/
@[inline] def fixedFrame4K (ver : Version) (cfg : AgaveConfig) : Bool :=
  !ver.manualStackFrameBump && cfg.stackFrameSize == 4096

/-- A standalone comparison ends its block. Isolate it so its guard miss
    replays exactly the original loads and ALU ops before the final jump. -/
def pubkeySlice? (ir : PackedIrProg) (pc id : UInt32) (op : IrOpView) : Option SliceKind :=
  match op with
  | .macroOp .pubkeyEqBranch _ _ _ wa wb _ _ ds _ =>
    match ir.getSlot (pc.toNat + 3), ir.getSlot (pc.toNat + 1) with
    | .fastWinLoad _ .b8 _ a oa _, .fastWinLoad _ .b8 _ b ob _ =>
      some (.guarded2 (spanGuard id wa false a oa 8 ds.toUInt16 32)
        (spanGuard id wb false b ob 0 (ds >>> 16).toUInt16 32))
    | _, _ => none
  | _ => none

/-- End of the linear part of a guarded slice, excluding a terminal comparison jump. -/
def linearDeoptEnd (ir : PackedIrProg) (sp ep : Nat) : Nat :=
  match ir.getSlot sp with
  | .macroOp .pubkeyEqBranch 16 .. => ep - 1
  | _ => ep

/-- End offset of reads at the head of the next block. A fixed lookahead
    limits work per load. A frame spill between reads uses neither pointer.
    Keep the read which consumes the base, then stop. -/
private def laterReadEnd (slots : ByteArray) (base : Reg) (lo : Int32) :
    Nat → Nat → UInt32 → UInt32
  | 0, _, best => best
  | fuel + 1, i, best =>
    if i + 16 > slots.size then best else
    let tag := slots.get! i
    if tag == 25 && slots.get! (i+3) == base then
      let raw := FastByteSlab.baReadU64LE slots i
      let off := (Int16.ofUInt16 (IrOpView.half2 raw)).toInt32
      let bytes := (memWidthOfU8 (IrOpView.byte1 raw >>> 1)).bytes.toUInt32
      let span := (off - lo).toUInt32 + bytes
      let best := if lo ≤ off && best < span && span ≤ 256 then span else best
      if slots.get! (i+2) == base then best else
        laterReadEnd slots base lo fuel (i+16) best
    else if tag == 22 || tag == 23 then laterReadEnd slots base lo fuel (i+16) best
    else best

/-- A 64-bit constant between a load and its comparison rules out
    the load-only private route. Plan for the checked XMM cache in this
    case. Leave ordinary load groups to the right-to-left edge pass. -/
@[inline] private def nextReadSpan (slots : ByteArray) (pc : Nat) (base : Reg)
    (lo : Int32) (need : UInt32) : UInt32 :=
  let i := 16 * (pc+1)
  if i + 64 > slots.size || slots.get! i != 6 || slots.get! (i+2) == base then need else
  let branch := slots.get! (i+32)
  if 11 ≤ branch && branch ≤ 14 && slots.get! (i+48) == 25 then
    laterReadEnd slots base lo 3 (i+48) need
  else need

/-- Do not change the start, slot or permission of the checked range.
    An enlarged probe cannot be an exact singleton. On a miss the emitter
    replays from the original PC with the original offsets and widths. -/
@[noinline] def readProbeSpan (slots : ByteArray) (pc : Nat) (dst base : Reg)
    (lo : Int32) (need : UInt32) : UInt32 :=
  if dst == base || base ≥ 10 || need ≥ 256 then need else
    let more := nextReadSpan slots pc base lo need
    if need < more && more ≤ 256 then more else need

theorem readProbeSpan_bounds (slots : ByteArray) (pc : Nat) (dst base : Reg)
    (lo : Int32) (need : UInt32) :
    need ≤ readProbeSpan slots pc dst base lo need ∧
    (readProbeSpan slots pc dst base lo need = need ∨
      (readProbeSpan slots pc dst base lo need).toNat ≤ 256) := by
  unfold readProbeSpan
  split
  · exact ⟨UInt32.le_refl _, Or.inl rfl⟩
  · dsimp only
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨UInt32.le_of_lt h.1, Or.inr (UInt32.le_iff_toNat_le.mp h.2)⟩
    · exact ⟨UInt32.le_refl _, Or.inl rfl⟩

#trjitt_verify_axioms readProbeSpan_bounds

/-- The lower bound uses a signed slot offset and an unsigned distance.
    Widen each before subtraction, including distances with bit 15 set. -/
private abbrev windowMin (off : Int16) (delta : UInt16) : Int32 :=
  Int32.ofInt (off.toInt - delta.toNat)

@[inline] private def windowMinFast (off : Int16) (delta : UInt16) : Int32 :=
  off.toInt32 - Int32.ofUInt32 delta.toUInt32

private theorem widen_delta (d : UInt16) : UInt32.ofNat d.toNat = d.toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt16.toNat_toUInt32]
  exact Nat.mod_eq_of_lt (Nat.lt_trans d.toNat_lt (by decide))

@[csimp] private theorem windowMin_eq : windowMin = windowMinFast := by
  funext off delta
  unfold windowMin windowMinFast
  rw [Int32.ofInt_sub, ← Int16.toInt_toInt32, Int32.ofInt_toInt, Int32.ofInt_eq_ofNat]
  rw [← widen_delta]
  rfl

private abbrev windowNeed (delta : UInt16) (w : MemWidth) : UInt32 :=
  (delta.toNat + w.bytes.toNat).toUInt32

@[inline] private def windowNeedFast (delta : UInt16) (w : MemWidth) : UInt32 :=
  delta.toUInt32 + w.bytes.toUInt32

@[csimp] private theorem windowNeed_eq : windowNeed = windowNeedFast := by
  funext delta w
  unfold windowNeed windowNeedFast Nat.toUInt32
  rw [UInt32.ofNat_add, widen_delta]
  cases w <;> rfl

#trjitt_verify_axioms windowMin_eq
#trjitt_verify_axioms windowNeed_eq

/-- CPS zero-tuple `.fastWin*` / paired-window classifier (`0` 6-tuple `Prod` allocations,
    `0` `IrOpView` boxes; compiles to unboxed LCNF join points). -/
@[inline] def fastWinInfoRawCPS {α : Type} (ir : PackedIrProg) (pc : Nat) (lo : UInt64)
    (onHit : UInt8 → Bool → Reg → Int32 → UInt32 → α) (onMiss : Unit → α) (extend : Bool := true) : α :=
  let tag := IrOpView.byte0 lo
  if tag == 25 then
    let f := IrOpView.byte1 lo
    let ws := f &&& 1
    let w := memWidthOfU8 (f >>> 1)
    let base := IrOpView.byte3 lo
    let origOff := Int16.ofUInt16 (IrOpView.half2 lo)
    let delta := IrOpView.half3 lo
    let start := windowMin origOff delta
    let need := windowNeed delta w
    onHit ws false base start (if extend then readProbeSpan ir.slots pc (IrOpView.byte2 lo) base start need else need)
  else if tag == 26 || tag == 27 then
    let f := IrOpView.byte1 lo
    let ws := f &&& 1
    let w := memWidthOfU8 (f >>> 1)
    let base := IrOpView.byte2 lo
    let origOff := Int16.ofUInt16 (IrOpView.half2 lo)
    let delta := IrOpView.half3 lo
    onHit ws true base (windowMin origOff delta) (windowNeed delta w)
  else if tag ≥ 29 then
    match MacroKind.ofU8 (IrOpView.byte1 lo) with
    | .winLoadPair64 =>
      let lo1 := rawLoAt ir (pc + 1)
      if IrOpView.byte0 lo1 == 25 && memWidthOfU8 ((IrOpView.byte1 lo1) >>> 1) == .b8 then
        let ws := (IrOpView.half2 lo).toUInt8
        let d := (IrOpView.word0 (rawHiAt ir pc)).toUInt16
        let base := IrOpView.byte3 lo1
        let off := Int16.ofUInt16 (IrOpView.half2 lo1)
        let g := spanGuard 0 ws false base off 8 d 16
        onHit g.winSlot g.writable g.baseReg g.minOff g.span
      else onMiss ()
    | .winStorePair64 =>
      let lo1 := rawLoAt ir (pc + 1)
      if IrOpView.byte0 lo1 == 26 && memWidthOfU8 ((IrOpView.byte1 lo1) >>> 1) == .b8 then
        let ws := (IrOpView.half2 lo).toUInt8
        let d := (IrOpView.word0 (rawHiAt ir pc)).toUInt16
        let base := IrOpView.byte2 lo1
        let off := Int16.ofUInt16 (IrOpView.half2 lo1)
        let g := spanGuard 0 ws true base off 8 d 16
        onHit g.winSlot g.writable g.baseReg g.minOff g.span
      else onMiss ()
    | _ => onMiss ()
  else onMiss ()

/-- Raw-word check for standalone `.pubkeyEqBranch` macro slice (`0` `IrOpView` boxes on miss). -/
@[inline] def pubkeySliceRaw? (ir : PackedIrProg) (pc : Nat) (id : UInt32) (lo : UInt64) :
    Option SliceKind :=
  if IrOpView.byte0 lo ≥ 29 && MacroKind.ofU8 (IrOpView.byte1 lo) == .pubkeyEqBranch then
    let lo3 := rawLoAt ir (pc + 3)
    let lo1 := rawLoAt ir (pc + 1)
    if IrOpView.byte0 lo3 == 25 && memWidthOfU8 ((IrOpView.byte1 lo3) >>> 1) == .b8 &&
       IrOpView.byte0 lo1 == 25 && memWidthOfU8 ((IrOpView.byte1 lo1) >>> 1) == .b8 then
      let r01 := IrOpView.half2 lo
      let wa := r01.toUInt8
      let wb := (r01 >>> 8).toUInt8
      let ds := IrOpView.word0 (rawHiAt ir pc)
      let a := IrOpView.byte3 lo3
      let oa := Int16.ofUInt16 (IrOpView.half2 lo3)
      let b := IrOpView.byte3 lo1
      let ob := Int16.ofUInt16 (IrOpView.half2 lo1)
      some (.guarded2 (spanGuard id wa false a oa 8 ds.toUInt16 32)
        (spanGuard id wb false b ob 0 (ds >>> 16).toUInt16 32))
    else none
  else none

/-- Tail-recursive plain-slice scanner (`0` `MProd`s, `0` heap allocations; returns packed
    `(slEndPc : UInt32, slCu : UInt32)` in a single unboxed `UInt64` register). -/
def buildPlainSliceLoop (ir : PackedIrProg) (ep : Nat) (endPc : UInt32) :
    Nat → Nat → UInt32 → UInt64
  | 0, jCur, slCu =>
    let slEndPc : UInt32 := if jCur < ep then jCur.toUInt32 else endPc
    (slEndPc.toUInt64 <<< 32) ||| slCu.toUInt64
  | innerFuel + 1, jCur, slCu =>
    if jCur < ep then
      let lo := rawLoAt ir jCur
      let tag := IrOpView.byte0 lo
      let stopsPlain : Bool :=
        tag == 24 ||
        (tag ≥ 29 && MacroKind.ofU8 (IrOpView.byte1 lo) == .pubkeyEqBranch) ||
        fastWinInfoRawCPS ir jCur lo (fun _ _ _ _ _ => true) (fun _ => false)
      if stopsPlain then
        (jCur.toUInt32.toUInt64 <<< 32) ||| slCu.toUInt64
      else
        let strideJ := rawStrideOf lo
        let opCuJ := (rawMaxCuOf lo).toUInt32
        buildPlainSliceLoop ir ep endPc innerFuel (jCur + strideJ) (slCu + opCuJ)
    else
      (endPc.toUInt64 <<< 32) ||| slCu.toUInt64

/-- The step of `buildPlainSliceLoop` on machine words, as long as the slots are plain at a glance. `slow` goes on from anything else. -/
@[specialize] private def plainWords (ir : PackedIrProg) (e : UInt64) (slow : Nat → Nat → UInt32 → UInt64) : Nat → UInt64 → UInt32 → UInt64
  | 0, j, cu => slow 0 j.toNat cu
  | fuel + 1, j, cu =>
    if j < e then
      let lo := FastByteSlab.baReadU64LE ir.slots (16 * j).toNat
      if unitTag lo then plainWords ir e slow fuel (j + 1) (cu + 1)
      else if lo.toUInt8 ≥ 24 && lo.toUInt8 < 28 then (j <<< 32) ||| cu.toUInt64
      else if lo.toUInt8 ≥ 20 && lo.toUInt8 < 24 then plainWords ir e slow fuel (j + 1) (cu + 1)
      else slow (fuel + 1) j.toNat cu
    else slow (fuel + 1) j.toNat cu

private def buildPlainSliceLoopSlow (ir : PackedIrProg) (ep : Nat) (endPc : UInt32) :
    Nat → Nat → UInt32 → UInt64
  | 0, jCur, slCu =>
    let slEndPc : UInt32 := if jCur < ep then jCur.toUInt32 else endPc
    (slEndPc.toUInt64 <<< 32) ||| slCu.toUInt64
  | innerFuel + 1, jCur, slCu =>
    if jCur < ep then
      let lo := rawLoAt ir jCur
      let tag := IrOpView.byte0 lo
      let stopsPlain : Bool :=
        tag == 24 ||
        (tag ≥ 29 && MacroKind.ofU8 (IrOpView.byte1 lo) == .pubkeyEqBranch) ||
        fastWinInfoRawCPS ir jCur lo (fun _ _ _ _ _ => true) (fun _ => false)
      if stopsPlain then
        (jCur.toUInt32.toUInt64 <<< 32) ||| slCu.toUInt64
      else
        buildPlainSliceLoopSlow ir ep endPc innerFuel (jCur + rawStrideOf lo) (slCu + (rawMaxCuOf lo).toUInt32)
    else
      (endPc.toUInt64 <<< 32) ||| slCu.toUInt64

private theorem plainSlow_eq (ir : PackedIrProg) (ep : Nat) (endPc : UInt32) : ∀ fuel j cu,
    buildPlainSliceLoop ir ep endPc fuel j cu = buildPlainSliceLoopSlow ir ep endPc fuel j cu
  | 0, _, _ => rfl
  | fuel + 1, j, cu => by
    rw [buildPlainSliceLoop, buildPlainSliceLoopSlow]
    dsimp only
    rw [plainSlow_eq ir ep endPc fuel]

/-- A tag below 24, `lddw` and `nop` aside, neither stops a plain slice nor costs or spans more than one. -/
private theorem plain_step (ir : PackedIrProg) (ep : Nat) (endPc : UInt32) (fuel j : Nat) (cu : UInt32) (hj : j < ep)
    (h : IrOpView.byte0 (rawLoAt ir j) < 24) (h6 : IrOpView.byte0 (rawLoAt ir j) ≠ 6) (h19 : IrOpView.byte0 (rawLoAt ir j) ≠ 19) :
    buildPlainSliceLoop ir ep endPc (fuel + 1) j cu = buildPlainSliceLoop ir ep endPc fuel (j + 1) (cu + 1) := by
  rw [buildPlainSliceLoop, ite_eq_left hj]
  dsimp only
  generalize hg : IrOpView.byte0 (rawLoAt ir j) = t at h h6 h19
  have hn : t.toNat < 24 := UInt8.lt_iff_toNat_lt.mp h
  have ne : ∀ k : UInt8, 24 ≤ k.toNat → (t == k) = false := fun k hk =>
    beq_false_of_ne fun x => by rw [x] at hn; omega
  have h29 : ¬ t ≥ 29 := fun x => by
    have : 29 ≤ t.toNat := UInt8.le_iff_toNat_le.mp x
    omega
  simp only [fastWinInfoRawCPS, rawStrideOf, rawMaxCuOf, hg, ne 24 (by decide), ne 25 (by decide), ne 26 (by decide), ne 27 (by decide),
    ne 28 (by decide), beq_false_of_ne h6, beq_false_of_ne h19, h29, decide_false, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A window operation stops it. -/
private theorem plain_stop (ir : PackedIrProg) (ep : Nat) (endPc : UInt32) (fuel j : Nat) (cu : UInt32) (hj : j < ep)
    (h : IrOpView.byte0 (rawLoAt ir j) = 24 ∨ IrOpView.byte0 (rawLoAt ir j) = 25 ∨ IrOpView.byte0 (rawLoAt ir j) = 26 ∨
      IrOpView.byte0 (rawLoAt ir j) = 27) :
    buildPlainSliceLoop ir ep endPc (fuel + 1) j cu = (j.toUInt32.toUInt64 <<< 32) ||| cu.toUInt64 := by
  rw [buildPlainSliceLoop, ite_eq_left hj]
  dsimp only
  refine ite_eq_left ?_
  rcases h with h | h | h | h <;> simp only [h, fastWinInfoRawCPS] <;> rfl

private theorem plainWords_eq (ir : PackedIrProg) (e : UInt64) (endPc : UInt32) (hn : e.toNat ≤ 2 ^ 32) (hs : 16 * e.toNat ≤ ir.slots.size) :
    ∀ (fuel : Nat) (j : UInt64) (cu : UInt32),
      plainWords ir e (buildPlainSliceLoopSlow ir e.toNat endPc) fuel j cu = buildPlainSliceLoop ir e.toNat endPc fuel j.toNat cu
  | 0, _, _ => (plainSlow_eq ..).symm
  | fuel + 1, j, cu => by
    rw [plainWords]
    by_cases h : j < e
    · have h' := UInt64.lt_iff_toNat_lt.mp h
      rw [ite_eq_left h]
      dsimp only
      rw [rawLoAt_slab h hn hs]
      have e1 : (j + 1).toNat = j.toNat + 1 := step_toNat h hn (by decide)
      have b0 : ∀ lo : UInt64, IrOpView.byte0 lo = lo.toUInt8 := fun _ => rfl
      split
      · rename_i hu
        have hf := (unitTag_facts hu).1
        have h6 : IrOpView.byte0 (rawLoAt ir j.toNat) ≠ 6 := by
          unfold unitTag at hu; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hu; exact hu.2
        have hf' : (IrOpView.byte0 (rawLoAt ir j.toNat)).toNat < 19 := UInt8.lt_iff_toNat_lt.mp hf
        rw [plainWords_eq ir e endPc hn hs fuel, e1, plain_step ir _ endPc fuel _ cu h' (UInt8.lt_iff_toNat_lt.mpr (by show _ < 24; omega)) h6
          (fun x => by rw [x] at hf'; exact absurd hf' (by decide))]
      split
      · rename_i hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        have w1 : 24 ≤ (rawLoAt ir j.toNat).toUInt8.toNat := UInt8.le_iff_toNat_le.mp hw.1
        have w2 : (rawLoAt ir j.toNat).toUInt8.toNat < 28 := UInt8.lt_iff_toNat_lt.mp hw.2
        rw [plain_stop ir _ endPc fuel _ cu h' (by
          simp only [b0, ← UInt8.toNat_inj]
          show _ = 24 ∨ _ = 25 ∨ _ = 26 ∨ _ = 27
          omega)]
        congr 2
        apply UInt64.toNat_inj.mp
        rw [UInt32.toNat_toUInt64]
        exact (Nat.mod_eq_of_lt (by omega)).symm
      split
      · rename_i hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        have w1 : 20 ≤ (rawLoAt ir j.toNat).toUInt8.toNat := UInt8.le_iff_toNat_le.mp hw.1
        rw [plainWords_eq ir e endPc hn hs fuel, e1, plain_step ir _ endPc fuel _ cu h' hw.2
          (fun x => by rw [b0] at x; rw [x] at w1; exact absurd w1 (by decide)) (fun x => by rw [b0] at x; rw [x] at w1; exact absurd w1 (by decide))]
      · exact (plainSlow_eq ..).symm
    · rw [ite_eq_right h]; exact (plainSlow_eq ..).symm

@[inline] private def buildPlainSliceLoopFast (ir : PackedIrProg) (ep : Nat) (endPc : UInt32) (fuel j : Nat) (cu : UInt32) : UInt64 :=
  if ep < 0x80000000 && j < 0x80000000 && 16 * ep ≤ ir.slots.size then
    plainWords ir ep.toUInt64 (buildPlainSliceLoopSlow ir ep endPc) fuel j.toUInt64 cu
  else buildPlainSliceLoopSlow ir ep endPc fuel j cu

@[csimp] private theorem buildPlainSliceLoop_eq_fast : buildPlainSliceLoop = buildPlainSliceLoopFast := by
  funext ir ep endPc fuel j cu
  unfold buildPlainSliceLoopFast
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have e1 : ep.toUInt64.toNat = ep := small_toNat (by omega)
    have := plainWords_eq ir ep.toUInt64 endPc (by omega) (by omega) fuel j.toUInt64 cu
    rw [e1, small_toNat (by omega)] at this
    exact this.symm
  · exact plainSlow_eq ir ep endPc fuel j cu

#trjitt_verify_axioms buildPlainSliceLoop_eq_fast

/-- Finalize one guarded slice from unboxed scalar state and push onto `sls` (`0` tuple boxes). -/
@[inline] def finishGuardedSlicePush (ep : Nat) (endPc : UInt32)
    (jCur : Nat) (slStartPc slCuBefore slCu myDeopt : UInt32)
    (sls : Array MachSlice)
    (g0Ws : UInt8) (g0Wr : Bool) (g0Base : Reg) (g0Min : Int32) (g0Span : UInt32)
    (hasG1 : Bool) (g1Ws : UInt8) (g1Wr : Bool) (g1Base : Reg) (g1Min : Int32) (g1Span : UInt32)
    (clob0 clob1 : Bool) : Array MachSlice :=
  let g0Final : WindowGuardPlan := {
    winSlot := g0Ws, writable := g0Wr, baseReg := g0Base, minOff := g0Min, span := g0Span,
    clobbersHostReg := if g0Ws == 0 then clob0 else clob1, coldDeoptSliceId := myDeopt
  }
  let kind : SliceKind :=
    if hasG1 then
      let g1Final : WindowGuardPlan := {
        winSlot := g1Ws, writable := g1Wr, baseReg := g1Base, minOff := g1Min, span := g1Span,
        clobbersHostReg := if g1Ws == 0 then clob0 else clob1, coldDeoptSliceId := myDeopt
      }
      .guarded2 g0Final g1Final
    else
      .guarded1 g0Final
  let slEndPc : UInt32 := if jCur < ep then jCur.toUInt32 else endPc
  sls.push {
    startPc := slStartPc, endPc := slEndPc,
    cuConsumedBefore := slCuBefore, sliceCu := slCu, kind := kind
  }

/-- A macro is the only case needing the full carry policy here. Specialize
    that policy at the constructor selected by the tag, without boxing a slot. -/
private abbrev stopsMacro (ir : PackedIrProg) (pc : Nat) (lo : UInt64)
    (_ : lo = rawLoAt ir pc) : Bool :=
  IrOpView.byte0 lo ≥ 29 && !carries (ir.getSlot pc)

@[inline] private def stopsMacroFast (ir : PackedIrProg) (pc : Nat) (lo : UInt64)
    (_ : lo = rawLoAt ir pc) : Bool :=
  IrOpView.byte0 lo ≥ 29 &&
    let hi := rawHiAt ir pc
    let r01 := IrOpView.half2 lo
    let r23 := IrOpView.half3 lo
    !(inline (carries (.macroOp (MacroKind.ofU8 (IrOpView.byte1 lo)) (IrOpView.byte2 lo)
      (IrOpView.byte3 lo &&& 0x0F) (IrOpView.byte3 lo >>> 4)
      r01.toUInt8 (r01 >>> 8).toUInt8 r23.toUInt8 (r23 >>> 8).toUInt8
      (IrOpView.word0 hi) (IrOpView.word1 hi))))

@[csimp] private theorem stopsMacro_eq : stopsMacro = stopsMacroFast := by
  funext ir pc lo h
  subst lo
  have pair : ir.getSlotRaw pc = (rawLoAt ir pc, rawHiAt ir pc) := by
    rw [PackedIrProg.getSlotRaw_eq_fast]
    unfold PackedIrProg.getSlotRawFast rawLoAt rawHiAt
    dsimp only
    split <;> rfl
  unfold stopsMacro stopsMacroFast PackedIrProg.getSlot
  rw [pair]
  dsimp only
  by_cases h : IrOpView.byte0 (rawLoAt ir pc) ≥ 29
  · unfold IrOpView.decodeSlot
    split <;> first
      | rfl
      | (rename_i e; rw [e] at h; exact absurd h (by decide))
  · simp only [decide_eq_false h, Bool.false_and]

#trjitt_verify_axioms stopsMacro_eq

/-- Standalone structurally-recursive unboxed-scalar guarded-slice scanner (`0` `MProd`s,
    `0` `PSigma`s, `0` intermediate `WindowGuardPlan` boxes, `0` return tuples). -/
def buildGuardedSliceLoop (ir : PackedIrProg) (ep : Nat) (endPc : UInt32)
    (slStartPc slCuBefore myDeopt : UInt32) (sls : Array MachSlice) :
    Nat → Nat →
    UInt8 → Bool → Reg → Int32 → UInt32 → Bool →
    Bool → UInt8 → Bool → Reg → Int32 → UInt32 → Bool →
    UInt16 → Bool → Bool → UInt32 → Array MachSlice
  | 0, jCur,
    g0Ws, g0Wr, g0Base, g0Min, g0Span, _,
    hasG1, g1Ws, g1Wr, g1Base, g1Min, g1Span, _,
    _, clob0, clob1, slCu =>
    finishGuardedSlicePush ep endPc jCur slStartPc slCuBefore slCu myDeopt sls
      g0Ws g0Wr g0Base g0Min g0Span hasG1 g1Ws g1Wr g1Base g1Min g1Span clob0 clob1
  | innerFuel + 1, jCur,
    g0Ws, g0Wr, g0Base, g0Min, g0Span, g0Explicit,
    hasG1, g1Ws, g1Wr, g1Base, g1Min, g1Span, g1Explicit,
    writtenMask, clob0, clob1, slCu =>
    if jCur < ep then
      let lo := rawLoAt ir jCur
      if rawClosesBeforeSlice lo then
        finishGuardedSlicePush ep endPc jCur slStartPc slCuBefore slCu myDeopt sls
          g0Ws g0Wr g0Base g0Min g0Span hasG1 g1Ws g1Wr g1Base g1Min g1Span clob0 clob1
      else
        let tag := IrOpView.byte0 lo
        let strideJ := rawStrideOf lo
        let opCuJ := (rawMaxCuOf lo).toUInt32
        if tag == 24 then
          let f := IrOpView.byte1 lo
          let ws2' := f &&& 1
          let wr2 := ((f >>> 1) &&& 1) == 1
          let base2 := IrOpView.byte2 lo
          if !hasG1 && ws2' != g0Ws && !machMaskHasReg writtenMask base2 then
            let hi := rawHiAt ir jCur
            let min2 := Int32.ofUInt32 (IrOpView.word0 hi)
            let span2 := IrOpView.word1 hi
            buildGuardedSliceLoop ir ep endPc slStartPc slCuBefore myDeopt sls
              innerFuel (jCur + strideJ)
              g0Ws g0Wr g0Base g0Min g0Span g0Explicit
              true ws2' wr2 base2 min2 span2 true
              writtenMask clob0 clob1 (slCu + opCuJ)
          else
            finishGuardedSlicePush ep endPc jCur slStartPc slCuBefore slCu myDeopt sls
              g0Ws g0Wr g0Base g0Min g0Span hasG1 g1Ws g1Wr g1Base g1Min g1Span clob0 clob1
        else if stopsMacro ir jCur lo rfl then
          finishGuardedSlicePush ep endPc jCur slStartPc slCuBefore slCu myDeopt sls
            g0Ws g0Wr g0Base g0Min g0Span hasG1 g1Ws g1Wr g1Base g1Min g1Span clob0 clob1
        else
          fastWinInfoRawCPS ir jCur lo
            (fun fwWs fwWr fwBase fwMin fwSpan =>
              if fwWs == g0Ws then
                if fwBase == g0Base && fwMin == g0Min &&
                   (!g0Explicit || ((!fwWr || g0Wr) && fwSpan ≤ g0Span)) then
                  let g0Wr' := if !g0Explicit then (g0Wr || fwWr) else g0Wr
                  let g0Span' := if !g0Explicit && fwSpan > g0Span then fwSpan else g0Span
                  let defJ := rawDefMaskOf lo
                  let writtenMask' := writtenMask ||| defJ
                  let clob0' := clob0 || rawClobbersWin0Of lo
                  let clob1' := clob1 || rawClobbersWin1Of lo
                  let slCu' := slCu + opCuJ
                  let nextJ := jCur + strideJ
                  if machMaskHasReg defJ g0Base || (hasG1 && machMaskHasReg defJ g1Base) then
                    finishGuardedSlicePush ep endPc nextJ slStartPc slCuBefore slCu' myDeopt sls
                      g0Ws g0Wr' g0Base g0Min g0Span' hasG1 g1Ws g1Wr g1Base g1Min g1Span clob0' clob1'
                  else
                    buildGuardedSliceLoop ir ep endPc slStartPc slCuBefore myDeopt sls
                      innerFuel nextJ
                      g0Ws g0Wr' g0Base g0Min g0Span' g0Explicit
                      hasG1 g1Ws g1Wr g1Base g1Min g1Span g1Explicit
                      writtenMask' clob0' clob1' slCu'
                else
                  finishGuardedSlicePush ep endPc jCur slStartPc slCuBefore slCu myDeopt sls
                    g0Ws g0Wr g0Base g0Min g0Span hasG1 g1Ws g1Wr g1Base g1Min g1Span clob0 clob1
              else if hasG1 && fwWs == g1Ws then
                if fwBase == g1Base && fwMin == g1Min &&
                   (!g1Explicit || ((!fwWr || g1Wr) && fwSpan ≤ g1Span)) then
                  let g1Wr' := if !g1Explicit then (g1Wr || fwWr) else g1Wr
                  let g1Span' := if !g1Explicit && fwSpan > g1Span then fwSpan else g1Span
                  let defJ := rawDefMaskOf lo
                  let writtenMask' := writtenMask ||| defJ
                  let clob0' := clob0 || rawClobbersWin0Of lo
                  let clob1' := clob1 || rawClobbersWin1Of lo
                  let slCu' := slCu + opCuJ
                  let nextJ := jCur + strideJ
                  if machMaskHasReg defJ g0Base || machMaskHasReg defJ g1Base then
                    finishGuardedSlicePush ep endPc nextJ slStartPc slCuBefore slCu' myDeopt sls
                      g0Ws g0Wr g0Base g0Min g0Span true g1Ws g1Wr' g1Base g1Min g1Span' clob0' clob1'
                  else
                    buildGuardedSliceLoop ir ep endPc slStartPc slCuBefore myDeopt sls
                      innerFuel nextJ
                      g0Ws g0Wr g0Base g0Min g0Span g0Explicit
                      true g1Ws g1Wr' g1Base g1Min g1Span' g1Explicit
                      writtenMask' clob0' clob1' slCu'
                else
                  finishGuardedSlicePush ep endPc jCur slStartPc slCuBefore slCu myDeopt sls
                    g0Ws g0Wr g0Base g0Min g0Span hasG1 g1Ws g1Wr g1Base g1Min g1Span clob0 clob1
              else if !hasG1 && fwWs != g0Ws && !machMaskHasReg writtenMask fwBase then
                let defJ := rawDefMaskOf lo
                let writtenMask' := writtenMask ||| defJ
                let clob0' := clob0 || rawClobbersWin0Of lo
                let clob1' := clob1 || rawClobbersWin1Of lo
                let slCu' := slCu + opCuJ
                let nextJ := jCur + strideJ
                if machMaskHasReg defJ g0Base || machMaskHasReg defJ fwBase then
                  finishGuardedSlicePush ep endPc nextJ slStartPc slCuBefore slCu' myDeopt sls
                    g0Ws g0Wr g0Base g0Min g0Span true fwWs fwWr fwBase fwMin fwSpan clob0' clob1'
                else
                  buildGuardedSliceLoop ir ep endPc slStartPc slCuBefore myDeopt sls
                    innerFuel nextJ
                    g0Ws g0Wr g0Base g0Min g0Span g0Explicit
                    true fwWs fwWr fwBase fwMin fwSpan false
                    writtenMask' clob0' clob1' slCu'
              else
                finishGuardedSlicePush ep endPc jCur slStartPc slCuBefore slCu myDeopt sls
                  g0Ws g0Wr g0Base g0Min g0Span hasG1 g1Ws g1Wr g1Base g1Min g1Span clob0 clob1)
            (fun _ =>
              let defJ := rawDefMaskOf lo
              -- A raw store (`.stx`, `.stImm`) may ask the host to privatize an account, which
              -- moves its buffer. A window resolved before it can point into the old buffer.
              -- `r10` is the frame of the unchecked frame accesses.
              if tag == 8 || tag == 9 || machMaskHasReg defJ 10 ||
                  machMaskHasReg defJ g0Base || (hasG1 && machMaskHasReg defJ g1Base) then
                finishGuardedSlicePush ep endPc jCur slStartPc slCuBefore slCu myDeopt sls
                  g0Ws g0Wr g0Base g0Min g0Span hasG1 g1Ws g1Wr g1Base g1Min g1Span clob0 clob1
              else
                let writtenMask' := writtenMask ||| defJ
                let clob0' := clob0 || rawClobbersWin0Of lo
                let clob1' := clob1 || rawClobbersWin1Of lo
                buildGuardedSliceLoop ir ep endPc slStartPc slCuBefore myDeopt sls
                  innerFuel (jCur + strideJ)
                  g0Ws g0Wr g0Base g0Min g0Span g0Explicit
                  hasG1 g1Ws g1Wr g1Base g1Min g1Span g1Explicit
                  writtenMask' clob0' clob1' (slCu + opCuJ))
    else
      finishGuardedSlicePush ep endPc jCur slStartPc slCuBefore slCu myDeopt sls
        g0Ws g0Wr g0Base g0Min g0Span hasG1 g1Ws g1Wr g1Base g1Min g1Span clob0 clob1

/-- Standalone structurally-recursive outer slice loop over `[cur, ep)` (`0` `collectSliceOps` arrays, `0` `MProd`s). -/
def buildSlicesOuterLoop (ir : PackedIrProg) (ep : Nat) (endPc : UInt32) :
    Nat → Nat → UInt32 → Array MachSlice → UInt32 → Array MachSlice × UInt32
  | 0, _, _, sls, deoptId => (sls, deoptId)
  | rem + 1, cur, slCuBefore, sls, deoptId =>
    if cur < ep then
      let slStartPc := cur.toUInt32
      let lo0 := rawLoAt ir cur
      let tag0 := IrOpView.byte0 lo0
      let stride0 := rawStrideOf lo0
      let opCu0 := (rawMaxCuOf lo0).toUInt32
      let cur1 := cur + stride0
      match pubkeySliceRaw? ir cur deoptId lo0 with
      | some kind =>
        let stop := if cur1 < ep then cur1.toUInt32 else endPc
        let sls' := sls.push ⟨slStartPc, stop, slCuBefore, opCu0, kind⟩
        buildSlicesOuterLoop ir ep endPc rem cur1 (slCuBefore + opCu0) sls' (deoptId + 1)
      | none =>
        if tag0 == 24 then
          let f := IrOpView.byte1 lo0
          let g0Ws := f &&& 1
          let g0Wr := ((f >>> 1) &&& 1) == 1
          let g0Base := IrOpView.byte2 lo0
          let hi0 := rawHiAt ir cur
          let g0Min := Int32.ofUInt32 (IrOpView.word0 hi0)
          let g0Span := IrOpView.word1 hi0
          let writtenMask := rawDefMaskOf lo0
          let clob0 := rawClobbersWin0Of lo0
          let clob1 := rawClobbersWin1Of lo0
          let myDeopt := deoptId
          let nextDeoptId := deoptId + 1
          let sls' :=
            if machMaskHasReg writtenMask g0Base then
              finishGuardedSlicePush ep endPc cur1 slStartPc slCuBefore opCu0 myDeopt sls
                g0Ws g0Wr g0Base g0Min g0Span false 0 false 0 0 0 clob0 clob1
            else
              buildGuardedSliceLoop ir ep endPc slStartPc slCuBefore myDeopt sls
                (ep - cur1) cur1
                g0Ws g0Wr g0Base g0Min g0Span true
                false 0 false 0 0 0 false
                writtenMask clob0 clob1 opCu0
          let last := sls'[sls'.size - 1]!
          buildSlicesOuterLoop ir ep endPc rem last.endPc.toNat (slCuBefore + last.sliceCu) sls' nextDeoptId
        else
          fastWinInfoRawCPS ir cur lo0
            (fun fwWs0 fwWr0 fwBase0 fwMin0 fwSpan0 =>
              let writtenMask := rawDefMaskOf lo0
              let clob0 := rawClobbersWin0Of lo0
              let clob1 := rawClobbersWin1Of lo0
              let myDeopt := deoptId
              let nextDeoptId := deoptId + 1
              let sls' :=
                if machMaskHasReg writtenMask fwBase0 then
                  finishGuardedSlicePush ep endPc cur1 slStartPc slCuBefore opCu0 myDeopt sls
                    fwWs0 fwWr0 fwBase0 fwMin0 fwSpan0 false 0 false 0 0 0 clob0 clob1
                else
                  buildGuardedSliceLoop ir ep endPc slStartPc slCuBefore myDeopt sls
                    (ep - cur1) cur1
                    fwWs0 fwWr0 fwBase0 fwMin0 fwSpan0 false
                    false 0 false 0 0 0 false
                    writtenMask clob0 clob1 opCu0
              let last := sls'[sls'.size - 1]!
              buildSlicesOuterLoop ir ep endPc rem last.endPc.toNat (slCuBefore + last.sliceCu) sls' nextDeoptId)
            (fun _ =>
              let pk := buildPlainSliceLoop ir ep endPc (ep - cur1) cur1 opCu0
              let slEndPc : UInt32 := (pk >>> 32).toUInt32
              let slCu : UInt32 := pk.toUInt32
              let sls' := sls.push {
                startPc := slStartPc, endPc := slEndPc,
                cuConsumedBefore := slCuBefore, sliceCu := slCu, kind := .plain
              }
              buildSlicesOuterLoop ir ep endPc rem slEndPc.toNat (slCuBefore + slCu) sls' deoptId)
    else
      (sls, deoptId)

/-- Partition one basic block `[startPc, endPc)` into 1-branch guarded/plain `MachSlice`s,
    collecting `FaultDesc`s and `ColdOocBlockDesc`s (`0` `collectSliceOps` arrays, `0` `MProd`s). -/
def buildOneMachBlock (ir : PackedIrProg) (cfg : CfgSummary)
    (cfgIdx : Nat) (bid : UInt32) (startPc endPc : UInt32)
    (oocs : Array ColdOocBlockDesc) (faults : Array FaultDesc) (nextDeopt : UInt32) :
    MachBlock × Array ColdOocBlockDesc × Array FaultDesc × UInt32 :=
  let sp := startPc.toNat
  let ep := endPc.toNat
  let span := ep - sp
  let blockMaxCu := sumBlockMaxCuLoop ir span sp ep 0
  let liveIn : UInt16 :=
    let off := 2 * cfgIdx
    if off + 2 ≤ cfg.liveIn.size then readU16LE cfg.liveIn off else 0x07FF
  let liveOut : UInt16 :=
    let off := 2 * cfgIdx
    if off + 2 ≤ cfg.liveOut.size then readU16LE cfg.liveOut off else 0x07FF
  let faults' := collectBlockFaultsLoop ir span sp ep blockMaxCu 0 faults
  let (slices, nextDeopt') := buildSlicesOuterLoop ir ep endPc span sp 0 #[] nextDeopt
  let blk : MachBlock := {
    blockId := bid
    startPc := startPc
    endPc := endPc
    blockMaxCu := blockMaxCu.toUInt32
    liveIn := liveIn
    liveOut := liveOut
    slices := slices
  }
  let oocs' :=
    if blockMaxCu > 0 then
      oocs.push { blockId := bid, startPc := startPc, endPc := endPc, blockMaxCu := blockMaxCu.toUInt32 }
    else oocs
  (blk, oocs', faults', nextDeopt')

private theorem buildOneMachBlock_bounds (ir : PackedIrProg) (cfg : CfgSummary)
    (cfgIdx : Nat) (bid startPc endPc : UInt32)
    (oocs : Array ColdOocBlockDesc) (faults : Array FaultDesc) (nextDeopt : UInt32) :
    (buildOneMachBlock ir cfg cfgIdx bid startPc endPc oocs faults nextDeopt).1.startPc = startPc ∧
    (buildOneMachBlock ir cfg cfgIdx bid startPc endPc oocs faults nextDeopt).1.endPc = endPc :=
  ⟨rfl, rfl⟩

/-- Structurally-recursive loop over `cfg`'s basic blocks enforcing `MachPlanWf.blocks_cov`
    directly by construction (zero `CfgWf` precondition needed!). -/
def buildMachBlocksLoop (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet) :
    Nat → Nat → Array MachBlock → Array ColdOocBlockDesc → Array FaultDesc → UInt32 →
    Array MachBlock × Array ColdOocBlockDesc × Array FaultDesc × UInt32
  | 0, _, blks, oocs, faults, nextDeopt => (blks, oocs, faults, nextDeopt)
  | rem + 1, i, blks, oocs, faults, nextDeopt =>
    if i < cfg.blockStart.size && i < cfg.blockEnd.size then
      let s := cfg.blockStart[i]!
      let e := cfg.blockEnd[i]!
      if s.toNat < e.toNat && e.toNat ≤ ir.numSlots && ir.isLeader s.toNat && Reach.keep live s.toNat then
        let bid := blks.size.toUInt32
        let (blk, oocs', faults', nextDeopt') :=
          buildOneMachBlock ir cfg i bid s e oocs faults nextDeopt
        buildMachBlocksLoop ir cfg live rem (i + 1) (blks.push blk) oocs' faults' nextDeopt'
      else
        buildMachBlocksLoop ir cfg live rem (i + 1) blks oocs faults nextDeopt
    else
      (blks, oocs, faults, nextDeopt)

private theorem buildMachBlocksLoop_cov (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet) :
    ∀ rem i blks oocs faults nextDeopt,
      (∀ b ∈ blks.toList,
        b.startPc.toNat < b.endPc.toNat ∧ b.endPc.toNat ≤ ir.numSlots ∧ ir.isLeader b.startPc.toNat = true) →
      ∀ b ∈ (buildMachBlocksLoop ir cfg live rem i blks oocs faults nextDeopt).1.toList,
        b.startPc.toNat < b.endPc.toNat ∧ b.endPc.toNat ≤ ir.numSlots ∧ ir.isLeader b.startPc.toNat = true
  | 0, _, blks, _, _, _, hblks => hblks
  | rem + 1, i, blks, oocs, faults, nextDeopt, hblks => by
    unfold buildMachBlocksLoop
    split
    · dsimp only
      split
      · rename_i hcov
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcov
        obtain ⟨⟨⟨hlt, hle⟩, hlead⟩, _⟩ := hcov
        apply buildMachBlocksLoop_cov ir cfg live rem (i + 1)
        intro b hb
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hb
        rcases hb with hmem | rfl
        · exact hblks b hmem
        · exact ⟨hlt, hle, hlead⟩
      · exact buildMachBlocksLoop_cov ir cfg live rem (i + 1) blks oocs faults nextDeopt hblks
    · exact hblks

private theorem buildMachBlocksLoop_keeps (ir : PackedIrProg) (cfg : CfgSummary)
    (live : Option BitSet) (pc : Nat) (hkeep : Reach.keep live pc = true)
    (hlead : ir.isLeader pc = true) (k : Nat)
    (hs : cfg.blockStart[k]!.toNat = pc) (he : pc < cfg.blockEnd[k]!.toNat)
    (hb : cfg.blockEnd[k]!.toNat ≤ ir.numSlots)
    (hk : k < min cfg.blockStart.size cfg.blockEnd.size) :
    ∀ (rem i : Nat) (blks : Array MachBlock) oocs faults nextDeopt, k < i + rem →
      (i ≤ k ∨ ∃ b ∈ blks.toList, b.startPc.toNat = pc) →
      ∃ b ∈ (buildMachBlocksLoop ir cfg live rem i blks oocs faults nextDeopt).1.toList,
        b.startPc.toNat = pc := by
  intro rem
  induction rem with
  | zero =>
    intro i blks oocs faults nextDeopt h hi
    exact hi.resolve_left (by omega)
  | succ rem ih =>
    intro i blks oocs faults nextDeopt h hi
    unfold buildMachBlocksLoop
    split
    · dsimp only
      split
      · apply ih _ _ _ _ _ (by omega)
        rcases hi with hi | ⟨b, hmem, hpc⟩
        · by_cases hi' : i = k
          · subst i
            right
            rw [Array.toList_push]
            exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hs⟩
          · exact Or.inl (by omega)
        · exact Or.inr ⟨b, by simp [hmem], hpc⟩
      · apply ih _ _ _ _ _ (by omega)
        rcases hi with hi | hmem
        · left
          by_cases hieq : i = k
          · subst i
            rename_i hf
            simp [hs, he, hb, hlead, hkeep] at hf
          · omega
        · exact Or.inr hmem
    · rename_i hf
      refine hi.resolve_left (fun hle => hf ?_)
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have hi := Nat.lt_of_le_of_lt hle hk
      exact ⟨Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _),
        Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)⟩

private def emptySlot (ir : PackedIrProg) (pc : Nat) := ir.getSlot pc == .empty

/-- Read just the opcode. Projecting a raw slot pair across the bounds
    check otherwise boxes the low UInt64 on every iteration. -/
def machSlotTag (ir : PackedIrProg) (pc : Nat) := IrOpView.byte0 (ir.getSlotRaw pc).1

@[inline] private def machSlotTagFast (ir : PackedIrProg) (pc : Nat) : UInt8 :=
  let pos := 16 * pc
  if pos + 16 ≤ ir.slots.size then (FastByteSlab.baReadU64LE ir.slots pos).toUInt8 else 0

@[csimp] private theorem machSlotTag_eq : machSlotTag = machSlotTagFast := by
  funext ir pc
  unfold machSlotTag machSlotTagFast
  rw [PackedIrProg.getSlotRaw_eq_fast]
  unfold PackedIrProg.getSlotRawFast
  dsimp only
  split <;> rfl

@[inline] private def emptyTag (ir : PackedIrProg) (pc : Nat) :=
  machSlotTag ir pc == 0

@[csimp] private theorem emptySlot_eq_tag : @emptySlot = @emptyTag := by
  funext ir pc
  unfold emptySlot emptyTag machSlotTag PackedIrProg.getSlot IrOpView.decodeSlot
  cases ir.getSlotRaw pc with
  | mk lo hi =>
    dsimp only
    generalize IrOpView.byte0 lo = tag
    split
    all_goals try rfl
    have h : tag ≠ 0 := by assumption
    exact (beq_eq_false_iff_ne.mpr h).symm

#trjitt_verify_axioms spanGuard_covers
#trjitt_verify_axioms pubkeySlice?
#trjitt_verify_axioms linearDeoptEnd
#trjitt_verify_axioms emptySlot_eq_tag

private def seedCallxLeadersLoop (ir : PackedIrProg) (n : Nat) (blocks : Array MachBlock) :
    Nat → Nat → Array CallxEntryKind → Array CallxEntryKind
  | 0, _, tbl => tbl
  | rem + 1, bi, tbl =>
    let sp := blocks[bi]!.startPc.toNat
    let tbl' :=
      if sp < n && ir.isLeader sp && !emptySlot ir sp then
        let bid := bi.toUInt32
        tbl.set! sp (if bid == 0xFFFFFFFF then .invalidTarget else .directLeader bid)
      else tbl
    seedCallxLeadersLoop ir n blocks rem (bi + 1) tbl'

private def fillCallxInteriorLoop (ir : PackedIrProg) :
    Nat → Nat → Array CallxEntryKind → Array CallxEntryKind
  | 0, _, tbl => tbl
  | pc + 1, nextLead, tbl =>
    if ir.isLeader pc then
      fillCallxInteriorLoop ir pc pc tbl
    else if !emptySlot ir pc then
      fillCallxInteriorLoop ir pc nextLead (tbl.set! pc (.coldMidBlock pc.toUInt32 nextLead.toUInt32))
    else
      fillCallxInteriorLoop ir pc nextLead tbl

/-- Build the `.pc_table` `callxTable` mapping every slot `0 .. ir.numSlots - 1` to:
    - `.invalidTarget` on `lddw` 2nd slots (`.empty`),
    - `.directLeader blockId` on block leaders,
    - `.coldMidBlock pc nextLeaderPc` on interior valid slots. -/
private def buildCallxTable (ir : PackedIrProg) (blocks : Array MachBlock) :
    Array CallxEntryKind :=
  let n := ir.numSlots
  if n == 0 then #[]
  else
    let tbl0 := Array.replicate n CallxEntryKind.invalidTarget
    let tbl1 := seedCallxLeadersLoop ir n blocks blocks.size 0 tbl0
    fillCallxInteriorLoop ir n n tbl1

/-- The planner only needs bounds, so omit the per-slot block-ID slab. -/
def directBoundsLoop (hot : PackedIrProg) :
    Nat → Nat → Array UInt32 → Array UInt32 → Array UInt32 × Array UInt32
  | 0, _, starts, ends => (starts, ends)
  | n+1, pc, starts, ends =>
    if hot.isLeader pc then
      let ends := if starts.size > 0 then ends.set! (starts.size - 1) pc.toUInt32 else ends
      directBoundsLoop hot n (pc+1) (starts.push pc.toUInt32) (ends.push hot.numSlots.toUInt32)
    else directBoundsLoop hot n (pc+1) starts ends

/-- `BitSet.test` on a machine word. -/
@[inline] private def bitAt (b : ByteArray) (c : UInt64) : Bool :=
  let k := (c >>> 3).toNat
  if k < b.size then ((b.get! k >>> (c.toUInt8 &&& 7)) &&& 1) == 1 else false

private theorem bitAt_eq (bs : BitSet) (c : UInt64) : bitAt bs.bytes c = bs.test c.toNat := by
  have h1 : (c >>> 3).toNat = c.toNat / 8 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have h2 : c.toUInt8 &&& 7 = (c.toNat % 8).toUInt8 := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_and, UInt64.toNat_toUInt8, show (7 : UInt8).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    show _ = c.toNat % 8 % 256
    omega
  unfold bitAt BitSet.test
  simp only [h1, h2]

private def directBoundsWords (leaders : ByteArray) (total : UInt32) :
    Nat → UInt64 → Array UInt32 → Array UInt32 → Array UInt32 × Array UInt32
  | 0, _, starts, ends => (starts, ends)
  | n+1, c, starts, ends =>
    if bitAt leaders c then
      let ends := if starts.size > 0 then ends.set! (starts.size - 1) c.toUInt32 else ends
      directBoundsWords leaders total n (c+1) (starts.push c.toUInt32) (ends.push total)
    else directBoundsWords leaders total n (c+1) starts ends

private theorem directBoundsWords_eq (hot : PackedIrProg) : ∀ (n : Nat) (c : UInt64) (starts ends : Array UInt32), c.toNat + n < 2 ^ 64 →
    directBoundsWords hot.leaders.bytes hot.numSlots.toUInt32 n c starts ends = directBoundsLoop hot n c.toNat starts ends
  | 0, _, _, _, _ => rfl
  | n+1, c, starts, ends, h => by
    have e1 : (c + 1).toNat = c.toNat + 1 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show c.toNat + 1 < _; omega)
    have e2 : c.toUInt32 = c.toNat.toUInt32 := by
      apply UInt32.toNat_inj.mp; rw [UInt64.toNat_toUInt32]; rfl
    rw [directBoundsWords, directBoundsLoop, bitAt_eq]
    unfold PackedIrProg.isLeader
    split
    · dsimp only; rw [directBoundsWords_eq hot n _ _ _ (by omega), e1, e2]
    · rw [directBoundsWords_eq hot n _ _ _ (by omega), e1]

private def directBoundsLoopSlow (hot : PackedIrProg) :
    Nat → Nat → Array UInt32 → Array UInt32 → Array UInt32 × Array UInt32
  | 0, _, starts, ends => (starts, ends)
  | n+1, pc, starts, ends =>
    if hot.isLeader pc then
      let ends := if starts.size > 0 then ends.set! (starts.size - 1) pc.toUInt32 else ends
      directBoundsLoopSlow hot n (pc+1) (starts.push pc.toUInt32) (ends.push hot.numSlots.toUInt32)
    else directBoundsLoopSlow hot n (pc+1) starts ends

private theorem directBoundsSlow_eq (hot : PackedIrProg) : ∀ n pc starts ends,
    directBoundsLoop hot n pc starts ends = directBoundsLoopSlow hot n pc starts ends
  | 0, _, _, _ => rfl
  | n+1, pc, starts, ends => by
    rw [directBoundsLoop, directBoundsLoopSlow]
    dsimp only
    rw [directBoundsSlow_eq hot n, directBoundsSlow_eq hot n]

private def directBoundsLoopFast (hot : PackedIrProg) (n pc : Nat) (starts ends : Array UInt32) : Array UInt32 × Array UInt32 :=
  if n < 0x80000000 && pc == 0 then directBoundsWords hot.leaders.bytes hot.numSlots.toUInt32 n 0 starts ends
  else directBoundsLoopSlow hot n pc starts ends

@[csimp] private theorem directBoundsLoop_eq_fast : directBoundsLoop = directBoundsLoopFast := by
  funext hot n pc starts ends
  unfold directBoundsLoopFast
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rw [directBoundsWords_eq hot n 0 _ _ (by show 0 + n < _; omega), h.2]; rfl
  · exact directBoundsSlow_eq hot n pc starts ends

#trjitt_verify_axioms directBoundsLoop_eq_fast

/-- Repartition the hot stream separately from raw indirect rejoin points.
    Do not index incoming liveness by block ID after the partition changes.
    `cfg.rpoOrder` holds the start slots of the blocks that shall come first, for a planner's summary: a hint, from a profile or empty.
    Whatever it holds, the blocks are the same (`BlockOrder.arrange_spec`). -/
def directBounds (hot : PackedIrProg) (cfg : CfgSummary) : CfgSummary :=
  let (starts, ends) := directBoundsLoop hot hot.numSlots 0 #[] #[]
  let (starts, ends) := BlockOrder.arrange cfg.rpoOrder starts ends
  { cfg with blockStart := starts, blockEnd := ends, numBlocks := starts.size,
             liveIn := ByteArray.empty, liveOut := ByteArray.empty }

private def findEntryBlockLoop (blocks : Array MachBlock) (entryPc : Nat) : Nat → Nat → UInt32
  | 0, _ => blocks.size.toUInt32
  | rem + 1, bi =>
    if blocks[bi]!.startPc.toNat == entryPc then bi.toUInt32
    else findEntryBlockLoop blocks entryPc rem (bi + 1)

/-- Finish serial planning with the partition already used to count candidates.
    The reachability mask and indirect targets still refer to the original IR. -/
def buildMachPlanWith (ir : PackedIrProg) (cfg : CfgSummary)
    (hot : PackedIrProg) (bounds : CfgSummary) : MachPlan :=
  let nCand := min bounds.blockStart.size bounds.blockEnd.size
  let (blocks, coldOocDescs, faultDescs, _) :=
    buildMachBlocksLoop hot bounds (Reach.mask ir cfg) nCand 0 #[] #[] #[] 0
  let entryBlockId : UInt32 := findEntryBlockLoop blocks ir.entryPc blocks.size 0
  let callxTable := if cfg.hasCallReg then buildCallxTable ir blocks else #[]
  { version          := ir.version
    cfg              := ir.cfg
    entryPc          := ir.entryPc.toUInt32
    entryBlockId     := entryBlockId
    numSlots         := ir.numSlots.toUInt32
    hasInternalCalls := cfg.hasInternalCalls
    hasSyscalls      := cfg.hasSyscalls
    hasCallReg       := cfg.hasCallReg
    blocks           := blocks
    coldOocDescs     := coldOocDescs
    faultDescs       := faultDescs
    callxTable       := callxTable }

/-- **Build Target-Independent `MachPlan` (`buildMachPlan`):**
    Lowers `(ir, cfg)` into 1-branch guarded/plain `MachSlice`s, `blockMaxCu` + `ColdOocBlockDesc`s,
    compact `FaultDesc`s, and `.pc_table` `callxTable` consumed identically by `X64Target` and `Arm64Target`. -/
def buildMachPlan (ir : PackedIrProg) (cfg : CfgSummary) : MachPlan :=
  let hot := Reach.directView ir
  let bounds := directBounds hot cfg
  buildMachPlanWith ir cfg hot bounds

theorem buildMachPlanWith_eq (ir : PackedIrProg) (cfg : CfgSummary) :
    buildMachPlanWith ir cfg (Reach.directView ir) (directBounds (Reach.directView ir) cfg) =
      buildMachPlan ir cfg := rfl

#trjitt_verify_axioms buildMachPlanWith_eq

/-- Every well-bounded candidate leader selected by the reachability mask
    has an actual emitted block. IDs are allocated only after selection. -/
theorem buildMachPlan_keeps (ir : PackedIrProg) (cfg : CfgSummary) (pc : Nat)
    (hkeep : Reach.keep (Reach.mask ir cfg) pc = true) (hlead : (Reach.directView ir).isLeader pc = true)
    (k : Nat) (hk : k < min (directBounds (Reach.directView ir) cfg).blockStart.size (directBounds (Reach.directView ir) cfg).blockEnd.size)
    (hs : (directBounds (Reach.directView ir) cfg).blockStart[k]!.toNat = pc) (he : pc < (directBounds (Reach.directView ir) cfg).blockEnd[k]!.toNat)
    (hb : (directBounds (Reach.directView ir) cfg).blockEnd[k]!.toNat ≤ ir.numSlots) :
    ∃ b ∈ (buildMachPlan ir cfg).blocks.toList, b.startPc.toNat = pc :=
  buildMachBlocksLoop_keeps (Reach.directView ir) (directBounds (Reach.directView ir) cfg) _ pc hkeep hlead k hs he hb hk
    (min (directBounds (Reach.directView ir) cfg).blockStart.size (directBounds (Reach.directView ir) cfg).blockEnd.size) 0 #[] #[] #[] 0
    (by omega) (Or.inl (Nat.zero_le _))

#trjitt_verify_axioms buildMachPlan_keeps

set_option maxRecDepth 4096 in
/-- A single EXIT gives the serial fallback a real candidate and a retained entry block. -/
theorem buildMachPlanWith_nonempty :
    ∃ (ir : PackedIrProg) (cfg : CfgSummary),
      let hot := Reach.directView ir
      let bounds := directBounds hot cfg
      min bounds.blockStart.size bounds.blockEnd.size < 128 ∧
        (buildMachPlanWith ir cfg hot bounds).blocks.size = 1 := by
  refine ⟨⟨.v0, {}, 0, 1,
    ⟨#[18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨1, ⟨#[1]⟩⟩, ⟨#[0x95, 0, 0, 0, 0, 0, 0, 0]⟩⟩, default, ?_⟩
  decide +kernel

#trjitt_verify_axioms buildMachPlanWith_nonempty

theorem buildMachPlan_no_callx (ir : PackedIrProg) (cfg : CfgSummary)
    (h : cfg.hasCallReg = false) : (buildMachPlan ir cfg).callxTable = #[] := by
  simp [buildMachPlan, buildMachPlanWith, h]

#trjitt_verify_axioms buildMachPlan_no_callx

/-- **Universal Structural Coherence (`buildMachPlan_wf`):**
    Holds for ANY `cfg : CfgSummary` with zero `CfgWf` precondition whenever `ir.numSlots < 2^32`. -/
theorem buildMachPlan_wf (ir : PackedIrProg) (cfg : CfgSummary)
    (hwf : PackedIrWf ir) (hsize : ir.numSlots < 2 ^ 32) :
    MachPlanWf ir (buildMachPlan ir cfg) :=
  { version_eq  := rfl
    cfg_eq      := rfl
    entryPc_eq  := by
      have hentLt : ir.entryPc < 2 ^ 32 := Nat.lt_trans hwf.entryLt hsize
      simp [buildMachPlan, buildMachPlanWith, Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hentLt]
    numSlots_eq := by
      simp [buildMachPlan, buildMachPlanWith, Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hsize]
    blocks_cov  :=
      let hot := Reach.directView ir
      let bounds := directBounds hot cfg
      buildMachBlocksLoop_cov hot bounds (Reach.mask ir cfg)
        (min bounds.blockStart.size bounds.blockEnd.size) 0 #[] #[] #[] 0
        (fun _ h => by simp at h) }

/-! ## Parallel `buildMachPlanWithWorkers` & Exact Serial Equivalence (`buildMachPlanWithWorkers_eq`) -/

@[inline] def shiftGuardDeopt (d : UInt32) (g : WindowGuardPlan) : WindowGuardPlan :=
  { g with coldDeoptSliceId := d + g.coldDeoptSliceId }

@[inline] def shiftSliceKindDeopt (d : UInt32) : SliceKind → SliceKind
  | .plain => .plain
  | .guarded1 g0 => .guarded1 (shiftGuardDeopt d g0)
  | .guarded2 g0 g1 => .guarded2 (shiftGuardDeopt d g0) (shiftGuardDeopt d g1)

@[inline] def shiftMachSliceDeopt (d : UInt32) (s : MachSlice) : MachSlice :=
  { s with kind := shiftSliceKindDeopt d s.kind }

@[inline] def shiftMachBlock (bidBase deoptBase : UInt32) (b : MachBlock) : MachBlock :=
  { b with blockId := bidBase + b.blockId
           slices := if deoptBase == 0 then b.slices else b.slices.map (shiftMachSliceDeopt deoptBase) }

@[inline] def shiftColdOoc (bidBase : UInt32) (o : ColdOocBlockDesc) : ColdOocBlockDesc :=
  { o with blockId := bidBase + o.blockId }

private abbrev MachBlocksChunk :=
  Array MachBlock × Array ColdOocBlockDesc × Array FaultDesc × UInt32

@[inline] private def mergeMachBlocksChunk (acc chunk : MachBlocksChunk) : MachBlocksChunk :=
  let (blksAcc, oocsAcc, faultsAcc, deoptAcc) := acc
  let (bL, oL, fL, dL) := chunk
  if blksAcc.isEmpty && oocsAcc.isEmpty && faultsAcc.isEmpty && deoptAcc == 0 then
    chunk
  else
    let bidBase := blksAcc.size.toUInt32
    let bShifted := if bidBase == 0 && deoptAcc == 0 then bL else bL.map (shiftMachBlock bidBase deoptAcc)
    let oShifted := if bidBase == 0 then oL else oL.map (shiftColdOoc bidBase)
    (blksAcc ++ bShifted, oocsAcc ++ oShifted, faultsAcc ++ fL, deoptAcc + dL)

/-- **Parallel Target-Independent `MachPlan` Builder (`buildMachPlanWithWorkers`):**
    Partitions `[0, nCand)` across `workers` ranges via `ParallelEmit.orderedMap` when
    `workers > 1 ∧ nCand ≥ 128`, reusing the partition in the serial fallback,
    and producing the exact same `MachPlan` value (`buildMachPlanWithWorkers_eq`). -/
def buildMachPlanWithWorkers (workers : Nat) (ir : PackedIrProg) (cfg : CfgSummary) : MachPlan :=
  if workers ≤ 1 then buildMachPlan ir cfg else
  let hot := Reach.directView ir
  let bounds := directBounds hot cfg
  let nCand := min bounds.blockStart.size bounds.blockEnd.size
  if nCand < 128 then
    buildMachPlanWith ir cfg hot bounds
  else
    let live := Reach.mask ir cfg
    let width := max 64 ((nCand + workers - 1) / workers)
    let chunks := ParallelEmit.orderedMap
      (fun (r : ParallelEmit.Span) =>
        buildMachBlocksLoop hot bounds live (r.hi - r.lo) r.lo #[] #[] #[] 0)
      (ParallelEmit.spans (fun x => x) width 0 nCand)
    let (blocks, coldOocDescs, faultDescs, _) :=
      chunks.foldl mergeMachBlocksChunk (#[], #[], #[], 0)
    let entryBlockId : UInt32 := findEntryBlockLoop blocks ir.entryPc blocks.size 0
    let callxTable := if cfg.hasCallReg then buildCallxTable ir blocks else #[]
    { version          := ir.version
      cfg              := ir.cfg
      entryPc          := ir.entryPc.toUInt32
      entryBlockId     := entryBlockId
      numSlots         := ir.numSlots.toUInt32
      hasInternalCalls := cfg.hasInternalCalls
      hasSyscalls      := cfg.hasSyscalls
      hasCallReg       := cfg.hasCallReg
      blocks           := blocks
      coldOocDescs     := coldOocDescs
      faultDescs       := faultDescs
      callxTable       := callxTable }

private theorem u32_zero_add_mp (x : UInt32) : (0 : UInt32) + x = x :=
  UInt32.eq_of_toBitVec_eq (BitVec.zero_add x.toBitVec)

private theorem u32_add_zero_mp (x : UInt32) : x + (0 : UInt32) = x :=
  UInt32.eq_of_toBitVec_eq (BitVec.add_zero x.toBitVec)

private theorem u32_add_assoc_mp (a b c : UInt32) : (a + b) + c = a + (b + c) :=
  UInt32.eq_of_toBitVec_eq (BitVec.add_assoc a.toBitVec b.toBitVec c.toBitVec)

private theorem nat_add_toUInt32_mp (a b : Nat) : (a + b).toUInt32 = a.toUInt32 + b.toUInt32 :=
  UInt32.eq_of_toBitVec_eq (BitVec.ofNat_add a b)

private theorem shiftMachSliceDeopt_zero : shiftMachSliceDeopt 0 = id := by
  funext s
  cases s with
  | mk sp ep cb sc kind =>
    cases kind with
    | plain => rfl
    | guarded1 g0 =>
      cases g0; simp [shiftMachSliceDeopt, shiftSliceKindDeopt, shiftGuardDeopt, u32_zero_add_mp]
    | guarded2 g0 g1 =>
      cases g0; cases g1
      simp [shiftMachSliceDeopt, shiftSliceKindDeopt, shiftGuardDeopt, u32_zero_add_mp]

private theorem shiftMachBlock_eq_raw (bidBase deoptBase : UInt32) (b : MachBlock) :
    shiftMachBlock bidBase deoptBase b =
      { b with blockId := bidBase + b.blockId
               slices := b.slices.map (shiftMachSliceDeopt deoptBase) } := by
  unfold shiftMachBlock
  split
  · rename_i h0
    have hd : deoptBase = 0 := beq_iff_eq.mp h0
    subst hd
    simp [shiftMachSliceDeopt_zero]
  · rfl

private theorem shiftMachBlock_zero_zero : shiftMachBlock 0 0 = id := by
  funext b
  rw [shiftMachBlock_eq_raw, shiftMachSliceDeopt_zero]
  cases b
  simp [u32_zero_add_mp]

private theorem shiftColdOoc_zero : shiftColdOoc 0 = id := by
  funext o
  cases o
  simp [shiftColdOoc, u32_zero_add_mp]

private theorem array_append_push_mp {α : Type} (a b : Array α) (x : α) :
    (a ++ b).push x = a ++ b.push x := by
  apply Array.ext'
  simp [Array.toList_append, Array.toList_push]

private theorem appendOpFaultDescsRaw_append (ir : PackedIrProg) (pfx faults : Array FaultDesc)
    (pc blockMaxCu cuUsed : Nat) (lo : UInt64) :
    appendOpFaultDescsRaw ir (pfx ++ faults) pc blockMaxCu cuUsed lo =
      pfx ++ appendOpFaultDescsRaw ir faults pc blockMaxCu cuUsed lo := by
  unfold appendOpFaultDescsRaw
  dsimp only
  split
  · split <;> simp [array_append_push_mp]
  · split
    · simp [array_append_push_mp]
    · split
      · simp [array_append_push_mp]
      · split
        · split <;> simp [array_append_push_mp]
        · split
          · simp [array_append_push_mp]
          · split
            · simp [array_append_push_mp]
            · split <;> simp [array_append_push_mp]

private theorem collectBlockFaultsLoop_append (ir : PackedIrProg) :
    ∀ (fuel cur endPc blockMaxCu cuAcc : Nat) (pfx faults : Array FaultDesc),
      collectBlockFaultsLoop ir fuel cur endPc blockMaxCu cuAcc (pfx ++ faults) =
        pfx ++ collectBlockFaultsLoop ir fuel cur endPc blockMaxCu cuAcc faults
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, cur, endPc, blockMaxCu, cuAcc, pfx, faults => by
    unfold collectBlockFaultsLoop
    split
    · dsimp
      rw [appendOpFaultDescsRaw_append]
      exact collectBlockFaultsLoop_append ir fuel _ endPc blockMaxCu _ pfx _
    · rfl

private theorem finishGuardedSlicePush_pos (ep : Nat) (endPc : UInt32)
    (jCur : Nat) (slStartPc slCuBefore slCu myDeopt : UInt32) (sls : Array MachSlice)
    (g0Ws : UInt8) (g0Wr : Bool) (g0Base : Reg) (g0Min : Int32) (g0Span : UInt32)
    (hasG1 : Bool) (g1Ws : UInt8) (g1Wr : Bool) (g1Base : Reg) (g1Min : Int32) (g1Span : UInt32)
    (clob0 clob1 : Bool) :
    0 < (finishGuardedSlicePush ep endPc jCur slStartPc slCuBefore slCu myDeopt sls
      g0Ws g0Wr g0Base g0Min g0Span hasG1 g1Ws g1Wr g1Base g1Min g1Span clob0 clob1).size := by
  unfold finishGuardedSlicePush
  simp only [Array.size_push]
  omega

theorem fastWinInfoRawCPS_prop {α : Type} (P : α → Prop) (ir : PackedIrProg) (pc : Nat) (lo : UInt64)
    (onHit : UInt8 → Bool → Reg → Int32 → UInt32 → α) (onMiss : Unit → α)
    (hHit : ∀ a b c d e, P (onHit a b c d e)) (hMiss : P (onMiss ())) :
    P (fastWinInfoRawCPS ir pc lo onHit onMiss) := by
  unfold fastWinInfoRawCPS
  dsimp +zetaHave
  split
  · exact hHit ..
  · split
    · exact hHit ..
    · split
      · split
        · split
          · exact hHit ..
          · exact hMiss
        · split
          · exact hHit ..
          · exact hMiss
        · exact hMiss
      · exact hMiss

private theorem fastWinInfoRawCPS_rel {α β : Type} (R : α → β → Prop) (ir : PackedIrProg) (pc : Nat) (lo : UInt64)
    (onHit1 : UInt8 → Bool → Reg → Int32 → UInt32 → α) (onMiss1 : Unit → α)
    (onHit2 : UInt8 → Bool → Reg → Int32 → UInt32 → β) (onMiss2 : Unit → β)
    (hHit : ∀ a b c d e, R (onHit1 a b c d e) (onHit2 a b c d e))
    (hMiss : R (onMiss1 ()) (onMiss2 ())) :
    R (fastWinInfoRawCPS ir pc lo onHit1 onMiss1) (fastWinInfoRawCPS ir pc lo onHit2 onMiss2) := by
  unfold fastWinInfoRawCPS
  dsimp +zetaHave
  split
  · exact hHit ..
  · split
    · exact hHit ..
    · split
      · split
        · split
          · exact hHit ..
          · exact hMiss
        · split
          · exact hHit ..
          · exact hMiss
        · exact hMiss
      · exact hMiss

private theorem buildGuardedSliceLoop_pos (ir : PackedIrProg) (ep : Nat) (endPc : UInt32)
    (slStartPc slCuBefore myDeopt : UInt32) (sls : Array MachSlice) :
    ∀ (innerFuel jCur : Nat)
      (g0Ws : UInt8) (g0Wr : Bool) (g0Base : Reg) (g0Min : Int32) (g0Span : UInt32) (g0Explicit : Bool)
      (hasG1 : Bool) (g1Ws : UInt8) (g1Wr : Bool) (g1Base : Reg) (g1Min : Int32) (g1Span : UInt32) (g1Explicit : Bool)
      (writtenMask : UInt16) (clob0 clob1 : Bool) (slCu : UInt32),
      0 < (buildGuardedSliceLoop ir ep endPc slStartPc slCuBefore myDeopt sls
        innerFuel jCur g0Ws g0Wr g0Base g0Min g0Span g0Explicit
        hasG1 g1Ws g1Wr g1Base g1Min g1Span g1Explicit writtenMask clob0 clob1 slCu).size
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    finishGuardedSlicePush_pos ..
  | innerFuel + 1, jCur, g0Ws, g0Wr, g0Base, g0Min, g0Span, g0Explicit,
    hasG1, g1Ws, g1Wr, g1Base, g1Min, g1Span, g1Explicit, writtenMask, clob0, clob1, slCu => by
    unfold buildGuardedSliceLoop
    dsimp +zetaHave
    split
    · split
      · exact finishGuardedSlicePush_pos ..
      · split
        · split
          · exact buildGuardedSliceLoop_pos ..
          · exact finishGuardedSlicePush_pos ..
        · split
          · exact finishGuardedSlicePush_pos ..
          · apply fastWinInfoRawCPS_prop (fun arr : Array MachSlice => 0 < arr.size)
            · intro a b c d e
              repeat (first | exact finishGuardedSlicePush_pos .. | apply buildGuardedSliceLoop_pos | split)
            · split
              · exact finishGuardedSlicePush_pos ..
              · exact buildGuardedSliceLoop_pos ..
    · exact finishGuardedSlicePush_pos ..

private theorem array_map_push_eq_mp {α β : Type} (f : α → β) (as : Array α) (a : α) (b : β)
    (h : b = f a) : (as.map f).push b = (as.push a).map f := by
  subst h; exact (Array.map_push ..).symm

private theorem finishGuardedSlicePush_shift (ep : Nat) (endPc : UInt32)
    (jCur : Nat) (slStartPc slCuBefore slCu d myDeopt : UInt32) (sls : Array MachSlice)
    (g0Ws : UInt8) (g0Wr : Bool) (g0Base : Reg) (g0Min : Int32) (g0Span : UInt32)
    (hasG1 : Bool) (g1Ws : UInt8) (g1Wr : Bool) (g1Base : Reg) (g1Min : Int32) (g1Span : UInt32)
    (clob0 clob1 : Bool) :
    finishGuardedSlicePush ep endPc jCur slStartPc slCuBefore slCu (d + myDeopt)
      (sls.map (shiftMachSliceDeopt d))
      g0Ws g0Wr g0Base g0Min g0Span hasG1 g1Ws g1Wr g1Base g1Min g1Span clob0 clob1 =
    (finishGuardedSlicePush ep endPc jCur slStartPc slCuBefore slCu myDeopt sls
      g0Ws g0Wr g0Base g0Min g0Span hasG1 g1Ws g1Wr g1Base g1Min g1Span clob0 clob1).map
      (shiftMachSliceDeopt d) := by
  unfold finishGuardedSlicePush
  dsimp +zetaHave
  cases hasG1
  · rw [if_neg (by decide : ¬ (false = true)), if_neg (by decide : ¬ (false = true))]
    exact array_map_push_eq_mp (shiftMachSliceDeopt d) sls _ _ rfl
  · rw [if_pos (rfl : true = true), if_pos (rfl : true = true)]
    exact array_map_push_eq_mp (shiftMachSliceDeopt d) sls _ _ rfl

private theorem buildGuardedSliceLoop_shift (ir : PackedIrProg) (ep : Nat) (endPc : UInt32)
    (slStartPc slCuBefore d myDeopt : UInt32) (sls : Array MachSlice) :
    ∀ (innerFuel jCur : Nat)
      (g0Ws : UInt8) (g0Wr : Bool) (g0Base : Reg) (g0Min : Int32) (g0Span : UInt32) (g0Explicit : Bool)
      (hasG1 : Bool) (g1Ws : UInt8) (g1Wr : Bool) (g1Base : Reg) (g1Min : Int32) (g1Span : UInt32) (g1Explicit : Bool)
      (writtenMask : UInt16) (clob0 clob1 : Bool) (slCu : UInt32),
      buildGuardedSliceLoop ir ep endPc slStartPc slCuBefore (d + myDeopt)
        (sls.map (shiftMachSliceDeopt d))
        innerFuel jCur g0Ws g0Wr g0Base g0Min g0Span g0Explicit
        hasG1 g1Ws g1Wr g1Base g1Min g1Span g1Explicit writtenMask clob0 clob1 slCu =
      (buildGuardedSliceLoop ir ep endPc slStartPc slCuBefore myDeopt sls
        innerFuel jCur g0Ws g0Wr g0Base g0Min g0Span g0Explicit
        hasG1 g1Ws g1Wr g1Base g1Min g1Span g1Explicit writtenMask clob0 clob1 slCu).map
        (shiftMachSliceDeopt d)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    finishGuardedSlicePush_shift ..
  | innerFuel + 1, jCur, g0Ws, g0Wr, g0Base, g0Min, g0Span, g0Explicit,
    hasG1, g1Ws, g1Wr, g1Base, g1Min, g1Span, g1Explicit, writtenMask, clob0, clob1, slCu => by
    unfold buildGuardedSliceLoop
    by_cases hj : jCur < ep
    · rw [ite_eq_left hj, ite_eq_left hj]
      dsimp only
      by_cases hc : rawClosesBeforeSlice (rawLoAt ir jCur) = true
      · rw [ite_eq_left hc, ite_eq_left hc]
        exact finishGuardedSlicePush_shift ..
      · rw [ite_eq_right hc, ite_eq_right hc]
        split
        · split
          · exact buildGuardedSliceLoop_shift ..
          · exact finishGuardedSlicePush_shift ..
        · split
          · exact finishGuardedSlicePush_shift ..
          · apply fastWinInfoRawCPS_rel (fun x y : Array MachSlice => x = y.map (shiftMachSliceDeopt d))
            · intro a b c dv ev
              repeat (first | exact finishGuardedSlicePush_shift .. | apply buildGuardedSliceLoop_shift | split)
            · split
              · exact finishGuardedSlicePush_shift ..
              · exact buildGuardedSliceLoop_shift ..
    · rw [ite_eq_right hj, ite_eq_right hj]
      exact finishGuardedSlicePush_shift ..

private theorem pubkeySliceRaw_shift (ir : PackedIrProg) (cur : Nat) (d deoptId : UInt32) (lo0 : UInt64) :
    pubkeySliceRaw? ir cur (d + deoptId) lo0 =
      (pubkeySliceRaw? ir cur deoptId lo0).map (shiftSliceKindDeopt d) := by
  unfold pubkeySliceRaw?
  split
  · simp only []
    split <;> rfl
  · rfl

private theorem last_shiftMachSlice_meta (arr : Array MachSlice) (d : UInt32) (hpos : 0 < arr.size) :
    ((arr.map (shiftMachSliceDeopt d))[(arr.map (shiftMachSliceDeopt d)).size - 1]!).endPc =
      (arr[arr.size - 1]!).endPc ∧
    ((arr.map (shiftMachSliceDeopt d))[(arr.map (shiftMachSliceDeopt d)).size - 1]!).sliceCu =
      (arr[arr.size - 1]!).sliceCu := by
  have hi : arr.size - 1 < arr.size := by omega
  have him : arr.size - 1 < (arr.map (shiftMachSliceDeopt d)).size := by
    rw [Array.size_map]; exact hi
  rw [Array.size_map, getElem!_pos (arr.map (shiftMachSliceDeopt d)) (arr.size - 1) him,
      getElem!_pos arr (arr.size - 1) hi, Array.getElem_map]
  exact ⟨rfl, rfl⟩

theorem buildSlicesOuterLoop_shift (ir : PackedIrProg) (ep : Nat) (endPc : UInt32) (d : UInt32) :
    ∀ (rem cur : Nat) (slCuBefore : UInt32) (sls : Array MachSlice) (deoptId : UInt32),
      buildSlicesOuterLoop ir ep endPc rem cur slCuBefore (sls.map (shiftMachSliceDeopt d)) (d + deoptId) =
        let r := buildSlicesOuterLoop ir ep endPc rem cur slCuBefore sls deoptId
        (r.1.map (shiftMachSliceDeopt d), d + r.2)
  | 0, _, _, _, _ => rfl
  | rem + 1, cur, slCuBefore, sls, deoptId => by
    unfold buildSlicesOuterLoop
    split
    · dsimp
      rw [pubkeySliceRaw_shift]
      cases hpk : pubkeySliceRaw? ir cur deoptId (rawLoAt ir cur) with
      | some kind =>
        dsimp [Option.map]
        have hpush : (sls.map (shiftMachSliceDeopt d)).push
            ⟨cur.toUInt32, if cur + rawStrideOf (rawLoAt ir cur) < ep then (cur + rawStrideOf (rawLoAt ir cur)).toUInt32 else endPc,
             slCuBefore, (rawMaxCuOf (rawLoAt ir cur)).toUInt32, shiftSliceKindDeopt d kind⟩ =
            (sls.push ⟨cur.toUInt32, if cur + rawStrideOf (rawLoAt ir cur) < ep then (cur + rawStrideOf (rawLoAt ir cur)).toUInt32 else endPc,
             slCuBefore, (rawMaxCuOf (rawLoAt ir cur)).toUInt32, kind⟩).map (shiftMachSliceDeopt d) := by
          simp [Array.map_push, shiftMachSliceDeopt]
        rw [hpush, u32_add_assoc_mp]
        exact buildSlicesOuterLoop_shift ir ep endPc d rem _ _ _ _
      | none =>
        simp only [Option.map]
        split
        · split
          · rw [finishGuardedSlicePush_shift, u32_add_assoc_mp]
            have hpos := finishGuardedSlicePush_pos ep endPc (cur + rawStrideOf (rawLoAt ir cur))
              cur.toUInt32 slCuBefore (rawMaxCuOf (rawLoAt ir cur)).toUInt32 deoptId sls
              (IrOpView.byte1 (rawLoAt ir cur) &&& 1) (((IrOpView.byte1 (rawLoAt ir cur) >>> 1) &&& 1) == 1)
              (IrOpView.byte2 (rawLoAt ir cur)) (Int32.ofUInt32 (IrOpView.word0 (rawHiAt ir cur)))
              (IrOpView.word1 (rawHiAt ir cur)) false 0 false 0 0 0
              (rawClobbersWin0Of (rawLoAt ir cur)) (rawClobbersWin1Of (rawLoAt ir cur))
            have hmeta := last_shiftMachSlice_meta _ d hpos
            rw [hmeta.1, hmeta.2]
            exact buildSlicesOuterLoop_shift ir ep endPc d rem _ _ _ _
          · rw [buildGuardedSliceLoop_shift, u32_add_assoc_mp]
            have hpos := buildGuardedSliceLoop_pos ir ep endPc cur.toUInt32 slCuBefore deoptId sls
              (ep - (cur + rawStrideOf (rawLoAt ir cur))) (cur + rawStrideOf (rawLoAt ir cur))
              (IrOpView.byte1 (rawLoAt ir cur) &&& 1) (((IrOpView.byte1 (rawLoAt ir cur) >>> 1) &&& 1) == 1)
              (IrOpView.byte2 (rawLoAt ir cur)) (Int32.ofUInt32 (IrOpView.word0 (rawHiAt ir cur)))
              (IrOpView.word1 (rawHiAt ir cur)) true false 0 false 0 0 0 false
              (rawDefMaskOf (rawLoAt ir cur)) (rawClobbersWin0Of (rawLoAt ir cur))
              (rawClobbersWin1Of (rawLoAt ir cur)) (rawMaxCuOf (rawLoAt ir cur)).toUInt32
            have hmeta := last_shiftMachSlice_meta _ d hpos
            rw [hmeta.1, hmeta.2]
            exact buildSlicesOuterLoop_shift ir ep endPc d rem _ _ _ _
        · have hPlain :
              let pk := buildPlainSliceLoop ir ep endPc (ep - (cur + rawStrideOf (rawLoAt ir cur)))
                (cur + rawStrideOf (rawLoAt ir cur)) (rawMaxCuOf (rawLoAt ir cur)).toUInt32
              let slEndPc : UInt32 := (pk >>> 32).toUInt32
              let slCu : UInt32 := pk.toUInt32
              buildSlicesOuterLoop ir ep endPc rem slEndPc.toNat (slCuBefore + slCu)
                ((sls.map (shiftMachSliceDeopt d)).push {
                  startPc := cur.toUInt32, endPc := slEndPc,
                  cuConsumedBefore := slCuBefore, sliceCu := slCu, kind := .plain
                }) (d + deoptId) =
              let r := buildSlicesOuterLoop ir ep endPc rem slEndPc.toNat (slCuBefore + slCu)
                (sls.push {
                  startPc := cur.toUInt32, endPc := slEndPc,
                  cuConsumedBefore := slCuBefore, sliceCu := slCu, kind := .plain
                }) deoptId
              (r.1.map (shiftMachSliceDeopt d), d + r.2) := by
            dsimp only
            have hp : ∀ (e s : UInt32),
                (sls.map (shiftMachSliceDeopt d)).push ⟨cur.toUInt32, e, slCuBefore, s, .plain⟩ =
                (sls.push ⟨cur.toUInt32, e, slCuBefore, s, .plain⟩).map (shiftMachSliceDeopt d) := by
              intro e s; simp [Array.map_push, shiftMachSliceDeopt, shiftSliceKindDeopt]
            rw [hp]
            exact buildSlicesOuterLoop_shift ir ep endPc d rem _ _ _ _
          have hHit : ∀ (fwWs0 : UInt8) (fwWr0 : Bool) (fwBase0 : Reg) (fwMin0 : Int32) (fwSpan0 : UInt32),
              (let writtenMask := rawDefMaskOf (rawLoAt ir cur)
               let clob0 := rawClobbersWin0Of (rawLoAt ir cur)
               let clob1 := rawClobbersWin1Of (rawLoAt ir cur)
               let sls' :=
                 if machMaskHasReg writtenMask fwBase0 then
                   finishGuardedSlicePush ep endPc (cur + rawStrideOf (rawLoAt ir cur)) cur.toUInt32
                     slCuBefore (rawMaxCuOf (rawLoAt ir cur)).toUInt32 (d + deoptId)
                     (sls.map (shiftMachSliceDeopt d))
                     fwWs0 fwWr0 fwBase0 fwMin0 fwSpan0 false 0 false 0 0 0 clob0 clob1
                 else
                   buildGuardedSliceLoop ir ep endPc cur.toUInt32 slCuBefore (d + deoptId)
                     (sls.map (shiftMachSliceDeopt d))
                     (ep - (cur + rawStrideOf (rawLoAt ir cur))) (cur + rawStrideOf (rawLoAt ir cur))
                     fwWs0 fwWr0 fwBase0 fwMin0 fwSpan0 false false 0 false 0 0 0 false
                     writtenMask clob0 clob1 (rawMaxCuOf (rawLoAt ir cur)).toUInt32
               let last := sls'[sls'.size - 1]!
               buildSlicesOuterLoop ir ep endPc rem last.endPc.toNat (slCuBefore + last.sliceCu)
                 sls' ((d + deoptId) + 1)) =
              (let writtenMask := rawDefMaskOf (rawLoAt ir cur)
               let clob0 := rawClobbersWin0Of (rawLoAt ir cur)
               let clob1 := rawClobbersWin1Of (rawLoAt ir cur)
               let sls0 :=
                 if machMaskHasReg writtenMask fwBase0 then
                   finishGuardedSlicePush ep endPc (cur + rawStrideOf (rawLoAt ir cur)) cur.toUInt32
                     slCuBefore (rawMaxCuOf (rawLoAt ir cur)).toUInt32 deoptId sls
                     fwWs0 fwWr0 fwBase0 fwMin0 fwSpan0 false 0 false 0 0 0 clob0 clob1
                 else
                   buildGuardedSliceLoop ir ep endPc cur.toUInt32 slCuBefore deoptId sls
                     (ep - (cur + rawStrideOf (rawLoAt ir cur))) (cur + rawStrideOf (rawLoAt ir cur))
                     fwWs0 fwWr0 fwBase0 fwMin0 fwSpan0 false false 0 false 0 0 0 false
                     writtenMask clob0 clob1 (rawMaxCuOf (rawLoAt ir cur)).toUInt32
               let last := sls0[sls0.size - 1]!
               let r := buildSlicesOuterLoop ir ep endPc rem last.endPc.toNat (slCuBefore + last.sliceCu)
                 sls0 (deoptId + 1)
               (r.1.map (shiftMachSliceDeopt d), d + r.2)) := by
            intro fwWs0 fwWr0 fwBase0 fwMin0 fwSpan0
            dsimp
            split
            · rw [finishGuardedSlicePush_shift, u32_add_assoc_mp]
              have hpos := finishGuardedSlicePush_pos ep endPc (cur + rawStrideOf (rawLoAt ir cur))
                cur.toUInt32 slCuBefore (rawMaxCuOf (rawLoAt ir cur)).toUInt32 deoptId sls
                fwWs0 fwWr0 fwBase0 fwMin0 fwSpan0 false 0 false 0 0 0
                (rawClobbersWin0Of (rawLoAt ir cur)) (rawClobbersWin1Of (rawLoAt ir cur))
              have hmeta := last_shiftMachSlice_meta _ d hpos
              rw [hmeta.1, hmeta.2]
              exact buildSlicesOuterLoop_shift ir ep endPc d rem _ _ _ _
            · rw [buildGuardedSliceLoop_shift, u32_add_assoc_mp]
              have hpos := buildGuardedSliceLoop_pos ir ep endPc cur.toUInt32 slCuBefore deoptId sls
                (ep - (cur + rawStrideOf (rawLoAt ir cur))) (cur + rawStrideOf (rawLoAt ir cur))
                fwWs0 fwWr0 fwBase0 fwMin0 fwSpan0 false false 0 false 0 0 0 false
                (rawDefMaskOf (rawLoAt ir cur)) (rawClobbersWin0Of (rawLoAt ir cur))
                (rawClobbersWin1Of (rawLoAt ir cur)) (rawMaxCuOf (rawLoAt ir cur)).toUInt32
              have hmeta := last_shiftMachSlice_meta _ d hpos
              rw [hmeta.1, hmeta.2]
              exact buildSlicesOuterLoop_shift ir ep endPc d rem _ _ _ _
          apply fastWinInfoRawCPS_rel
            (fun (x y : Array MachSlice × UInt32) => x = (y.1.map (shiftMachSliceDeopt d), d + y.2))
          · exact hHit
          · exact hPlain
    · rfl

private theorem mergeMachBlocksChunk_spec (acc chunk : MachBlocksChunk) :
    mergeMachBlocksChunk acc chunk =
      let (blksAcc, oocsAcc, faultsAcc, deoptAcc) := acc
      let (bL, oL, fL, dL) := chunk
      (blksAcc ++ bL.map (shiftMachBlock blksAcc.size.toUInt32 deoptAcc),
       oocsAcc ++ oL.map (shiftColdOoc blksAcc.size.toUInt32),
       faultsAcc ++ fL,
       deoptAcc + dL) := by
  rcases acc with ⟨blksAcc, oocsAcc, faultsAcc, deoptAcc⟩
  rcases chunk with ⟨bL, oL, fL, dL⟩
  unfold mergeMachBlocksChunk
  dsimp only
  split
  · rename_i hemp
    simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hemp
    rcases hemp with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    simp [shiftMachBlock_zero_zero, shiftColdOoc_zero, u32_zero_add_mp]
  · split
    · rename_i h0
      simp only [Bool.and_eq_true, beq_iff_eq] at h0
      rcases h0 with ⟨hb0, hd0⟩
      rw [hb0, hd0]
      simp [shiftMachBlock_zero_zero, shiftColdOoc_zero]
    · split
      · rename_i hb0
        have hb : blksAcc.size.toUInt32 = 0 := beq_iff_eq.mp hb0
        rw [hb]
        simp [shiftColdOoc_zero]
      · rfl

private theorem buildOneMachBlock_shift (ir : PackedIrProg) (cfg : CfgSummary)
    (cfgIdx : Nat) (bidBase bid startPc endPc : UInt32)
    (oocsPfx oocs : Array ColdOocBlockDesc) (faultsPfx faults : Array FaultDesc)
    (deoptBase nextDeopt : UInt32) :
    buildOneMachBlock ir cfg cfgIdx (bidBase + bid) startPc endPc
      (oocsPfx ++ oocs.map (shiftColdOoc bidBase)) (faultsPfx ++ faults) (deoptBase + nextDeopt) =
    let (blk, oocs', faults', nextDeopt') :=
      buildOneMachBlock ir cfg cfgIdx bid startPc endPc oocs faults nextDeopt
    (shiftMachBlock bidBase deoptBase blk,
     oocsPfx ++ oocs'.map (shiftColdOoc bidBase),
     faultsPfx ++ faults',
     deoptBase + nextDeopt') := by
  unfold buildOneMachBlock
  simp only []
  have hempMap : (#[] : Array MachSlice) = (#[] : Array MachSlice).map (shiftMachSliceDeopt deoptBase) := by simp
  conv => lhs; rw [collectBlockFaultsLoop_append, hempMap, buildSlicesOuterLoop_shift]
  simp only [shiftMachBlock_eq_raw]
  by_cases hcu : sumBlockMaxCuLoop ir (endPc.toNat - startPc.toNat) startPc.toNat endPc.toNat 0 > 0
  · simp [hcu, array_append_push_mp, Array.map_push, shiftColdOoc]
  · simp [hcu]

private theorem buildMachBlocksLoop_shift (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet) :
    ∀ (rem i : Nat) (blksPfx blks : Array MachBlock)
      (oocsPfx oocs : Array ColdOocBlockDesc) (faultsPfx faults : Array FaultDesc)
      (deoptBase nextDeopt : UInt32),
      buildMachBlocksLoop ir cfg live rem i
        (blksPfx ++ blks.map (shiftMachBlock blksPfx.size.toUInt32 deoptBase))
        (oocsPfx ++ oocs.map (shiftColdOoc blksPfx.size.toUInt32))
        (faultsPfx ++ faults)
        (deoptBase + nextDeopt) =
      let (bL, oL, fL, dL) := buildMachBlocksLoop ir cfg live rem i blks oocs faults nextDeopt
      (blksPfx ++ bL.map (shiftMachBlock blksPfx.size.toUInt32 deoptBase),
       oocsPfx ++ oL.map (shiftColdOoc blksPfx.size.toUInt32),
       faultsPfx ++ fL,
       deoptBase + dL)
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | rem + 1, i, blksPfx, blks, oocsPfx, oocs, faultsPfx, faults, deoptBase, nextDeopt => by
    unfold buildMachBlocksLoop
    split
    · dsimp only
      split
      · have hsz : (blksPfx ++ blks.map (shiftMachBlock blksPfx.size.toUInt32 deoptBase)).size.toUInt32 =
            blksPfx.size.toUInt32 + blks.size.toUInt32 := by
          rw [Array.size_append, Array.size_map, nat_add_toUInt32_mp]
        rw [hsz, buildOneMachBlock_shift]
        dsimp only
        have hpush : (blksPfx ++ blks.map (shiftMachBlock blksPfx.size.toUInt32 deoptBase)).push
            (shiftMachBlock blksPfx.size.toUInt32 deoptBase
              (buildOneMachBlock ir cfg i blks.size.toUInt32 cfg.blockStart[i]! cfg.blockEnd[i]! oocs faults nextDeopt).1) =
            blksPfx ++ (blks.push (buildOneMachBlock ir cfg i blks.size.toUInt32 cfg.blockStart[i]! cfg.blockEnd[i]! oocs faults nextDeopt).1).map
              (shiftMachBlock blksPfx.size.toUInt32 deoptBase) := by
          rw [array_append_push_mp, Array.map_push]
        rw [hpush]
        exact buildMachBlocksLoop_shift ir cfg live rem (i + 1) blksPfx _ oocsPfx _ faultsPfx _ deoptBase _
      · exact buildMachBlocksLoop_shift ir cfg live rem (i + 1) blksPfx blks oocsPfx oocs faultsPfx faults deoptBase nextDeopt
    · rfl

private theorem buildMachBlocksLoop_add (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet) :
    ∀ (r1 r2 i : Nat) (blks : Array MachBlock) (oocs : Array ColdOocBlockDesc)
      (faults : Array FaultDesc) (nextDeopt : UInt32),
      buildMachBlocksLoop ir cfg live (r1 + r2) i blks oocs faults nextDeopt =
        buildMachBlocksLoop ir cfg live r2 (i + r1)
          (buildMachBlocksLoop ir cfg live r1 i blks oocs faults nextDeopt).1
          (buildMachBlocksLoop ir cfg live r1 i blks oocs faults nextDeopt).2.1
          (buildMachBlocksLoop ir cfg live r1 i blks oocs faults nextDeopt).2.2.1
          (buildMachBlocksLoop ir cfg live r1 i blks oocs faults nextDeopt).2.2.2
  | 0, r2, i, blks, oocs, faults, nextDeopt => by
    simp [buildMachBlocksLoop]
  | r1 + 1, r2, i, blks, oocs, faults, nextDeopt => by
    have hL : buildMachBlocksLoop ir cfg live ((r1 + 1) + r2) i blks oocs faults nextDeopt =
        buildMachBlocksLoop ir cfg live ((r1 + r2) + 1) i blks oocs faults nextDeopt := by
      rw [Nat.succ_add]
    rw [hL]
    simp only [buildMachBlocksLoop]
    split
    · split
      · rw [buildMachBlocksLoop_add ir cfg live r1 r2 (i + 1), show (i + 1) + r1 = i + (r1 + 1) by omega]
      · rw [buildMachBlocksLoop_add ir cfg live r1 r2 (i + 1), show (i + 1) + r1 = i + (r1 + 1) by omega]
    · rename_i hge
      cases r2 with
      | zero => rfl
      | succ r2' =>
        unfold buildMachBlocksLoop
        have hge' : (decide (i + (r1 + 1) < cfg.blockStart.size) && decide (i + (r1 + 1) < cfg.blockEnd.size)) = false := by
          cases h1 : decide (i + (r1 + 1) < cfg.blockStart.size) with
          | false => rfl
          | true =>
            cases h2 : decide (i + (r1 + 1) < cfg.blockEnd.size) with
            | false => rfl
            | true =>
              have lt1 : i < cfg.blockStart.size := Nat.lt_of_le_of_lt (by omega) (of_decide_eq_true h1)
              have lt2 : i < cfg.blockEnd.size := Nat.lt_of_le_of_lt (by omega) (of_decide_eq_true h2)
              exact absurd (by simp [lt1, lt2]) hge
        simp [hge']

private theorem partition_machBlocks_fold (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet)
    (cut : Nat → Nat) (width : Nat) :
    ∀ (fuel lo hi : Nat) (acc : MachBlocksChunk),
      ((ParallelEmit.partition cut width fuel lo hi).map
        (fun (r : ParallelEmit.Span) =>
          buildMachBlocksLoop ir cfg live (r.hi - r.lo) r.lo #[] #[] #[] 0)).foldl
        mergeMachBlocksChunk acc =
      buildMachBlocksLoop ir cfg live (hi - lo) lo acc.1 acc.2.1 acc.2.2.1 acc.2.2.2
  | fuel, lo, hi, acc => by
    induction fuel generalizing lo acc with
    | zero =>
      rw [ParallelEmit.partition]
      split
      · have h0 : hi - lo = 0 := by omega
        rw [h0]; simp [buildMachBlocksLoop]
      · simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
        rw [mergeMachBlocksChunk_spec]
        rcases acc with ⟨bA, oA, fA, dA⟩
        have hstep := buildMachBlocksLoop_shift ir cfg live (hi - lo) lo bA #[] oA #[] fA #[] dA 0
        simpa [u32_add_zero_mp] using hstep.symm
    | succ n ih =>
      rw [ParallelEmit.partition]
      split
      · have h0 : hi - lo = 0 := by omega
        rw [h0]; simp [buildMachBlocksLoop]
      · let mid := min hi (max (lo + 1) (cut (lo + width)))
        have hlo : lo ≤ mid := by dsimp only [mid]; omega
        have hhi : mid ≤ hi := Nat.min_le_left ..
        simp only [List.map_cons, List.foldl_cons]
        rw [ih mid]
        have h1 : mergeMachBlocksChunk acc
            (buildMachBlocksLoop ir cfg live (mid - lo) lo #[] #[] #[] 0) =
            buildMachBlocksLoop ir cfg live (mid - lo) lo acc.1 acc.2.1 acc.2.2.1 acc.2.2.2 := by
          rw [mergeMachBlocksChunk_spec]
          rcases acc with ⟨bA, oA, fA, dA⟩
          have hstep := buildMachBlocksLoop_shift ir cfg live (mid - lo) lo bA #[] oA #[] fA #[] dA 0
          simpa [u32_add_zero_mp] using hstep.symm
        rw [h1]
        have hsplit : hi - lo = (mid - lo) + (hi - mid) := by omega
        rw [hsplit, buildMachBlocksLoop_add, show lo + (mid - lo) = mid by omega]

/-- **Exact Serial Equivalence (`buildMachPlanWithWorkers_eq`):**
    For ALL `workers`, `ir`, and `cfg`, `buildMachPlanWithWorkers` produces the exact same
    `MachPlan` value as `buildMachPlan`! -/
@[simp] theorem buildMachPlanWithWorkers_eq (workers : Nat) (ir : PackedIrProg) (cfg : CfgSummary) :
    buildMachPlanWithWorkers workers ir cfg = buildMachPlan ir cfg := by
  unfold buildMachPlanWithWorkers
  split
  · rfl
  simp only []
  split
  · exact buildMachPlanWith_eq ir cfg
  · rw [ParallelEmit.orderedMap_eq, ParallelEmit.spans,
        partition_machBlocks_fold (Reach.directView ir) (directBounds (Reach.directView ir) cfg)
          (Reach.mask ir cfg) (fun x => x) _ _ 0 _ (#[], #[], #[], 0),
        Nat.sub_zero]
    rfl

/-! ## Streaming x86 layout

Only the block bounds and debit survive the reachability pass. The x86
emitter allocates its own fault and deopt labels, so the ARM-specific
running deopt number can be erased at the layout boundary. -/
namespace X64Stream

abbrev Header := ColdOocBlockDesc

def header (b : MachBlock) : Header :=
  ⟨b.blockId, b.startPc, b.endPc, b.blockMaxCu⟩

def localSlice (s : MachSlice) : MachSlice :=
  { s with kind := match s.kind with
    | .plain => .plain
    | .guarded1 g => .guarded1 { g with coldDeoptSliceId := 0 }
    | .guarded2 g h => .guarded2 { g with coldDeoptSliceId := 0 } { h with coldDeoptSliceId := 0 } }

/-- Most slices are plain or the first guarded one of their block, whose number is 0 already. -/
def localSliceFast (s : MachSlice) : MachSlice :=
  match s.kind with
  | .plain => s
  | .guarded1 g => if g.coldDeoptSliceId == 0 then s else { s with kind := .guarded1 { g with coldDeoptSliceId := 0 } }
  | .guarded2 g h =>
    if g.coldDeoptSliceId == 0 && h.coldDeoptSliceId == 0 then s
    else { s with kind := .guarded2 { g with coldDeoptSliceId := 0 } { h with coldDeoptSliceId := 0 } }

@[csimp] theorem localSlice_eq_fast : localSlice = localSliceFast := by
  funext s
  obtain ⟨a, b, c, d, k⟩ := s
  cases k with
  | plain => rfl
  | guarded1 g =>
    obtain ⟨_, _, _, _, _, _, i⟩ := g
    simp only [localSlice, localSliceFast]
    split
    · rename_i h; rw [beq_iff_eq] at h; subst h; rfl
    · rfl
  | guarded2 g h =>
    obtain ⟨_, _, _, _, _, _, i⟩ := g
    obtain ⟨_, _, _, _, _, _, j⟩ := h
    simp only [localSlice, localSliceFast]
    split
    · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨h1, h2⟩ := h; subst h1; subst h2; rfl
    · rfl

#trjitt_verify_axioms localSlice_eq_fast

/-- Continue at the first boundary after the plain prefix. The x64 emitter
    assigns its own deopt labels, so build local guards at the point of
    insertion. The guarded scan and its closing conditions are shared. -/
def localSlices (ir : PackedIrProg) (ep : Nat) (endPc : UInt32) :
    Nat → Nat → UInt32 → Array MachSlice → Array MachSlice
  | 0, _, _, sls => sls
  | rem + 1, cur, before, sls =>
    if cur < ep then
      let lo := rawLoAt ir cur
      let start := cur.toUInt32
      let next := cur + rawStrideOf lo
      let cu := (rawMaxCuOf lo).toUInt32
      match pubkeySliceRaw? ir cur 0 lo with
      | some kind =>
        let stop := if next < ep then next.toUInt32 else endPc
        localSlices ir ep endPc rem next (before + cu) (sls.push ⟨start, stop, before, cu, kind⟩)
      | none =>
        let guarded := fun ws wr base off span explicit =>
          let written := rawDefMaskOf lo
          let c0 := rawClobbersWin0Of lo
          let c1 := rawClobbersWin1Of lo
          let out :=
            if machMaskHasReg written base then
              finishGuardedSlicePush ep endPc next start before cu 0 sls
                ws wr base off span false 0 false 0 0 0 c0 c1
            else
              buildGuardedSliceLoop ir ep endPc start before 0 sls (ep - next) next
                ws wr base off span explicit false 0 false 0 0 0 false written c0 c1 cu
          let last := out[out.size - 1]!
          localSlices ir ep endPc rem last.endPc.toNat (before + last.sliceCu) out
        if IrOpView.byte0 lo == 24 then
          let f := IrOpView.byte1 lo
          let hi := rawHiAt ir cur
          guarded (f &&& 1) (((f >>> 1) &&& 1) == 1) (IrOpView.byte2 lo)
            (Int32.ofUInt32 (IrOpView.word0 hi)) (IrOpView.word1 hi) true
        else
          fastWinInfoRawCPS ir cur lo
            (fun ws wr base off span => guarded ws wr base off span false)
            (fun _ =>
              let pk := buildPlainSliceLoop ir ep endPc (ep - next) next cu
              let stop := (pk >>> 32).toUInt32
              localSlices ir ep endPc rem stop.toNat (before + pk.toUInt32)
                (sls.push ⟨start, stop, before, pk.toUInt32, .plain⟩))
    else sls

private theorem finish_local (myDeopt : UInt32) (ep : Nat) (endPc : UInt32)
    (jCur : Nat) (slStartPc slCuBefore slCu : UInt32) (sls : Array MachSlice)
    (g0Ws : UInt8) (g0Wr : Bool) (g0Base : Reg) (g0Min : Int32) (g0Span : UInt32)
    (hasG1 : Bool) (g1Ws : UInt8) (g1Wr : Bool) (g1Base : Reg) (g1Min : Int32) (g1Span : UInt32)
    (clob0 clob1 : Bool) :
    finishGuardedSlicePush ep endPc jCur slStartPc slCuBefore slCu 0
      (sls.map localSlice)
      g0Ws g0Wr g0Base g0Min g0Span hasG1 g1Ws g1Wr g1Base g1Min g1Span clob0 clob1 =
    (finishGuardedSlicePush ep endPc jCur slStartPc slCuBefore slCu myDeopt sls
      g0Ws g0Wr g0Base g0Min g0Span hasG1 g1Ws g1Wr g1Base g1Min g1Span clob0 clob1).map
      localSlice := by
  unfold finishGuardedSlicePush
  dsimp +zetaHave
  cases hasG1
  · rw [if_neg (by decide : ¬ (false = true)), if_neg (by decide : ¬ (false = true))]
    exact array_map_push_eq_mp localSlice sls _ _ rfl
  · rw [if_pos (rfl : true = true), if_pos (rfl : true = true)]
    exact array_map_push_eq_mp localSlice sls _ _ rfl

private theorem guarded_local (myDeopt : UInt32) (ir : PackedIrProg) (ep : Nat) (endPc : UInt32)
    (slStartPc slCuBefore : UInt32) (sls : Array MachSlice) :
    ∀ (innerFuel jCur : Nat)
      (g0Ws : UInt8) (g0Wr : Bool) (g0Base : Reg) (g0Min : Int32) (g0Span : UInt32) (g0Explicit : Bool)
      (hasG1 : Bool) (g1Ws : UInt8) (g1Wr : Bool) (g1Base : Reg) (g1Min : Int32) (g1Span : UInt32) (g1Explicit : Bool)
      (writtenMask : UInt16) (clob0 clob1 : Bool) (slCu : UInt32),
      buildGuardedSliceLoop ir ep endPc slStartPc slCuBefore 0
        (sls.map localSlice)
        innerFuel jCur g0Ws g0Wr g0Base g0Min g0Span g0Explicit
        hasG1 g1Ws g1Wr g1Base g1Min g1Span g1Explicit writtenMask clob0 clob1 slCu =
      (buildGuardedSliceLoop ir ep endPc slStartPc slCuBefore myDeopt sls
        innerFuel jCur g0Ws g0Wr g0Base g0Min g0Span g0Explicit
        hasG1 g1Ws g1Wr g1Base g1Min g1Span g1Explicit writtenMask clob0 clob1 slCu).map
        localSlice
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    finish_local ..
  | innerFuel + 1, jCur, g0Ws, g0Wr, g0Base, g0Min, g0Span, g0Explicit,
    hasG1, g1Ws, g1Wr, g1Base, g1Min, g1Span, g1Explicit, writtenMask, clob0, clob1, slCu => by
    unfold buildGuardedSliceLoop
    by_cases hj : jCur < ep
    · rw [ite_eq_left hj, ite_eq_left hj]
      dsimp only
      by_cases hc : rawClosesBeforeSlice (rawLoAt ir jCur) = true
      · rw [ite_eq_left hc, ite_eq_left hc]
        exact finish_local ..
      · rw [ite_eq_right hc, ite_eq_right hc]
        split
        · split
          · exact guarded_local ..
          · exact finish_local ..
        · split
          · exact finish_local ..
          · apply fastWinInfoRawCPS_rel (fun x y : Array MachSlice => x = y.map localSlice)
            · intro a b c dv ev
              repeat (first | exact finish_local .. | apply guarded_local | split)
            · split
              · exact finish_local ..
              · exact guarded_local ..
    · rw [ite_eq_right hj, ite_eq_right hj]
      exact finish_local ..

private theorem pubkey_local (ir : PackedIrProg) (cur : Nat) (id : UInt32) (lo : UInt64) :
    pubkeySliceRaw? ir cur 0 lo =
      (pubkeySliceRaw? ir cur id lo).map (fun k => (localSlice ⟨0, 0, 0, 0, k⟩).kind) := by
  unfold pubkeySliceRaw?
  split
  · simp only []
    split <;> rfl
  · rfl

theorem local_last (a : Array MachSlice) :
    (a.map localSlice)[(a.map localSlice).size - 1]! = localSlice a[a.size - 1]! := by
  rw [Array.size_map]
  by_cases h : a.size - 1 < a.size
  · rw [getElem!_pos (a.map localSlice) (a.size - 1) (by simpa using h), Array.getElem_map, getElem!_pos a (a.size - 1) h]
  · rw [getElem!_neg (a.map localSlice) (a.size - 1) (by simpa using h), getElem!_neg a (a.size - 1) h]
    rfl

/-- Local construction agrees with erasing the global numbers afterwards,
    for every prefix, starting number and fuel, including exhausted walks. -/
theorem localSlices_eq (ir : PackedIrProg) (ep : Nat) (endPc : UInt32) :
    ∀ (rem cur : Nat) (before : UInt32) (sls : Array MachSlice) (d : UInt32),
      localSlices ir ep endPc rem cur before (sls.map localSlice) =
        (buildSlicesOuterLoop ir ep endPc rem cur before sls d).1.map localSlice
  | 0, _, _, _, _ => rfl
  | rem + 1, cur, before, sls, d => by
    rw [localSlices, buildSlicesOuterLoop]
    split
    · dsimp only
      rw [pubkey_local ir cur d]
      cases hpk : pubkeySliceRaw? ir cur d (rawLoAt ir cur) with
      | some k =>
        dsimp only [Option.map]
        rw [← localSlices_eq ir ep endPc rem, Array.map_push]
        rfl
      | none =>
        dsimp only [Option.map]
        split
        · split
          · rw [finish_local d, local_last]
            exact localSlices_eq ir ep endPc rem _ _ _ _
          · rw [guarded_local d, local_last]
            exact localSlices_eq ir ep endPc rem _ _ _ _
        · apply fastWinInfoRawCPS_rel (fun x (y : Array MachSlice × UInt32) => x = y.1.map localSlice)
          · intro ws wr base off span
            split
            · rw [finish_local d, local_last]
              exact localSlices_eq ir ep endPc rem _ _ _ _
            · rw [guarded_local d, local_last]
              exact localSlices_eq ir ep endPc rem _ _ _ _
          · rw [← localSlices_eq ir ep endPc rem, Array.map_push]
            rfl
    · rfl

#trjitt_verify_axioms localSlices_eq

/-- A single plain slice carries exactly the enclosing block bounds.
    The emitter and register planner can iterate those bounds directly. -/
def compactSlices (s e : UInt32) (xs : Array MachSlice) : Array MachSlice :=
  if xs.size == 1 && xs[0]!.kind == .plain && xs[0]!.startPc == s &&
     xs[0]!.endPc == e && xs[0]!.cuConsumedBefore == 0 then #[] else xs

def localBlock (b : MachBlock) : MachBlock :=
  { b with liveIn := 0x07ff, liveOut := 0x07ff, slices := compactSlices b.startPc b.endPc (b.slices.map localSlice) }

def recover (ir : PackedIrProg) (h : Header) : MachBlock :=
  let sp := h.startPc.toNat
  let ep := h.endPc.toNat
  let sl := buildSlicesOuterLoop ir ep h.endPc (ep-sp) sp 0 #[] 0
  ⟨h.blockId, h.startPc, h.endPc, h.blockMaxCu, 0x07ff, 0x07ff, compactSlices h.startPc h.endPc (sl.1.map localSlice)⟩

theorem recover_one (ir : PackedIrProg) (cfg : CfgSummary) (i : Nat)
    (bid s e : UInt32) (os : Array Header) (fs : Array FaultDesc) (d : UInt32) :
    localBlock (buildOneMachBlock ir cfg i bid s e os fs d).1 =
      recover ir (header (buildOneMachBlock ir cfg i bid s e os fs d).1) := by
  have erase : localSlice ∘ shiftMachSliceDeopt d = localSlice := by
    funext sl
    cases sl with
    | mk _ _ _ _ k => cases k <;> rfl
  have hs := congrArg Prod.fst (buildSlicesOuterLoop_shift ir e.toNat e d
    (e.toNat - s.toNat) s.toNat 0 #[] 0)
  simp only [Array.map_empty, u32_add_zero_mp] at hs
  simp only [localBlock, buildOneMachBlock, header, recover, hs, Array.map_map, erase]

def plainPrefix (ir : PackedIrProg) (s e : UInt32) : UInt64 :=
  let lo := rawLoAt ir s.toNat
  let pc := s.toNat + rawStrideOf lo
  buildPlainSliceLoop ir e.toNat e (e.toNat - pc) pc (rawMaxCuOf lo).toUInt32

theorem done_slices (ir : PackedIrProg) (e : UInt32) (n : Nat)
    (cu : UInt32) (xs : Array MachSlice) :
    buildSlicesOuterLoop ir e.toNat e n e.toNat cu xs 0 = (xs, 0) := by
  cases n <;> simp [buildSlicesOuterLoop]

/-- The scanner returns both the next PC and the debit of the first slice.
    The outer loop has spent one unit of fuel, regardless of the prefix length. -/
def recoverFrom (ir : PackedIrProg) (h : Header) (pk : UInt64) : MachBlock :=
  let stopPc := (pk >>> 32).toUInt32
  let cu := pk.toUInt32
  let first : MachSlice := ⟨h.startPc, stopPc, 0, cu, .plain⟩
  let sl := buildSlicesOuterLoop ir h.endPc.toNat h.endPc (h.endPc.toNat - h.startPc.toNat - 1)
    stopPc.toNat cu (#[].push first) 0
  ⟨h.blockId, h.startPc, h.endPc, h.blockMaxCu, 0x07ff, 0x07ff, compactSlices h.startPc h.endPc (sl.1.map localSlice)⟩

theorem recoverFrom_eq (ir : PackedIrProg) (h : Header)
    (lt : h.startPc.toNat < h.endPc.toNat) (tag : IrOpView.byte0 (rawLoAt ir h.startPc.toNat) < 24) :
    recover ir h = recoverFrom ir h (plainPrefix ir h.startPc h.endPc) := by
  rcases h with ⟨bid, s, e, cost⟩
  dsimp only at lt tag ⊢
  have hn : e.toNat - s.toNat = (e.toNat - s.toNat - 1) + 1 := by omega
  let t := IrOpView.byte0 (rawLoAt ir s.toNat)
  have ht : t < 24 := tag
  have h24 : (t == 24) = false := beq_false_of_ne (by intro h; rw [h] at ht; revert ht; decide)
  have h25 : (t == 25) = false := beq_false_of_ne (by intro h; rw [h] at ht; revert ht; decide)
  have h26 : (t == 26) = false := beq_false_of_ne (by intro h; rw [h] at ht; revert ht; decide)
  have h27 : (t == 27) = false := beq_false_of_ne (by intro h; rw [h] at ht; revert ht; decide)
  have h29 : ¬ t ≥ 29 := by
    intro h
    have h1 : t.toNat < 24 := UInt8.lt_iff_toNat_lt.mp ht
    have h2 : 29 ≤ t.toNat := UInt8.le_iff_toNat_le.mp h
    omega
  simp only [t] at h24 h25 h26 h27 h29
  unfold recover
  dsimp only
  rw [hn, buildSlicesOuterLoop]
  simp only [lt, ↓reduceIte, pubkeySliceRaw?, fastWinInfoRawCPS, h29, decide_false,
    Bool.false_and, h24, h25, h26, h27, Bool.false_eq_true, Bool.false_or,
    UInt32.ofNat_toNat, u32_zero_add_mp, recoverFrom, plainPrefix]

/-- A plain ALU slot followed by a window load stops strictly inside the block. -/
theorem recoverFrom_mixed :
    ∃ (ir : PackedIrProg) (h : Header),
      h.startPc.toNat < h.endPc.toNat ∧ IrOpView.byte0 (rawLoAt ir h.startPc.toNat) < 24 ∧
      let stopPc := (plainPrefix ir h.startPc h.endPc >>> 32).toUInt32
      h.startPc < stopPc ∧ stopPc < h.endPc := by
  refine ⟨{ (default : PackedIrProg) with numSlots := 2, slots :=
    ⟨#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ }, ⟨0, 0, 2, 2⟩, ?_⟩
  decide +kernel

#trjitt_verify_axioms recoverFrom_eq
#trjitt_verify_axioms recoverFrom_mixed

/-- Allocate a first slice only when the plain prefix leaves a suffix. -/
def recoverFast (ir : PackedIrProg) (h : Header) : MachBlock :=
  if h.startPc.toNat < h.endPc.toNat && IrOpView.byte0 (rawLoAt ir h.startPc.toNat) < 24 then
    let pk := plainPrefix ir h.startPc h.endPc
    if (pk >>> 32).toUInt32 == h.endPc then
      ⟨h.blockId, h.startPc, h.endPc, h.blockMaxCu, 0x07ff, 0x07ff, #[]⟩
    else recoverFrom ir h pk
  else recover ir h

@[csimp] theorem recover_eq : recover = recoverFast := by
  funext ir h
  unfold recoverFast
  split
  · rename_i test
    simp only [Bool.and_eq_true, decide_eq_true_eq] at test
    rw [recoverFrom_eq ir h test.1 test.2]
    try dsimp only
    split
    · rename_i stop
      rw [beq_iff_eq] at stop
      simp only [recoverFrom, stop, done_slices, Array.map_push, Array.map_empty]
      simp [compactSlices, localSlice] <;> rfl
    · rfl
  · rfl

#trjitt_verify_axioms recover_eq

def collect (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet) :
    Nat → Nat → Array Header → Array Header → Array Header × Array Header
  | 0, _, hs, os => (hs, os)
  | n+1, i, hs, os =>
    if i < cfg.blockStart.size && i < cfg.blockEnd.size then
      let s := cfg.blockStart[i]!
      let e := cfg.blockEnd[i]!
      if s.toNat < e.toNat && e.toNat ≤ ir.numSlots && ir.isLeader s.toNat && Reach.keep live s.toNat then
        let cu := sumBlockMaxCuLoop ir (e.toNat - s.toNat) s.toNat e.toNat 0
        let h : Header := ⟨hs.size.toUInt32, s, e, cu.toUInt32⟩
        collect ir cfg live n (i+1) (hs.push h) (if cu > 0 then os.push h else os)
      else collect ir cfg live n (i+1) hs os
    else (hs, os)

theorem collect_eq (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet) :
    ∀ n i (bs : Array MachBlock) os fs d, bs.map localBlock = (bs.map header).map (recover ir) →
      let r := buildMachBlocksLoop ir cfg live n i bs os fs d
      collect ir cfg live n i (bs.map header) os = (r.1.map header, r.2.1) ∧
        r.1.map localBlock = (r.1.map header).map (recover ir)
  | 0, _, _, _, _, _, h => ⟨rfl, h⟩
  | n+1, i, bs, os, fs, d, h => by
    simp only [collect, buildMachBlocksLoop, Array.size_map]
    split
    · split
      · let b := buildOneMachBlock ir cfg i bs.size.toUInt32 cfg.blockStart[i]! cfg.blockEnd[i]! os fs d
        have hb : (bs.push b.1).map localBlock = ((bs.push b.1).map header).map (recover ir) := by
          rw [Array.map_push, Array.map_push, Array.map_push, h, recover_one]
        have ih := collect_eq ir cfg live n (i+1) _ b.2.1 b.2.2.1 b.2.2.2 hb
        rw [Array.map_push] at ih
        exact ih
      · exact collect_eq ir cfg live n (i+1) bs os fs d h
    · exact ⟨rfl, h⟩

/-- These disjoint ranges fit in immediate Lean scalars on x86-64.
    Even a full-width PC or block ID needs no allocation. -/
abbrev midBase : Nat := 0x100000001

@[inline] def code : CallxEntryKind → Nat
  | .invalidTarget => 0
  | .directLeader id => id.toNat + 1
  | .coldMidBlock pc _ => midBase + pc.toNat

def seed (ir : PackedIrProg) (hs : Array Header) :
    Nat → Nat → Array Nat → Array Nat
  | 0, _, tbl => tbl
  | n+1, i, tbl =>
    let sp := hs[i]!.startPc.toNat
    let tbl := if sp < ir.numSlots && ir.isLeader sp && !emptySlot ir sp then
        let bid := i.toUInt32
        tbl.set! sp (if bid == 0xffffffff then 0 else bid.toNat + 1)
      else tbl
    seed ir hs n (i+1) tbl

theorem seed_eq (ir : PackedIrProg) (bs : Array MachBlock) :
    ∀ n i (t : Array CallxEntryKind), i + n ≤ bs.size → seed ir (bs.map header) n i (t.map code) =
      (seedCallxLeadersLoop ir ir.numSlots bs n i t).map code
  | 0, _, _, _ => rfl
  | n+1, i, t, h => by
    have hi : i < bs.size := by omega
    have hi' : i < (bs.map header).size := by simpa
    rw [seed, seedCallxLeadersLoop, getElem!_pos (bs.map header) i hi', Array.getElem_map, getElem!_pos bs i hi]
    dsimp only [header]
    rw [← seed_eq ir bs n (i+1) _ (by omega)]
    simp only [apply_ite (Array.map code), Array.set!_eq_setIfInBounds, Array.map_setIfInBounds,
      apply_ite code]
    rfl

def fill (ir : PackedIrProg) : Nat → Array Nat → Array Nat
  | 0, t => t
  | pc+1, t =>
    if ir.isLeader pc then fill ir pc t
    else if !emptySlot ir pc then fill ir pc (t.set! pc (midBase + pc.toUInt32.toNat))
    else fill ir pc t

theorem fill_eq (ir : PackedIrProg) : ∀ n next (t : Array CallxEntryKind),
    fill ir n (t.map code) = (fillCallxInteriorLoop ir n next t).map code
  | 0, _, _ => rfl
  | pc+1, next, t => by
    rw [fill, fillCallxInteriorLoop]
    split
    · exact fill_eq ir pc _ _
    · split
      · rw [← fill_eq]
        simp only [Array.set!_eq_setIfInBounds, Array.map_setIfInBounds, code]
      · exact fill_eq ir pc _ _

def fillWords (ir : PackedIrProg) : Nat → Array Nat → Array Nat
  | 0, t => t
  | pc+1, t =>
    let c := pc.toUInt64
    if bitAt ir.leaders.bytes c then fillWords ir pc t
    else if (FastByteSlab.baReadU64LE ir.slots (16 * c).toNat).toUInt8 == 0 then fillWords ir pc t
    else fillWords ir pc (t.set! pc (0x100000001 + c).toNat)

theorem fillWords_eq (ir : PackedIrProg) : ∀ (n : Nat) (t : Array Nat), n ≤ 2 ^ 31 → 16 * n ≤ ir.slots.size → fillWords ir n t = fill ir n t
  | 0, _, _, _ => rfl
  | pc+1, t, h, hs => by
    have e1 : pc.toUInt64.toNat = pc := small_toNat (by omega)
    have e2 : (0x100000001 + pc.toUInt64).toNat = midBase + pc.toUInt32.toNat := by
      rw [UInt64.toNat_add, e1, show pc.toUInt32.toNat = pc from Nat.mod_eq_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by show 0x100000001 + pc < _; omega)
    have e3 : emptySlot ir pc = ((FastByteSlab.baReadU64LE ir.slots (16 * pc.toUInt64).toNat).toUInt8 == 0) := by
      have := congrFun (congrFun emptySlot_eq_tag ir) pc
      rw [this, rawLoAt_slab (n := (pc + 1).toUInt64) (UInt64.lt_iff_toNat_lt.mpr (by rw [e1, small_toNat (by omega)]; omega))
        (by rw [small_toNat (by omega)]; omega) (by rw [small_toNat (by omega)]; omega), e1]
      unfold emptyTag
      rw [machSlotTag_eq]
      unfold machSlotTagFast rawLoAt
      dsimp only
      split <;> rfl
    rw [fillWords, fill]
    dsimp only
    rw [bitAt_eq, e1, e2, e3, fillWords_eq ir pc _ (by omega) (by omega), fillWords_eq ir pc _ (by omega) (by omega)]
    unfold PackedIrProg.isLeader
    split
    · rfl
    · cases ((FastByteSlab.baReadU64LE ir.slots (16 * pc.toUInt64).toNat).toUInt8 == 0) <;> rfl

def fillSlow (ir : PackedIrProg) : Nat → Array Nat → Array Nat
  | 0, t => t
  | pc+1, t =>
    if ir.isLeader pc then fillSlow ir pc t
    else if !emptySlot ir pc then fillSlow ir pc (t.set! pc (midBase + pc.toUInt32.toNat))
    else fillSlow ir pc t

theorem fillSlow_eq (ir : PackedIrProg) : ∀ n t, fill ir n t = fillSlow ir n t
  | 0, _ => rfl
  | pc+1, t => by rw [fill, fillSlow, fillSlow_eq ir pc, fillSlow_eq ir pc]

def fillFast (ir : PackedIrProg) (n : Nat) (t : Array Nat) : Array Nat :=
  if n ≤ 0x80000000 && 16 * n ≤ ir.slots.size then fillWords ir n t else fillSlow ir n t

@[csimp] theorem fill_eq_fast : fill = fillFast := by
  funext ir n t
  unfold fillFast
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact (fillWords_eq ir n t h.1 h.2).symm
  · exact fillSlow_eq ir n t

#trjitt_verify_axioms fill_eq_fast

def table (ir : PackedIrProg) (hs : Array Header) : Array Nat :=
  let n := ir.numSlots
  if n == 0 then #[] else
    fill ir n (seed ir hs hs.size 0 (Array.replicate n 0))

theorem table_eq (ir : PackedIrProg) (bs : Array MachBlock) :
    table ir (bs.map header) = (buildCallxTable ir bs).map code := by
  unfold table buildCallxTable
  dsimp only
  split
  · simp
  · rw [← fill_eq, ← seed_eq ir bs bs.size 0 _ (by simp), Array.map_replicate, Array.size_map]
    rfl

structure Input where
  info : MachPlan
  headers : Array Header
  targets : Array Nat
  block : Nat → MachBlock

def ofPlan (p : MachPlan) : Input :=
  ⟨{ p with entryBlockId := 0, blocks := #[], faultDescs := #[], callxTable := #[] },
    p.blocks.map header, p.callxTable.map code,
    fun i => (p.blocks[i]?.map localBlock).getD default⟩

def build (ir : PackedIrProg) (cfg : CfgSummary) : Input :=
  let hot := Reach.directView ir
  let bounds := directBounds hot cfg
  let (hs, os) := collect hot bounds (Reach.mask ir cfg)
    (min bounds.blockStart.size bounds.blockEnd.size) 0 #[] #[]
  let info : MachPlan := {
    version := ir.version, cfg := ir.cfg, entryPc := ir.entryPc.toUInt32, entryBlockId := 0,
    numSlots := ir.numSlots.toUInt32, hasInternalCalls := cfg.hasInternalCalls,
    hasSyscalls := cfg.hasSyscalls, hasCallReg := cfg.hasCallReg,
    blocks := #[], coldOocDescs := os, faultDescs := #[],
    callxTable := #[] }
  ⟨info, hs, (if cfg.hasCallReg then table ir hs else #[]), fun i => (hs[i]?.map (recover hot)).getD default⟩

theorem build_eq (ir : PackedIrProg) (cfg : CfgSummary) :
    build ir cfg = ofPlan (buildMachPlan ir cfg) := by
  let hot := Reach.directView ir
  let b := directBounds hot cfg
  have h := collect_eq hot b (Reach.mask ir cfg)
    (min b.blockStart.size b.blockEnd.size) 0 #[] #[] #[] 0 (by simp)
  simp only [Array.map_empty, b, hot] at h
  unfold build ofPlan buildMachPlan buildMachPlanWith
  simp only [h.1, table_eq, apply_ite (Array.map code), Array.map_empty]
  congr 1
  funext i
  simp only [← Array.getElem?_map, h.2]

#trjitt_verify_axioms build_eq

end X64Stream

#trjitt_verify_axioms machOpStride_pos
#trjitt_verify_axioms slotStride_eq_machOpStride
#trjitt_verify_axioms maxCu_eq_machOpMaxCu
#trjitt_verify_axioms defRegMask_eq_machOpDefMask
#trjitt_verify_axioms clobbersX64Rdx_eq_machOpClobbersWin0
#trjitt_verify_axioms clobbersX64Rcx_eq_machOpClobbersWin1
#trjitt_verify_axioms buildMachPlan_wf
#trjitt_verify_axioms buildMachPlanWithWorkers_eq

end Trjitt.Backend
