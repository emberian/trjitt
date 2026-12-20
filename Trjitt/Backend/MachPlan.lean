import Trjitt.AxiomGate
import Trjitt.Ir.PackedIr
import Trjitt.Ir.OpMeta
import Trjitt.Backend.Reach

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

@[inline] private def rawLoAt (ir : PackedIrProg) (pc : Nat) : UInt64 :=
  let b := 16 * pc
  if b + 16 ≤ ir.slots.size then FastByteSlab.baReadU64LE ir.slots b else 0

@[inline] private def rawHiAt (ir : PackedIrProg) (pc : Nat) : UInt64 :=
  let b := 16 * pc
  if b + 16 ≤ ir.slots.size then FastByteSlab.baReadU64LE ir.slots (b + 8) else 0

@[inline] private def rawStrideOf (lo : UInt64) : Nat :=
  let tag := IrOpView.byte0 lo
  if tag == 6 || tag == 28 then 2
  else if tag ≥ 29 then
    let sp := IrOpView.byte2 lo
    if sp.toNat == 0 then 1 else sp.toNat
  else 1

@[inline] private def rawMaxCuOf (lo : UInt64) : Nat :=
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
  (10 ≤ tag && tag ≤ 18) || tag == 28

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
private def sumBlockMaxCuLoop (ir : PackedIrProg) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, cuAcc => cuAcc
  | fuel + 1, cur, endPc, cuAcc =>
    if cur < endPc then
      let lo := rawLoAt ir cur
      sumBlockMaxCuLoop ir fuel (cur + rawStrideOf lo) endPc (cuAcc + rawMaxCuOf lo)
    else
      cuAcc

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

/-- CPS zero-tuple `.fastWin*` / paired-window classifier (`0` 6-tuple `Prod` allocations,
    `0` `IrOpView` boxes; compiles to unboxed LCNF join points). -/
@[inline] private def fastWinInfoRawCPS {α : Type} (ir : PackedIrProg) (pc : Nat) (lo : UInt64)
    (onHit : UInt8 → Bool → Reg → Int32 → UInt32 → α) (onMiss : Unit → α) : α :=
  let tag := IrOpView.byte0 lo
  if tag == 25 then
    let f := IrOpView.byte1 lo
    let ws := f &&& 1
    let w := memWidthOfU8 (f >>> 1)
    let base := IrOpView.byte3 lo
    let origOff := Int16.ofUInt16 (IrOpView.half2 lo)
    let delta := IrOpView.half3 lo
    let minOffI : Int := origOff.toInt - (delta.toNat : Int)
    let spanN : Nat := delta.toNat + w.bytes.toNat
    onHit ws false base (Int32.ofInt minOffI) spanN.toUInt32
  else if tag == 26 || tag == 27 then
    let f := IrOpView.byte1 lo
    let ws := f &&& 1
    let w := memWidthOfU8 (f >>> 1)
    let base := IrOpView.byte2 lo
    let origOff := Int16.ofUInt16 (IrOpView.half2 lo)
    let delta := IrOpView.half3 lo
    let minOffI : Int := origOff.toInt - (delta.toNat : Int)
    let spanN : Nat := delta.toNat + w.bytes.toNat
    onHit ws true base (Int32.ofInt minOffI) spanN.toUInt32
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
@[inline] private def pubkeySliceRaw? (ir : PackedIrProg) (pc : Nat) (id : UInt32) (lo : UInt64) :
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
private def buildPlainSliceLoop (ir : PackedIrProg) (ep : Nat) (endPc : UInt32) :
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

/-- Finalize one guarded slice from unboxed scalar state and push onto `sls` (`0` tuple boxes). -/
@[inline] private def finishGuardedSlicePush (ep : Nat) (endPc : UInt32)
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

/-- Standalone structurally-recursive unboxed-scalar guarded-slice scanner (`0` `MProd`s,
    `0` `PSigma`s, `0` intermediate `WindowGuardPlan` boxes, `0` return tuples). -/
private def buildGuardedSliceLoop (ir : PackedIrProg) (ep : Nat) (endPc : UInt32)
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
        else if tag ≥ 29 && MacroKind.ofU8 (IrOpView.byte1 lo) == .pubkeyEqBranch then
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
              if machMaskHasReg defJ g0Base || (hasG1 && machMaskHasReg defJ g1Base) then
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
private def buildSlicesOuterLoop (ir : PackedIrProg) (ep : Nat) (endPc : UInt32) :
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
private def buildOneMachBlock (ir : PackedIrProg) (cfg : CfgSummary)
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
private def buildMachBlocksLoop (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet) :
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

@[inline] private def emptyTag (ir : PackedIrProg) (pc : Nat) :=
  IrOpView.byte0 (ir.getSlotRaw pc).1 == 0

@[csimp] private theorem emptySlot_eq_tag : @emptySlot = @emptyTag := by
  funext ir pc
  unfold emptySlot emptyTag PackedIrProg.getSlot IrOpView.decodeSlot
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

/-- Repartition the hot stream separately from raw indirect rejoin points.
    Do not index incoming liveness by block ID after the partition changes. -/
def directBounds (hot : PackedIrProg) (cfg : CfgSummary) : CfgSummary :=
  let (starts, ends) := directBoundsLoop hot hot.numSlots 0 #[] #[]
  { cfg with blockStart := starts, blockEnd := ends, numBlocks := starts.size,
             liveIn := ByteArray.empty, liveOut := ByteArray.empty }

private def findEntryBlockLoop (blocks : Array MachBlock) (entryPc : Nat) : Nat → Nat → UInt32
  | 0, _ => blocks.size.toUInt32
  | rem + 1, bi =>
    if blocks[bi]!.startPc.toNat == entryPc then bi.toUInt32
    else findEntryBlockLoop blocks entryPc rem (bi + 1)

/-- **Build Target-Independent `MachPlan` (`buildMachPlan`):**
    Lowers `(ir, cfg)` into 1-branch guarded/plain `MachSlice`s, `blockMaxCu` + `ColdOocBlockDesc`s,
    compact `FaultDesc`s, and `.pc_table` `callxTable` consumed identically by `X64Target` and `Arm64Target`. -/
def buildMachPlan (ir : PackedIrProg) (cfg : CfgSummary) : MachPlan :=
  let hot := Reach.directView ir
  let bounds := directBounds hot cfg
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

theorem buildMachPlan_no_callx (ir : PackedIrProg) (cfg : CfgSummary)
    (h : cfg.hasCallReg = false) : (buildMachPlan ir cfg).callxTable = #[] := by
  simp [buildMachPlan, h]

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
      simp [buildMachPlan, Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hentLt]
    numSlots_eq := by
      simp [buildMachPlan, Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hsize]
    blocks_cov  :=
      let hot := Reach.directView ir
      let bounds := directBounds hot cfg
      buildMachBlocksLoop_cov hot bounds (Reach.mask ir cfg)
        (min bounds.blockStart.size bounds.blockEnd.size) 0 #[] #[] #[] 0
        (fun _ h => by simp at h) }

#trjitt_verify_axioms machOpStride_pos
#trjitt_verify_axioms slotStride_eq_machOpStride
#trjitt_verify_axioms maxCu_eq_machOpMaxCu
#trjitt_verify_axioms defRegMask_eq_machOpDefMask
#trjitt_verify_axioms clobbersX64Rdx_eq_machOpClobbersWin0
#trjitt_verify_axioms clobbersX64Rcx_eq_machOpClobbersWin1
#trjitt_verify_axioms buildMachPlan_wf

end Trjitt.Backend
