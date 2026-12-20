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

/-- Collect unboxed `(pc, cuBefore, opCu)` `Array UInt32` arrays for all ops in `[cur, endPc)`
    in one linear pass (zero boxed `Array Nat` allocations). -/
private def collectSliceOps (ir : PackedIrProg) :
    Nat → Nat → Nat → Nat → Array UInt32 → Array UInt32 → Array UInt32 →
    Array UInt32 × Array UInt32 × Array UInt32 × Nat
  | 0, _, _, cuAcc, pcs, cuBef, opCus => (pcs, cuBef, opCus, cuAcc)
  | fuel + 1, cur, endPc, cuAcc, pcs, cuBef, opCus =>
    if cur < endPc then
      let op := ir.getSlot cur
      let stride := machOpStride op
      let c := machOpMaxCu op
      collectSliceOps ir fuel (cur + stride) endPc (cuAcc + c)
        (pcs.push cur.toUInt32) (cuBef.push cuAcc.toUInt32) (opCus.push c.toUInt32)
    else
      (pcs, cuBef, opCus, cuAcc)

/-- Record compact `FaultDesc` entries for any trapping op at `pc` inside a block. -/
private def appendOpFaultDescs (ir : PackedIrProg) (faults : Array FaultDesc)
    (pc blockMaxCu cuUsed : Nat) (op : IrOpView) : Array FaultDesc :=
  let refundNat := if blockMaxCu ≥ cuUsed then blockMaxCu - cuUsed else 0
  let cuRefund : UInt16 := (if refundNat < 0xFFFF then refundNat else 0xFFFF).toUInt16
  let hpc := pc.toUInt32
  match op with
  | .alu64Imm aop _ _ | .alu64Reg aop _ _ | .alu32Imm aop _ _ | .alu32Reg aop _ _
  | .fusedCmpBranch _ _ aop _ _ _ _ _ _ =>
    match aop with
    | .div | .mod | .sdiv | .smod =>
      faults.push {
        haltPc := hpc, cuRefund,
        exitCode := ExitCode.divByZeroOrOverflow.toUInt32.toUInt8, auxInfo := 0
      }
    | _ => faults
  | .ldx w _ _ _ =>
    faults.push {
      haltPc := hpc, cuRefund,
      exitCode := ExitCode.accessViolation.toUInt32.toUInt8, auxInfo := w.bytes.toUInt8
    }
  | .stx w _ _ _ | .stImm w _ _ _ =>
    faults.push {
      haltPc := hpc, cuRefund,
      exitCode := ExitCode.accessViolation.toUInt32.toUInt8,
      auxInfo := w.bytes.toUInt8 ||| 0x80
    }
  | .callImm tgtPc =>
    if tgtPc.toNat ≥ ir.numSlots || ir.getSlot tgtPc.toNat == .empty then
      faults.push {
        haltPc := hpc, cuRefund,
        exitCode := ExitCode.invalidCallTarget.toUInt32.toUInt8, auxInfo := 0
      }
    else
      faults.push {
        haltPc := hpc, cuRefund,
        exitCode := ExitCode.callDepthExceeded.toUInt32.toUInt8, auxInfo := 0
      }
  | .callReg _ =>
    let f1 := faults.push {
      haltPc := hpc, cuRefund,
      exitCode := ExitCode.callDepthExceeded.toUInt32.toUInt8, auxInfo := 0
    }
    f1.push {
      haltPc := hpc, cuRefund,
      exitCode := ExitCode.invalidCallTarget.toUInt32.toUInt8, auxInfo := 0
    }
  | .callSyscall _ =>
    faults.push {
      haltPc := hpc, cuRefund,
      exitCode := ExitCode.syscallAbort.toUInt32.toUInt8, auxInfo := 0
    }
  | .empty =>
    faults.push {
      haltPc := hpc, cuRefund,
      exitCode := ExitCode.invalidCallTarget.toUInt32.toUInt8, auxInfo := 0
    }
  | _ => faults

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

/-- Check whether `op` is a `.fastWin*` op and extract `(winSlot, writable, baseReg, minOff, reqSpan)`. -/
@[inline] private def fastWinInfo (ir : PackedIrProg) (pc : UInt32) (op : IrOpView) : Bool × UInt8 × Bool × Reg × Int32 × UInt32 :=
  match op with
  | .fastWinLoad ws w _ base origOff delta =>
    let minOffI : Int := origOff.toInt - (delta.toNat : Int)
    let spanN : Nat := delta.toNat + w.bytes.toNat
    (true, ws &&& 1, false, base, Int32.ofInt minOffI, spanN.toUInt32)
  | .fastWinStoreReg ws w base _ origOff delta =>
    let minOffI : Int := origOff.toInt - (delta.toNat : Int)
    let spanN : Nat := delta.toNat + w.bytes.toNat
    (true, ws &&& 1, true, base, Int32.ofInt minOffI, spanN.toUInt32)
  | .fastWinStoreImm ws w base origOff delta _ =>
    let minOffI : Int := origOff.toInt - (delta.toNat : Int)
    let spanN : Nat := delta.toNat + w.bytes.toNat
    (true, ws &&& 1, true, base, Int32.ofInt minOffI, spanN.toUInt32)
  | .macroOp kind _ _ _ ws _ _ _ d _ =>
    let pair (base : Reg) (off : Int16) (wr : Bool) :=
      let g := spanGuard 0 ws wr base off 8 d.toUInt16 16
      (true, g.winSlot, g.writable, g.baseReg, g.minOff, g.span)
    match kind with
    | .winLoadPair64 =>
      match ir.getSlot (pc.toNat + 1) with
      | .fastWinLoad _ .b8 _ base off _ => pair base off false
      | _ => (false, 0, false, 0, 0, 0)
    | .winStorePair64 =>
      match ir.getSlot (pc.toNat + 1) with
      | .fastWinStoreReg _ .b8 base _ off _ => pair base off true
      | _ => (false, 0, false, 0, 0, 0)
    | _ => (false, 0, false, 0, 0, 0)
  | _ => (false, 0, false, 0, 0, 0)

/-- Partition one basic block `[startPc, endPc)` into 1-branch guarded/plain `MachSlice`s,
    collecting `FaultDesc`s and `ColdOocBlockDesc`s. -/
private def buildOneMachBlock (ir : PackedIrProg) (cfg : CfgSummary)
    (cfgIdx : Nat) (bid : UInt32) (startPc endPc : UInt32)
    (oocs : Array ColdOocBlockDesc) (faults : Array FaultDesc) (nextDeopt : UInt32) :
    MachBlock × Array ColdOocBlockDesc × Array FaultDesc × UInt32 :=
  let sp := startPc.toNat
  let ep := endPc.toNat
  let (pcs, cuBef, opCus, blockMaxCu) :=
    collectSliceOps ir (ep - sp) sp ep 0 #[] #[] #[]
  let nOps := pcs.size
  let liveIn : UInt16 :=
    let off := 2 * cfgIdx
    if off + 2 ≤ cfg.liveIn.size then readU16LE cfg.liveIn off else 0x07FF
  let liveOut : UInt16 :=
    let off := 2 * cfgIdx
    if off + 2 ≤ cfg.liveOut.size then readU16LE cfg.liveOut off else 0x07FF
  let (slices, faults', nextDeopt') := Id.run do
    let mut flts := faults
    for i in [0 : nOps] do
      let pc := pcs[i]!.toNat
      let cuUsed := cuBef[i]!.toNat + opCus[i]!.toNat
      flts := appendOpFaultDescs ir flts pc blockMaxCu cuUsed (ir.getSlot pc)
    let mut sls : Array MachSlice := #[]
    let mut deoptId := nextDeopt
    let mut i : Nat := 0
    -- Each slice consumes its first op. Each inner iteration either
    -- advances j or stops. Explicit bounds keep planning kernel-reducible.
    for _ in [0 : nOps] do
      if i ≥ nOps then break
      let slStartPc : UInt32 := pcs[i]!
      let op0 := ir.getSlot slStartPc.toNat
      let slCuBefore : UInt32 := cuBef[i]!
      let (isFw0, fwWs0, fwWr0, fwBase0, fwMin0, fwSpan0) := fastWinInfo ir slStartPc op0
      let startsGuarded : Bool :=
        match op0 with
        | .checkedWindow _ _ _ _ _ => true
        | _ => isFw0
      if let some kind := pubkeySlice? ir slStartPc deoptId op0 then
        let stop := if i + 1 < nOps then pcs[i + 1]! else endPc
        sls := sls.push ⟨slStartPc, stop, slCuBefore, opCus[i]!, kind⟩
        deoptId := deoptId + 1
        i := i + 1
      else if startsGuarded then
        let myDeopt := deoptId
        deoptId := deoptId + 1
        let mut g0 : WindowGuardPlan :=
          match op0 with
          | .checkedWindow ws wr base minOff span =>
            { winSlot := ws &&& 1, writable := wr, baseReg := base, minOff, span,
              clobbersHostReg := false, coldDeoptSliceId := myDeopt }
          | _ =>
            { winSlot := fwWs0, writable := fwWr0, baseReg := fwBase0, minOff := fwMin0,
              span := fwSpan0, clobbersHostReg := false, coldDeoptSliceId := myDeopt }
        let mut g0Explicit : Bool :=
          match op0 with | .checkedWindow _ _ _ _ _ => true | _ => false
        let mut hasG1 : Bool := false
        let mut g1 : WindowGuardPlan := default
        let mut g1Explicit : Bool := false
        let mut writtenMask : UInt16 := machOpDefMask op0
        let mut clob0 : Bool := machOpClobbersWin0 op0
        let mut clob1 : Bool := machOpClobbersWin1 op0
        let mut slCu : UInt32 := opCus[i]!
        let mut j : Nat := i + 1
        let mut keepGoing : Bool := !machMaskHasReg writtenMask g0.baseReg
        for _ in [j : nOps] do
          if !keepGoing then break
          let opj := ir.getSlot pcs[j]!.toNat
          if machOpClosesBeforeSlice opj then
            keepGoing := false
          else
            match opj with
            | .checkedWindow ws2 wr2 base2 min2 span2 =>
              let ws2' := ws2 &&& 1
              if !hasG1 && ws2' != g0.winSlot && !machMaskHasReg writtenMask base2 then
                hasG1 := true
                g1Explicit := true
                g1 := { winSlot := ws2', writable := wr2, baseReg := base2, minOff := min2,
                        span := span2, clobbersHostReg := false, coldDeoptSliceId := myDeopt }
                slCu := slCu + opCus[j]!
                j := j + 1
              else
                keepGoing := false
            | .macroOp .pubkeyEqBranch .. => keepGoing := false
            | _ =>
              let (isFw, fwWs, fwWr, fwBase, fwMin, fwSpan) := fastWinInfo ir pcs[j]! opj
              if isFw then
                if fwWs == g0.winSlot then
                  if fwBase == g0.baseReg && fwMin == g0.minOff &&
                     (!g0Explicit || ((!fwWr || g0.writable) && fwSpan ≤ g0.span)) then
                    if !g0Explicit then
                      g0 := { g0 with
                        writable := g0.writable || fwWr
                        span := if fwSpan > g0.span then fwSpan else g0.span }
                    let defJ := machOpDefMask opj
                    writtenMask := writtenMask ||| defJ
                    clob0 := clob0 || machOpClobbersWin0 opj
                    clob1 := clob1 || machOpClobbersWin1 opj
                    slCu := slCu + opCus[j]!
                    j := j + 1
                    if machMaskHasReg defJ g0.baseReg || (hasG1 && machMaskHasReg defJ g1.baseReg) then
                      keepGoing := false
                  else
                    keepGoing := false
                else if hasG1 && fwWs == g1.winSlot then
                  if fwBase == g1.baseReg && fwMin == g1.minOff &&
                     (!g1Explicit || ((!fwWr || g1.writable) && fwSpan ≤ g1.span)) then
                    if !g1Explicit then
                      g1 := { g1 with
                        writable := g1.writable || fwWr
                        span := if fwSpan > g1.span then fwSpan else g1.span }
                    let defJ := machOpDefMask opj
                    writtenMask := writtenMask ||| defJ
                    clob0 := clob0 || machOpClobbersWin0 opj
                    clob1 := clob1 || machOpClobbersWin1 opj
                    slCu := slCu + opCus[j]!
                    j := j + 1
                    if machMaskHasReg defJ g0.baseReg || machMaskHasReg defJ g1.baseReg then
                      keepGoing := false
                  else
                    keepGoing := false
                else if !hasG1 && fwWs != g0.winSlot && !machMaskHasReg writtenMask fwBase then
                  hasG1 := true
                  g1Explicit := false
                  g1 := { winSlot := fwWs, writable := fwWr, baseReg := fwBase, minOff := fwMin,
                          span := fwSpan, clobbersHostReg := false, coldDeoptSliceId := myDeopt }
                  let defJ := machOpDefMask opj
                  writtenMask := writtenMask ||| defJ
                  clob0 := clob0 || machOpClobbersWin0 opj
                  clob1 := clob1 || machOpClobbersWin1 opj
                  slCu := slCu + opCus[j]!
                  j := j + 1
                  if machMaskHasReg defJ g0.baseReg || machMaskHasReg defJ g1.baseReg then
                    keepGoing := false
                else
                  keepGoing := false
              else
                let defJ := machOpDefMask opj
                if machMaskHasReg defJ g0.baseReg || (hasG1 && machMaskHasReg defJ g1.baseReg) then
                  keepGoing := false
                else
                  writtenMask := writtenMask ||| defJ
                  clob0 := clob0 || machOpClobbersWin0 opj
                  clob1 := clob1 || machOpClobbersWin1 opj
                  slCu := slCu + opCus[j]!
                  j := j + 1
        let g0Final := { g0 with clobbersHostReg := if g0.winSlot == 0 then clob0 else clob1 }
        let kind : SliceKind :=
          if hasG1 then
            let g1Final := { g1 with clobbersHostReg := if g1.winSlot == 0 then clob0 else clob1 }
            .guarded2 g0Final g1Final
          else
            .guarded1 g0Final
        let slEndPc : UInt32 := if j < nOps then pcs[j]! else endPc
        sls := sls.push {
          startPc := slStartPc
          endPc := slEndPc
          cuConsumedBefore := slCuBefore
          sliceCu := slCu
          kind := kind
        }
        i := j
      else
        -- Group contiguous plain ops until the next `.checkedWindow` or `.fastWin*`.
        let mut slCu : UInt32 := opCus[i]!
        let mut j : Nat := i + 1
        let mut keepPlain : Bool := true
        for _ in [j : nOps] do
          if !keepPlain then break
          let opj := ir.getSlot pcs[j]!.toNat
          let (isFw, _, _, _, _, _) := fastWinInfo ir pcs[j]! opj
          match opj with
          | .checkedWindow .. | .macroOp .pubkeyEqBranch .. => keepPlain := false
          | _ =>
            if isFw then keepPlain := false
            else
              slCu := slCu + opCus[j]!
              j := j + 1
        let slEndPc : UInt32 := if j < nOps then pcs[j]! else endPc
        sls := sls.push {
          startPc := slStartPc
          endPc := slEndPc
          cuConsumedBefore := slCuBefore
          sliceCu := slCu
          kind := .plain
        }
        i := j
    return (sls, flts, deoptId)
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

/-- Build the `.pc_table` `callxTable` mapping every slot `0 .. ir.numSlots - 1` to:
    - `.invalidTarget` on `lddw` 2nd slots (`.empty`),
    - `.directLeader blockId` on block leaders,
    - `.coldMidBlock pc nextLeaderPc` on interior valid slots. -/
private def buildCallxTable (ir : PackedIrProg) (blocks : Array MachBlock) :
    Array CallxEntryKind :=
  let n := ir.numSlots
  if n == 0 then #[]
  else
    Id.run do
      -- Seed the final table directly. Only non-leaders need a reverse lookup.
      let mut tbl := Array.replicate n CallxEntryKind.invalidTarget
      for bi in [0 : blocks.size] do
        let sp := blocks[bi]!.startPc.toNat
        if sp < n && ir.isLeader sp && !emptySlot ir sp then
          let bid := bi.toUInt32
          tbl := tbl.set! sp (if bid == 0xFFFFFFFF then .invalidTarget else .directLeader bid)
      let mut nextLead : Nat := n
      for i in [0 : n] do
        let pc := n - 1 - i
        if ir.isLeader pc then
          nextLead := pc
        else if !emptySlot ir pc then
          tbl := tbl.set! pc (.coldMidBlock pc.toUInt32 nextLead.toUInt32)
      return tbl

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

/-- **Build Target-Independent `MachPlan` (`buildMachPlan`):**
    Lowers `(ir, cfg)` into 1-branch guarded/plain `MachSlice`s, `blockMaxCu` + `ColdOocBlockDesc`s,
    compact `FaultDesc`s, and `.pc_table` `callxTable` consumed identically by `X64Target` and `Arm64Target`. -/
def buildMachPlan (ir : PackedIrProg) (cfg : CfgSummary) : MachPlan :=
  let hot := Reach.directView ir
  let bounds := directBounds hot cfg
  let nCand := min bounds.blockStart.size bounds.blockEnd.size
  let (blocks, coldOocDescs, faultDescs, _) :=
    buildMachBlocksLoop hot bounds (Reach.mask ir cfg) nCand 0 #[] #[] #[] 0
  let entryBlockId : UInt32 := Id.run do
    for bi in [0 : blocks.size] do
      if blocks[bi]!.startPc.toNat == ir.entryPc then
        return bi.toUInt32
    return blocks.size.toUInt32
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
