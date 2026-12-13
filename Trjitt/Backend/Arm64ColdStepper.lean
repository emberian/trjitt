import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.Ir.PackedIr
import Trjitt.Backend.MachPlan
import Trjitt.Backend.Arm64EmitCore
import Trjitt.Backend.ColdOp

/-!
# ARMv8-A Shared `ext_regions` Window Resolver, Compact `FaultDesc` Dispatcher & Cold Bytecode Stepper
(`Trjitt.Backend.Arm64ColdStepper`)

Eliminates per-op fault stub bloat, per-block cold OOC native clones, per-slice cold deopt
native clones, and `direct_mapping` (`10 × 1 MB`) `WindowGuardPlan` misses on ARMv8-A:

1. **`emitArm64ResolveWindowExtHelper` (`helperResolveWindowExt`):**
   - Called on flat-region miss when `ctx->ext_regions_count != 0` inside `WindowGuardPlan`.
   - Enforces a 64-bit wrap guard (`vaddr + (span - 1)` carry check), scans `ext_regions_ptr[0..n-1]`,
     requires `(!writable) || ((flags & 3) == 1)` (writable AND not COW!), and returns
     `host_ptr + (vaddr - vm_addr)` directly for caching into `xWin0`/`xWin1` (`x16`/`x17`).
   - Preserves all guest registers `x1..x11`, `xCu`, `xWin0`, `xWin1`, `xCallDepth`, `xFrameTop`.
2. **`emitArm64FaultTableHelper` & `emitArm64OocPureHelper`:**
   - Shrinks every trapping op's island-local stub to 2 words (`MOVZ xTmp1, #idx; B helperFaultTable`)
     reading an 8-byte `FaultDesc` table entry embedded directly after the helper (`ADR < 100 B`).
   - Shrinks every pure multi-op block's cold OOC stub to 2 words (`MOVZ xTmp1, #idx; B helperOocPure`)
     reading an 8-byte `(startPc, blockMaxCu)` table entry.
3. **`emitArm64ColdStepper` (`helperColdOocStep` / `helperColdDeoptStep` / `helperColdStep`):**
   - Single per-program compact ARMv8-A interpreter loop (~1.1 KiB) executing canonical 8-byte
     `ColdOp64` words from `.cold_raw_pool`, replacing 12–20 words/slot of duplicated native code
     in every side-effecting OOC block and guarded deopt slice!
   - Uses symbolic `CodeBuf` integer target IDs (zero hand-counted branch offsets inside the stepper).
-/

namespace Trjitt.Backend.Arm64ColdStepper

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Backend
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.ColdOp
open Trjitt.Emit.Arm64Encoder
open Trjitt.Tactics.FrameSpec

private abbrev encCmpImm64 := Emit.Arm64Encoder.encodeCmpImm64
private abbrev encAdr := Arm64Emit.encodeAdr

/-! ## 1. Shared `ext_regions` Window Resolver (`helperResolveWindowExt`) -/

/-- Exact closed-form word count of `emitArm64ResolveWindowExtHelper` (`33` load / `37` store). -/
@[inline] def measureArm64ResolveWindowExtWords (writable : Bool) : Nat :=
  33 + (if writable then 4 else 0)

/-- Emit shared `ext_regions` window resolution helper (`helperResolveWindowExt`):
    - Inputs: `xTmp1 = windowStart (vaddr)`, `xTmp2 = span`, `xCtx = ctx`.
    - Output: `xTmp1 = host_ptr + (windowStart - vm_addr)` on hit, or `0` on miss/wrap/RO/COW.
    - Checks 64-bit wraparound (`vaddr + (span - 1)` no carry) and `(!writable) || ((flags & 3) == 1)`
      (writable AND NOT COW!). Preserves ALL guest regs `x1..x11`, `xCu`, `xWin0`, `xWin1`,
      `xCallDepth`, `xFrameTop`, `x29`, `x30`. -/
def emitArm64ResolveWindowExtHelper (b : CodeBuf) (writable : Bool) : CodeBuf :=
  let wExtra : Nat := if writable then 4 else 0
  let nextIdx : Nat := 24 + wExtra
  let failIdx : Nat := 26 + wExtra
  -- Prolog (idx 0..3)
  let b := b.emitArm64Word (encodeStp64Pre xWin0 xWin1 31#5 (BitVec.ofInt 7 (-2)))
  let b := b.emitArm64Word (encodeStp64Pre xCallDepth xFrameTop 31#5 (BitVec.ofInt 7 (-2)))
  let b := b.emitArm64Word (encodeMovReg64 xWin0 xTmp1)   -- `xWin0 = vaddr`
  let b := b.emitArm64Word (encodeMovReg64 xWin1 xTmp2)   -- `xWin1 = span`
  -- 64-bit wrap guard (idx 4..7): if `span != 0`, check `vaddr + (span - 1)` does not overflow 64 bits
  let b := b.emitArm64Word (encodeCbz64 xWin1 4#19)
  let b := b.emitArm64Word (encodeSubImm64 xTmp3 xWin1 1#12)
  let b := b.emitArm64Word (encodeAddsReg64 31#5 xWin0 xTmp3)
  let b := b.emitArm64Word (encodeBcond Cond.cs (BitVec.ofInt 19 (Int.ofNat (failIdx - 7))))
  -- Load `ext_regions_ptr` (`+0x108`) & `ext_regions_count` (`+0x110`, `imm7 = 33`) (idx 8..11)
  let b := b.emitArm64Word (encodeLdp64Signed xCallDepth xFrameTop xCtx 33#7)
  let b := b.emitArm64Word (encodeCbz64 xFrameTop (BitVec.ofInt 19 (Int.ofNat (failIdx - 9))))
  let b := b.emitArm64Word (encodeCbz64 xCallDepth (BitVec.ofInt 19 (Int.ofNat (failIdx - 10))))
  let b := b.emitArm64Word (encodeAddReg64 xFrameTop xCallDepth xFrameTop 0#2 5#6) -- `end = ptr + cnt*32`
  -- Loop header (idx 12..20)
  let b := b.emitArm64Word (encodeCmpReg64 xCallDepth xFrameTop)
  let b := b.emitArm64Word (encodeBcond Cond.cs (BitVec.ofInt 19 (Int.ofNat (failIdx - 13))))
  let b := b.emitArm64Word (encodeLdp64Signed xTmp2 xTmp3 xCallDepth 0#7)          -- `vm_addr, len`
  let b := b.emitArm64Word (encodeSubsReg64 xTmp1 xWin0 xTmp2)                     -- `off = vaddr - vm_addr`
  let b := b.emitArm64Word (encodeBcond Cond.cc (BitVec.ofInt 19 (Int.ofNat (nextIdx - 16))))
  let b := b.emitArm64Word (encodeSubsReg64 xTmp3 xTmp3 xTmp1)                     -- `rem = len - off`
  let b := b.emitArm64Word (encodeBcond Cond.cc (BitVec.ofInt 19 (Int.ofNat (nextIdx - 18))))
  let b := b.emitArm64Word (encodeCmpReg64 xTmp3 xWin1)                            -- `rem >= span`
  let b := b.emitArm64Word (encodeBcond Cond.cc (BitVec.ofInt 19 (Int.ofNat (nextIdx - 20))))
  -- Writable & NOT COW check (idx 21..24 when `writable = true`): `(flags & 3) == 1`
  let b :=
    if writable then
      let b1 := b.emitArm64Word (encodeLdr32 xTmp3 xCallDepth 6#12)                -- `flags` at `+0x18`
      let b2 := b1.emitArm64Word (encodeUbfx64 xTmp3 xTmp3 0 2)                    -- `flags & 3`
      let b3 := b2.emitArm64Word (encCmpImm64 xTmp3 1#12)                       -- writable && !COW
      b3.emitArm64Word (encodeBcond Cond.ne 4#19)                                  -- skip hit -> `next`
    else b
  -- Hit (idx `21+wExtra .. 23+wExtra`): `xTmp1 := host_ptr + off`, jump to `ok` (+7 words)
  let b := b.emitArm64Word (encodeLdr64 xTmp2 xCallDepth 2#12)                     -- `host_ptr` at `+0x10`
  let b := b.emitArm64Word (encodeAddReg64 xTmp1 xTmp2 xTmp1)
  let b := b.emitArm64Word (encodeB 7#26)
  -- `next` (idx `24+wExtra .. 25+wExtra`): `cur += 32; B loop`
  let b := b.emitArm64Word (encodeAddImm64 xCallDepth xCallDepth 32#12)
  let b := b.emitArm64Word (encodeB (BitVec.ofInt 26 (-(Int.ofNat (13 + wExtra)))))
  -- `fail` (idx `26+wExtra .. 29+wExtra`): `xTmp1 := 0; pop; RET`
  let b := b.emitArm64Word (encodeMovz64 xTmp1 0#16 0#2)
  let b := b.emitArm64Word (encodeLdp64Post xCallDepth xFrameTop 31#5 2#7)
  let b := b.emitArm64Word (encodeLdp64Post xWin0 xWin1 31#5 2#7)
  let b := b.emitArm64Word (encodeRet 30#5)
  -- `ok` (idx `30+wExtra .. 32+wExtra`): `pop; RET`
  let b := b.emitArm64Word (encodeLdp64Post xCallDepth xFrameTop 31#5 2#7)
  let b := b.emitArm64Word (encodeLdp64Post xWin0 xWin1 31#5 2#7)
  b.emitArm64Word (encodeRet 30#5)

@[simp] theorem emitArm64ResolveWindowExtHelper_size (b : CodeBuf) (writable : Bool) :
    (emitArm64ResolveWindowExtHelper b writable).bytes.size =
      b.bytes.size + 4 * measureArm64ResolveWindowExtWords writable := by
  cases writable <;> simp [emitArm64ResolveWindowExtHelper, measureArm64ResolveWindowExtWords]

/-! ## 2. Compact Shared `FaultDesc` & Pure-OOC Table Dispatchers (`2` Words Per Trap Site!) -/

/-- Emit a compact 2-word (or 3-word if `idx ≥ 65536`) island-local cold dispatch stub:
    `MOVZ xTmp1, #idx; B helperTarget`. Preserves `xTmp2` (`faultKind`) and `xTmp3` (`faultVaddr`)! -/
def emitArm64CompactIdxJump (b : CodeBuf) (idx : UInt32) (helperTarget : UInt32) : CodeBuf :=
  let b1 := emitMovImm64ToBuf b xTmp1 idx.toUInt64
  emitBToTarget b1 helperTarget

/-- Emit a compact 5-word (or 6-word if `idx ≥ 65536`) cold deopt dispatch stub preserving `x30`:
    `STP x30, xzr, [SP, #-16]!; MOVZ xTmp1, #idx; BL helperColdDeoptStep; LDP x30, xzr, [SP], #16; B resumeTarget`. -/
def emitArm64CompactDeoptStub (b : CodeBuf) (idx : UInt32)
    (helperDeoptTarget resumeTarget : UInt32) : CodeBuf :=
  let b0 := b.emitArm64Word (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))
  let b1 := emitMovImm64ToBuf b0 xTmp1 idx.toUInt64
  let b2 := emitBlToTarget b1 helperDeoptTarget
  let b3 := b2.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
  emitBToTarget b3 resumeTarget

/-- Emit shared 22-word `FaultDesc` table dispatcher (`helperFaultTable`), placed immediately
    before `.fault_table` so `ADR xWin0, faultTableTarget` is always `< 100 bytes`.
    - Input: `xTmp1 = faultIdx`; for `accessViolation` (`exitCode = 3`), `xTmp2 = runtime faultKind`,
      `xTmp3 = runtime faultVaddr`. -/
def emitArm64FaultTableHelper (b : CodeBuf) (faultTableTarget epCommonTarget : UInt32) : CodeBuf :=
  let b := emitFixupWord b (encAdr xWin0 0#21) faultTableTarget fixupAdr21
  let b := b.emitArm64Word (encodeAddReg64 xWin0 xWin0 xTmp1 0#2 3#6)   -- `&faultTable[faultIdx]`
  let b := b.emitArm64Word (encodeLdr32 xWin1 xWin0 0#12)               -- `haltPc : u32`
  let b := b.emitArm64Word (encodeStr64 xWin1 xCtx 24#12)               -- `ctx->halt_pc` (`+0xC0`)
  let b := b.emitArm64Word (encodeLdrh xWin1 xWin0 2#12)                -- `cuRefund : u16` (`+4`)
  let b := b.emitArm64Word (encodeAddReg64 xCu xCu xWin1)               -- `xCu += cuRefund`
  let b := b.emitArm64Word (encodeLdrb xTmp1 xWin0 6#12)                -- `exitCode : u8` (`+6`)
  let b := b.emitArm64Word (encodeLdrb xWin1 xWin0 7#12)                -- `auxInfo : u8` (`+7`)
  -- If `exitCode == 7` (`syscallAbort`), `ctx->exit_code` was already set by syscall callback!
  let b := b.emitArm64Word (encCmpImm64 xTmp1 7#12)
  let b := b.emitArm64Word (encodeBcond Cond.eq 2#19)
  let b := b.emitArm64Word (encodeStr32 xTmp1 xCtx 24#12)               -- `ctx->exit_code` (`+0x60`)
  -- If `exitCode == 3` (`accessViolation`), store `fault_vaddr`/`fault_len`/`fault_kind`
  let b := b.emitArm64Word (encCmpImm64 xTmp1 3#12)
  let b := b.emitArm64Word (encodeBcond Cond.ne 6#19)
  let b := b.emitArm64Word (encodeStr64 xTmp3 xCtx 31#12)               -- `ctx->fault_vaddr` (`+0xF8`)
  let b := b.emitArm64Word (encodeUbfx64 xWin1 xWin1 0 4)               -- `faultLen = auxInfo & 0xF`
  let b := b.emitArm64Word (encodeStr32 xWin1 xCtx 64#12)               -- `ctx->fault_len` (`+0x100`)
  let b := b.emitArm64Word (encodeStr32 xTmp2 xCtx 65#12)               -- `ctx->fault_kind` (`+0x104`)
  let b := emitBToTarget b epCommonTarget
  -- Non-AV: if `(auxInfo >>> 4) != 0`, write `ctx->fault_kind`
  let b := b.emitArm64Word (encodeUbfx64 xWin1 xWin1 4 4)
  let b := b.emitArm64Word (encodeCbz64 xWin1 2#19)
  let b := b.emitArm64Word (encodeStr32 xWin1 xCtx 65#12)
  emitBToTarget b epCommonTarget

@[simp] theorem emitArm64FaultTableHelper_size (b : CodeBuf) (ft ep : UInt32) :
    (emitArm64FaultTableHelper b ft ep).bytes.size = b.bytes.size + 4 * 22 := by
  simp [emitArm64FaultTableHelper]

/-- Emit shared 11-word pure-OOC table dispatcher (`helperOocPure`), placed immediately before
    `.ooc_pure_table` (`(startPc : u32, blockMaxCu : u32)` 8 B/entry). -/
def emitArm64OocPureHelper (b : CodeBuf) (oocPureTableTarget epOocTarget : UInt32) : CodeBuf :=
  let b := emitFixupWord b (encAdr xWin0 0#21) oocPureTableTarget fixupAdr21
  let b := b.emitArm64Word (encodeAddReg64 xWin0 xWin0 xTmp1 0#2 3#6)   -- `&oocPureTable[idx]`
  let b := b.emitArm64Word (encodeLdr32 xTmp2 xWin0 0#12)               -- `startPc`
  let b := b.emitArm64Word (encodeLdr32 xWin1 xWin0 1#12)               -- `blockMaxCu`
  let b := b.emitArm64Word (encodeAddReg64 xCu xCu xWin1)               -- restore pre-block `xCu`
  let b := b.emitArm64Word (encCmpImm64 xCu 0#12)
  let b := b.emitArm64Word (encodeCsel64 xTmp1 xCu 31#5 Cond.gt)        -- `steps = max(0, xCu)`
  let b := b.emitArm64Word (encodeAddReg64 xTmp1 xTmp2 xTmp1)           -- `haltPc = startPc + steps`
  let b := b.emitArm64Word (encodeStr64 xTmp1 xCtx 24#12)               -- `ctx->halt_pc` (`+0xC0`)
  let b := b.emitArm64Word (encodeCsel64 xCu 31#5 xCu Cond.gt)          -- `xCu' = min(0, xCu)`
  emitBToTarget b epOocTarget

@[simp] theorem emitArm64OocPureHelper_size (b : CodeBuf) (ot ep : UInt32) :
    (emitArm64OocPureHelper b ot ep).bytes.size = b.bytes.size + 4 * 11 := by
  simp [emitArm64OocPureHelper]

/-! ## 3. Shared Compact ARMv8-A Cold `ColdOp64` Bytecode Stepper (`helperColdStep`) -/

/-- Entry stubs for `helperColdOocStep` (placed right before `.ooc_step_table`, 12 B/entry)
    and `helperColdDeoptStep` (placed right before `.deopt_step_table`, 12 B/entry). -/
def emitArm64ColdOocEntry (b : CodeBuf) (oocStepTableTarget helperColdStepTarget : UInt32) : CodeBuf :=
  -- `xTmp1 = idx`; entry at `&tbl + idx * 12 = (poolByteOff : u32, startPc : u32, blockMaxCu : u32)`
  let b := emitFixupWord b (encAdr xWin0 0#21) oocStepTableTarget fixupAdr21
  let b := b.emitArm64Word (encodeAddReg64 xTmp1 xTmp1 xTmp1 0#2 1#6)   -- `idx * 3`
  let b := b.emitArm64Word (encodeAddReg64 xWin0 xWin0 xTmp1 0#2 2#6)   -- `&tbl + idx * 12`
  let b := b.emitArm64Word (encodeLdr32 xTmp1 xWin0 0#12)               -- `poolByteOff`
  let b := b.emitArm64Word (encodeLdr32 xTmp2 xWin0 1#12)               -- `startPc`
  let b := b.emitArm64Word (encodeLdr32 xWin1 xWin0 2#12)               -- `blockMaxCu`
  let b := b.emitArm64Word (encodeAddReg64 xCu xCu xWin1)               -- refund `blockMaxCu`
  let b := b.emitArm64Word (encodeMovz64 xTmp3 0#16 0#2)                -- `mode = 0 (OOC)`
  emitBToTarget b helperColdStepTarget

def emitArm64ColdDeoptEntry (b : CodeBuf) (deoptStepTableTarget helperColdStepTarget : UInt32) : CodeBuf :=
  -- `xTmp1 = idx`; entry at `&tbl + idx * 12 = (poolByteOff : u32, startPc : u32, cuRefundBase : u32)`
  let b := emitFixupWord b (encAdr xWin0 0#21) deoptStepTableTarget fixupAdr21
  let b := b.emitArm64Word (encodeAddReg64 xTmp1 xTmp1 xTmp1 0#2 1#6)   -- `idx * 3`
  let b := b.emitArm64Word (encodeAddReg64 xWin0 xWin0 xTmp1 0#2 2#6)   -- `&tbl + idx * 12`
  let b := b.emitArm64Word (encodeLdr32 xTmp1 xWin0 0#12)               -- `poolByteOff`
  let b := b.emitArm64Word (encodeLdr32 xTmp2 xWin0 1#12)               -- `startPc`
  let b := b.emitArm64Word (encodeLdr32 xWin1 xWin0 2#12)               -- `cuRefundBase`
  let b := b.emitArm64Word (encodeMovz64 xTmp3 1#16 0#2)                -- `mode = 1 (DEOPT)`
  emitBToTarget b helperColdStepTarget

private def emitArm64ColdCase (st : CodeBuf × Array UInt32) (tag : UInt8)
    (body : CodeBuf → CodeBuf) (doneLbl : UInt32) : CodeBuf × Array UInt32 :=
  let (bIn, oIn) := st
  let nextLbl : UInt32 := oIn.size.toUInt32
  let o1 := oIn.push 0
  let b1 := bIn.emitArm64Word (encCmpImm64 xTmp2 (BitVec.ofNat 12 tag.toNat))
  let b2 := emitBcondToTarget b1 Cond.ne nextLbl true
  let b3 := body b2
  let b4 := emitBToTarget b3 doneLbl
  let o2 := o1.set! nextLbl.toNat b4.bytes.size.toUInt32
  (b4, o2)

private def emitArm64ReloadGuestRegs (b : CodeBuf) : CodeBuf :=
  let b := b.emitArm64Word (encodeLdp64Signed (gprOf 0) (gprOf 1) xCtx 0#7)
  let b := b.emitArm64Word (encodeLdp64Signed (gprOf 2) (gprOf 3) xCtx 2#7)
  let b := b.emitArm64Word (encodeLdp64Signed (gprOf 4) (gprOf 5) xCtx 4#7)
  let b := b.emitArm64Word (encodeLdp64Signed (gprOf 6) (gprOf 7) xCtx 6#7)
  let b := b.emitArm64Word (encodeLdp64Signed (gprOf 8) (gprOf 9) xCtx 8#7)
  b.emitArm64Word (encodeLdr64 (gprOf 10) xCtx 10#12)

private def emitArm64ColdAlu64Cases (st : CodeBuf × Array UInt32)
    (lblStoreNext1 lblTrapDivZ lblTrapDivOvf : UInt32) : CodeBuf × Array UInt32 :=
  let st := emitArm64ColdCase st coldOpcAdd64    (fun b => b.emitArm64Word (encodeAddReg64 10#5 10#5 11#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcSub64    (fun b => b.emitArm64Word (encodeSubReg64 10#5 10#5 11#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcSub64Rev (fun b => b.emitArm64Word (encodeSubReg64 10#5 11#5 10#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcMul64    (fun b => b.emitArm64Word (encodeMul64 10#5 10#5 11#5))    lblStoreNext1
  let st := emitArm64ColdCase st coldOpcDiv64 (fun b =>
    let b := emitCbzToTarget b 11#5 lblTrapDivZ true
    b.emitArm64Word (encodeUdiv64 10#5 10#5 11#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcDiv64Zext (fun b =>
    let b := emitCbzToTarget b 9#5 lblTrapDivZ true
    b.emitArm64Word (encodeUdiv64 10#5 10#5 9#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcOr64     (fun b => b.emitArm64Word (encodeOrrReg64 10#5 10#5 11#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcAnd64    (fun b => b.emitArm64Word (encodeAndReg64 10#5 10#5 11#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcLsh64    (fun b => b.emitArm64Word (encodeLslv64 10#5 10#5 11#5))   lblStoreNext1
  let st := emitArm64ColdCase st coldOpcRsh64    (fun b => b.emitArm64Word (encodeLsrv64 10#5 10#5 11#5))   lblStoreNext1
  let st := emitArm64ColdCase st coldOpcNeg64    (fun b => b.emitArm64Word (encodeNeg64 10#5 10#5))         lblStoreNext1
  let st := emitArm64ColdCase st coldOpcMod64 (fun b =>
    let b := emitCbzToTarget b 11#5 lblTrapDivZ true
    let b := b.emitArm64Word (encodeUdiv64 xTmp1 10#5 11#5)
    b.emitArm64Word (encodeMsub64 10#5 xTmp1 11#5 10#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcMod64Zext (fun b =>
    let b := emitCbzToTarget b 9#5 lblTrapDivZ true
    let b := b.emitArm64Word (encodeUdiv64 xTmp1 10#5 9#5)
    b.emitArm64Word (encodeMsub64 10#5 xTmp1 9#5 10#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcXor64    (fun b => b.emitArm64Word (encodeEorReg64 10#5 10#5 11#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcMov64    (fun b => b.emitArm64Word (encodeMovReg64 10#5 11#5))      lblStoreNext1
  let st := emitArm64ColdCase st coldOpcArsh64   (fun b => b.emitArm64Word (encodeAsrv64 10#5 10#5 11#5))   lblStoreNext1
  let st := emitArm64ColdCase st coldOpcSdiv64 (fun b =>
    let b := emitCbzToTarget b 11#5 lblTrapDivZ true
    let b := b.emitArm64Word (encodeAddsImm64 31#5 11#5 1#12)
    let b := b.emitArm64Word (encodeBcond Cond.ne 4#19)
    let b := b.emitArm64Word (encodeMovz64 xTmp1 0x8000#16 3#2)
    let b := b.emitArm64Word (encodeCmpReg64 10#5 xTmp1)
    let b := emitBcondToTarget b Cond.eq lblTrapDivOvf true
    b.emitArm64Word (encodeSdiv64 10#5 10#5 11#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcSmod64 (fun b =>
    let b := emitCbzToTarget b 11#5 lblTrapDivZ true
    let b := b.emitArm64Word (encodeAddsImm64 31#5 11#5 1#12)
    let b := b.emitArm64Word (encodeBcond Cond.ne 4#19)
    let b := b.emitArm64Word (encodeMovz64 xTmp1 0x8000#16 3#2)
    let b := b.emitArm64Word (encodeCmpReg64 10#5 xTmp1)
    let b := emitBcondToTarget b Cond.eq lblTrapDivOvf true
    let b := b.emitArm64Word (encodeSdiv64 xTmp1 10#5 11#5)
    b.emitArm64Word (encodeMsub64 10#5 xTmp1 11#5 10#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcHor64 (fun b =>
    let b := b.emitArm64Word (encodeLslImm64 xTmp1 9#5 32)
    b.emitArm64Word (encodeOrrReg64 10#5 10#5 xTmp1)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcUhmul64 (fun b =>
    let b := b.emitArm64Word (encodeUbfx64 xTmp1 5#5 7 1)
    let b := b.emitArm64Word (encCmpImm64 xTmp1 0#12)
    let b := b.emitArm64Word (encodeCsel64 11#5 9#5 11#5 Cond.eq)
    b.emitArm64Word (encodeUmulh64 10#5 10#5 11#5)) lblStoreNext1
  emitArm64ColdCase st coldOpcShmul64 (fun b => b.emitArm64Word (encodeSmulh64 10#5 10#5 11#5)) lblStoreNext1

private def emitArm64ColdAlu32Cases (st : CodeBuf × Array UInt32)
    (lblAlu32Fin lblTrapDivZ lblTrapDivOvf : UInt32) : CodeBuf × Array UInt32 :=
  let st := emitArm64ColdCase st coldOpcAdd32    (fun b => b.emitArm64Word (encodeAddReg32 10#5 10#5 11#5)) lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcSub32    (fun b => b.emitArm64Word (encodeSubReg32 10#5 10#5 11#5)) lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcSub32Rev (fun b => b.emitArm64Word (encodeSubReg32 10#5 11#5 10#5)) lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcMul32    (fun b => b.emitArm64Word (encodeMul32 10#5 10#5 11#5))    lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcDiv32 (fun b =>
    let b := b.emitArm64Word (encodeMovReg32 xTmp1 11#5)
    let b := emitCbzToTarget b xTmp1 lblTrapDivZ true
    b.emitArm64Word (encodeUdiv32 10#5 10#5 11#5)) lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcOr32     (fun b => b.emitArm64Word (encodeOrrReg32 10#5 10#5 11#5)) lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcAnd32    (fun b => b.emitArm64Word (encodeAndReg32 10#5 10#5 11#5)) lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcLsh32    (fun b => b.emitArm64Word (encodeLslv32 10#5 10#5 11#5))   lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcRsh32    (fun b => b.emitArm64Word (encodeLsrv32 10#5 10#5 11#5))   lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcNeg32    (fun b => b.emitArm64Word (encodeSubReg32 10#5 31#5 10#5)) lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcMod32 (fun b =>
    let b := b.emitArm64Word (encodeMovReg32 xTmp1 11#5)
    let b := emitCbzToTarget b xTmp1 lblTrapDivZ true
    let b := b.emitArm64Word (encodeUdiv32 xTmp1 10#5 11#5)
    b.emitArm64Word (encodeMsub32 10#5 xTmp1 11#5 10#5)) lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcXor32    (fun b => b.emitArm64Word (encodeEorReg32 10#5 10#5 11#5)) lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcMov32    (fun b => b.emitArm64Word (encodeMovReg32 10#5 11#5))      lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcArsh32   (fun b => b.emitArm64Word (encodeAsrv32 10#5 10#5 11#5))   lblAlu32Fin
  let st := emitArm64ColdCase st coldOpcSdiv32 (fun b =>
    let b := b.emitArm64Word (encodeMovReg32 xTmp1 11#5)
    let b := emitCbzToTarget b xTmp1 lblTrapDivZ true
    let b := b.emitArm64Word (encodeAddsImm32 31#5 11#5 1#12)
    let b := b.emitArm64Word (encodeBcond Cond.ne 4#19)
    let b := b.emitArm64Word (encodeMovz32 xTmp1 0x8000#16 1#2)
    let b := b.emitArm64Word (encodeCmpReg32 10#5 xTmp1)
    let b := emitBcondToTarget b Cond.eq lblTrapDivOvf true
    b.emitArm64Word (encodeSdiv32 10#5 10#5 11#5)) lblAlu32Fin
  emitArm64ColdCase st coldOpcSmod32 (fun b =>
    let b := b.emitArm64Word (encodeMovReg32 xTmp1 11#5)
    let b := emitCbzToTarget b xTmp1 lblTrapDivZ true
    let b := b.emitArm64Word (encodeAddsImm32 31#5 11#5 1#12)
    let b := b.emitArm64Word (encodeBcond Cond.ne 4#19)
    let b := b.emitArm64Word (encodeMovz32 xTmp1 0x8000#16 1#2)
    let b := b.emitArm64Word (encodeCmpReg32 10#5 xTmp1)
    let b := emitBcondToTarget b Cond.eq lblTrapDivOvf true
    let b := b.emitArm64Word (encodeSdiv32 xTmp1 10#5 11#5)
    b.emitArm64Word (encodeMsub32 10#5 xTmp1 11#5 10#5)) lblAlu32Fin

private def emitArm64ColdMemAndEndianCases (st : CodeBuf × Array UInt32)
    (lblLoop lblStoreNext1 lblNext1 lblTrapAv helperLoadSlow helperStoreSlow : UInt32) :
    CodeBuf × Array UInt32 :=
  -- LDDW (`0x31`, reads next 8-byte `imm64` from `[x1]`, advances `x1 += 8`, `curPc += 2`)
  let st := emitArm64ColdCase st coldOpcLddw (fun b =>
    let b := b.emitArm64Word (encodeLdr64 10#5 1#5 0#12)
    let b := b.emitArm64Word (encodeAddImm64 1#5 1#5 8#12)
    let b := b.emitArm64Word (encodeAddReg64 xTmp1 xCtx 6#5 0#2 3#6)
    let b := b.emitArm64Word (encodeStr64 10#5 xTmp1 0#12)
    b.emitArm64Word (encodeAddImm64 2#5 2#5 2#12)) lblLoop
  -- Endian (`0x32 .. 0x37`)
  let st := emitArm64ColdCase st coldOpcLe16 (fun b => b.emitArm64Word (encodeUxth64 10#5 10#5))   lblStoreNext1
  let st := emitArm64ColdCase st coldOpcLe32 (fun b => b.emitArm64Word (encodeMovReg32 10#5 10#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcLe64 (fun b => b)                                          lblNext1
  let st := emitArm64ColdCase st coldOpcBe16 (fun b =>
    (b.emitArm64Word (encodeRev16_32 10#5 10#5)).emitArm64Word (encodeUxth64 10#5 10#5)) lblStoreNext1
  let st := emitArm64ColdCase st coldOpcBe32 (fun b => b.emitArm64Word (encodeRev32 10#5 10#5))    lblStoreNext1
  let st := emitArm64ColdCase st coldOpcBe64 (fun b => b.emitArm64Word (encodeRev64 10#5 10#5))    lblStoreNext1
  -- Memory Loads (`LDX`: `0x38 .. 0x3B`)
  let emitLdx (s : CodeBuf × Array UInt32) (tag : UInt8) (w : MemWidth) :=
    emitArm64ColdCase s tag (fun b =>
      let b := b.emitArm64Word (encodeAddReg64 xTmp1 xCtx 7#5 0#2 3#6)
      let b := b.emitArm64Word (encodeLdr64 xTmp1 xTmp1 0#12)
      let b := b.emitArm64Word (encodeAddReg64 xTmp1 xTmp1 8#5)
      let b := b.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2)
      let b := b.emitArm64Word (encodeMovz64 9#5 (BitVec.ofNat 16 w.bytes.toNat) 0#2)
      let b := emitBlToTarget b helperLoadSlow
      let b := emitCbzToTarget b xTmp1 lblTrapAv true
      b.emitArm64Word (encodeLoadWidth w 10#5 xTmp1 0#12)) lblStoreNext1
  let st := emitLdx st coldOpcLdx1 .b1
  let st := emitLdx st coldOpcLdx2 .b2
  let st := emitLdx st coldOpcLdx4 .b4
  let st := emitLdx st coldOpcLdx8 .b8
  -- Memory Stores (`STX`/`STImm`: `0x3C .. 0x3F`, value already in `x11`)
  let emitSt (s : CodeBuf × Array UInt32) (tag : UInt8) (w : MemWidth) :=
    emitArm64ColdCase s tag (fun b =>
      let b := b.emitArm64Word (encodeAddReg64 xTmp1 10#5 8#5)
      let b := b.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2)
      let b := b.emitArm64Word (encodeMovz64 9#5 (BitVec.ofNat 16 w.bytes.toNat) 0#2)
      let b := emitBlToTarget b helperStoreSlow
      let b := emitCbzToTarget b xTmp1 lblTrapAv true
      b.emitArm64Word (encodeStoreWidth w 11#5 xTmp1 0#12)) lblNext1
  let st := emitSt st coldOpcSt1 .b1
  let st := emitSt st coldOpcSt2 .b2
  let st := emitSt st coldOpcSt4 .b4
  emitSt st coldOpcSt8 .b8

/-- Emit the shared ARMv8-A cold `ColdOp64` bytecode stepper (`helperColdStep`), placed immediately
    before `.cold_raw_pool` (`ADR` distance `< 1.5 KiB << 1 MiB`), using symbolic `CodeBuf` target IDs
    allocated in `targetOffs` (zero hand-counted branch offsets!). -/
def emitArm64ColdStepperCore (buf0 : CodeBuf) (targetOffs0 : Array UInt32)
    (coldPoolTarget helperLoadSlow helperStoreSlow epOoc epDiv epAv : UInt32) :
    CodeBuf × Array UInt32 :=
  let allocT (o : Array UInt32) : UInt32 × Array UInt32 := (o.size.toUInt32, o.push 0)
  let (lblLoop, o)       := allocT targetOffs0
  let (lblDeoptCheck, o) := allocT o
  let (lblDecode, o)     := allocT o
  let (lblRhsImm, o)     := allocT o
  let (lblDispatch, o)   := allocT o
  let (lblAlu32Fin, o)   := allocT o
  let (lblStoreNext1, o) := allocT o
  let (lblNext1, o)      := allocT o
  let (lblDeoptDone, o)  := allocT o
  let (lblHaltOoc, o)    := allocT o
  let (lblTrapDivZ, o)   := allocT o
  let (lblTrapDivOvf, o) := allocT o
  let (lblTrapDivCmn, o) := allocT o
  let (lblTrapAv, o)     := allocT o
  -- 1. Spill `r0..r10` into `ctx->regs[0..10]` and save `x30` on host stack.
  let buf := buf0.emitArm64Word (encodeStp64Signed (gprOf 0) (gprOf 1) xCtx 0#7)
  let buf := buf.emitArm64Word (encodeStp64Signed (gprOf 2) (gprOf 3) xCtx 2#7)
  let buf := buf.emitArm64Word (encodeStp64Signed (gprOf 4) (gprOf 5) xCtx 4#7)
  let buf := buf.emitArm64Word (encodeStp64Signed (gprOf 6) (gprOf 7) xCtx 6#7)
  let buf := buf.emitArm64Word (encodeStp64Signed (gprOf 8) (gprOf 9) xCtx 8#7)
  let buf := buf.emitArm64Word (encodeStr64 (gprOf 10) xCtx 10#12)
  let buf := buf.emitArm64Word (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))
  -- 2. Initialize stepper state in `x1..x4` (`x1..x11` are preserved across `helperLoadSlow`/`helperStoreSlow`!).
  let buf := emitFixupWord buf (encAdr 1#5 0#21) coldPoolTarget fixupAdr21
  let buf := buf.emitArm64Word (encodeAddReg64 1#5 1#5 xTmp1)
  let buf := buf.emitArm64Word (encodeMovReg64 2#5 xTmp2)
  let buf := buf.emitArm64Word (encodeMovReg64 3#5 xTmp3)
  let buf := buf.emitArm64Word (encodeMovReg64 4#5 xWin1)
  -- 3. Main loop (`lblLoop`)
  let o := o.set! lblLoop.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeLdrb 5#5 1#5 0#12)                     -- `x5 = rawOpc`
  let buf := emitCbnzToTarget buf 3#5 lblDeoptCheck true                     -- if `mode == 1`, deopt path
  -- OOC mode (`mode == 0`): check `xCu ≤ 0` FIRST
  let buf := buf.emitArm64Word (encCmpImm64 xCu 0#12)
  let buf := emitBcondToTarget buf Cond.le lblHaltOoc true
  let buf := emitCbzToTarget buf 5#5 lblHaltOoc true
  let buf := buf.emitArm64Word (encodeSubImm64 xCu xCu 1#12)
  let buf := emitBToTarget buf lblDecode
  -- DEOPT mode (`mode == 1`): stop on `END (0)`, else decrement `refundRem`
  let o := o.set! lblDeoptCheck.toNat buf.bytes.size.toUInt32
  let buf := emitCbzToTarget buf 5#5 lblDeoptDone true
  let buf := buf.emitArm64Word (encodeSubImm64 4#5 4#5 1#12)
  -- 4. Decode `ColdOp64` header at `[x1]` (`x6=dst, x7=src, x8=sext16(off), x9=immU32, x10=regs[dst], x11=rhs`)
  let o := o.set! lblDecode.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeLdrb xTmp1 1#5 1#12)
  let buf := buf.emitArm64Word (encodeUbfx64 6#5 xTmp1 0 4)
  let buf := buf.emitArm64Word (encodeUbfx64 7#5 xTmp1 4 4)
  let buf := buf.emitArm64Word (encodeLdrh 8#5 1#5 1#12)
  let buf := buf.emitArm64Word (encodeSxth64 8#5 8#5)
  let buf := buf.emitArm64Word (encodeLdr32 9#5 1#5 1#12)
  let buf := buf.emitArm64Word (encodeAddImm64 1#5 1#5 8#12)
  let buf := buf.emitArm64Word (encodeAddReg64 xTmp1 xCtx 6#5 0#2 3#6)
  let buf := buf.emitArm64Word (encodeLdr64 10#5 xTmp1 0#12)
  let buf := buf.emitArm64Word (encodeUbfx64 xTmp1 5#5 7 1)
  let buf := emitCbzToTarget buf xTmp1 lblRhsImm true
  let buf := buf.emitArm64Word (encodeAddReg64 xTmp1 xCtx 7#5 0#2 3#6)
  let buf := buf.emitArm64Word (encodeLdr64 11#5 xTmp1 0#12)
  let buf := emitBToTarget buf lblDispatch
  let o := o.set! lblRhsImm.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeSxtw 11#5 9#5)
  -- 5. Dispatch on canonical 6-bit tag `xTmp2 = rawOpc & 0x3F`
  let o := o.set! lblDispatch.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeUbfx64 xTmp2 5#5 0 6)
  let st := emitArm64ColdAlu64Cases (buf, o) lblStoreNext1 lblTrapDivZ lblTrapDivOvf
  let st := emitArm64ColdAlu32Cases st lblAlu32Fin lblTrapDivZ lblTrapDivOvf
  let (buf, o) := emitArm64ColdMemAndEndianCases st lblLoop lblStoreNext1 lblNext1 lblTrapAv
    helperLoadSlow helperStoreSlow
  let buf := emitBToTarget buf lblHaltOoc
  -- 6. Shared ALU32 sign-extend + store-back + `curPc += 1` tail
  let o := o.set! lblAlu32Fin.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeUbfx64 xTmp1 5#5 6 1)
  let buf := buf.emitArm64Word (encodeCbz64 xTmp1 2#19)
  let buf := buf.emitArm64Word (encodeSxtw 10#5 10#5)
  let o := o.set! lblStoreNext1.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeAddReg64 xTmp1 xCtx 6#5 0#2 3#6)
  let buf := buf.emitArm64Word (encodeStr64 10#5 xTmp1 0#12)
  let o := o.set! lblNext1.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeAddImm64 2#5 2#5 1#12)
  let buf := emitBToTarget buf lblLoop
  -- 7. Clean DEOPT return (`lblDeoptDone`): pop `x30`, reload `r0..r10`, refresh `xFrameTop`, `RET`!
  let o := o.set! lblDeoptDone.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
  let buf := emitArm64ReloadGuestRegs buf
  let buf := buf.emitArm64Word (encodeLdr64 xTmp1 xCtx 15#12)
  let buf := buf.emitArm64Word (encodeMovz64 xTmp2 2#16 2#2)
  let buf := buf.emitArm64Word (encodeSubReg64 xTmp2 (gprOf 10) xTmp2)
  let buf := buf.emitArm64Word (encodeAddReg64 xFrameTop xTmp1 xTmp2)
  let buf := buf.emitArm64Word (encodeRet 30#5)
  -- 8. OOC halt (`lblHaltOoc`): pop `x30`, `ctx->halt_pc := curPc`, reload `r0..r10`, `B epOoc`
  let o := o.set! lblHaltOoc.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
  let buf := buf.emitArm64Word (encodeStr64 2#5 xCtx 24#12)
  let buf := emitArm64ReloadGuestRegs buf
  let buf := emitBToTarget buf epOoc
  -- 9. Division trap (`lblTrapDivZ` / `lblTrapDivOvf`): refund `x4` if `mode == 1`, store `halt_pc` & `fault_kind`, `B epDiv`
  let o := o.set! lblTrapDivZ.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 faultKindDivByZero.toNat) 0#2)
  let buf := emitBToTarget buf lblTrapDivCmn
  let o := o.set! lblTrapDivOvf.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 faultKindDivOverflow.toNat) 0#2)
  let o := o.set! lblTrapDivCmn.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
  let buf := buf.emitArm64Word (encodeCbz64 3#5 2#19)
  let buf := buf.emitArm64Word (encodeAddReg64 xCu xCu 4#5)
  let buf := buf.emitArm64Word (encodeStr64 2#5 xCtx 24#12)
  let buf := buf.emitArm64Word (encodeStr32 xTmp2 xCtx 65#12)
  let buf := emitArm64ReloadGuestRegs buf
  let buf := emitBToTarget buf epDiv
  -- 10. AccessViolation trap (`lblTrapAv`): `xTmp3 = fault_vaddr`, `xTmp2 = fault_kind`, `x9 = fault_len`
  let o := o.set! lblTrapAv.toNat buf.bytes.size.toUInt32
  let buf := buf.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
  let buf := buf.emitArm64Word (encodeCbz64 3#5 2#19)
  let buf := buf.emitArm64Word (encodeAddReg64 xCu xCu 4#5)
  let buf := buf.emitArm64Word (encodeStr64 2#5 xCtx 24#12)
  let buf := buf.emitArm64Word (encodeStr64 xTmp3 xCtx 31#12)
  let buf := buf.emitArm64Word (encodeStr32 9#5 xCtx 64#12)
  let buf := buf.emitArm64Word (encodeStr32 xTmp2 xCtx 65#12)
  let buf := emitArm64ReloadGuestRegs buf
  let buf := emitBToTarget buf epAv
  (buf, o)

#trjitt_verify_axioms emitArm64ResolveWindowExtHelper_size
#trjitt_verify_axioms emitArm64FaultTableHelper_size
#trjitt_verify_axioms emitArm64OocPureHelper_size

end Trjitt.Backend.Arm64ColdStepper
