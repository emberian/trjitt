import Trjitt.Backend.JumpPc
import Trjitt.Backend.ParallelEmit
import Trjitt.Backend.WindowEdges
import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Ir.PackedIr
import Trjitt.Ir.OpClass
import Trjitt.Backend.MachPlan
import Trjitt.Backend.HostSim
import Trjitt.Backend.Arm64EmitCore
import Trjitt.Backend.ColdOp
import Trjitt.Backend.MacroStop
import Trjitt.Backend.X64Replay
import Trjitt.Backend.Arm64ColdStepper
import Trjitt.Backend.Arm64MemRoutine
import Trjitt.Backend.Arm64MemCall

/-!
# Single-Pass Closed-Form `CodeBuf` ARMv8-A Compiler (`Trjitt.Backend.Arm64Emit`)

Single-source ARMv8-A compiler consuming `(PackedIrProg, MachPlan)` and emitting directly into
`FrameSpec.CodeBuf` in ONE O(N) pass (`0` dummy-emit passes, `0` `String` labels, `0` basic-block
duplication, `0` mirror functions):

1. **Exact Closed-Form Word-Count Measures (`measureOpWords`, `measureSliceWords`, `measureBlockWords`):**
   - Proved exact via `emitOpToBuf_size`, `emitSlice_words_eq_measure`, and
     `emitBlock_words_eq_measure` (`#trjitt_verify_axioms`-gated).
2. **`<= 640 KiB` (`163,840`-word) `imm19`-Safe Chunked Islands:**
   - Partitions `plan.blocks` into islands strictly within `±1 MiB` (`imm19` range) so intra-island
     `B.cond`/`CBZ`/`CBNZ` and island-local cold traps are 1 word, while cross-island conditional
     branches lower cleanly to 2-word `B.!cond +2; B target` (`imm26`, `±128 MiB`).
3. **Zero Basic-Block Duplication & Full Conformance:**
   - Shared `helperLoadSlow` / `helperStoreSlow` (4 regions + `v0` stack guard gaps + `ext_regions`),
     shared `helperSyscall`, shared `helperCalleeRet` (callee-pop `BL`/`RET` gated ONLY on
     `plan.hasInternalCalls`), shared `helperResolveCallx` + `.pc_table` (leader-direct / cold
     mid-block `rawText` landing pads), compact `FaultDesc` & `ColdOocBlockDesc` handlers populating
     `halt_pc` (`+0xC0`) and `fault_vaddr`/`fault_len`/`fault_kind` (`+0xF8/+0x100/+0x104`).
-/

namespace Trjitt.Backend.Arm64Emit

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Backend
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.ColdOp
open Trjitt.Backend.Arm64ColdStepper
open Trjitt.Backend.Arm64MemCall
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.ConstDiv
open Trjitt.Tactics.FrameSpec

/-! ## 1. Island & Target-ID Layout Metadata (Zero `String` Labels) -/

/-- Hard `imm19`-safe island word budget (`140,000` hot words = `560 KiB`, leaving `> 80 KiB`
    headroom for the island's cold footer inside the `<= 640 KiB` / `163,840`-word island cap). -/
abbrev arm64IslandHotCapWords : Nat := 140000
abbrev arm64IslandMaxWords    : Nat := 163840

/-- The fault targets of one slot, as `EmitEnv` names them. -/
structure TrapTargets where
  divZero : UInt32
  divOvf : UInt32
  avLoad : UInt32
  avStore : UInt32
  callDepth : UInt32
  invalidCall : UInt32
  sysAbort : UInt32
  deriving Inhabited

/-- Target-ID layout shared across block/op emission and single-pass `applyArm64Fixups`.
    Every jump/call/ADR target is a dense `UInt32` index into `targetWordOffs`. -/
structure EmitEnv where
  ver              : Version
  cfg              : AgaveConfig
  numSlots         : Nat
  hasInternalCalls : Bool
  hasSyscalls      : Bool
  hasCallReg       : Bool
  -- Shared epilogue & runtime helper target IDs (`imm26`-reachable from any island)
  epOk             : UInt32
  epOoc            : UInt32
  epDiv            : UInt32
  epAv             : UInt32
  epCallDepth      : UInt32
  epInvalidCall    : UInt32
  epOverrun        : UInt32
  epSyscallAbort   : UInt32
  helperLoadSlow   : UInt32
  helperStoreSlow  : UInt32
  helperSyscall    : UInt32
  helperCalleeRet  : UInt32
  helperCallx      : UInt32
  pcTableTarget    : UInt32
  -- Branch targets depend on the destination. Fault targets are already resolved for this slot.
  pcToBlockId      : Nat → UInt32
  isNearBlock      : UInt32 → Bool
  bitNear          : UInt32 → Bool := fun _ => false
  traps            : TrapTargets
  coldDeopt        : UInt32
  -- Shared `ext_regions` window-guard fast-path targets (`useIndexedWin` selects 10-word table guard)
  helperWinExtLoad  : UInt32 := 0
  helperWinExtStore : UInt32 := 0
  useWinExt         : Bool := false
  useIndexedWin     : Bool := false
  isInvalidCallImm  : UInt32 → Bool := fun _ => false
  memCallStub       : Option UInt32 := none

-- Keep the PC-indexed interface used by the slot proofs. No function is stored per target.
@[inline] def EmitEnv.divZeroStubOf (e : EmitEnv) (_ : Nat) := e.traps.divZero
@[inline] def EmitEnv.divOvfStubOf (e : EmitEnv) (_ : Nat) := e.traps.divOvf
@[inline] def EmitEnv.avLoadStubOf (e : EmitEnv) (_ : Nat) := e.traps.avLoad
@[inline] def EmitEnv.avStoreStubOf (e : EmitEnv) (_ : Nat) := e.traps.avStore
@[inline] def EmitEnv.callDepthStubOf (e : EmitEnv) (_ : Nat) := e.traps.callDepth
@[inline] def EmitEnv.invalidCallOf (e : EmitEnv) (_ : Nat) := e.traps.invalidCall
@[inline] def EmitEnv.syscallAbortOf (e : EmitEnv) (_ : Nat) := e.traps.sysAbort
@[inline] def EmitEnv.memCallStubOf (e : EmitEnv) (_ : Nat) := e.memCallStub
@[inline] def EmitEnv.coldDeoptOf (e : EmitEnv) (_ : UInt32) := e.coldDeopt

/-- Compute `pubkeyEqBranch` target PC `((pc : Int) + spanSlots + branchOff.toInt).toNat`
    (pinned ABI: `= pc_last + 1 + branchOff`). -/
@[inline] def pubkeyTargetPcOf (pc : Nat) (spanSlots : UInt8) (arg1 : UInt32) : Nat :=
  ((pc : Int) + spanSlots.toNat + (Int16.ofUInt16 arg1.toUInt16).toInt).toNat

/-! ## 2. 32-Bit & 64-Bit Branch, Call, Syscall, Slow Memory & `Op` Emitters + Exact Measures -/

/-- Exact closed-form word count for `emitCmp32FlagsToBuf` (1-word 32-bit `#imm12` fast path!). -/
@[inline] def measureCmp32FlagsWords (cond : JmpCond) (isImm : Bool) (cmpImm : Int32) : Nat :=
  if isImm then
    let u32 := cmpImm.toUInt32
    if cond == .set then
      measureMovImm64Words u32.toUInt64 + 1
    else
      if u32.toNat < 4096 then 1
      else measureMovImm64Words u32.toUInt64 + 1
  else 1

/-- Emit 32-bit `CMP W` / `TST W` setting ARMv8-A NZCV flags (`1` word for `0 ≤ u32 < 4096`!). -/
def emitCmp32FlagsToBuf (b : CodeBuf) (cond : JmpCond) (lhs : BitVec 5)
    (isImm : Bool) (rhs : BitVec 5) (cmpImm : Int32) : CodeBuf × BitVec 4 :=
  if isImm then
    let u32 := cmpImm.toUInt32
    if cond == .set then
      let b1 := emitMovImm64ToBuf b xTmp1 u32.toUInt64
      (b1.emitArm64Word (encodeTstReg32 lhs xTmp1), Cond.ne)
    else if u32.toNat < 4096 then
      (b.emitArm64Word (encodeCmpImm32 lhs (BitVec.ofNat 12 u32.toNat)), jmpCondToArmCond cond)
    else
      let b1 := emitMovImm64ToBuf b xTmp1 u32.toUInt64
      (b1.emitArm64Word (encodeCmpReg32 lhs xTmp1), jmpCondToArmCond cond)
  else
    if cond == .set then
      (b.emitArm64Word (encodeTstReg32 lhs rhs), Cond.ne)
    else
      (b.emitArm64Word (encodeCmpReg32 lhs rhs), jmpCondToArmCond cond)

@[simp] theorem emitCmp32FlagsToBuf_size (b : CodeBuf) (cond : JmpCond) (lhs : BitVec 5)
    (isImm : Bool) (rhs : BitVec 5) (cmpImm : Int32) :
    (emitCmp32FlagsToBuf b cond lhs isImm rhs cmpImm).1.bytes.size =
      b.bytes.size + 4 * measureCmp32FlagsWords cond isImm cmpImm := by
  unfold emitCmp32FlagsToBuf measureCmp32FlagsWords
  dsimp only
  cases isImm
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> simp
  · simp only [↓reduceIte]
    split
    · simp; omega
    · split <;> simp <;> omega

/-- Measure slow-path memory load (`BL helperLoadSlow` -> `CBZ xTmp1, avStub` -> `LDR*`). -/
@[inline] def measureSlowLoadWords (src : Reg) (off : Int16) : Nat :=
  measureAddImm64DeltaWords xTmp1 (gprOf src) (Int32.ofInt off.toInt) + 6

/-- Emit compact slow-path `ldx` calling shared `helperLoadSlow` (supports 4 regions + stack gaps + `ext_regions`). -/
def emitSlowLoadToBuf (b : CodeBuf) (env : EmitEnv) (w : MemWidth) (dst src : Reg)
    (off : Int16) (avStub : UInt32) : CodeBuf :=
  let b1 := emitAddImm64DeltaToBuf b xTmp1 (gprOf src) (Int32.ofInt off.toInt)
  let b2 := b1.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2)
  let b3 := b2.emitArm64Word (encodeStp64Pre 30#5 xTmp1 31#5 (BitVec.ofInt 7 (-2)))
  let b4 := emitBlToTarget b3 env.helperLoadSlow
  let b5 := b4.emitArm64Word (encodeLdp64Post 30#5 xTmp3 31#5 2#7)
  let b6 := emitCbzToTarget b5 xTmp1 avStub true
  b6.emitArm64Word (encodeLoadWidth w (gprOf dst) xTmp1 0#12)

@[simp] theorem emitSlowLoadToBuf_size (b : CodeBuf) (env : EmitEnv) (w : MemWidth)
    (dst src : Reg) (off : Int16) (av : UInt32) :
    (emitSlowLoadToBuf b env w dst src off av).bytes.size =
      b.bytes.size + 4 * measureSlowLoadWords src off := by
  unfold emitSlowLoadToBuf measureSlowLoadWords
  simp [measureBcondWords]; omega

/-- Measure slow-path register store (`BL helperStoreSlow` -> `CBZ xTmp1, avStub` -> `STR*`). -/
@[inline] def measureSlowStoreRegWords (dst : Reg) (off : Int16) : Nat :=
  measureAddImm64DeltaWords xTmp1 (gprOf dst) (Int32.ofInt off.toInt) + 6

/-- Emit compact slow-path `stx` calling shared `helperStoreSlow`. -/
def emitSlowStoreRegToBuf (b : CodeBuf) (env : EmitEnv) (w : MemWidth) (dst src : Reg)
    (off : Int16) (avStub : UInt32) : CodeBuf :=
  let b1 := emitAddImm64DeltaToBuf b xTmp1 (gprOf dst) (Int32.ofInt off.toInt)
  let b2 := b1.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2)
  let b3 := b2.emitArm64Word (encodeStp64Pre 30#5 xTmp1 31#5 (BitVec.ofInt 7 (-2)))
  let b4 := emitBlToTarget b3 env.helperStoreSlow
  let b5 := b4.emitArm64Word (encodeLdp64Post 30#5 xTmp3 31#5 2#7)
  let b6 := emitCbzToTarget b5 xTmp1 avStub true
  b6.emitArm64Word (encodeStoreWidth w (gprOf src) xTmp1 0#12)

@[simp] theorem emitSlowStoreRegToBuf_size (b : CodeBuf) (env : EmitEnv) (w : MemWidth)
    (dst src : Reg) (off : Int16) (av : UInt32) :
    (emitSlowStoreRegToBuf b env w dst src off av).bytes.size =
      b.bytes.size + 4 * measureSlowStoreRegWords dst off := by
  unfold emitSlowStoreRegToBuf measureSlowStoreRegWords
  simp [measureBcondWords]; omega

/-- Measure slow-path immediate store (`XZR` when `imm == 0`). -/
@[inline] def measureSlowStoreImmWords (dst : Reg) (off : Int16) (imm : Int32) : Nat :=
  measureAddImm64DeltaWords xTmp1 (gprOf dst) (Int32.ofInt off.toInt) + 6 +
    (if imm == 0 then 0 else measureMovImm64Words (sext32To64 imm))

/-- Emit compact slow-path `stImm` calling shared `helperStoreSlow`. -/
def emitSlowStoreImmToBuf (b : CodeBuf) (env : EmitEnv) (w : MemWidth) (dst : Reg)
    (off : Int16) (imm : Int32) (avStub : UInt32) : CodeBuf :=
  let b1 := emitAddImm64DeltaToBuf b xTmp1 (gprOf dst) (Int32.ofInt off.toInt)
  let b2 := b1.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2)
  let b3 := b2.emitArm64Word (encodeStp64Pre 30#5 xTmp1 31#5 (BitVec.ofInt 7 (-2)))
  let b4 := emitBlToTarget b3 env.helperStoreSlow
  let b5 := b4.emitArm64Word (encodeLdp64Post 30#5 xTmp3 31#5 2#7)
  let b6 := emitCbzToTarget b5 xTmp1 avStub true
  if imm == 0 then
    b6.emitArm64Word (encodeStoreWidth w 31#5 xTmp1 0#12)
  else
    let b7 := emitMovImm64ToBuf b6 xTmp2 (sext32To64 imm)
    b7.emitArm64Word (encodeStoreWidth w xTmp2 xTmp1 0#12)

@[simp] theorem emitSlowStoreImmToBuf_size (b : CodeBuf) (env : EmitEnv) (w : MemWidth)
    (dst : Reg) (off : Int16) (imm : Int32) (av : UInt32) :
    (emitSlowStoreImmToBuf b env w dst off imm av).bytes.size =
      b.bytes.size + 4 * measureSlowStoreImmWords dst off imm := by
  unfold emitSlowStoreImmToBuf measureSlowStoreImmWords
  split <;> simp [measureBcondWords] <;> omega

/-- Stack frame bump per internal call (`0` on v1/v2 dynamic frames; `2*F` with gaps; `F` otherwise). -/
@[inline] def callStackBumpBytes (ver : Version) (cfg : AgaveConfig) : Nat :=
  if ver.manualStackFrameBump then 0
  else if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize
  else cfg.stackFrameSize

/-- Four paired stores, increment call depth, then advance the stack pointers. -/
@[inline] def measureCallFrameWords (ver : Version) (cfg : AgaveConfig) : Nat :=
  let bump := callStackBumpBytes ver cfg
  5 + (if bump == 0 then 0
       else if bump < 4096 then 2
       else if bump % 4096 == 0 && bump / 4096 < 4096 then 2
       else measureMovImm64Words (UInt64.ofNat bump) + 2)

@[inline] def measureCallPushWords (ver : Version) (cfg : AgaveConfig) : Nat :=
  measureCallDepthCheckWords cfg + measureCallFrameWords ver cfg

/-- Push the callee-pop frame once the caller has checked depth. -/
def emitCallFrameToBuf (b2 : CodeBuf) (ver : Version) (cfg : AgaveConfig) : CodeBuf :=
  -- Push 64-byte 16-byte-aligned frame (`[SP+0..47]` popped by callee, `[SP+48..63]` popped after `BL`)
  let b3 := b2.emitArm64Word (encodeStp64Pre (gprOf 6) (gprOf 7) 31#5 (BitVec.ofInt 7 (-8)))
  let b4 := b3.emitArm64Word (encodeStp64Signed (gprOf 8) (gprOf 9) 31#5 2#7)
  let b5 := b4.emitArm64Word (encodeStp64Signed (gprOf 10) xFrameTop 31#5 4#7)
  let b6 := b5.emitArm64Word (encodeStp64Signed 30#5 31#5 31#5 6#7)
  let b7 := b6.emitArm64Word (encodeAddImm64 xCallDepth xCallDepth 1#12)
  let bump := callStackBumpBytes ver cfg
  if bump == 0 then b7
  else if bump < 4096 then
    let imm := BitVec.ofNat 12 bump
    (b7.emitArm64Word (encodeAddImm64 (gprOf 10) (gprOf 10) imm)).emitArm64Word
      (encodeAddImm64 xFrameTop xFrameTop imm)
  else if bump % 4096 == 0 && bump / 4096 < 4096 then
    let imm := BitVec.ofNat 12 (bump / 4096)
    (b7.emitArm64Word (encodeAddImm64 (gprOf 10) (gprOf 10) imm 1#1)).emitArm64Word
      (encodeAddImm64 xFrameTop xFrameTop imm 1#1)
  else
    let b8 := emitMovImm64ToBuf b7 xTmp2 (UInt64.ofNat bump)
    let b9 := b8.emitArm64Word (encodeAddReg64 (gprOf 10) (gprOf 10) xTmp2)
    b9.emitArm64Word (encodeAddReg64 xFrameTop xFrameTop xTmp2)

@[simp] theorem emitCallFrameToBuf_size (b : CodeBuf) (ver : Version) (cfg : AgaveConfig) :
    (emitCallFrameToBuf b ver cfg).bytes.size = b.bytes.size + 4 * measureCallFrameWords ver cfg := by
  unfold emitCallFrameToBuf measureCallFrameWords
  dsimp only
  split
  · simp
  · split
    · simp
    · split <;> simp <;> omega

/-- Direct calls check depth immediately before pushing. Indirect calls must
    check it before resolving the target and only push on successful resolution. -/
def emitCallPushToBuf (b : CodeBuf) (ver : Version) (cfg : AgaveConfig) (depthStub : UInt32) : CodeBuf :=
  emitCallFrameToBuf (emitCallDepthCheckToBuf b cfg depthStub) ver cfg

@[simp] theorem emitCallPushToBuf_size (b : CodeBuf) (ver : Version) (cfg : AgaveConfig)
    (ds : UInt32) :
    (emitCallPushToBuf b ver cfg ds).bytes.size = b.bytes.size + 4 * measureCallPushWords ver cfg := by
  simp only [emitCallPushToBuf, emitCallFrameToBuf_size, emitCallDepthCheckToBuf_size, measureCallPushWords]
  omega

/-- Emit shared 5-word callee-pop return helper (`helperCalleeRet`, matching `LNSym` `stepper_RET`!). -/
def emitCalleeRetHelperToBuf (b : CodeBuf) : CodeBuf :=
  let b1 := b.emitArm64Word (encodeSubImm64 xCallDepth xCallDepth 1#12)
  let b2 := b1.emitArm64Word (encodeLdp64Signed (gprOf 10) xFrameTop 31#5 4#7)
  let b3 := b2.emitArm64Word (encodeLdp64Signed (gprOf 8) (gprOf 9) 31#5 2#7)
  let b4 := b3.emitArm64Word (encodeLdp64Post (gprOf 6) (gprOf 7) 31#5 6#7)
  b4.emitArm64Word (encodeRet 30#5)

@[simp] theorem emitCalleeRetHelperToBuf_size (b : CodeBuf) :
    (emitCalleeRetHelperToBuf b).bytes.size = b.bytes.size + 4 * 5 := by
  simp [emitCalleeRetHelperToBuf]

def measureImmJcc (is32 : Bool) (cond : JmpCond) (imm : Int32) (near : Bool) : Nat :=
  (if zeroTest cond imm then 0 else if is32 then measureCmp32FlagsWords cond true imm
   else measureCmp64FlagsWords cond true imm) + measureBcondWords near

def emitImmJcc (b : CodeBuf) (is32 : Bool) (cond : JmpCond) (dst : Reg) (imm : Int32)
    (tgt : UInt32) (near : Bool) : CodeBuf :=
  if zeroTest cond imm then emitZeroBranch b is32 (cond == .ne) (gprOf dst) tgt near
  else
    let (b1, cc) := if is32 then emitCmp32FlagsToBuf b cond (gprOf dst) true 31#5 imm
                    else emitCmp64FlagsToBuf b cond (gprOf dst) true 31#5 imm
    emitBcondToTarget b1 cc tgt near

@[simp] theorem emitImmJcc_size (b : CodeBuf) (is32 : Bool) (cond : JmpCond) (dst : Reg)
    (imm : Int32) (tgt : UInt32) (near : Bool) :
    (emitImmJcc b is32 cond dst imm tgt near).bytes.size =
      b.bytes.size + 4 * measureImmJcc is32 cond imm near := by
  cases is32 <;> cases h : zeroTest cond imm <;> simp [emitImmJcc, measureImmJcc, h] <;> omega

/-- Exact word count for `emitFusedAndTest`. -/
def measureFusedAndTest (is32 isImm : Bool) (cond : JmpCond) (aluImm cmpImm : Int32)
    (near : Bool) : Nat :=
  (if isImm then
      measureMovImm64Words (if is32 then aluImm.toUInt32.toUInt64 else sext32To64 aluImm)
    else 0) + 1 +
  (if zeroTest cond cmpImm then 0
    else if is32 then measureCmp32FlagsWords cond true cmpImm
    else measureCmp64FlagsWords cond true cmpImm) + measureBcondWords near

/-- Branch of a `fusedCmpBranch` whose ALU op is `and`, writing no guest register. With `a` the
    value of `dst` and `b` the immediate or the value of `src`, it compares `a &&& b` against
    `cmpImm`. For `eq`/`ne` against zero: `TST dst, b` then `B.EQ`/`B.NE`. Any other comparison
    forms `a &&& b` in the scratch `xTmp2` and compares that. An immediate goes to `xTmp1`. -/
def emitFusedAndTest (b : CodeBuf) (is32 isImm : Bool) (cond : JmpCond) (dst src : Reg)
    (aluImm cmpImm : Int32) (tgt : UInt32) (near : Bool) : CodeBuf :=
  let rd := gprOf dst
  let b1 :=
    if isImm then
      emitMovImm64ToBuf b xTmp1 (if is32 then aluImm.toUInt32.toUInt64 else sext32To64 aluImm)
    else b
  let rm := if isImm then xTmp1 else gprOf src
  if zeroTest cond cmpImm then
    let b2 := b1.emitArm64Word (if is32 then encodeTstReg32 rd rm else encodeTstReg64 rd rm)
    emitBcondToTarget b2 (if cond == .ne then Cond.ne else Cond.eq) tgt near
  else
    let b2 := b1.emitArm64Word (if is32 then encodeAndReg32 xTmp2 rd rm else encodeAndReg64 xTmp2 rd rm)
    let fl := if is32 then emitCmp32FlagsToBuf b2 cond xTmp2 true 31#5 cmpImm
              else emitCmp64FlagsToBuf b2 cond xTmp2 true 31#5 cmpImm
    emitBcondToTarget fl.1 fl.2 tgt near

@[simp] theorem emitFusedAndTest_size (b : CodeBuf) (is32 isImm : Bool) (cond : JmpCond)
    (dst src : Reg) (aluImm cmpImm : Int32) (tgt : UInt32) (near : Bool) :
    (emitFusedAndTest b is32 isImm cond dst src aluImm cmpImm tgt near).bytes.size =
      b.bytes.size + 4 * measureFusedAndTest is32 isImm cond aluImm cmpImm near := by
  cases is32 <;> cases isImm <;> cases h : zeroTest cond cmpImm <;>
    simp [emitFusedAndTest, measureFusedAndTest, h] <;> omega

/-- Exact closed-form word count for `emitOpToBuf` covering ALL 30 `IrOpView` constructors. -/
def measureOpWords (env : EmitEnv) (pc : Nat) (op : IrOpView) : Nat :=
  match op with
  | .empty => 1
  | .nop _ => 0
  | .alu64Imm aop dst imm => if dst == 10 && aop == .add then measureFrameBumpWords imm else measureAlu64ImmWords env.ver aop imm
  | .alu64Reg aop dst src => measureAlu64RegWords aop dst src
  | .alu32Imm aop _ imm => measureAlu32ImmWords env.ver aop imm
  | .alu32Reg aop _ _ => measureAlu32RegWords env.ver aop
  | .endian k _ => measureEndianWords k
  | .lddw _ imm64 => measureMovImm64Words imm64
  | .ldx _ _ src off => measureSlowLoadWords src off
  | .stx _ dst _ off => measureSlowStoreRegWords dst off
  | .stImm _ dst off imm => measureSlowStoreImmWords dst off imm
  | .ja _ => 1
  | .jcc64Imm cond _ off imm =>
    let near := env.isNearBlock (env.pcToBlockId (jumpPcOf pc off))
    measureImmJcc false cond imm near
  | .jcc64Reg cond _ _ off =>
    let near := env.isNearBlock (env.pcToBlockId (jumpPcOf pc off))
    measureCmp64FlagsWords cond false 0 + measureBcondWords near
  | .jcc32Imm cond _ off imm =>
    let near := env.isNearBlock (env.pcToBlockId (jumpPcOf pc off))
    measureImmJcc true cond imm near
  | .jcc32Reg cond _ _ off =>
    let near := env.isNearBlock (env.pcToBlockId (jumpPcOf pc off))
    measureCmp32FlagsWords cond false 0 + measureBcondWords near
  | .callImm targetPc =>
    if env.isInvalidCallImm targetPc then 1
    else match env.memCallStubOf pc with
      | some _ => measureCallDepthCheckWords env.cfg + 3
      | none => measureCallPushWords env.ver env.cfg + 2  -- `BL target` + `LDP x30, xzr, [SP], #16`
  | .callSyscall shash =>
    -- `STP x30, xzr, [SP, #-16]!` + `movImm xTmp1, shash` + `BL helperSyscall` + `LDP x30, xzr` + `CBNZ`
    measureMovImm64Words shash.toUInt64 + 4
  | .callReg _ =>
    measureCallDepthCheckWords env.cfg + 5 + measureCallFrameWords env.ver env.cfg + 2
  | .exit =>
    -- Leaf exit (`!hasInternalCalls`): `movImm halt_pc` + `STR halt_pc` + `B epOk`
    -- Internal-call exit: `CBZ xCallDepth, +2; B helperCalleeRet` (2w) + leaf exit!
    (if env.hasInternalCalls then 2 else 0) + measureMovImm64Words (UInt64.ofNat pc) + 2
  | .frameBump delta => measureFrameBumpWords delta
  | .fastFrameLoad w _ off =>
    match frameAddr (fixedFrame4K env.ver env.cfg) w off with
    | .signed v => measureFastFrameLoadWords v
    | .scaled d => measureFastWinAccessWords w d
  | .fastFrameStoreReg w _ off =>
    match frameAddr (fixedFrame4K env.ver env.cfg) w off with
    | .signed v => measureFastFrameStoreRegWords v
    | .scaled d => measureFastWinAccessWords w d
  | .fastFrameStoreImm w off imm =>
    match frameAddr (fixedFrame4K env.ver env.cfg) w off with
    | .signed v => measureFastFrameStoreImmWords v imm
    | .scaled d => measureFastWinStoreImmWords w d imm
  | .checkedWindow _ _ _ _ _ => 0  -- lowered via `SliceKind` `WindowGuardPlan` at slice entry
  | .fastWinLoad _ w _ _ _ delta => measureFastWinAccessWords w delta.toNat
  | .fastWinStoreReg _ w _ _ _ delta => measureFastWinAccessWords w delta.toNat
  | .fastWinStoreImm _ w _ _ delta imm => measureFastWinStoreImmWords w delta.toNat imm
  | .fusedCmpBranch is32 isImm aluOp cond dst src brOff aluImm cmpImm =>
    let tgt := env.pcToBlockId (jumpPcOf (pc + 1) brOff)
    if isImm && aluOp == .and && aluImm == 1 && zeroTest cond cmpImm then
      measureBcondWords (env.bitNear tgt)
    else if !fusedWritesDst aluOp then
      measureFusedAndTest is32 isImm cond aluImm cmpImm (env.isNearBlock tgt)
    else
      let aluW :=
        if is32 then
          if isImm then measureAlu32ImmWords env.ver aluOp aluImm
          else measureAlu32RegWords env.ver aluOp
        else
          if isImm then measureAlu64ImmWords env.ver aluOp aluImm
          else measureAlu64RegWords aluOp dst src
      aluW + measureImmJcc is32 cond cmpImm (env.isNearBlock tgt)
  | .macroOp kind spanSlots cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 =>
    let near :=
      if kind == .pubkeyEqBranch then
        env.isNearBlock (env.pcToBlockId (pubkeyTargetPcOf pc spanSlots arg1))
      else true
    measureMacroWords kind cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 near

/-- Single-source ARMv8-A emitter for one `IrOpView` directly into `CodeBuf`. -/
def emitOpToBuf (b : CodeBuf) (env : EmitEnv) (pc : Nat) (op : IrOpView) : CodeBuf :=
  match op with
  | .empty => emitBToTarget b (env.invalidCallOf pc)
  | .nop _ => b
  | .alu64Imm aop dst imm =>
    -- `add64 r10, imm` moves the frame of a version with manual frames, and the pinned frame register with it.
    if dst == 10 && aop == .add then emitFrameBumpToBuf b imm
    else emitAlu64ImmToBuf b env.ver aop dst imm (env.divZeroStubOf pc) (env.divOvfStubOf pc)
  | .alu64Reg aop dst src =>
    emitAlu64RegToBuf b aop dst src (env.divZeroStubOf pc) (env.divOvfStubOf pc)
  | .alu32Imm aop dst imm =>
    emitAlu32ImmToBuf b env.ver aop dst imm (env.divZeroStubOf pc) (env.divOvfStubOf pc)
  | .alu32Reg aop dst src =>
    emitAlu32RegToBuf b env.ver aop dst src (env.divZeroStubOf pc) (env.divOvfStubOf pc)
  | .endian k dst => emitEndianToBuf b k dst
  | .lddw dst imm64 => emitMovImm64ToBuf b (gprOf dst) imm64
  | .ldx w dst src off => emitSlowLoadToBuf b env w dst src off (env.avLoadStubOf pc)
  | .stx w dst src off => emitSlowStoreRegToBuf b env w dst src off (env.avStoreStubOf pc)
  | .stImm w dst off imm => emitSlowStoreImmToBuf b env w dst off imm (env.avStoreStubOf pc)
  | .ja off => emitBToTarget b (env.pcToBlockId (jumpPcOf pc off))
  | .jcc64Imm cond dst off imm =>
    let tgt := env.pcToBlockId (jumpPcOf pc off)
    let near := env.isNearBlock tgt
    emitImmJcc b false cond dst imm tgt near
  | .jcc64Reg cond dst src off =>
    let tgt := env.pcToBlockId (jumpPcOf pc off)
    let near := env.isNearBlock tgt
    let (b1, armCond) := emitCmp64FlagsToBuf b cond (gprOf dst) false (gprOf src) 0
    emitBcondToTarget b1 armCond tgt near
  | .jcc32Imm cond dst off imm =>
    let tgt := env.pcToBlockId (jumpPcOf pc off)
    let near := env.isNearBlock tgt
    emitImmJcc b true cond dst imm tgt near
  | .jcc32Reg cond dst src off =>
    let tgt := env.pcToBlockId (jumpPcOf pc off)
    let near := env.isNearBlock tgt
    let (b1, armCond) := emitCmp32FlagsToBuf b cond (gprOf dst) false (gprOf src) 0
    emitBcondToTarget b1 armCond tgt near
  | .callImm targetPc =>
    if env.isInvalidCallImm targetPc then
      emitBToTarget b (env.invalidCallOf pc)
    else match env.memCallStubOf pc with
      | some stubId =>
        let b1 := emitCallDepthCheckToBuf b env.cfg (env.callDepthStubOf pc)
        let b2 := b1.emitArm64Word (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))
        let b3 := emitBlToTarget b2 stubId
        b3.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
      | none =>
        let b1 := emitCallPushToBuf b env.ver env.cfg (env.callDepthStubOf pc)
        let b2 := emitBlToTarget b1 (env.pcToBlockId targetPc.toNat)
        b2.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
  | .callSyscall shash =>
    let b1 := b.emitArm64Word (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))
    let b2 := emitMovImm64ToBuf b1 xTmp1 shash.toUInt64
    let b3 := emitBlToTarget b2 env.helperSyscall
    let b4 := b3.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
    emitCbnzToTarget b4 xTmp1 (env.syscallAbortOf pc) true
  | .callReg reg =>
    -- Agave priority: check `callDepth` BEFORE target validation!
    let b1 := emitCallDepthCheckToBuf b env.cfg (env.callDepthStubOf pc)
    let b2 := b1.emitArm64Word (encodeMovReg64 xTmp1 (gprOf reg))
    let b3 := b2.emitArm64Word (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))
    let b4 := emitBlToTarget b3 env.helperCallx
    let b5 := b4.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
    let b6 := emitCbzToTarget b5 xTmp1 (env.invalidCallOf pc) true
    let b7 := emitCallFrameToBuf b6 env.ver env.cfg
    let b8 := b7.emitArm64Word (encodeBlr xTmp1)
    b8.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
  | .exit =>
    let b0 :=
      if env.hasInternalCalls then
        let ba := b.emitArm64Word (encodeCbz64 xCallDepth 2#19)
        emitBToTarget ba env.helperCalleeRet
      else b
    let b1 := emitMovImm64ToBuf b0 xTmp1 (UInt64.ofNat pc)
    let b2 := b1.emitArm64Word (encodeStr64 xTmp1 xCtx 24#12)
    emitBToTarget b2 env.epOk
  | .frameBump delta => emitFrameBumpToBuf b delta
  | .fastFrameLoad w dst off =>
    match frameAddr (fixedFrame4K env.ver env.cfg) w off with
    | .signed v => emitFastFrameLoadToBuf b w dst v
    | .scaled d => emitFastWinLoadToBuf b xFrameTop w (gprOf dst) d
  | .fastFrameStoreReg w src off =>
    match frameAddr (fixedFrame4K env.ver env.cfg) w off with
    | .signed v => emitFastFrameStoreRegToBuf b w src v
    | .scaled d => emitFastWinStoreRegToBuf b xFrameTop w (gprOf src) d
  | .fastFrameStoreImm w off imm =>
    match frameAddr (fixedFrame4K env.ver env.cfg) w off with
    | .signed v => emitFastFrameStoreImmToBuf b w v imm
    | .scaled d => emitFastWinStoreImmToBuf b xFrameTop w d imm
  | .checkedWindow _ _ _ _ _ => b
  | .fastWinLoad ws w dst _ _ delta => emitFastWinLoadToBuf b (winRegOf ws) w (gprOf dst) delta.toNat
  | .fastWinStoreReg ws w _ src _ delta => emitFastWinStoreRegToBuf b (winRegOf ws) w (gprOf src) delta.toNat
  | .fastWinStoreImm ws w _ _ delta imm => emitFastWinStoreImmToBuf b (winRegOf ws) w delta.toNat imm
  | .fusedCmpBranch is32 isImm aluOp cond dst src brOff aluImm cmpImm =>
    let tgt := env.pcToBlockId (jumpPcOf (pc + 1) brOff)
    if isImm && aluOp == .and && aluImm == 1 && zeroTest cond cmpImm then
      emitBitBranch b (cond == .ne) (gprOf dst) tgt (env.bitNear tgt)
    else if !fusedWritesDst aluOp then
      -- `and` only tests: flags for the branch, no guest register written.
      emitFusedAndTest b is32 isImm cond dst src aluImm cmpImm tgt (env.isNearBlock tgt)
    else
      let b1 :=
        if is32 then
          if isImm then emitAlu32ImmToBuf b env.ver aluOp dst aluImm (env.divZeroStubOf pc) (env.divOvfStubOf pc)
          else emitAlu32RegToBuf b env.ver aluOp dst src (env.divZeroStubOf pc) (env.divOvfStubOf pc)
        else
          if isImm then emitAlu64ImmToBuf b env.ver aluOp dst aluImm (env.divZeroStubOf pc) (env.divOvfStubOf pc)
          else emitAlu64RegToBuf b aluOp dst src (env.divZeroStubOf pc) (env.divOvfStubOf pc)
      emitImmJcc b1 is32 cond dst cmpImm tgt (env.isNearBlock tgt)
  | .macroOp kind spanSlots cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 =>
    let tgt :=
      if kind == .pubkeyEqBranch then env.pcToBlockId (pubkeyTargetPcOf pc spanSlots arg1) else 0
    let near :=
      if kind == .pubkeyEqBranch then env.isNearBlock tgt else true
    emitMacroToBuf b kind cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 tgt near

@[simp] theorem emitOpToBuf_size (b : CodeBuf) (env : EmitEnv) (pc : Nat) (op : IrOpView) :
    (emitOpToBuf b env pc op).bytes.size = b.bytes.size + 4 * measureOpWords env pc op := by
  cases op <;> unfold emitOpToBuf measureOpWords <;> dsimp only
  · simp
  · split <;> simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp; omega
  · simp
  · simp; omega
  · rename_i targetPc
    cases env.isInvalidCallImm targetPc
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases env.memCallStubOf pc <;> simp <;> omega
    · simp
  · simp [measureBcondWords]; omega
  · simp [measureBcondWords]; omega
  · cases env.hasInternalCalls <;> simp <;> omega
  · simp
  · simp
  · split <;> simp
  · split <;> simp
  · split <;> simp
  · simp
  · simp
  · simp
  · simp
  · rename_i is32 isImm aluOp cond dst src brOff aluImm cmpImm
    split
    · simp
    · split
      · simp
      · cases is32 <;> cases isImm <;> simp <;> omega
  · rename_i kind spanSlots cuTaken cuAlt r0 r1 r2 r3 arg0 arg1
    cases (kind == .pubkeyEqBranch) <;> simp

/-! ## 3. Exact Closed-Form Slice & Block Measure + `emitSlice_words_eq_measure` -/

/-- Exact slot-advance stride (`2` for `lddw`, `max 1 spanSlots` for `macroOp`, `2` for `fusedCmpBranch`, `1` else). -/
@[inline] def opSlotStride : IrOpView → Nat
  | .lddw _ _ => 2
  | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => 2
  | .macroOp _ span _ _ _ _ _ _ _ _ => if span.toNat == 0 then 1 else span.toNat
  | _ => 1

theorem opSlotStride_pos (op : IrOpView) : 0 < opSlotStride op := by
  cases op <;> simp [opSlotStride]
  split <;> omega

/-- Exact closed-form word count for slice guard preamble (`WindowGuardPlan` for `guarded1`/`guarded2`). -/
def measureSliceGuardWords (env : EmitEnv) : SliceKind → Nat
  | .plain => 0
  | .guarded1 g0 =>
    if env.useIndexedWin then measureArm64IndexedWinGuardWords g0 true
    else if env.useWinExt then measureWindowGuardWithExtWords env.ver env.cfg g0
    else measureWindowGuardWords env.ver env.cfg g0
  | .guarded2 g0 g1 =>
    if env.useIndexedWin then
      measureArm64IndexedWinGuardWords g0 true + measureArm64IndexedWinGuardWords g1 true
    else if env.useWinExt then
      measureWindowGuardWithExtWords env.ver env.cfg g0 +
        measureWindowGuardWithExtWords env.ver env.cfg g1
    else
      measureWindowGuardWords env.ver env.cfg g0 + measureWindowGuardWords env.ver env.cfg g1

/-- Emit slice guard preamble (`0`, `1`, or `2` 1-branch `WindowGuardPlan` guards). -/
def emitSliceGuardToBuf (b : CodeBuf) (env : EmitEnv) : SliceKind → CodeBuf
  | .plain => b
  | .guarded1 g0 =>
    if env.useIndexedWin then
      let tbl0 := if g0.writable then arm64WrWinTblOff else arm64RoWinTblOff
      emitArm64IndexedWinGuard b g0 tbl0 (env.coldDeoptOf g0.coldDeoptSliceId) true
    else if env.useWinExt then
      let extH := if g0.writable then env.helperWinExtStore else env.helperWinExtLoad
      emitWindowGuardWithExtToBuf b env.ver env.cfg g0 extH (env.coldDeoptOf g0.coldDeoptSliceId)
    else
      emitWindowGuardToBuf b env.ver env.cfg g0 (env.coldDeoptOf g0.coldDeoptSliceId)
  | .guarded2 g0 g1 =>
    if env.useIndexedWin then
      let tbl0 := if g0.writable then arm64WrWinTblOff else arm64RoWinTblOff
      let tbl1 := if g1.writable then arm64WrWinTblOff else arm64RoWinTblOff
      let b1 := emitArm64IndexedWinGuard b g0 tbl0 (env.coldDeoptOf g0.coldDeoptSliceId) true
      emitArm64IndexedWinGuard b1 g1 tbl1 (env.coldDeoptOf g1.coldDeoptSliceId) true
    else if env.useWinExt then
      let extH0 := if g0.writable then env.helperWinExtStore else env.helperWinExtLoad
      let extH1 := if g1.writable then env.helperWinExtStore else env.helperWinExtLoad
      let b1 := emitWindowGuardWithExtToBuf b env.ver env.cfg g0 extH0 (env.coldDeoptOf g0.coldDeoptSliceId)
      emitWindowGuardWithExtToBuf b1 env.ver env.cfg g1 extH1 (env.coldDeoptOf g1.coldDeoptSliceId)
    else
      let b1 := emitWindowGuardToBuf b env.ver env.cfg g0 (env.coldDeoptOf g0.coldDeoptSliceId)
      emitWindowGuardToBuf b1 env.ver env.cfg g1 (env.coldDeoptOf g1.coldDeoptSliceId)

@[simp] theorem emitSliceGuardToBuf_size (b : CodeBuf) (env : EmitEnv) (k : SliceKind) :
    (emitSliceGuardToBuf b env k).bytes.size = b.bytes.size + 4 * measureSliceGuardWords env k := by
  cases k <;> cases h1 : env.useIndexedWin <;> cases h2 : env.useWinExt <;>
    simp [emitSliceGuardToBuf, measureSliceGuardWords, h1, h2] <;> omega

/-- Exact closed-form word count for all ops in slot range `[pc, endPc)` of `ir`. -/
def measureSlotRangeWords (ir : PackedIrProg) (env : EmitEnv) (pc endPc : Nat) : Nat :=
  if h : pc < endPc then
    let op := ir.getSlot pc
    let stride := opSlotStride op
    have : endPc - (pc + stride) < endPc - pc := by have := opSlotStride_pos op; omega
    match selectPair64 ir (fixedFrame4K env.ver env.cfg) pc endPc op with
    | some _ => 1 + measureSlotRangeWords ir env (pc + 2) endPc
    | none => measureOpWords env pc op + measureSlotRangeWords ir env (pc + stride) endPc
  else 0
termination_by endPc - pc

/-- `n` more than `measureSlotRangeWords`. The compiled code is a loop: a block can be as long as the text, and a stack that grows with it runs out. -/
def measureSlotRangeFrom (ir : PackedIrProg) (env : EmitEnv) (pc endPc n : Nat) : Nat :=
  if h : pc < endPc then
    let op := ir.getSlot pc
    let stride := opSlotStride op
    have : endPc - (pc + stride) < endPc - pc := by have := opSlotStride_pos op; omega
    match selectPair64 ir (fixedFrame4K env.ver env.cfg) pc endPc op with
    | some _ => measureSlotRangeFrom ir env (pc + 2) endPc (n + 1)
    | none => measureSlotRangeFrom ir env (pc + stride) endPc (n + measureOpWords env pc op)
  else n
termination_by endPc - pc

theorem measureSlotRangeFrom_eq (ir : PackedIrProg) (env : EmitEnv) (pc endPc n : Nat) : measureSlotRangeFrom ir env pc endPc n = n + measureSlotRangeWords ir env pc endPc := by
  rw [measureSlotRangeFrom, measureSlotRangeWords]
  split
  · dsimp only
    have := opSlotStride_pos (ir.getSlot pc)
    split
    · rw [measureSlotRangeFrom_eq, Nat.add_assoc]
    · rw [measureSlotRangeFrom_eq, Nat.add_assoc]
  · rfl
termination_by endPc - pc
decreasing_by all_goals omega

open IrOpView in
/-- Slots `pc` and `pc + 1` lie in the range and the second has the tag `tag`: only then can the two share a word. -/
@[inline] def pairTag (ir : PackedIrProg) (pc stop : Nat) (tag : UInt8) : Bool :=
  if pc + 1 < stop then byte0 (ir.getSlotRaw (pc + 1)).1 == tag else false

open IrOpView in
theorem tag_of_pair {lo hi : UInt64} :
    (∀ {w d o}, decodeSlot lo hi = .fastFrameLoad w d o → byte0 lo = 21) ∧ (∀ {w d o}, decodeSlot lo hi = .fastFrameStoreReg w d o → byte0 lo = 22) ∧
    (∀ {s w d b o x}, decodeSlot lo hi = .fastWinLoad s w d b o x → byte0 lo = 25) ∧ (∀ {s w d b o x}, decodeSlot lo hi = .fastWinStoreReg s w d b o x → byte0 lo = 26) := by
  unfold decodeSlot
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intros; rename_i h
    split at h <;> first | assumption | exact IrOpView.noConfusion h

open IrOpView in
theorem selectPair64_none {ir : PackedIrProg} {fixed : Bool} {pc stop : Nat} {op : IrOpView}
    (h : match op with
      | .fastFrameLoad .. => pairTag ir pc stop 21 = false
      | .fastFrameStoreReg .. => pairTag ir pc stop 22 = false
      | .fastWinLoad .. => pairTag ir pc stop 25 = false
      | .fastWinStoreReg .. => pairTag ir pc stop 26 = false
      | _ => True) : selectPair64 ir fixed pc stop op = none := by
  unfold selectPair64
  split
  · rfl
  · rename_i hs
    have hs : pc + 1 < stop := by omega
    have hg : ir.getSlot (pc + 1) = decodeSlot (ir.getSlotRaw (pc + 1)).1 (ir.getSlotRaw (pc + 1)).2 := rfl
    simp only [pairTag, hs, ite_true] at h
    have T := @tag_of_pair (ir.getSlotRaw (pc + 1)).1 (ir.getSlotRaw (pc + 1)).2
    rw [← hg] at T
    split
    · split
      · rfl
      · split
        · rename_i e; rw [T.1 e] at h; exact Bool.noConfusion (show true = false from h)
        · rfl
    · split
      · rfl
      · split
        · rename_i e; rw [T.2.1 e] at h; exact Bool.noConfusion (show true = false from h)
        · rfl
    · split
      · rename_i e; rw [T.2.2.1 e] at h; exact Bool.noConfusion (show true = false from h)
      · rfl
    · split
      · rename_i e; rw [T.2.2.2 e] at h; exact Bool.noConfusion (show true = false from h)
      · rfl
    · rfl

open IrOpView in
/-- The rare slots, decoded. Kept out of the loop. -/
@[noinline] def measureRare (env : EmitEnv) (pc : Nat) (lo hi : UInt64) : Nat := measureOpWords env pc (decodeSlot lo hi)

open IrOpView in
/-- `measureOpWords` on the packed slot. The frequent operations are measured from their fields, without a decoded view. -/
@[inline] def measureOpRaw (env : EmitEnv) (fixed : Bool) (pc : Nat) (lo hi : UInt64) : Nat :=
  match byte0 lo with
  | 1 =>
    let aop := aluOpOfU8 (byte1 lo)
    let imm := Int32.ofUInt32 (word0 hi)
    if byte2 lo == 10 && aop == .add then measureFrameBumpWords imm else measureAlu64ImmWords env.ver aop imm
  | 2 => measureAlu64RegWords (aluOpOfU8 (byte1 lo)) (byte2 lo) (byte3 lo)
  | 3 => measureAlu32ImmWords env.ver (aluOpOfU8 (byte1 lo)) (Int32.ofUInt32 (word0 hi))
  | 4 => measureAlu32RegWords env.ver (aluOpOfU8 (byte1 lo))
  | 6 => measureMovImm64Words hi
  | 7 => measureSlowLoadWords (byte3 lo) (Int16.ofUInt16 (half2 lo))
  | 8 => measureSlowStoreRegWords (byte2 lo) (Int16.ofUInt16 (half2 lo))
  | 10 => 1
  | 19 => 0
  | 24 => 0
  | 21 =>
    match frameAddr fixed (memWidthOfU8 (byte1 lo)) (Int16.ofUInt16 (half2 lo)) with
    | .signed v => measureFastFrameLoadWords v
    | .scaled d => measureFastWinAccessWords (memWidthOfU8 (byte1 lo)) d
  | 22 =>
    match frameAddr fixed (memWidthOfU8 (byte1 lo)) (Int16.ofUInt16 (half2 lo)) with
    | .signed v => measureFastFrameStoreRegWords v
    | .scaled d => measureFastWinAccessWords (memWidthOfU8 (byte1 lo)) d
  | 25 => measureFastWinAccessWords (memWidthOfU8 (byte1 lo >>> 1)) (half3 lo).toNat
  | 26 => measureFastWinAccessWords (memWidthOfU8 (byte1 lo >>> 1)) (half3 lo).toNat
  | _ => measureRare env pc lo hi

open IrOpView in
theorem measureOpRaw_eq (env : EmitEnv) (pc : Nat) (lo hi : UInt64) :
    measureOpRaw env (fixedFrame4K env.ver env.cfg) pc lo hi = measureOpWords env pc (decodeSlot lo hi) := by
  unfold measureOpRaw measureRare decodeSlot
  generalize byte0 lo = tag
  split <;> rfl

open IrOpView in
@[inline] def strideRaw (lo : UInt64) : Nat :=
  match byte0 lo with
  | 0 | 1 | 2 | 3 | 4 | 5 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => 1
  | 6 | 28 => 2
  | _ => if (byte2 lo).toNat == 0 then 1 else (byte2 lo).toNat

open IrOpView in
theorem strideRaw_eq (lo hi : UInt64) : strideRaw lo = opSlotStride (decodeSlot lo hi) := by
  unfold strideRaw decodeSlot
  generalize byte0 lo = tag
  symm
  split <;> first
    | rfl
    | (symm; split <;> first | rfl | (exfalso; simp_all; done))

open IrOpView in
/-- Whether the slot with the low word `lo` could start a pair. -/
@[inline] def pairStart (ir : PackedIrProg) (pc stop : Nat) (lo : UInt64) : Bool :=
  match byte0 lo with
  | 21 | 22 | 25 | 26 => pairTag ir pc stop (byte0 lo)
  | _ => false

open IrOpView in
theorem pairStart_none {ir : PackedIrProg} {fixed : Bool} {pc stop : Nat} {lo hi : UInt64} (h : pairStart ir pc stop lo = false) :
    selectPair64 ir fixed pc stop (decodeSlot lo hi) = none := by
  unfold pairStart at h
  have T := @tag_of_pair lo hi
  apply selectPair64_none
  split <;> first
    | trivial
    | (rename_i e; rw [T.1 e] at h; exact h)
    | (rename_i e; rw [T.2.1 e] at h; exact h)
    | (rename_i e; rw [T.2.2.1 e] at h; exact h)
    | (rename_i e; rw [T.2.2.2 e] at h; exact h)

open IrOpView in
/-- Whether the slot and the one behind it share a word. -/
@[noinline] def sharesWord (ir : PackedIrProg) (fixed : Bool) (pc stop : Nat) (lo hi : UInt64) : Bool := (selectPair64 ir fixed pc stop (decodeSlot lo hi)).isSome

open IrOpView in
/-- `measureSlotRangeFrom`, on the packed slots. -/
def measureSlotsRaw (ir : PackedIrProg) (env : EmitEnv) (fixed : Bool) (pc endPc n : Nat) : Nat :=
  if h : pc < endPc then
    let r := ir.getSlotRaw pc
    if pairStart ir pc endPc r.1 && sharesWord ir fixed pc endPc r.1 r.2 then measureSlotsRaw ir env fixed (pc + 2) endPc (n + 1)
    else
      have : 0 < strideRaw r.1 := strideRaw_eq r.1 r.2 ▸ opSlotStride_pos _
      measureSlotsRaw ir env fixed (pc + strideRaw r.1) endPc (n + measureOpRaw env fixed pc r.1 r.2)
  else n
termination_by endPc - pc
decreasing_by all_goals simp only [r] at *; omega

theorem measureSlotsRaw_eq (ir : PackedIrProg) (env : EmitEnv) (pc endPc n : Nat) :
    measureSlotsRaw ir env (fixedFrame4K env.ver env.cfg) pc endPc n = measureSlotRangeFrom ir env pc endPc n := by
  rw [measureSlotsRaw, measureSlotRangeFrom]
  split
  · dsimp only
    have hg : ir.getSlot pc = IrOpView.decodeSlot (ir.getSlotRaw pc).1 (ir.getSlotRaw pc).2 := rfl
    have hp := opSlotStride_pos (ir.getSlot pc)
    rw [hg] at hp ⊢
    rw [measureOpRaw_eq, strideRaw_eq _ (ir.getSlotRaw pc).2]
    unfold sharesWord
    cases hs : selectPair64 ir (fixedFrame4K env.ver env.cfg) pc endPc (IrOpView.decodeSlot (ir.getSlotRaw pc).1 (ir.getSlotRaw pc).2) with
    | none =>
      simp only [Option.isSome_none, Bool.and_false, Bool.false_eq_true, ite_false]
      exact measureSlotsRaw_eq ir env _ endPc _
    | some p =>
      have : pairStart ir pc endPc (ir.getSlotRaw pc).1 = true := by
        cases h : pairStart ir pc endPc (ir.getSlotRaw pc).1
        · rw [pairStart_none h] at hs; cases hs
        · rfl
      simp only [this, Option.isSome_some, Bool.and_true, ite_true]
      exact measureSlotsRaw_eq ir env _ endPc _
  · rfl
termination_by endPc - pc
decreasing_by all_goals (have := opSlotStride_pos (IrOpView.decodeSlot (ir.getSlotRaw pc).1 (ir.getSlotRaw pc).2); omega)

def measureSlotRangeLoop (ir : PackedIrProg) (env : EmitEnv) (pc endPc : Nat) : Nat := measureSlotsRaw ir env (fixedFrame4K env.ver env.cfg) pc endPc 0

@[csimp] theorem measureSlotRangeWords_eq_loop : @measureSlotRangeWords = @measureSlotRangeLoop := by
  funext ir env pc endPc
  rw [measureSlotRangeLoop, measureSlotsRaw_eq, measureSlotRangeFrom_eq, Nat.zero_add]

/-- Single-source emission loop over slot range `[pc, endPc)` directly into `CodeBuf`. -/
def emitSlotRangeToBuf (b : CodeBuf) (ir : PackedIrProg) (env : EmitEnv) (pc endPc : Nat) : CodeBuf :=
  if h : pc < endPc then
    let op := ir.getSlot pc
    let stride := opSlotStride op
    have : endPc - (pc + stride) < endPc - pc := by have := opSlotStride_pos op; omega
    match selectPair64 ir (fixedFrame4K env.ver env.cfg) pc endPc op with
    | some pair => emitSlotRangeToBuf (b.emitArm64Word pair.word) ir env (pc + 2) endPc
    | none => emitSlotRangeToBuf (emitOpToBuf b env pc op) ir env (pc + stride) endPc
  else b
termination_by endPc - pc

theorem emitSlotRangeToBuf_size (b : CodeBuf) (ir : PackedIrProg) (env : EmitEnv) (pc endPc : Nat) :
    (emitSlotRangeToBuf b ir env pc endPc).bytes.size =
      b.bytes.size + 4 * measureSlotRangeWords ir env pc endPc := by
  unfold emitSlotRangeToBuf measureSlotRangeWords
  split
  · rename_i h
    dsimp only
    have _hpos := opSlotStride_pos (ir.getSlot pc)
    split
    · rename_i pair _
      rw [emitSlotRangeToBuf_size (b.emitArm64Word pair.word) ir env (pc + 2) endPc, emitArm64Word_size]
      omega
    · rw [emitSlotRangeToBuf_size (emitOpToBuf b env pc (ir.getSlot pc)) ir env
        (pc + opSlotStride (ir.getSlot pc)) endPc, emitOpToBuf_size]
      omega
  · simp
termination_by endPc - pc
decreasing_by all_goals omega

/-- Exact closed-form word count of a single `MachSlice` (`0` dummy emission!). -/
def measureSliceWords (ir : PackedIrProg) (env : EmitEnv) (sl : MachSlice) : Nat :=
  measureSliceGuardWords env sl.kind + measureSlotRangeWords ir env sl.startPc.toNat sl.endPc.toNat

/-- Single-source ARMv8-A emitter for one `MachSlice` directly into `CodeBuf`. -/
def emitSliceToBuf (b : CodeBuf) (ir : PackedIrProg) (env : EmitEnv) (sl : MachSlice) : CodeBuf :=
  let b1 := emitSliceGuardToBuf b env sl.kind
  emitSlotRangeToBuf b1 ir env sl.startPc.toNat sl.endPc.toNat

/-- **Closed-Form Slice Measure Equality (`emitSlice_words_eq_measure`):**
    The exact number of bytes appended by `emitSliceToBuf` equals `4 * measureSliceWords`! -/
theorem emitSlice_words_eq_measure (b : CodeBuf) (ir : PackedIrProg) (env : EmitEnv) (sl : MachSlice) :
    (emitSliceToBuf b ir env sl).bytes.size = b.bytes.size + 4 * measureSliceWords ir env sl := by
  unfold emitSliceToBuf measureSliceWords
  rw [emitSlotRangeToBuf_size, emitSliceGuardToBuf_size]
  omega

/-- Exact closed-form word count for block CU-metering header (`SUBS xCu, #blockMaxCu; B.LT oocStub`). -/
@[inline] def measureBlockHeaderWords (blockMaxCu : UInt32) : Nat :=
  let cu := blockMaxCu.toNat
  if cu == 0 then 0
  else if cu < 4096 then 2
  else measureMovImm64Words blockMaxCu.toUInt64 + 2

/-- Emit coalesced block CU-metering header (`SUBS xCu, #blockMaxCu; B.LT oocStub`). -/
def emitBlockHeaderToBuf (b : CodeBuf) (blockMaxCu : UInt32) (oocStub : UInt32) : CodeBuf :=
  let cu := blockMaxCu.toNat
  if cu == 0 then b
  else if cu < 4096 then
    let b1 := b.emitArm64Word (encodeSubsImm64 xCu xCu (BitVec.ofNat 12 cu))
    emitBcondToTarget b1 Cond.lt oocStub true
  else
    let b1 := emitMovImm64ToBuf b xTmp1 blockMaxCu.toUInt64
    let b2 := b1.emitArm64Word (encodeSubsReg64 xCu xCu xTmp1)
    emitBcondToTarget b2 Cond.lt oocStub true

@[simp] theorem emitBlockHeaderToBuf_size (b : CodeBuf) (cu : UInt32) (ooc : UInt32) :
    (emitBlockHeaderToBuf b cu ooc).bytes.size = b.bytes.size + 4 * measureBlockHeaderWords cu := by
  unfold emitBlockHeaderToBuf measureBlockHeaderWords
  dsimp only
  split
  · simp
  · split <;> simp [measureBcondWords] <;> omega

/-- Pay for the next block and enter it at `body`. If the units do not suffice they are given back, and the block's own entry `child` decides. -/
def emitPayToBuf (b : CodeBuf) (cost child body : UInt32) : CodeBuf :=
  let (b, undo) :=
    if cost.toNat < 4096 then
      (b.emitArm64Word (encodeSubsImm64 xCu xCu (BitVec.ofNat 12 cost.toNat)), encodeAddImm64 xCu xCu (BitVec.ofNat 12 cost.toNat))
    else ((emitMovImm64ToBuf b xTmp1 cost.toUInt64).emitArm64Word (encodeSubsReg64 xCu xCu xTmp1), encodeAddReg64 xCu xCu xTmp1)
  let b := emitBToTarget (b.emitArm64Word (encodeBcond Cond.lt 2#19)) body
  emitBToTarget (b.emitArm64Word undo) child

/-- **From a slice into the next block, behind that block's checks**, which this slice's checks cover. `op` is the conditional branch that ends the block, once more:
    a cold replay goes on at the original. -/
def emitSharedEdgeToBuf (b : CodeBuf) (env : EmitEnv) (pc : Nat) (op : IrOpView) (cost child body : UInt32) : CodeBuf :=
  emitPayToBuf (emitOpToBuf b env pc op) cost child body

/-- Exact closed-form word count for a list of `MachSlice`s. -/
def measureSlicesWords (ir : PackedIrProg) (env : EmitEnv) : List MachSlice → Nat
  | [] => 0
  | sl :: rest => measureSliceWords ir env sl + measureSlicesWords ir env rest

def measureSlicesFrom (ir : PackedIrProg) (env : EmitEnv) : List MachSlice → Nat → Nat
  | [], n => n
  | sl :: rest, n => measureSlicesFrom ir env rest (n + measureSliceWords ir env sl)

theorem measureSlicesFrom_eq (ir : PackedIrProg) (env : EmitEnv) : ∀ (l : List MachSlice) (n : Nat), measureSlicesFrom ir env l n = n + measureSlicesWords ir env l
  | [], _ => rfl
  | sl :: rest, n => by rw [measureSlicesFrom, measureSlicesFrom_eq ir env rest, measureSlicesWords, Nat.add_assoc]

def measureSlicesLoop (ir : PackedIrProg) (env : EmitEnv) (l : List MachSlice) : Nat := measureSlicesFrom ir env l 0

@[csimp] theorem measureSlicesWords_eq_loop : @measureSlicesWords = @measureSlicesLoop := by
  funext ir env l
  rw [measureSlicesLoop, measureSlicesFrom_eq, Nat.zero_add]

def emitSlicesToBuf (b : CodeBuf) (ir : PackedIrProg) (env : EmitEnv) : List MachSlice → CodeBuf
  | [] => b
  | sl :: rest => emitSlicesToBuf (emitSliceToBuf b ir env sl) ir env rest

theorem emitSlicesToBuf_size (b : CodeBuf) (ir : PackedIrProg) (env : EmitEnv) (sls : List MachSlice) :
    (emitSlicesToBuf b ir env sls).bytes.size = b.bytes.size + 4 * measureSlicesWords ir env sls := by
  induction sls generalizing b with
  | nil => simp [emitSlicesToBuf, measureSlicesWords]
  | cons sl rest ih =>
    simp only [emitSlicesToBuf, measureSlicesWords]
    rw [ih, emitSlice_words_eq_measure]
    omega

/-- Whether a `MachBlock` falls through cleanly or ends with an unconditional terminator / overrun.
    When `needsOverrunJump = true` (last block at `endPc == numSlots` with fallthrough), adds 1 word `B epOverrun`. -/
def measureBlockWords (ir : PackedIrProg) (env : EmitEnv) (blk : MachBlock)
    (needsFallthroughB : Bool := false) : Nat :=
  measureBlockHeaderWords blk.blockMaxCu +
    measureSlicesWords ir env blk.slices.toList +
    (if needsFallthroughB then 1 else 0)

/-- Single-source ARMv8-A emitter for one `MachBlock` directly into `CodeBuf`. -/
def emitBlockToBuf (b : CodeBuf) (ir : PackedIrProg) (env : EmitEnv) (blk : MachBlock)
    (oocStub : UInt32) (fallthroughTarget : Option UInt32 := none) : CodeBuf :=
  let b1 := emitBlockHeaderToBuf b blk.blockMaxCu oocStub
  let b2 := emitSlicesToBuf b1 ir env blk.slices.toList
  match fallthroughTarget with
  | none => b2
  | some tgt => emitBToTarget b2 tgt

/-- **Closed-Form Block Measure Equality (`emitBlock_words_eq_measure`):**
    The exact number of bytes appended by `emitBlockToBuf` equals `4 * measureBlockWords`! -/
theorem emitBlock_words_eq_measure (b : CodeBuf) (ir : PackedIrProg) (env : EmitEnv)
    (blk : MachBlock) (oocStub : UInt32) (ft : Option UInt32) :
    (emitBlockToBuf b ir env blk oocStub ft).bytes.size =
      b.bytes.size + 4 * measureBlockWords ir env blk ft.isSome := by
  unfold emitBlockToBuf measureBlockWords
  cases ft <;> simp [emitSlicesToBuf_size] <;> omega

/-! ## 4. Shared Runtime Helpers, Epilogue, Compact Cold Handlers & `.pc_table` -/

/-- Emit prologue: save `(x29, x30)` and `(x19, x20)`, reserve 160 B for `(roTbl, wrTbl)`,
    anchor `x29 := SP` (permanent across all call depths!), populate both 5-entry region tables,
    zero `xCallDepth` when `hasInternalCalls`, load `r0..r10` & `xCu` via 6 `LDP`s, initialize
    `xFrameTop`, and jump to entry. -/
def emitPrologueToBuf (b : CodeBuf) (ver : Version) (cfg : AgaveConfig)
    (hasInternalCalls : Bool) (entryTarget : UInt32) : CodeBuf :=
  let b1 := b.emitArm64Word (encodeStp64Pre 29#5 30#5 31#5 (BitVec.ofInt 7 (-2)))
  let b2 := b1.emitArm64Word (encodeStp64Pre xCallDepth xFrameTop 31#5 (BitVec.ofInt 7 (-2)))
  let b2a := b2.emitArm64Word (encodeSubImm64 31#5 31#5 (BitVec.ofNat 12 arm64RegionTablesTotalBytes))
  let b3 := b2a.emitArm64Word (encodeMovFromSp 29#5)
  let b3a := emitArm64InitRegionTables b3 ver cfg arm64RoWinTblOff arm64WrWinTblOff
  let b4 := if hasInternalCalls then b3a.emitArm64Word (encodeMovz64 xCallDepth 0#16 0#2) else b3a
  -- Load `regs[0..10]` (`x1..x11`) & `cu` (`x12`) in 6 `LDP` instructions
  let b5 := b4.emitArm64Word (encodeLdp64Signed (gprOf 0)  (gprOf 1)  xCtx 0#7)
  let b6 := b5.emitArm64Word (encodeLdp64Signed (gprOf 2)  (gprOf 3)  xCtx 2#7)
  let b7 := b6.emitArm64Word (encodeLdp64Signed (gprOf 4)  (gprOf 5)  xCtx 4#7)
  let b8 := b7.emitArm64Word (encodeLdp64Signed (gprOf 6)  (gprOf 7)  xCtx 6#7)
  let b9 := b8.emitArm64Word (encodeLdp64Signed (gprOf 8)  (gprOf 9)  xCtx 8#7)
  let b10 := b9.emitArm64Word (encodeLdp64Signed (gprOf 10) xCu       xCtx 10#7)
  -- `xFrameTop := stack_ptr + (r10 - 0x200000000)`
  let b11 := b10.emitArm64Word (encodeLdr64 xTmp1 xCtx 15#12)
  let b12 := b11.emitArm64Word (encodeMovz64 xTmp2 2#16 2#2)
  let b13 := b12.emitArm64Word (encodeSubReg64 xTmp2 (gprOf 10) xTmp2)
  let b14 := b13.emitArm64Word (encodeAddReg64 xFrameTop xTmp1 xTmp2)
  emitBToTarget (biasFrame b14 (fixedFrame4K ver cfg)) entryTarget

/-- Set the context exit code and branch to the shared register writeback. -/
def emitEpEntry (epCommonId : UInt32) (bIn : CodeBuf) (code : ExitCode) : CodeBuf :=
  let b1 := bIn.emitArm64Word (encodeMovz64 xTmp1 (BitVec.ofNat 16 code.toUInt32.toNat) 0#2)
  let b2 := b1.emitArm64Word (encodeStr32 xTmp1 xCtx 24#12)
  emitBToTarget b2 epCommonId

/-- Where a guest stops that has no slot to run: behind the last slot, and at an entry in the second slot of an `lddw` (`empty`), which
    the verifier admits. Out of compute if the meter is used up, else one unit and the exit code. A program of the second kind enters no
    block, so both share one label. -/
def emitStopEntry (b : CodeBuf) (epCommon epOoc : UInt32) (pc : Nat) (empty : Bool) : CodeBuf :=
  let b1 := (emitMovImm64ToBuf b xTmp1 (UInt64.ofNat pc)).emitArm64Word (encodeStr64 xTmp1 xCtx 24#12)
  let b2 := b1.emitArm64Word (encodeCmpImm64 xCu 0#12)
  let b3 := emitBcondToTarget b2 Cond.le epOoc true
  let b4 := b3.emitArm64Word (encodeSubImm64 xCu xCu 1#12)
  if empty then
    let b5 := (b4.emitArm64Word (encodeMovz64 xTmp1 (BitVec.ofNat 16 faultKindUnsupported.toNat) 0#2)).emitArm64Word (encodeStr32 xTmp1 xCtx 65#12)
    emitEpEntry epCommon b5 .invalidCallTarget
  else emitEpEntry epCommon b4 .executionOverrun

/-- Emit shared epilogue save-and-return sequence (`SP := x29 + 160`, store `r0..r10` & `xCu`, pop frames, `RET`). -/
def emitCommonEpilogueToBuf (b : CodeBuf) : CodeBuf :=
  let b1 := b.emitArm64Word (encodeMovToSp 29#5)
  let b1a := b1.emitArm64Word (encodeAddImm64 31#5 31#5 (BitVec.ofNat 12 arm64RegionTablesTotalBytes))
  let b2 := b1a.emitArm64Word (encodeStp64Signed (gprOf 0)  (gprOf 1)  xCtx 0#7)
  let b3 := b2.emitArm64Word (encodeStp64Signed (gprOf 2)  (gprOf 3)  xCtx 2#7)
  let b4 := b3.emitArm64Word (encodeStp64Signed (gprOf 4)  (gprOf 5)  xCtx 4#7)
  let b5 := b4.emitArm64Word (encodeStp64Signed (gprOf 6)  (gprOf 7)  xCtx 6#7)
  let b6 := b5.emitArm64Word (encodeStp64Signed (gprOf 8)  (gprOf 9)  xCtx 8#7)
  let b7 := b6.emitArm64Word (encodeStp64Signed (gprOf 10) xCu       xCtx 10#7)
  let b8 := b7.emitArm64Word (encodeLdp64Post xCallDepth xFrameTop 31#5 2#7)
  let b9 := b8.emitArm64Word (encodeLdp64Post 29#5 30#5 31#5 2#7)
  b9.emitArm64Word (encodeRet 30#5)

/-- Emit shared register-aware syscall helper (`helperSyscall`).
    - Input: `xTmp1 = syscall hash`.
    - `emitMemFront` answers memory syscalls in the image where the host allows it; what it refuses goes on here.
    - Saves `r0..r10` & `xCu` into `TrjittNativeCtx`, writes `syscall_id` (`+0x64`) and `exit_code := 0` (`+0x60`),
      invokes `ctx->syscall_trampoline(ctx)` (`+0xB0`), reloads `r0..r10`, `xCu`, `xFrameTop`, and returns
      `xTmp1 = ctx->exit_code` via `RET`! -/
def emitSyscallHelperToBuf (b : CodeBuf) (ver : Version) (cfg : AgaveConfig) : CodeBuf :=
  let b := Arm64MemRoutine.emitMemFront b ver (fixedFrame4K ver cfg)
  -- Opt-in native leaf. x13 retains the hash on a miss (C=0).
  let b := b.emitArm64Word (encodeLdr64 xTmp2 xCtx 33#12)
  let b := b.emitArm64Word (encodeAddsImm64 31#5 xTmp2 1#12)
  let b := b.emitArm64Word (encodeBcond Cond.ne 9#19)
  let b := b.emitArm64Word (encodeLdr64 xTmp2 xCtx 34#12)
  let b := b.emitArm64Word (encodeCbnz64 xTmp2 7#19)
  let b := b.emitArm64Word (encodeLdr64 xTmp2 xCtx 23#12)
  let b := b.emitArm64Word (encodeStp64Pre xCtx 30#5 31#5 (BitVec.ofInt 7 (-2)))
  let b := b.emitArm64Word (encodeBlr xTmp2)
  let b := b.emitArm64Word (encodeLdp64Post xCtx 30#5 31#5 2#7)
  let b := b.emitArm64Word (encodeBcond Cond.lo 2#19)
  let b := b.emitArm64Word (encodeRet 30#5)
  let b1 := b.emitArm64Word (encodeStp64Signed (gprOf 0)  (gprOf 1)  xCtx 0#7)
  let b2 := b1.emitArm64Word (encodeStp64Signed (gprOf 2)  (gprOf 3)  xCtx 2#7)
  let b3 := b2.emitArm64Word (encodeStp64Signed (gprOf 4)  (gprOf 5)  xCtx 4#7)
  let b4 := b3.emitArm64Word (encodeStp64Signed (gprOf 6)  (gprOf 7)  xCtx 6#7)
  let b5 := b4.emitArm64Word (encodeStp64Signed (gprOf 8)  (gprOf 9)  xCtx 8#7)
  let b6 := b5.emitArm64Word (encodeStp64Signed (gprOf 10) xCu       xCtx 10#7)
  -- `exit_code` (+0x60, imm12=24) := 0; `syscall_id` (+0x64, imm12=25) := hash; `fault_kind` (+0x104, imm12=65) := 0
  let b7 := b6.emitArm64Word (encodeStr32 31#5 xCtx 24#12)
  let b8 := b7.emitArm64Word (encodeStr32 xTmp1 xCtx 25#12)
  let b8a := b8.emitArm64Word (encodeStr32 31#5 xCtx 65#12)
  -- Load `syscall_trampoline` (+0xB0, imm12=22); if NULL, abort with code 7!
  let b9 := b8a.emitArm64Word (encodeLdr64 xTmp2 xCtx 22#12)
  let b10 := b9.emitArm64Word (encodeCbnz64 xTmp2 4#19)
  let b11 := b10.emitArm64Word (encodeMovz64 xTmp1 7#16 0#2)
  let b12 := b11.emitArm64Word (encodeStr32 xTmp1 xCtx 24#12)
  let b13 := b12.emitArm64Word (encodeRet 30#5)
  -- Call C trampoline with `x0 = xCtx` (save `xCtx, x30` on stack across C call; `x29` is callee-saved!)
  let b14 := b13.emitArm64Word (encodeStp64Pre xCtx 30#5 31#5 (BitVec.ofInt 7 (-2)))
  let b15 := b14.emitArm64Word (encodeBlr xTmp2)
  let b16 := b15.emitArm64Word (encodeLdp64Post xCtx 30#5 31#5 2#7)
  -- The region tables stand if the host left `TRJITT_HOST_REGIONS_UNCHANGED` in `fault_kind`. Take the hint out and go on behind the rebuild.
  let h1 := b16.emitArm64Word (encodeLdr32 xTmp1 xCtx 65#12)
  let h2 := h1.emitArm64Word (encodeMovz64 xTmp2 0x8000#16 1#2)
  let h3 := h2.emitArm64Word (encodeCmpReg64 xTmp1 xTmp2)
  let h4 := h3.emitArm64Word (encodeBcond Cond.ne 3#19)
  let h5 := h4.emitArm64Word (encodeStr32 31#5 xCtx 65#12)
  let h6 := h5.emitArm64Word (encodeB (BitVec.ofInt 26 (Int.ofNat (measureArm64InitRegionTablesWords ver cfg + 1))))
  -- Any other value: the syscall may have moved regions.
  let b16a := emitArm64InitRegionTables h6 ver cfg arm64RoWinTblOff arm64WrWinTblOff
  -- Reload `r0..r10`, `xCu`, and recompute `xFrameTop`
  let b17 := b16a.emitArm64Word (encodeLdp64Signed (gprOf 0)  (gprOf 1)  xCtx 0#7)
  let b18 := b17.emitArm64Word (encodeLdp64Signed (gprOf 2)  (gprOf 3)  xCtx 2#7)
  let b19 := b18.emitArm64Word (encodeLdp64Signed (gprOf 4)  (gprOf 5)  xCtx 4#7)
  let b20 := b19.emitArm64Word (encodeLdp64Signed (gprOf 6)  (gprOf 7)  xCtx 6#7)
  let b21 := b20.emitArm64Word (encodeLdp64Signed (gprOf 8)  (gprOf 9)  xCtx 8#7)
  let b22 := b21.emitArm64Word (encodeLdp64Signed (gprOf 10) xCu       xCtx 10#7)
  let b23 := b22.emitArm64Word (encodeLdr64 xTmp1 xCtx 15#12)
  let b24 := b23.emitArm64Word (encodeMovz64 xTmp2 2#16 2#2)
  let b25 := b24.emitArm64Word (encodeSubReg64 xTmp2 (gprOf 10) xTmp2)
  let b26 := b25.emitArm64Word (encodeAddReg64 xFrameTop xTmp1 xTmp2)
  -- Return `xTmp1 := ctx->exit_code` (32-bit zero-extended)
  let b27 := (biasFrame b26 (fixedFrame4K ver cfg)).emitArm64Word (encodeLdr32 xTmp1 xCtx 24#12)
  b27.emitArm64Word (encodeRet 30#5)

/-- Exact closed-form word count of `emitCallxHelperToBuf` (uses fixed 4-word `MOVZ+3 MOVK` for
    `pcTableByteOff` so `.pc_table` offset is exact in closed form with ZERO dummy emission!). -/
@[inline] def measureCallxHelperWords (cfg : AgaveConfig) (numSlots : Nat) : Nat :=
  measureMovImm64Words cfg.textVaddr + measureMovImm64Words (UInt64.ofNat numSlots) + 24

/-- Emit shared `callReg` (`callx`) resolver (`helperCallx`), placed RIGHT before `helperResolvePc`
    and `.pc_table` (and right after `helperColdMid`), so every `ADR` is `< 256 bytes << 1 MiB`!
    - Input: `xTmp1 = target vaddr`.
    - Output:
      * If `vaddr < textVaddr` or `slotIdx ≥ numSlots`: `xTmp1 = 0`.
      * If `.pc_table[slotIdx]` bit 31 == 0 (`.directLeader` hot block): `xTmp1 = codeBase + byteOff`.
      * If `.pc_table[slotIdx]` bit 31 == 1 (cold mid-block / `.empty`):
        `xWin0 = (entry & 0x7FFFFFFF) << 3` (`poolByteOff`), `xWin1 = slotIdx` (`startPc`),
        `xTmp1 = &helperColdMid`!
    - Uses `textVaddr` and truncating integer division `(vaddr - textVaddr) / 8` (Agave exact!). -/
def emitCallxHelperToBuf (b : CodeBuf) (cfg : AgaveConfig) (numSlots : Nat)
    (pcTableTarget helperColdMidTarget : UInt32) (pcTableByteOff : UInt64) : CodeBuf :=
  let b1 := emitMovImm64ToBuf b xTmp2 cfg.textVaddr
  let b2 := b1.emitArm64Word (encodeSubsReg64 xTmp1 xTmp1 xTmp2)
  let nSlotsW := measureMovImm64Words (UInt64.ofNat numSlots)
  let b3 := b2.emitArm64Word (encodeBcond Cond.cc (BitVec.ofInt 19 (Int.ofNat (21 + nSlotsW))))
  let b4 := b3.emitArm64Word (encodeLsrImm64 xTmp1 xTmp1 3#6)
  let b5 := emitMovImm64ToBuf b4 xTmp2 (UInt64.ofNat numSlots)
  let b6 := b5.emitArm64Word (encodeCmpReg64 xTmp1 xTmp2)
  let b7 := b6.emitArm64Word (encodeBcond Cond.cs 18#19)
  -- Load `entry = pcTable[slotIdx]` (`UInt32`; bit 31 == 0 = hot leader, bit 31 == 1 = coldMid/empty)
  let b8 := emitFixupWord b7 (encodeAdr xTmp2 0#21) pcTableTarget fixupAdr21
  let b9 := b8.emitArm64Word (encodeAddReg64 xTmp3 xTmp2 xTmp1 0#2 2#6)
  let b10 := b9.emitArm64Word (encodeLdr32 xTmp3 xTmp3 0#12)
  let b11 := b10.emitArm64Word (encodeUbfx64 xWin0 xTmp3 31 1)
  let b12 := b11.emitArm64Word (encodeCbnz64 xWin0 8#19)
  -- Direct leader (`bit 31 == 0`): `codeBase = &pcTable - pcTableByteOff`; `xTmp1 = codeBase + entry`
  let h0 : BitVec 16 := BitVec.ofNat 16 (pcTableByteOff.toNat % 65536)
  let h1 : BitVec 16 := BitVec.ofNat 16 ((pcTableByteOff.toNat / 65536) % 65536)
  let h2 : BitVec 16 := BitVec.ofNat 16 ((pcTableByteOff.toNat / 4294967296) % 65536)
  let h3 : BitVec 16 := BitVec.ofNat 16 ((pcTableByteOff.toNat / 281474976710656) % 65536)
  let b13 := (((b12.emitArm64Word (encodeMovz64 xWin0 h0 0#2))
                |>.emitArm64Word (encodeMovk64 xWin0 h1 1#2))
                |>.emitArm64Word (encodeMovk64 xWin0 h2 2#2))
                |>.emitArm64Word (encodeMovk64 xWin0 h3 3#2)
  let b14 := b13.emitArm64Word (encodeSubReg64 xTmp2 xTmp2 xWin0)
  let b15 := b14.emitArm64Word (encodeAddReg64 xTmp1 xTmp2 xTmp3)
  let b16 := b15.emitArm64Word (encodeRet 30#5)
  -- Cold mid-block / `.empty` (`bit 31 == 1`, 5 words):
  let b17 := b16.emitArm64Word (encodeUbfx64 xWin0 xTmp3 0 31)
  let b18 := b17.emitArm64Word (encodeLslImm64 xWin0 xWin0 3)
  let b19 := b18.emitArm64Word (encodeMovReg64 xWin1 xTmp1)
  let b20 := emitFixupWord b19 (encodeAdr xTmp1 0#21) helperColdMidTarget fixupAdr21
  let b21 := b20.emitArm64Word (encodeRet 30#5)
  -- `invalid` (2 words):
  let b22 := b21.emitArm64Word (encodeMovz64 xTmp1 0#16 0#2)
  b22.emitArm64Word (encodeRet 30#5)

@[simp] theorem emitCallxHelperToBuf_size (b : CodeBuf) (cfg : AgaveConfig) (numSlots : Nat)
    (pt cm : UInt32) (off : UInt64) :
    (emitCallxHelperToBuf b cfg numSlots pt cm off).bytes.size =
      b.bytes.size + 4 * measureCallxHelperWords cfg numSlots := by
  unfold emitCallxHelperToBuf measureCallxHelperWords
  simp; omega

/-- Exact closed-form word count of `emitResolvePcHelperToBuf` (`19` words = `76` bytes). -/
@[inline] def measureResolvePcHelperWords : Nat := 19

/-- Emit shared `.pc_table` slot resolver (`helperResolvePc`), placed IMMEDIATELY before `.pc_table`
    so `ADR` is ALWAYS `< 100 B << 1 MiB` regardless of `.cold_raw_pool` size!
    - Input: `xTmp1 = slotIdx` (`0 ≤ slotIdx < numSlots`).
    - Output:
      * If `.directLeader`: `xTmp1 = codeBase + byteOff`, `xTmp2 = 0`.
      * If cold mid-block / `.empty`: `xWin0 = poolByteOff`, `xWin1 = slotIdx`,
        `xTmp1 = &helperColdMid`, `xTmp2 = 1`.
    - Preserves `x0..x12`, `x19..x29`, `SP`. -/
def emitResolvePcHelperToBuf (b : CodeBuf) (pcTableTarget helperColdMidTarget : UInt32)
    (pcTableByteOff : UInt64) : CodeBuf :=
  let b0 := emitFixupWord b (encodeAdr xTmp2 0#21) pcTableTarget fixupAdr21
  let b1 := b0.emitArm64Word (encodeAddReg64 xTmp3 xTmp2 xTmp1 0#2 2#6)
  let b2 := b1.emitArm64Word (encodeLdr32 xTmp3 xTmp3 0#12)
  let b3 := b2.emitArm64Word (encodeUbfx64 xWin0 xTmp3 31 1)
  let b4 := b3.emitArm64Word (encodeCbnz64 xWin0 9#19)
  -- Hot `.directLeader` (8 words):
  let h0 : BitVec 16 := BitVec.ofNat 16 (pcTableByteOff.toNat % 65536)
  let h1 : BitVec 16 := BitVec.ofNat 16 ((pcTableByteOff.toNat / 65536) % 65536)
  let h2 : BitVec 16 := BitVec.ofNat 16 ((pcTableByteOff.toNat / 4294967296) % 65536)
  let h3 : BitVec 16 := BitVec.ofNat 16 ((pcTableByteOff.toNat / 281474976710656) % 65536)
  let b5 := (((b4.emitArm64Word (encodeMovz64 xWin0 h0 0#2))
                |>.emitArm64Word (encodeMovk64 xWin0 h1 1#2))
                |>.emitArm64Word (encodeMovk64 xWin0 h2 2#2))
                |>.emitArm64Word (encodeMovk64 xWin0 h3 3#2)
  let b6 := b5.emitArm64Word (encodeSubReg64 xTmp2 xTmp2 xWin0)
  let b7 := b6.emitArm64Word (encodeAddReg64 xTmp1 xTmp2 xTmp3)
  let b8 := b7.emitArm64Word (encodeMovz64 xTmp2 0#16 0#2)
  let b9 := b8.emitArm64Word (encodeRet 30#5)
  -- Cold mid-block / `.empty` (6 words):
  let b10 := b9.emitArm64Word (encodeUbfx64 xWin0 xTmp3 0 31)
  let b11 := b10.emitArm64Word (encodeLslImm64 xWin0 xWin0 3)
  let b12 := b11.emitArm64Word (encodeMovReg64 xWin1 xTmp1)
  let b13 := emitFixupWord b12 (encodeAdr xTmp1 0#21) helperColdMidTarget fixupAdr21
  let b14 := b13.emitArm64Word (encodeMovz64 xTmp2 1#16 0#2)
  b14.emitArm64Word (encodeRet 30#5)

@[simp] theorem emitResolvePcHelperToBuf_size (b : CodeBuf) (pt cm : UInt32) (off : UInt64) :
    (emitResolvePcHelperToBuf b pt cm off).bytes.size =
      b.bytes.size + 4 * measureResolvePcHelperWords := by
  unfold emitResolvePcHelperToBuf measureResolvePcHelperWords
  simp

/-- Emit one compact island-local cold fault stub (`halt_pc`, `cuRefund`, `fault_vaddr/len/kind`, `B ep`). -/
def emitFaultStubToBuf (b : CodeBuf) (env : EmitEnv)
    (haltPc : Nat) (cuRefund : Nat) (exitCode : ExitCode) (faultKind : UInt32) (faultLen : UInt32) :
    CodeBuf :=
  let b1 :=
    if cuRefund == 0 then b
    else if cuRefund < 4096 then
      b.emitArm64Word (encodeAddImm64 xCu xCu (BitVec.ofNat 12 cuRefund))
    else
      (emitMovImm64ToBuf b xTmp1 (UInt64.ofNat cuRefund)).emitArm64Word (encodeAddReg64 xCu xCu xTmp1)
  let b2 := (emitMovImm64ToBuf b1 xTmp1 (UInt64.ofNat haltPc)).emitArm64Word (encodeStr64 xTmp1 xCtx 24#12)
  match exitCode with
  | .accessViolation =>
    -- `xTmp3` holds `fault_vaddr`, `xTmp2` holds `fault_kind` (`1=load_av`, `2=store_av`, `3=stack_gap_av`)
    let b3 := b2.emitArm64Word (encodeStr64 xTmp3 xCtx 31#12) -- `+0xF8`
    let b4 := (b3.emitArm64Word (encodeMovz64 xTmp1 (BitVec.ofNat 16 faultLen.toNat) 0#2))
                |>.emitArm64Word (encodeStr32 xTmp1 xCtx 64#12) -- `+0x100`
    let b5 := b4.emitArm64Word (encodeStr32 xTmp2 xCtx 65#12) -- `+0x104`
    emitBToTarget b5 env.epAv
  | .divByZeroOrOverflow =>
    let b3 := (b2.emitArm64Word (encodeMovz64 xTmp1 (BitVec.ofNat 16 faultKind.toNat) 0#2))
                |>.emitArm64Word (encodeStr32 xTmp1 xCtx 65#12)
    emitBToTarget b3 env.epDiv
  | .callDepthExceeded => emitBToTarget b2 env.epCallDepth
  | .invalidCallTarget =>
    let b3 :=
      if faultKind == 0 then b2
      else
        (b2.emitArm64Word (encodeMovz64 xTmp1 (BitVec.ofNat 16 faultKind.toNat) 0#2))
          |>.emitArm64Word (encodeStr32 xTmp1 xCtx 65#12)
    emitBToTarget b3 env.epInvalidCall
  | .syscallAbort => emitBToTarget b2 env.epSyscallAbort
  | .outOfCompute => emitBToTarget b2 env.epOoc
  | .executionOverrun => emitBToTarget b2 env.epOverrun
  | .ok => emitBToTarget b2 env.epOk

/-- Check whether optimized `ir.slots` in `[startPc, endPc)` are pure single-slot 1-CU non-trapping ops
    (so `ColdOocBlockDesc` computes `halt_pc = startPc + max(0, xCu)` in 8 words with ZERO duplicated instructions!). -/
def isPureSingleSlotBlock (ir : PackedIrProg) (startPc endPc : Nat) : Bool :=
  let rec go (pc : Nat) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      if pc ≥ endPc then true
      else
        let isLast := pc + 1 == endPc
        match ir.getSlot pc with
        | .nop c => c ≤ 1 && go (pc + 1) fuel'
        | .checkedWindow .. | .frameBump .. | .endian _ _ | .fastFrameLoad .. => go (pc + 1) fuel'
        | .alu64Imm op _ _ | .alu64Reg op _ _ | .alu32Imm op _ _ | .alu32Reg op _ _ =>
          match op with
          | .div | .mod | .sdiv | .smod => false
          | _ => go (pc + 1) fuel'
        | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _
        | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _ | .exit =>
          isLast
        | _ => false
  go startPc (endPc - startPc)

/-! ### Cold paths: runs of the shared stepper, with the macros it has no word for between them

A block the guest cannot pay for, or a slice whose window check failed, is a chain. A run is a descriptor for `helperColdStep`. A macro with two prices has no word in the pool, so its own code
stands between two runs. In a block that is not paid for it is priced first, or by its outcome. -/

/-- One rung for each number of units up to `m` and either outcome. The key is twice the units, plus one for the first outcome. -/
def rungsOf (stop : Bool → Nat → Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | m + 1 => rungsOf stop m ++ [(2 * (m + 1), stop false (m + 1)), (2 * (m + 1) + 1, stop true (m + 1))]

/-- The rungs in front of `l`, built from the last one back. -/
def rungsFrom (stop : Bool → Nat → Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, l => l
  | m + 1, l => rungsFrom stop m ((2 * (m + 1), stop false (m + 1)) :: (2 * (m + 1) + 1, stop true (m + 1)) :: l)

theorem rungsFrom_eq (stop : Bool → Nat → Nat) (m : Nat) (l : List (Nat × Nat)) : rungsFrom stop m l = rungsOf stop m ++ l := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih => rw [rungsFrom, ih, rungsOf, List.append_assoc]; rfl

/-- What the compiled code runs for `rungsOf`, which copies its list once for every rung. -/
def rungsLoop (stop : Bool → Nat → Nat) (m : Nat) : List (Nat × Nat) := rungsFrom stop m []

@[csimp] theorem rungsOf_eq_loop : @rungsOf = @rungsLoop := by
  funext stop m
  exact (List.append_nil _).symm.trans (rungsFrom_eq stop m []).symm

/-- `x13` becomes the slot of the rung whose key is in `x15`. -/
def emitRungsToBuf (b : CodeBuf) : List (Nat × Nat) → CodeBuf
  | [] => b
  | p :: l =>
    let b := emitMovImm64ToBuf (b.emitArm64Word (encodeCmpImm64 xTmp3 (BitVec.ofNat 12 p.1))) xTmp2 (UInt64.ofNat p.2)
    emitRungsToBuf (b.emitArm64Word (encodeCsel64 xTmp1 xTmp2 xTmp1 Cond.eq)) l

def measureRungsWords : List (Nat × Nat) → Nat
  | [] => 0
  | p :: l => 2 + measureMovImm64Words (UInt64.ofNat p.2) + measureRungsWords l

/-- Take the price in `x13` from the units in `x16`. If they do not suffice, the units and the outcome in `x17` select the slot where the guest is out of compute. -/
def emitSettleToBuf (b : CodeBuf) (rungs : List (Nat × Nat)) (ooc : UInt32) : CodeBuf :=
  let b := (b.emitArm64Word (encodeSubReg64 xCu xWin0 xTmp1)).emitArm64Word (encodeCmpImm64 xCu 0#12)
  let b := b.emitArm64Word (encodeBcond Cond.ge (BitVec.ofNat 19 (measureRungsWords rungs + 5)))
  let b := emitRungsToBuf (b.emitArm64Word (encodeAddReg64 xTmp3 xWin1 xWin0 0#2 1#6)) rungs
  let b := (b.emitArm64Word (encodeStr64 xTmp1 xCtx 24#12)).emitArm64Word (encodeMovz64 xCu 0#16 0#2)
  emitBToTarget b ooc

/-- The macro has run with prices 1 and 2, so the change of the meter is its outcome. -/
def emitPriceToBuf (b : CodeBuf) (ct ca : Nat) (rungs : List (Nat × Nat)) (ooc : UInt32) : CodeBuf :=
  let b := b.emitArm64Word (encodeSubReg64 xWin1 xCu xWin0)
  let b := (b.emitArm64Word (encodeMovz64 xTmp1 (BitVec.ofNat 16 ct) 0#2)).emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 ca) 0#2)
  let b := (b.emitArm64Word (encodeCmpImm64 xWin1 0#12)).emitArm64Word (encodeCsel64 xTmp1 xTmp1 xTmp2 Cond.ne)
  emitSettleToBuf b rungs ooc

/-- Pay `cost` units for the operation at `pc`, whose slots cost one unit each. -/
def emitPaidToBuf (b : CodeBuf) (cost pc : Nat) (ooc : UInt32) : CodeBuf :=
  let b := b.emitArm64Word (encodeMovReg64 xWin0 xCu)
  let b := (b.emitArm64Word (encodeMovz64 xTmp1 (BitVec.ofNat 16 cost) 0#2)).emitArm64Word (encodeMovz64 xWin1 0#16 0#2)
  emitSettleToBuf b (rungsOf (fun _ i => pc + i) (cost - 1)) ooc

/-- In front of the operation at `pc`: a guest without units stops here. What follows may count on one. -/
def emitDoorToBuf (b : CodeBuf) (pc : Nat) (ooc : UInt32) : CodeBuf :=
  let b := b.emitArm64Word (encodeCmpImm64 xCu 0#12)
  let b := b.emitArm64Word (encodeBcond Cond.gt (BitVec.ofNat 19 (measureMovImm64Words (UInt64.ofNat pc) + 3)))
  emitBToTarget ((emitMovImm64ToBuf b xTmp1 (UInt64.ofNat pc)).emitArm64Word (encodeStr64 xTmp1 xCtx 24#12)) ooc

/-- An empty slot at `pc`: the guest pays for it and traps. It does not end its block, so what the block's last operation is does not matter here. -/
def emitEmptyToBuf (b : CodeBuf) (pc : Nat) (inv : UInt32) : CodeBuf :=
  let b := emitMovImm64ToBuf (b.emitArm64Word (encodeSubImm64 xCu xCu 1#12)) xTmp1 (UInt64.ofNat pc)
  let b := (b.emitArm64Word (encodeStr64 xTmp1 xCtx 24#12)).emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 faultKindUnsupported.toNat) 0#2)
  emitBToTarget (b.emitArm64Word (encodeStr32 xTmp2 xCtx 65#12)) inv

/-- The operation at `pc` that ends a chain: pay, and go to its hot code at `last`. -/
def emitLastToBuf (b : CodeBuf) (op : IrOpView) (pc : Nat) (ooc inv last : UInt32) : CodeBuf :=
  match op with
  | .empty => emitEmptyToBuf b pc inv
  | op => emitBToTarget (emitPaidToBuf b op.maxCu pc ooc) last

/-- Macros whose price depends on their outcome. -/
def isForkKind : MacroKind → Bool
  | .csel64 | .boolCset64 | .satSub64 | .uMin64 | .uMax64 | .u128Add | .u128Sub => true
  | _ => false

/-- An operation the stepper has no word for, in a block that is not paid for. -/
def emitMeteredToBuf (b : CodeBuf) (ir : PackedIrProg) (env : EmitEnv) (pc : Nat) (op : IrOpView) : CodeBuf :=
  match op with
  | .macroOp k sp ct ca r0 r1 r2 r3 a0 a1 =>
    if isForkKind k then
      let ct' := IrOpView.decodeMacroCu ct
      let ca' := IrOpView.decodeMacroCu ca
      let stop (t : Bool) (i : Nat) : Nat := RegMacro.stopAt k (if sp == 0 then 1 else sp.toNat) ct' (RegMacro.nextJcc ir pc) t pc i
      let b := emitOpToBuf (b.emitArm64Word (encodeMovReg64 xWin0 xCu)) env pc (.macroOp k sp 1 2 r0 r1 r2 r3 a0 a1)
      emitPriceToBuf b ct' ca' (rungsOf stop (max ct' ca' - 1)) env.epOoc
    else emitOpToBuf (emitPaidToBuf b op.maxCu pc env.epOoc) env pc op
  | _ => emitOpToBuf (emitPaidToBuf b op.maxCu pc env.epOoc) env pc op

/-- The operation ends its block, or traps. -/
def leavesBlock : IrOpView → Bool
  | .ja _ | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .fusedCmpBranch .. | .exit | .empty | .callImm _ | .callReg _ | .callSyscall _ => true
  | _ => false

/-- The stepper runs the operation as the guest does: it does not end the block, and the slots of a macro still hold the instructions it was fused from. -/
def isPooled (ir : PackedIrProg) (pc : Nat) : Bool := !leavesBlock (ir.getSlot pc) && !(ir.getSlot pc).isKey && X64ColdMacro.replaysAt ir pc

/-- The end of the run of such operations from `pc`, and `n` more than their price. -/
def pooledRun (ir : PackedIrProg) (stop : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, pc, n => (pc, n)
  | fuel + 1, pc, n => if pc < stop && isPooled ir pc then pooledRun ir stop fuel (pc + (ir.getSlot pc).slotStride) (n + (ir.getSlot pc).maxCu) else (pc, n)

/-- Give back the debit of the block's header. -/
def emitRefundToBuf (b : CodeBuf) (cost : Nat) : CodeBuf :=
  (emitMovImm64ToBuf b xTmp1 (UInt64.ofNat cost)).emitArm64Word (encodeAddReg64 xCu xCu xTmp1)

/-! ### A comparison of two keys, on a cold path

`pubkeyEqBranch` writes no register, and the fifteen slots behind it write temporaries, so the stepper cannot run them in its place. This code does: eight loads through the lookup helper, in the order of
the slots, with the guest's registers left alone. The guest has not paid. The first load that faults is a trap at its slot if the units reach it, and else the units ran out in front of it. -/

/-- One word of a key, from `base + off + 8k` into `rd`, where bits 3 to 5 of `x17` are `k`. A null answer of the helper goes `miss` words on. -/
def emitKeyLoadToBuf (b : CodeBuf) (rd base : BitVec 5) (off : UInt64) (helper : UInt32) (miss : Nat) : CodeBuf :=
  let b := (emitMovImm64ToBuf b xTmp1 off).emitArm64Word (encodeUbfx64 xTmp3 xWin1 3 3)
  let b := (b.emitArm64Word (encodeAddReg64 xTmp1 xTmp1 xTmp3 0#2 3#6)).emitArm64Word (encodeAddReg64 xTmp1 xTmp1 base)
  let b := (b.emitArm64Word (encodeMovz64 xTmp2 8#16 0#2)).emitArm64Word (encodeStp64Pre 30#5 xTmp1 31#5 (BitVec.ofInt 7 (-2)))
  let b := (emitBlToTarget b helper).emitArm64Word (encodeLdp64Post 30#5 xTmp3 31#5 2#7)
  (b.emitArm64Word (encodeCbz64 xTmp1 (BitVec.ofNat 19 miss))).emitArm64Word (encodeLoadWidth .b8 rd xTmp1 0#12)

def measureKeyLoadWords (off : UInt64) : Nat := measureMovImm64Words off + 9

/-- Words of a round of the loop: both loads, and the comparison. -/
def measureKeyRoundWords (offA offB : UInt64) : Nat := 1 + measureKeyLoadWords offA + measureKeyLoadWords offB + 7

/-- **The comparison.** `x17` is 8 times the number of words compared, plus 64 for each pair that differed. `eq` is the condition under which the guest goes to `tgt`, and `next` is the slot behind. -/
def emitKeyColdToBuf (b : CodeBuf) (baseA baseB : BitVec 5) (offA offB : UInt64) (isNe : Bool) (pc : Nat) (tgt next load ooc av : UInt32) : CodeBuf :=
  let movPc := measureMovImm64Words (UInt64.ofNat pc)
  let b := b.emitArm64Word (encodeMovz64 xWin1 0#16 0#2)
  -- a round
  let b := b.emitArm64Word (encodeMovz64 xWin0 0#16 0#2)
  let b := emitKeyLoadToBuf b xWin0 baseA offA load (measureKeyLoadWords offB + 17)
  let b := emitKeyLoadToBuf b xTmp1 baseB offB load 16
  let b := (b.emitArm64Word (encodeCmpReg64 xWin0 xTmp1)).emitArm64Word (encodeAddImm64 xTmp1 xWin1 64#12)
  let b := (b.emitArm64Word (encodeCsel64 xWin1 xTmp1 xWin1 Cond.ne)).emitArm64Word (encodeAddImm64 xWin1 xWin1 8#12)
  let b := (b.emitArm64Word (encodeUbfx64 xTmp3 xWin1 3 3)).emitArm64Word (encodeCmpImm64 xTmp3 4#12)
  let b := b.emitArm64Word (encodeBcond Cond.ne (BitVec.ofInt 19 (1 - (measureKeyRoundWords offA offB : Int))))
  -- all eight loads served: pay, and go
  let b := b.emitArm64Word (encodeCmpImm64 xCu 16#12)
  let b := b.emitArm64Word (encodeBcond Cond.lt (BitVec.ofNat 19 (movPc + 23)))
  let b := (b.emitArm64Word (encodeSubImm64 xCu xCu 16#12)).emitArm64Word (encodeCmpImm64 xWin1 32#12)
  let b := b.emitArm64Word (encodeBcond (if isNe then Cond.eq else Cond.ne) 2#19)
  let b := emitBToTarget (emitBToTarget b tgt) next
  -- a load faulted: `x16` becomes its slot, counted from here
  let b := (b.emitArm64Word (encodeMovz64 xWin0 1#16 0#2)).emitArm64Word (encodeUbfx64 xWin1 xWin1 3 3)
  let b := (b.emitArm64Word (encodeAddReg64 xWin0 xWin0 xWin1 0#2 2#6)).emitArm64Word (encodeCmpImm64 xWin1 0#12)
  let b := (b.emitArm64Word (encodeSubImm64 xTmp1 xWin0 1#12)).emitArm64Word (encodeCsel64 xWin0 xTmp1 xWin0 Cond.ne)
  let b := (b.emitArm64Word (encodeCmpReg64 xCu xWin0)).emitArm64Word (encodeBcond Cond.le (BitVec.ofNat 19 (movPc + 10)))
  let b := (b.emitArm64Word (encodeSubReg64 xCu xCu xWin0)).emitArm64Word (encodeSubImm64 xCu xCu 1#12)
  let b := (emitMovImm64ToBuf b xTmp1 (UInt64.ofNat pc)).emitArm64Word (encodeAddReg64 xTmp1 xTmp1 xWin0)
  let b := (b.emitArm64Word (encodeStr64 xTmp1 xCtx 24#12)).emitArm64Word (encodeStr64 xTmp3 xCtx 31#12)
  let b := (b.emitArm64Word (encodeMovz64 xTmp1 8#16 0#2)).emitArm64Word (encodeStr32 xTmp1 xCtx 64#12)
  let b := emitBToTarget (b.emitArm64Word (encodeStr32 xTmp2 xCtx 65#12)) av
  -- out of units
  let b := (emitMovImm64ToBuf b xTmp1 (UInt64.ofNat pc)).emitArm64Word (encodeAddReg64 xTmp1 xTmp1 xCu)
  let b := (b.emitArm64Word (encodeStr64 xTmp1 xCtx 24#12)).emitArm64Word (encodeMovz64 xCu 0#16 0#2)
  emitBToTarget b ooc

/-- The comparison at slot `pc`. The loads of the slots behind it name the keys: the first one's second word is loaded at slot 3, the second one's first word at slot 1. -/
def emitKeyToBuf (b : CodeBuf) (ir : PackedIrProg) (env : EmitEnv) (pc : Nat) : CodeBuf :=
  match ir.getSlot pc, ir.getSlot (pc + 3), ir.getSlot (pc + 1) with
  | .macroOp _ span _ _ _ _ r2 _ _ a1, .fastWinLoad _ _ _ baseA offA _, .fastWinLoad _ _ _ baseB offB _ =>
    emitKeyColdToBuf b (gprOf baseA) (gprOf baseB) (sextInt64 (offA.toInt - 8)) (sextInt64 offB.toInt) (r2 != 0) pc
      (env.pcToBlockId (pubkeyTargetPcOf pc span a1)) (env.pcToBlockId (pc + span.toNat)) env.helperLoadSlow env.epOoc env.epAv
  | _, _, _ => b

/-- What a chain appends to: the code, the pool, and the table of its descriptors. -/
structure ChainSt where
  buf   : CodeBuf
  pool  : ColdPool
  table : ByteArray
  count : UInt32

/-- Append little-endian `UInt32` to a `ByteArray` table. -/
@[inline] private def pushTableU32LE (ba : ByteArray) (v : UInt32) : ByteArray :=
  ba.push (v &&& 0xFF).toUInt8
    |>.push ((v >>> 8) &&& 0xFF).toUInt8
    |>.push ((v >>> 16) &&& 0xFF).toUInt8
    |>.push ((v >>> 24) &&& 0xFF).toUInt8

/-- The run `[pc, stop)` on the stepper, with `refund` in its descriptor. -/
def chainRun (ir : PackedIrProg) (helper : UInt32) (t : ChainSt) (pc stop refund : Nat) : ChainSt :=
  let (pool, off, _) := t.pool.appendAt ir pc stop 0
  { buf := emitArm64CompactDeoptStub t.buf t.count helper, pool, count := t.count + 1
    table := pushTableU32LE (pushTableU32LE (pushTableU32LE t.table off) pc.toUInt32) (UInt32.ofNat refund) }

/-- **A block the guest may not be able to pay for**, from slot `pc` to `stop`. `next` is the block behind it and `last` the hot code in front of its last operation. -/
def chainOoc (ir : PackedIrProg) (env : EmitEnv) (helper next last : UInt32) (stop : Nat) : Nat → Nat → ChainSt → ChainSt
  | 0, _, t => { t with buf := emitBToTarget t.buf next }
  | fuel + 1, pc, t =>
    if pc < stop then
      let op := ir.getSlot pc
      if op.isKey then { t with buf := emitKeyToBuf (emitDoorToBuf t.buf pc env.epOoc) ir env pc }
      else if leavesBlock op then { t with buf := emitLastToBuf (emitDoorToBuf t.buf pc env.epOoc) op pc env.epOoc env.epInvalidCall last }
      else
        let (e, _) := pooledRun ir stop (stop - pc) pc 0
        if pc < e then chainOoc ir env helper next last stop fuel e (chainRun ir helper t pc e 0)
        else chainOoc ir env helper next last stop fuel (pc + op.slotStride) { t with buf := emitMeteredToBuf (emitDoorToBuf t.buf pc env.epOoc) ir env pc op }
    else { t with buf := emitBToTarget t.buf next }

/-- **The replay of a slice** the guest has paid for. `owed` is what the block still holds for the slots from `pc` on: a trap gives it back. -/
def chainReplay (ir : PackedIrProg) (env : EmitEnv) (helper resume : UInt32) (stop : Nat) : Nat → Nat → Nat → ChainSt → ChainSt
  | 0, _, _, t => { t with buf := emitBToTarget t.buf resume }
  | fuel + 1, pc, owed, t =>
    if pc < stop then
      let op := ir.getSlot pc
      if op.isKey then { t with buf := emitKeyToBuf (emitRefundToBuf t.buf owed) ir env pc } else
      let (e, n) := pooledRun ir stop (stop - pc) pc 0
      if pc < e then chainReplay ir env helper resume stop fuel e (owed - n) (chainRun ir helper t pc e owed)
      else chainReplay ir env helper resume stop fuel (pc + op.slotStride) (owed - op.maxCu) { t with buf := emitOpToBuf t.buf env pc op }
    else { t with buf := emitBToTarget t.buf resume }

/-! ## 5. Single-Pass `applyArm64Fixups` & `<= 640 KiB` Island Compilation Driver -/

/-- Patch a single ARMv8-A branch/ADR word at `patchByteOff` targeting `targetByteOff` (`4`-byte aligned). -/
@[inline] def patchArm64Word (origWord : UInt32) (kind : UInt8) (patchByteOff targetByteOff : Nat) : UInt32 :=
  let byteDelta : Int := (targetByteOff : Int) - (patchByteOff : Int)
  let wordDelta : Int := byteDelta / 4
  let bv := origWord.toBitVec
  let patched : BitVec 32 :=
    match kind with
    | 0 => encodeB (BitVec.ofInt 26 wordDelta)
    | 1 => encodeBl (BitVec.ofInt 26 wordDelta)
    | 2 =>
      let cond : BitVec 4 := BitVec.extractLsb' 0 4 bv
      encodeBcond cond (BitVec.ofInt 19 wordDelta)
    | 3 =>
      let rt : BitVec 5 := BitVec.extractLsb' 0 5 bv
      encodeCbz64 rt (BitVec.ofInt 19 wordDelta)
    | 4 =>
      let rt : BitVec 5 := BitVec.extractLsb' 0 5 bv
      encodeCbnz64 rt (BitVec.ofInt 19 wordDelta)
    | 5 =>
      let rd : BitVec 5 := BitVec.extractLsb' 0 5 bv
      encodeAdr rd (BitVec.ofInt 21 byteDelta)
    | 6 => encodeCbz32 (BitVec.extractLsb' 0 5 bv) (BitVec.ofInt 19 wordDelta)
    | 7 => encodeCbnz32 (BitVec.extractLsb' 0 5 bv) (BitVec.ofInt 19 wordDelta)
    | 8 => encodeTestBit0 false (BitVec.extractLsb' 0 5 bv) (BitVec.ofInt 14 wordDelta)
    | 9 => encodeTestBit0 true (BitVec.extractLsb' 0 5 bv) (BitVec.ofInt 14 wordDelta)
    | _ => bv
  UInt32.ofBitVec patched

/-- Apply all recorded `(patchByteOff, targetId, fixupKind)` fixups in place over `buf.bytes`. -/
def applyArm64Fixups (buf : CodeBuf) (targetByteOffs : Array UInt32) : ByteArray :=
  buf.foldFixups (init := buf.bytes) fun bytes (patchOff, targetId, kind) =>
    let pos := patchOff.toNat
    if pos + 4 ≤ bytes.size && targetId.toNat < targetByteOffs.size then
      let tgtOff := targetByteOffs[targetId.toNat]!.toNat
      let orig := Sbpf.readU32LE bytes pos
      let patched := patchArm64Word orig kind pos tgtOff
      CodeBuf.patchU32LE bytes pos patched
    else
      bytes

theorem applyArm64Fixups_size (buf : CodeBuf) (offs : Array UInt32) :
    (applyArm64Fixups buf offs).size = buf.bytes.size := by
  unfold applyArm64Fixups
  have hfold : ∀ (fs : List (UInt32 × UInt32 × UInt8)) (acc : ByteArray),
      (fs.foldl (fun bytes (f : UInt32 × UInt32 × UInt8) =>
        let pos := f.1.toNat
        if pos + 4 ≤ bytes.size && f.2.1.toNat < offs.size then
          let tgtOff := offs[f.2.1.toNat]!.toNat
          let orig := Sbpf.readU32LE bytes pos
          let patched := patchArm64Word orig f.2.2 pos tgtOff
          CodeBuf.patchU32LE bytes pos patched
        else bytes) acc).size = acc.size := by
    intro fs
    induction fs with
    | nil => intro acc; rfl
    | cons f rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      split
      · exact CodeBuf.patchU32LE_size acc _ _
      · rfl
  unfold CodeBuf.foldFixups
  rw [← Array.foldl_toList]
  exact hfold buf.fixups.toList buf.bytes

/-- Zero-allocation structurally recursive index range `[start, stop)` (kernel-reducible). -/
private structure IdxRange where
  start : Nat
  stop  : Nat

@[specialize] private def IdxRange.forInLoop {m : Type u → Type v} [Monad m] {β : Type u}
    (i : Nat) (rem : Nat) (acc : β) (f : Nat → β → m (ForInStep β)) : m β :=
  match rem with
  | 0 => pure acc
  | n + 1 => do
    match ← f i acc with
    | .done b  => pure b
    | .yield b => forInLoop (i + 1) n b f

@[inline] private instance [Monad m] : ForIn m IdxRange Nat where
  forIn r init f := IdxRange.forInLoop r.start (r.stop - r.start) init f

/-- Per-island block range `[startBlk, endBlk)` keeping each island `<= 640 KiB` (`163,840` words). -/
structure Arm64Island where
  islandId : UInt32
  startBlk : Nat
  endBlk   : Nat
  deriving Repr, Inhabited

/-- Partition `plan.blocks` into `<= 640 KiB` `imm19`-safe islands in ONE linear O(N) pass using
    our closed-form `measureBlockWords` upper bound (`isNearBlock := false` conservatively). -/
def partitionIslands (ir : PackedIrProg) (plan : MachPlan) (baseEnv : EmitEnv) :
    Array Arm64Island × Array UInt32 × Array Nat :=
  let nBlks := plan.blocks.size
  Id.run do
    let mut islands : Array Arm64Island := #[]
    let mut blkToIsland : Array UInt32 := Array.emptyWithCapacity nBlks
    let mut bounds := Array.emptyWithCapacity (nBlks + 1) |>.push (0 : Nat)
    let mut curStart : Nat := 0
    let mut curWords : Nat := 0
    let mut islandId : UInt32 := 0
    for i in IdxRange.mk 0 nBlks do
      let blk := plan.blocks[i]!
      -- Include the per-block reserve for alternate entries and fallthroughs
      -- in both the island budget and the shorter bit-test range check.
      let bw := measureBlockWords ir baseEnv blk true + 24
      bounds := bounds.push (bounds[i]! + bw)
      if i > curStart && curWords + bw > arm64IslandHotCapWords then
        islands := islands.push { islandId, startBlk := curStart, endBlk := i }
        islandId := islandId + 1
        curStart := i
        curWords := bw
        blkToIsland := blkToIsland.push islandId
      else
        curWords := curWords + bw
        blkToIsland := blkToIsland.push islandId
    if nBlks > 0 then
      islands := islands.push { islandId, startBlk := curStart, endBlk := nBlks }
    return (islands, blkToIsland, bounds)

/-- Internal cold stub record queued while emitting an island's hot blocks, flushed into that
    island's own `imm19`-near footer! -/
structure QueuedFaultStub where
  targetId  : UInt32
  haltPc    : Nat
  cuRefund  : Nat
  exitCode  : ExitCode
  faultKind : UInt32
  faultLen  : UInt32
  deriving Inhabited

/-- Which field of `TrapTargets` a fault goes to. -/
inductive TrapSite where
  | divZero | divOvf | avLoad | avStore | callDepth | invalidCall | sysAbort

def TrapTargets.set (t : TrapTargets) (site : TrapSite) (id : UInt32) : TrapTargets :=
  match site with
  | .divZero => { t with divZero := id }
  | .divOvf => { t with divOvf := id }
  | .avLoad => { t with avLoad := id }
  | .avStore => { t with avStore := id }
  | .callDepth => { t with callDepth := id }
  | .invalidCall => { t with invalidCall := id }
  | .sysAbort => { t with sysAbort := id }

/-- The faults of a division by the constant `imm`. Zero always faults, and `-1` can only overflow, in a signed division. No other
    divisor has a branch to a stub. -/
def divImmFaults (sg : Bool) (imm : Int32) : List (TrapSite × ExitCode × UInt32 × UInt32) :=
  if imm == 0 then [(.divZero, .divByZeroOrOverflow, faultKindDivByZero, 0)]
  else if sg && imm == -1 then [(.divOvf, .divByZeroOrOverflow, faultKindDivOverflow, 0)]
  else []

/-- Every fault the native code of a slot can take: where it is raised, its exit code, kind and
    access length. In a cold replay the frame and window accesses go through the checked helpers, so
    they can fault as well. -/
def slotFaults (isInvalidCallImm : UInt32 → Bool) (cold : Bool) (op : IrOpView) :
    List (TrapSite × ExitCode × UInt32 × UInt32) :=
  let load (w : MemWidth) := [(.avLoad, .accessViolation, faultKindLoadAv, w.bytes.toUInt32)]
  let store (w : MemWidth) := [(.avStore, .accessViolation, faultKindStoreAv, w.bytes.toUInt32)]
  match op with
  | .alu64Imm aop _ imm | .alu32Imm aop _ imm =>
    match aop with
    | .div | .mod => divImmFaults false imm
    | .sdiv | .smod => divImmFaults true imm
    | _ => []
  | .alu64Reg aop _ _ | .alu32Reg aop _ _ | .fusedCmpBranch _ _ aop _ _ _ _ _ _ =>
    match aop with
    | .div | .mod => [(.divZero, .divByZeroOrOverflow, faultKindDivByZero, 0)]
    | .sdiv | .smod => [(.divZero, .divByZeroOrOverflow, faultKindDivByZero, 0),
        (.divOvf, .divByZeroOrOverflow, faultKindDivOverflow, 0)]
    | _ => []
  | .ldx w _ _ _ => load w
  | .stx w _ _ _ | .stImm w _ _ _ => store w
  | .fastWinLoad _ w _ _ _ _ | .fastFrameLoad w _ _ => if cold then load w else []
  | .fastWinStoreReg _ w _ _ _ _ | .fastWinStoreImm _ w _ _ _ _
  | .fastFrameStoreReg w _ _ | .fastFrameStoreImm w _ _ => if cold then store w else []
  | .macroOp .winLoadPair64 _ _ _ _ _ _ _ _ _ => if cold then load .b8 else []
  | .macroOp .winStorePair64 _ _ _ _ _ _ _ _ _ => if cold then store .b8 else []
  | .callImm tgt =>
    if isInvalidCallImm tgt then [(.invalidCall, .invalidCallTarget, faultKindUnsupported, 0)]
    else [(.callDepth, .callDepthExceeded, faultKindNone, 0)]
  | .callReg _ => [(.callDepth, .callDepthExceeded, faultKindNone, 0),
      (.invalidCall, .invalidCallTarget, faultKindNone, 0)]
  | .callSyscall _ => [(.sysAbort, .syscallAbort, faultKindNone, 0)]
  | .empty => [(.invalidCall, .invalidCallTarget, faultKindUnsupported, 0)]
  | _ => []

/-- Give each fault of a slot a fresh target and queue its stub. -/
def allocFaults (faults : List (TrapSite × ExitCode × UInt32 × UInt32)) (haltPc cuRefund : Nat)
    (t : TrapTargets) (offs : Array UInt32) (queue : Array QueuedFaultStub) :
    TrapTargets × Array UInt32 × Array QueuedFaultStub :=
  match faults with
  | [] => (t, offs, queue)
  | (site, exitCode, faultKind, faultLen) :: rest =>
    let id := offs.size.toUInt32
    allocFaults rest haltPc cuRefund (t.set site id) (offs.push 0)
      (queue.push { targetId := id, haltPc, cuRefund, exitCode, faultKind, faultLen })

/-- The shared epilogues as fault targets: what a slot that cannot trap is given. -/
def EmitEnv.sharedTraps (env : EmitEnv) : TrapTargets :=
  { divZero := env.epDiv, divOvf := env.epDiv, avLoad := env.epAv, avStore := env.epAv,
    callDepth := env.epCallDepth, invalidCall := env.epInvalidCall, sysAbort := env.epSyscallAbort }

/-- Internal cold deopt slice record queued for `.guarded1`/`.guarded2` slices in an island. -/
structure QueuedDeoptSlice where
  targetId     : UInt32
  slice        : MachSlice
  resumeTarget : UInt32
  blockMaxCu   : Nat := 0
  deriving Inhabited

/-- Internal out-of-line `ext_regions` window-guard miss stub queued in an island's cold footer. -/
structure QueuedWinMiss where
  targetId         : UInt32
  deoptTarget      : UInt32
  resumeAfterGuard : UInt32
  guard            : WindowGuardPlan
  deriving Inhabited

/-- Append compact 8-byte `FaultDesc` table entry:
    `(haltPc : u32, cuRefund : u16, exitCode : u8, auxInfo : u8)`. -/
@[inline] private def pushFaultTableEntry (ba : ByteArray)
    (haltPc cuRefund : Nat) (exitCode : ExitCode) (faultKind faultLen : UInt32) : ByteArray :=
  let aux : UInt8 := ((faultLen &&& (0xF : UInt32)) ||| ((faultKind &&& (0xF : UInt32)) <<< (4 : UInt32))).toUInt8
  (pushTableU32LE ba (UInt32.ofNat haltPc))
    |>.push (UInt8.ofNat (cuRefund % 256))
    |>.push (UInt8.ofNat ((cuRefund / 256) % 256))
    |>.push exitCode.toUInt32.toUInt8
    |>.push aux

/-- Emit the queued fault stubs, each at its own target: an index into the shared fault table, or
    the whole stub when the refund does not fit the table's 16 bits. -/
def emitFaultStubs (env : EmitEnv) (helperFaultTable : UInt32) (stubs : Array QueuedFaultStub)
    (buf : CodeBuf) (offs : Array UInt32) (table : ByteArray) (count : UInt32) :
    CodeBuf × Array UInt32 × ByteArray × UInt32 :=
  stubs.foldl (init := (buf, offs, table, count)) fun (buf, offs, table, count) stub =>
    let offs := offs.set! stub.targetId.toNat buf.bytes.size.toUInt32
    if stub.cuRefund < 65536 then
      (emitArm64CompactIdxJump buf count helperFaultTable, offs,
        pushFaultTableEntry table stub.haltPc stub.cuRefund stub.exitCode stub.faultKind stub.faultLen, count + 1)
    else
      (emitFaultStubToBuf buf env stub.haltPc stub.cuRefund stub.exitCode stub.faultKind stub.faultLen,
        offs, table, count)

private structure IslandHot where
  buf : CodeBuf
  offsets : Array UInt32
  ooc : Array (UInt32 × ColdOocBlockDesc) := #[]
  faults : Array QueuedFaultStub := #[]
  misses : Array QueuedWinMiss := #[]
  deopts : Array QueuedDeoptSlice := #[]
  memCalls : Array QueuedMemCall := #[]
  loads : Bool := false
  stores : Bool := false

/-- Keep the original island IDs for branch selection. Only labels after
the fixed helper table, the entries behind the checks (from `bodies` on) and those in front of the last operations (from `lasts` on) are private. Queue order is also pool insertion order. -/
private def linkHot (bodies lasts fixed : Nat) (dst : IslandHot) (base : Nat)
    (part : ParallelEmit.Span × IslandHot) : IslandHot := Id.run do
  let (r, src) := part
  let ⟨cb, offsets, ooc, faults, misses, deopts, memCalls, loads, stores⟩ := dst
  let mut offsets := offsets
  for i in [r.lo:r.hi] do
    offsets := offsets.set! i (src.offsets[i]! + base.toUInt32)
    offsets := offsets.set! (bodies + i) (src.offsets[bodies + i]! + base.toUInt32)
    offsets := offsets.set! (lasts + i) (src.offsets[lasts + i]! + base.toUInt32)
  let mut memCalls := memCalls
  let mut j := 0
  let mut ids := Array.emptyWithCapacity (src.offsets.size - fixed)
  for i in [fixed:src.offsets.size] do
    let fresh := offsets.size.toUInt32
    let mut id := fresh
    if j < src.memCalls.size && src.memCalls[j]!.targetId.toNat == i then
      let key := src.memCalls[j]!.key
      j := j + 1
      match findMemCall memCalls key with
      | some existing => id := existing
      | none => memCalls := memCalls.push ⟨fresh, key⟩
    if id == fresh then
      let off := src.offsets[i]!
      offsets := offsets.push (if off == 0 then 0 else off + base.toUInt32)
    ids := ids.push id
  let rename (id : UInt32) := if id.toNat < fixed then id else ids[id.toNat - fixed]!
  let fs := ParallelEmit.relocate cb.fixupData src.buf.fixupData base.toUInt32 rename
  let mut ooc := ooc
  for (id,d) in src.ooc do ooc := ooc.push (rename id,d)
  let mut faults := faults
  for t in src.faults do faults := faults.push { t with targetId := rename t.targetId }
  let mut misses := misses
  for t in src.misses do
    misses := misses.push { t with targetId := rename t.targetId, deoptTarget := rename t.deoptTarget,
                                   resumeAfterGuard := rename t.resumeAfterGuard }
  let mut deopts := deopts
  for t in src.deopts do
    deopts := deopts.push { t with targetId := rename t.targetId, resumeTarget := rename t.resumeTarget }
  return ⟨{ cb with fixupData := fs }, offsets, ooc, faults, misses, deopts, memCalls,
    loads || src.loads, stores || src.stores⟩

private def parallelIsland (bodies lasts fixed width : Nat) (isl : Arm64Island)
    (emit : ParallelEmit.Span → CodeBuf → Array UInt32 → IslandHot)
    (buf : CodeBuf) (offsets : Array UInt32) : IslandHot :=
  if width == 0 then emit ⟨isl.startBlk,isl.endBlk⟩ buf offsets else
  let chunks := ParallelEmit.orderedMap (fun (r : ParallelEmit.Span) =>
    let n := r.hi - r.lo
    let cb : CodeBuf := { bytes := ByteArray.emptyWithCapacity (n * 96)
                          fixupData := FixupSlab.emptyWithCapacity (n * 4) }
    (r, emit r cb (Array.replicate fixed 0))) (ParallelEmit.spans id width isl.startBlk isl.endBlk)
  let ⟨bytes,pcs,fs⟩ := buf
  let (out,h) := ParallelEmit.concatChunksWithPrefixSum
    (fun (c : ParallelEmit.Span × IslandHot) => c.2.buf.bytes) (linkHot bodies lasts fixed)
    (bytes, { buf := ⟨ByteArray.empty,pcs,fs⟩, offsets }) chunks
  ⟨⟨out,h.buf.pcOffs,h.buf.fixupData⟩, h.offsets, h.ooc, h.faults, h.misses, h.deopts, h.memCalls, h.loads, h.stores⟩

/-- Return the buffer with its current offset. The body offset is used after the
    slot loop. Keep the size read here so the loop owns the byte array outright. -/
@[noinline] private def sliceBodyStart (b : CodeBuf) : CodeBuf × UInt32 :=
  (b, b.bytes.size.toUInt32)

/-! ## The slots of a slice

`walkSlots` is the driver's innermost loop. The compiled code is `walkRaw`, which branches on the tag of the packed word and hands the fields to the emitters: no slot is decoded into an
`IrOpView` and no environment is made for it, except for the rare ones, which go through `walkOp`. -/

/-- Where the emitter stands inside a slice. -/
structure SlotWalk where
  buf      : CodeBuf
  offs     : Array UInt32
  faults   : Array QueuedFaultStub
  memCalls : Array QueuedMemCall
  /-- The word in front of the last operation emitted so far. -/
  last     : UInt32
  pc       : Nat
  cu       : Nat

/-- What a slice asks of its block: `env` holds everything but the slot's own trap targets, `paid` is what the block has debited, `stop` the end of the slice. -/
structure SliceCtx where
  env   : EmitEnv
  start : Nat
  paid  : Nat
  stop  : Nat

/-- What a trap of `op` has used of the block's debit: a fused branch traps in its first half. -/
@[inline] def usedAtTrap (op : IrOpView) (cu : Nat) : Nat :=
  match op with
  | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => cu + 1
  | _ => cu + machOpMaxCu op

/-- The slot `op` at `t.pc`. Stubs are queued only for operations that can trap. Two adjacent 64-bit accesses share one word. -/
def walkOp (ir : PackedIrProg) (c : SliceCtx) (op : IrOpView) (t : SlotWalk) : SlotWalk :=
  match t with
  | ⟨buf, offs, faults, memCalls, _, pc, cu⟩ =>
    let tr := allocFaults (slotFaults c.env.isInvalidCallImm false op) pc
      (if c.paid ≥ usedAtTrap op cu then c.paid - usedAtTrap op cu else 0) c.env.sharedTraps offs faults
    let mc := allocMemCall (match op with | .callImm tgt => callKeyAt ir c.start pc tgt | _ => none) tr.2.1 memCalls
    let at' := sliceBodyStart buf
    match selectPair64 ir (fixedFrame4K c.env.ver c.env.cfg) pc c.stop op with
    | some pair => ⟨at'.1.emitArm64Word pair.word, mc.2.1, tr.2.2, mc.2.2, at'.2, pc + 2, cu + machOpMaxCu op + 1⟩
    | none => ⟨emitOpToBuf at'.1 { c.env with traps := tr.1, memCallStub := mc.1 } pc op, mc.2.1, tr.2.2, mc.2.2, at'.2, pc + opSlotStride op, cu + machOpMaxCu op⟩

def walkSlots (ir : PackedIrProg) (c : SliceCtx) : Nat → SlotWalk → SlotWalk
  | 0, t => t
  | n + 1, t => walkSlots ir c n (if t.pc < c.stop then walkOp ir c (ir.getSlot t.pc) t else t)

/-- The operations that divide, and so can trap. -/
def divides : AluOp → Bool
  | .div | .mod | .sdiv | .smod => true
  | _ => false

/-- The part of `emitOpToBuf` for a fused comparison and branch. -/
def emitFused (b : CodeBuf) (env : EmitEnv) (pc : Nat) (is32 isImm : Bool) (aluOp : AluOp) (cond : JmpCond) (dst src : Reg) (brOff : Int16) (aluImm cmpImm : Int32) : CodeBuf :=
  let tgt := env.pcToBlockId (jumpPcOf (pc + 1) brOff)
  if isImm && aluOp == .and && aluImm == 1 && zeroTest cond cmpImm then emitBitBranch b (cond == .ne) (gprOf dst) tgt (env.bitNear tgt)
  else if !fusedWritesDst aluOp then emitFusedAndTest b is32 isImm cond dst src aluImm cmpImm tgt (env.isNearBlock tgt)
  else
    let b1 :=
      if is32 then
        if isImm then emitAlu32ImmToBuf b env.ver aluOp dst aluImm env.epDiv env.epDiv else emitAlu32RegToBuf b env.ver aluOp dst src env.epDiv env.epDiv
      else
        if isImm then emitAlu64ImmToBuf b env.ver aluOp dst aluImm env.epDiv env.epDiv else emitAlu64RegToBuf b aluOp dst src env.epDiv env.epDiv
    emitImmJcc b1 is32 cond dst cmpImm tgt (env.isNearBlock tgt)

open IrOpView in
/-- A slot that is neither a division, nor a memory call, nor half of a pair, from its packed word. Its fault, if it is an access through the lookup helpers, goes to `av`. `none`: not one of these. -/
@[inline] def emitRaw (b : CodeBuf) (env : EmitEnv) (fixed : Bool) (pc : Nat) (lo hi : UInt64) (av : UInt32) : CodeBuf :=
  match byte0 lo with
  | 1 =>
    if byte2 lo == 10 && aluOpOfU8 (byte1 lo) == .add then emitFrameBumpToBuf b (Int32.ofUInt32 (word0 hi))
    else emitAlu64ImmToBuf b env.ver (aluOpOfU8 (byte1 lo)) (byte2 lo) (Int32.ofUInt32 (word0 hi)) env.epDiv env.epDiv
  | 2 => emitAlu64RegToBuf b (aluOpOfU8 (byte1 lo)) (byte2 lo) (byte3 lo) env.epDiv env.epDiv
  | 3 => emitAlu32ImmToBuf b env.ver (aluOpOfU8 (byte1 lo)) (byte2 lo) (Int32.ofUInt32 (word0 hi)) env.epDiv env.epDiv
  | 4 => emitAlu32RegToBuf b env.ver (aluOpOfU8 (byte1 lo)) (byte2 lo) (byte3 lo) env.epDiv env.epDiv
  | 6 => emitMovImm64ToBuf b (gprOf (byte2 lo)) hi
  | 7 => emitSlowLoadToBuf b env (memWidthOfU8 (byte1 lo)) (byte2 lo) (byte3 lo) (Int16.ofUInt16 (half2 lo)) av
  | 8 => emitSlowStoreRegToBuf b env (memWidthOfU8 (byte1 lo)) (byte2 lo) (byte3 lo) (Int16.ofUInt16 (half2 lo)) av
  | 9 => emitSlowStoreImmToBuf b env (memWidthOfU8 (byte1 lo)) (byte2 lo) (Int16.ofUInt16 (half2 lo)) (Int32.ofUInt32 (word0 hi)) av
  | 10 => emitBToTarget b (env.pcToBlockId (jumpPcOf pc (Int16.ofUInt16 (half2 lo))))
  | 11 =>
    let tgt := env.pcToBlockId (jumpPcOf pc (Int16.ofUInt16 (half2 lo)))
    emitImmJcc b false (jmpCondOfU8 (byte1 lo)) (byte2 lo) (Int32.ofUInt32 (word0 hi)) tgt (env.isNearBlock tgt)
  | 12 =>
    let tgt := env.pcToBlockId (jumpPcOf pc (Int16.ofUInt16 (half2 lo)))
    let r := emitCmp64FlagsToBuf b (jmpCondOfU8 (byte1 lo)) (gprOf (byte2 lo)) false (gprOf (byte3 lo)) 0
    emitBcondToTarget r.1 r.2 tgt (env.isNearBlock tgt)
  | 21 =>
    match frameAddr fixed (memWidthOfU8 (byte1 lo)) (Int16.ofUInt16 (half2 lo)) with
    | .signed v => emitFastFrameLoadToBuf b (memWidthOfU8 (byte1 lo)) (byte2 lo) v
    | .scaled d => emitFastWinLoadToBuf b xFrameTop (memWidthOfU8 (byte1 lo)) (gprOf (byte2 lo)) d
  | 22 =>
    match frameAddr fixed (memWidthOfU8 (byte1 lo)) (Int16.ofUInt16 (half2 lo)) with
    | .signed v => emitFastFrameStoreRegToBuf b (memWidthOfU8 (byte1 lo)) (byte2 lo) v
    | .scaled d => emitFastWinStoreRegToBuf b xFrameTop (memWidthOfU8 (byte1 lo)) (gprOf (byte2 lo)) d
  | 23 =>
    match frameAddr fixed (memWidthOfU8 (byte1 lo)) (Int16.ofUInt16 (half2 lo)) with
    | .signed v => emitFastFrameStoreImmToBuf b (memWidthOfU8 (byte1 lo)) v (Int32.ofUInt32 (word0 hi))
    | .scaled d => emitFastWinStoreImmToBuf b xFrameTop (memWidthOfU8 (byte1 lo)) d (Int32.ofUInt32 (word0 hi))
  | 25 => emitFastWinLoadToBuf b (winRegOf (byte1 lo &&& 1)) (memWidthOfU8 (byte1 lo >>> 1)) (gprOf (byte2 lo)) (half3 lo).toNat
  | 26 => emitFastWinStoreRegToBuf b (winRegOf (byte1 lo &&& 1)) (memWidthOfU8 (byte1 lo >>> 1)) (gprOf (byte3 lo)) (half3 lo).toNat
  | 27 => emitFastWinStoreImmToBuf b (winRegOf (byte1 lo &&& 1)) (memWidthOfU8 (byte1 lo >>> 1)) (half3 lo).toNat (Int32.ofUInt32 (word0 hi))
  | 28 =>
    emitFused b env pc ((byte2 lo &&& 1) == 1) (((byte2 lo >>> 1) &&& 1) == 1) (aluOpOfU8 (byte1 lo)) (jmpCondOfU8 (byte2 lo >>> 2)) (half3 lo).toUInt8 (half3 lo >>> 8).toUInt8
      (Int16.ofUInt16 (half2 lo)) (Int32.ofUInt32 (word0 hi)) (Int32.ofUInt32 (word1 hi))
  | _ => b

/-- How a slot is walked: by `emitRaw`, by `emitRaw` with one access fault, or by `walkOp`. -/
inductive RawClass where
  | plain | load | store | rare
  deriving DecidableEq

open IrOpView in
@[inline] def rawClass (ir : PackedIrProg) (pc stop : Nat) (lo : UInt64) : RawClass :=
  match byte0 lo with
  | 1 | 2 | 3 | 4 | 28 => if divides (aluOpOfU8 (byte1 lo)) then .rare else .plain
  | 6 | 10 | 11 | 12 | 23 | 24 | 27 => .plain
  | 21 | 22 | 25 | 26 => if pairTag ir pc stop (byte0 lo) then .rare else .plain
  | 7 => .load
  | 8 | 9 => .store
  | _ => .rare

open IrOpView in
/-- `walkOp` for the rare slots, kept out of the loop. -/
@[noinline] def walkRare (ir : PackedIrProg) (c : SliceCtx) (lo hi : UInt64) (t : SlotWalk) : SlotWalk := walkOp ir c (decodeSlot lo hi) t

open IrOpView in
/-- The stub of an access at `pc` that goes through the lookup helpers. -/
def accessStub (c : SliceCtx) (id : UInt32) (pc cu : Nat) (kind : UInt32) (lo : UInt64) : QueuedFaultStub :=
  { targetId := id, haltPc := pc, cuRefund := if c.paid ≥ cu + 1 then c.paid - (cu + 1) else 0, exitCode := .accessViolation, faultKind := kind, faultLen := (memWidthOfU8 (byte1 lo)).bytes.toUInt32 }

open IrOpView in
/-- `walkSlots` on the packed words. `here` is the size of `b`. -/
def walkRaw (ir : PackedIrProg) (c : SliceCtx) (fixed : Bool) : Nat → Nat → Nat → CodeBuf → Array UInt32 → Array QueuedFaultStub → Array QueuedMemCall → UInt32 → UInt32 → SlotWalk
  | 0, pc, cu, b, o, f, m, last, _ => ⟨b, o, f, m, last, pc, cu⟩
  | n + 1, pc, cu, b, o, f, m, last, here =>
    if pc < c.stop then
      let r := ir.getSlotRaw pc
      let k := if byte0 r.1 == 28 then 2 else 1
      match rawClass ir pc c.stop r.1 with
      | .plain =>
        let b' := emitRaw b c.env fixed pc r.1 r.2 0
        walkRaw ir c fixed n (pc + if byte0 r.1 == 6 then 2 else k) (cu + k) b' o f m here b'.bytes.size.toUInt32
      | .load =>
        let id := o.size.toUInt32
        let b' := emitRaw b c.env fixed pc r.1 r.2 id
        walkRaw ir c fixed n (pc + 1) (cu + 1) b' (o.push 0) (f.push (accessStub c id pc cu faultKindLoadAv r.1)) m here b'.bytes.size.toUInt32
      | .store =>
        let id := o.size.toUInt32
        let b' := emitRaw b c.env fixed pc r.1 r.2 id
        walkRaw ir c fixed n (pc + 1) (cu + 1) b' (o.push 0) (f.push (accessStub c id pc cu faultKindStoreAv r.1)) m here b'.bytes.size.toUInt32
      | .rare =>
        match walkRare ir c r.1 r.2 ⟨b, o, f, m, last, pc, cu⟩ with
        | ⟨b', o', f', m', last', pc', cu'⟩ => walkRaw ir c fixed n pc' cu' b' o' f' m' last' b'.bytes.size.toUInt32
    else ⟨b, o, f, m, last, pc, cu⟩

theorem walkSlots_done {ir : PackedIrProg} {c : SliceCtx} : ∀ {n : Nat} {t : SlotWalk}, ¬ t.pc < c.stop → walkSlots ir c n t = t
  | 0, _, _ => rfl
  | n + 1, t, h => by rw [walkSlots, ite_eq_right h]; exact walkSlots_done h

theorem slotFaults_alu (inv : UInt32 → Bool) {aop : AluOp} (h : divides aop = false) :
    (∀ d i, slotFaults inv false (.alu64Imm aop d i) = []) ∧ (∀ d s, slotFaults inv false (.alu64Reg aop d s) = []) ∧
    (∀ d i, slotFaults inv false (.alu32Imm aop d i) = []) ∧ (∀ d s, slotFaults inv false (.alu32Reg aop d s) = []) ∧
    (∀ a b cc d s o i j, slotFaults inv false (.fusedCmpBranch a b aop cc d s o i j) = []) := by
  cases aop <;> first | exact Bool.noConfusion h | exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

/-- A slot without a stub of its own, outside a pair. -/
theorem walkOp_plain {ir : PackedIrProg} {c : SliceCtx} {op : IrOpView} {b : CodeBuf} {o : Array UInt32} {f : Array QueuedFaultStub} {m : Array QueuedMemCall} {last : UInt32} {pc cu : Nat}
    (hf : slotFaults c.env.isInvalidCallImm false op = []) (hm : (match op with | .callImm _ => False | _ => True)) (hs : selectPair64 ir (fixedFrame4K c.env.ver c.env.cfg) pc c.stop op = none) :
    walkOp ir c op ⟨b, o, f, m, last, pc, cu⟩ =
      ⟨emitOpToBuf b { c.env with traps := c.env.sharedTraps, memCallStub := none } pc op, o, f, m, b.bytes.size.toUInt32, pc + opSlotStride op, cu + machOpMaxCu op⟩ := by
  unfold walkOp
  dsimp only
  rw [hf, hs]
  cases op <;> first | exact hm.elim | rfl

set_option maxHeartbeats 1000000 in
open IrOpView in
theorem walk_plain {ir : PackedIrProg} {c : SliceCtx} {lo hi : UInt64} {b : CodeBuf} {o : Array UInt32} {f : Array QueuedFaultStub} {m : Array QueuedMemCall} {last : UInt32} {pc cu : Nat}
    (h : rawClass ir pc c.stop lo = .plain) :
    walkOp ir c (decodeSlot lo hi) ⟨b, o, f, m, last, pc, cu⟩ =
      ⟨emitRaw b c.env (fixedFrame4K c.env.ver c.env.cfg) pc lo hi 0, o, f, m, b.bytes.size.toUInt32, pc + (if byte0 lo == 6 then 2 else if byte0 lo == 28 then 2 else 1), cu + if byte0 lo == 28 then 2 else 1⟩ := by
  unfold rawClass at h
  unfold emitRaw decodeSlot
  generalize byte0 lo = tag at h ⊢
  revert h
  split <;> intro h
  all_goals first
    | exact RawClass.noConfusion h
    | exact (walkOp_plain (op := .lddw _ _) rfl trivial (selectPair64_none trivial)).trans rfl
    | exact (walkOp_plain (op := .ja _) rfl trivial (selectPair64_none trivial)).trans rfl
    | exact (walkOp_plain (op := .jcc64Imm _ _ _ _) rfl trivial (selectPair64_none trivial)).trans rfl
    | exact (walkOp_plain (op := .jcc64Reg _ _ _ _) rfl trivial (selectPair64_none trivial)).trans rfl
    | exact (walkOp_plain (op := .fastFrameStoreImm _ _ _) rfl trivial (selectPair64_none trivial)).trans rfl
    | exact (walkOp_plain (op := .checkedWindow _ _ _ _ _) rfl trivial (selectPair64_none trivial)).trans rfl
    | exact (walkOp_plain (op := .fastWinStoreImm _ _ _ _ _ _) rfl trivial (selectPair64_none trivial)).trans rfl
    | (split at h
       · exact RawClass.noConfusion h
       · rename_i hd
         have hd := Bool.eq_false_iff.mpr hd
         first
           | exact (walkOp_plain (op := .alu64Imm _ _ _) ((slotFaults_alu _ hd).1 _ _) trivial (selectPair64_none trivial)).trans rfl
           | exact (walkOp_plain (op := .alu64Reg _ _ _) ((slotFaults_alu _ hd).2.1 _ _) trivial (selectPair64_none trivial)).trans rfl
           | exact (walkOp_plain (op := .alu32Imm _ _ _) ((slotFaults_alu _ hd).2.2.1 _ _) trivial (selectPair64_none trivial)).trans rfl
           | exact (walkOp_plain (op := .alu32Reg _ _ _) ((slotFaults_alu _ hd).2.2.2.1 _ _) trivial (selectPair64_none trivial)).trans rfl
           | exact (walkOp_plain (op := .fusedCmpBranch _ _ _ _ _ _ _ _ _) ((slotFaults_alu _ hd).2.2.2.2 _ _ _ _ _ _ _ _) trivial (selectPair64_none trivial)).trans rfl
           | exact (walkOp_plain (op := .fastFrameLoad _ _ _) rfl trivial (selectPair64_none hd)).trans rfl
           | exact (walkOp_plain (op := .fastFrameStoreReg _ _ _) rfl trivial (selectPair64_none hd)).trans rfl
           | exact (walkOp_plain (op := .fastWinLoad _ _ _ _ _ _) rfl trivial (selectPair64_none hd)).trans rfl
           | exact (walkOp_plain (op := .fastWinStoreReg _ _ _ _ _ _) rfl trivial (selectPair64_none hd)).trans rfl)

open IrOpView in
theorem rawClass_access {ir : PackedIrProg} {pc stop : Nat} {lo : UInt64} :
    (rawClass ir pc stop lo = .load → byte0 lo = 7) ∧ (rawClass ir pc stop lo = .store → byte0 lo = 8 ∨ byte0 lo = 9) := by
  unfold rawClass
  refine ⟨?_, ?_⟩
  all_goals
    intro h
    split at h <;> first
      | assumption
      | exact .inl (by assumption)
      | exact .inr (by assumption)
      | exact RawClass.noConfusion h
      | (split at h <;> exact RawClass.noConfusion h)

open IrOpView in
theorem walk_access {ir : PackedIrProg} {c : SliceCtx} {lo hi : UInt64} {b : CodeBuf} {o : Array UInt32} {f : Array QueuedFaultStub} {m : Array QueuedMemCall} {last : UInt32} {pc cu : Nat} :
    (rawClass ir pc c.stop lo = .load → walkOp ir c (decodeSlot lo hi) ⟨b, o, f, m, last, pc, cu⟩ =
      ⟨emitRaw b c.env (fixedFrame4K c.env.ver c.env.cfg) pc lo hi o.size.toUInt32, o.push 0, f.push (accessStub c o.size.toUInt32 pc cu faultKindLoadAv lo), m, b.bytes.size.toUInt32, pc + 1, cu + 1⟩) ∧
    (rawClass ir pc c.stop lo = .store → walkOp ir c (decodeSlot lo hi) ⟨b, o, f, m, last, pc, cu⟩ =
      ⟨emitRaw b c.env (fixedFrame4K c.env.ver c.env.cfg) pc lo hi o.size.toUInt32, o.push 0, f.push (accessStub c o.size.toUInt32 pc cu faultKindStoreAv lo), m, b.bytes.size.toUInt32, pc + 1, cu + 1⟩) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e : byte0 lo = 7 := rawClass_access.1 h
    unfold decodeSlot emitRaw
    rw [e]
    unfold walkOp
    dsimp only
    rw [selectPair64_none trivial]
    rfl
  · rcases rawClass_access.2 h with e | e
    all_goals
      unfold decodeSlot emitRaw
      rw [e]
      unfold walkOp
      dsimp only
      rw [selectPair64_none trivial]
      rfl

open IrOpView in
theorem walkRaw_eq (ir : PackedIrProg) (c : SliceCtx) : ∀ (n pc cu : Nat) (b : CodeBuf) (o : Array UInt32) (f : Array QueuedFaultStub) (m : Array QueuedMemCall) (last : UInt32),
    walkRaw ir c (fixedFrame4K c.env.ver c.env.cfg) n pc cu b o f m last b.bytes.size.toUInt32 = walkSlots ir c n ⟨b, o, f, m, last, pc, cu⟩ := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro pc cu b o f m last
    rw [walkRaw]
    by_cases hp : pc < c.stop
    · rw [walkSlots, ite_eq_left hp, ite_eq_left (show (SlotWalk.mk b o f m last pc cu).pc < c.stop from hp)]
      show _ = walkSlots ir c n (walkOp ir c (decodeSlot (ir.getSlotRaw pc).1 (ir.getSlotRaw pc).2) ⟨b, o, f, m, last, pc, cu⟩)
      dsimp only
      split
      · rename_i h
        rw [ih, walk_plain h]
      · rename_i h
        rw [ih, walk_access.1 h]
      · rename_i h
        rw [ih, walk_access.2 h]
      · exact ih _ _ _ _ _ _ _
    · rw [ite_eq_right hp, walkSlots_done hp]

def walkSlotsRaw (ir : PackedIrProg) (c : SliceCtx) (n : Nat) (t : SlotWalk) : SlotWalk :=
  match t with
  | ⟨b, o, f, m, last, pc, cu⟩ =>
    let at' := sliceBodyStart b
    walkRaw ir c (fixedFrame4K c.env.ver c.env.cfg) n pc cu at'.1 o f m last at'.2

@[csimp] theorem walkSlots_eq_raw : @walkSlots = @walkSlotsRaw := by
  funext ir c n t
  exact (walkRaw_eq ir c n _ _ _ _ _ _ _).symm

#trjitt_verify_axioms walkSlots_eq_raw

/-- The environment as one object. Inlined, its thirty fields would be captured one by one by every loop body of the driver. -/
@[noinline] def EmitEnv.held (e : EmitEnv) : EmitEnv := e

/-- The environment of block `bi`. Upper bounds use long branches. Stay within the hot island so no unmeasured cold footer can intervene. -/
@[noinline] def EmitEnv.atBlock (e : EmitEnv) (near : UInt32 → Bool) (bounds : Array Nat) (bi : Nat) : EmitEnv :=
  { e with
    isNearBlock := near
    bitNear := fun tgt => near tgt && bounds[max bi tgt.toNat + 1]! - bounds[min bi tgt.toNat]! < 8192 }

/-- The environment behind the slots of an island. -/
@[noinline] def EmitEnv.inIsland (e : EmitEnv) (near : UInt32 → Bool) : EmitEnv := { e with isNearBlock := near }

/-- Emit code and fixups. The first targets already contain the block offsets. -/
def compileArm64BodyWithWorkers (workers : Nat) (ir : PackedIrProg) (plan : MachPlan) : CodeBuf × Array UInt32 :=
  let nBlks := plan.blocks.size
  let nSlots := ir.numSlots
  -- Build fast `pc -> blockId` lookup table (`UInt32` array, `0xFFFFFFFF` if non-leader)
  let pcToBlkArr : Array UInt32 := Id.run do
    let mut arr := Array.replicate nSlots (0xFFFFFFFF : UInt32)
    for i in IdxRange.mk 0 nBlks do
      let sp := plan.blocks[i]!.startPc.toNat
      if sp < nSlots then
        arr := arr.set! sp i.toUInt32
    return arr
  -- Reserve fixed global target IDs:
  --  `0 .. nBlks - 1`: hot MachBlocks
  --  `nBlks .. nBlks + 13`: epilogues + shared runtime helpers
  --  `nBlks + 14 ..`: dynamically allocated per-island cold stubs / OOC / deopt / mid-block targets!
  let epBase : UInt32 := nBlks.toUInt32
  let epOkId           := epBase + 0
  let epOocId          := epBase + 1
  let epDivId          := epBase + 2
  let epAvId           := epBase + 3
  let epCallDepthId    := epBase + 4
  let epInvalidCallId  := epBase + 5
  let epOverrunId      := epBase + 6
  let epSyscallAbortId := epBase + 7
  let helperLoadId     := epBase + 8
  let helperStoreId    := epBase + 9
  let helperSyscallId  := epBase + 10
  let helperCalleeId   := epBase + 11
  let helperCallxId       := epBase + 12
  let pcTableId           := epBase + 13
  let epCommonId          := epBase + 14
  let helperWinExtLoadId  := epBase + 15
  let helperWinExtStoreId := epBase + 16
  let helperFaultTableId  := epBase + 17
  let faultTableId        := epBase + 18
  let helperOocPureId     := epBase + 19
  let oocPureTableId      := epBase + 20
  let helperColdOocId     := epBase + 21
  let oocStepTableId      := epBase + 22
  let helperColdDeoptId   := epBase + 23
  let deoptStepTableId    := epBase + 24
  let helperColdStepId    := epBase + 25
  let coldRawPoolId       := epBase + 26
  let helperColdMidId     := epBase + 27
  let helperResolvePcId   := epBase + 28
  --  `nBlks + 29 ..`: for each block, the word behind the checks of its first slice, where the block in front may enter it
  --  behind those: for each block, the word in front of its last operation, where a cold path that can pay for it goes on
  let lastBase            := nBlks + 29 + nBlks
  let dynBase             := lastBase + nBlks
  let pcToBlk (pc : Nat) : UInt32 :=
    if pc < pcToBlkArr.size then
      let bid := pcToBlkArr[pc]!
      if bid == 0xFFFFFFFF then epOverrunId else bid
    else epOverrunId
  let baseEnv : EmitEnv := EmitEnv.held {
    ver := plan.version, cfg := plan.cfg, numSlots := nSlots
    hasInternalCalls := plan.hasInternalCalls, hasSyscalls := plan.hasSyscalls
    hasCallReg := plan.hasCallReg
    epOk := epOkId, epOoc := epOocId, epDiv := epDivId, epAv := epAvId
    epCallDepth := epCallDepthId, epInvalidCall := epInvalidCallId
    epOverrun := epOverrunId, epSyscallAbort := epSyscallAbortId
    helperLoadSlow := helperLoadId, helperStoreSlow := helperStoreId
    helperSyscall := helperSyscallId, helperCalleeRet := helperCalleeId
    helperCallx := helperCallxId, pcTableTarget := pcTableId
    pcToBlockId := pcToBlk, isNearBlock := fun _ => false
    traps := ⟨epDivId, epDivId, epAvId, epAvId, epCallDepthId, epInvalidCallId, epSyscallAbortId⟩
    coldDeopt := epOverrunId
    helperWinExtLoad := helperWinExtLoadId, helperWinExtStore := helperWinExtStoreId
    useWinExt := true, useIndexedWin := true
    isInvalidCallImm := fun tgt => tgt.toNat ≥ nSlots || ir.getSlot tgt.toNat == .empty
  }
  let (islands, blkToIsland, bounds) := partitionIslands ir plan baseEnv
  -- Index `coldOocDescs` by `blockId` for O(1) lookup
  let oocByBlk : Array UInt32 := Id.run do
    let mut arr := Array.replicate nBlks (0xFFFFFFFF : UInt32)
    for i in IdxRange.mk 0 plan.coldOocDescs.size do
      let bid := plan.coldOocDescs[i]!.blockId.toNat
      if bid < nBlks then arr := arr.set! bid i.toUInt32
    return arr
  Id.run do
    let mut targetOffs : Array UInt32 := Array.replicate dynBase 0
    let allocTarget (offs : Array UInt32) : UInt32 × Array UInt32 :=
      (offs.size.toUInt32, offs.push 0)
    let mut buf : CodeBuf := {
      bytes  := ByteArray.emptyWithCapacity (nSlots * 16 + 1024)
      pcOffs := #[]
      fixupData := FixupSlab.emptyWithCapacity (nBlks * 3 + 64)
    }
    -- Compact shared cold dispatch tables & canonical `ColdOp64` pool (emitted ONCE per program!)
    let mut hasGuardedLoad  : Bool := false
    let mut hasGuardedStore : Bool := false
    let mut faultTableBytes : ByteArray := ByteArray.emptyWithCapacity 512
    let mut faultCount      : UInt32 := 0
    let mut oocPureBytes    : ByteArray := ByteArray.emptyWithCapacity 256
    let mut oocPureCount    : UInt32 := 0
    let mut oocStepBytes    : ByteArray := ByteArray.emptyWithCapacity 256
    let mut oocStepCount    : UInt32 := 0
    let mut deoptStepBytes  : ByteArray := ByteArray.emptyWithCapacity 256
    let mut deoptStepCount  : UInt32 := 0
    let mut coldRawPool := ColdPool.init nSlots
    -- 1. Prologue at byte offset 0
    let entryTgt :=
      if ir.getSlot ir.entryPc == .empty then epOverrunId
      else if plan.entryBlockId.toNat < nBlks then plan.entryBlockId
      else pcToBlk plan.entryPc.toNat
    buf := emitPrologueToBuf buf plan.version plan.cfg plan.hasInternalCalls entryTgt
    -- 2. Emit each `<= 640 KiB` island (hot blocks + island-local cold footer!)
    let edges := WindowEdges.plan ir plan.blocks
    let emitHot (isl : Arm64Island) (r : ParallelEmit.Span) (initial : CodeBuf)
        (initOffs : Array UInt32) : IslandHot := Id.run do
      let mut buf := initial
      let mut targetOffs := initOffs
      let mut hasGuardedLoad := false
      let mut hasGuardedStore := false
      let mut islandOocTargets : Array (UInt32 × ColdOocBlockDesc) := #[]
      let mut islandFaultStubs : Array QueuedFaultStub := #[]
      let mut islandWinMisses  : Array QueuedWinMiss := #[]
      let mut islandDeopts     : Array QueuedDeoptSlice := #[]
      let mut islandMemCalls   : Array QueuedMemCall := #[]
      let isNearInIsland (tgtId : UInt32) : Bool :=
        tgtId.toNat < blkToIsland.size && blkToIsland[tgtId.toNat]! == isl.islandId
      for bi in IdxRange.mk r.lo r.hi do
        let blk := plan.blocks[bi]!
        let blkByteOff := buf.bytes.size.toUInt32
        targetOffs := targetOffs.set! bi blkByteOff
        -- Allocate island-local OOC target for this block (if `blockMaxCu > 0`)
        let (oocTgt, to1) := allocTarget targetOffs
        targetOffs := to1
        let oocDesc : ColdOocBlockDesc :=
          if bi < oocByBlk.size && oocByBlk[bi]! != 0xFFFFFFFF then
            plan.coldOocDescs[oocByBlk[bi]!.toNat]!
          else
            { blockId := blk.blockId, startPc := blk.startPc, endPc := blk.endPc, blockMaxCu := blk.blockMaxCu }
        if blk.blockMaxCu > 0 then
          islandOocTargets := islandOocTargets.push (oocTgt, { oocDesc with blockId := bi.toUInt32 })
        -- Emit block CU header
        buf := emitBlockHeaderToBuf buf blk.blockMaxCu oocTgt
        -- The word in front of the last operation emitted so far
        let mut last : UInt32 := buf.bytes.size.toUInt32
        let slotEnv := baseEnv.atBlock isNearInIsland bounds bi
        -- Emit slices inside block, queueing island-local fault & deopt stubs as needed
        for si in IdxRange.mk 0 blk.slices.size do
          let sl := blk.slices[si]!
          let sl := if si == 0 then { sl with kind := edges[bi]!.kind } else sl
          -- Resume target after this slice (for window-guard cold deopt fallback)
          let (resumeTgt, toR) := allocTarget targetOffs
          targetOffs := toR
          let mut deoptTgt0 : UInt32 := epOverrunId
          let mut deoptTgt1 : UInt32 := epOverrunId
          match sl.kind with
          | .plain => pure ()
          | .guarded1 g0 =>
            let (dt, toD) := allocTarget targetOffs; targetOffs := toD
            deoptTgt0 := dt
            if g0.writable then hasGuardedStore := true else hasGuardedLoad := true
            islandDeopts := islandDeopts.push
              { targetId := dt, slice := sl, resumeTarget := resumeTgt, blockMaxCu := blk.blockMaxCu.toNat }
          | .guarded2 g0 g1 =>
            let (dt, toD) := allocTarget targetOffs; targetOffs := toD
            deoptTgt0 := dt; deoptTgt1 := dt
            if g0.writable then hasGuardedStore := true else hasGuardedLoad := true
            if g1.writable then hasGuardedStore := true else hasGuardedLoad := true
            islandDeopts := islandDeopts.push
              { targetId := dt, slice := sl, resumeTarget := resumeTgt, blockMaxCu := blk.blockMaxCu.toNat }
          -- Emit compact 10-word 5-entry indexed guard preamble (`ext_regions` fallback out-of-line in footer!)
          match sl.kind with
          | .plain => pure ()
          | .guarded1 g0 =>
            let (missTgt0, toM0) := allocTarget targetOffs; targetOffs := toM0
            let (afterTgt0, toA0) := allocTarget targetOffs; targetOffs := toA0
            let tbl0 := if g0.writable then arm64WrWinTblOff else arm64RoWinTblOff
            buf := emitArm64IndexedWinGuard buf g0 tbl0 missTgt0 true
            (buf, targetOffs) := buf.recordTarget targetOffs afterTgt0
            islandWinMisses := islandWinMisses.push
              { targetId := missTgt0, deoptTarget := deoptTgt0, resumeAfterGuard := afterTgt0, guard := g0 }
          | .guarded2 g0 g1 =>
            let (missTgt0, toM0) := allocTarget targetOffs; targetOffs := toM0
            let (afterTgt0, toA0) := allocTarget targetOffs; targetOffs := toA0
            let (missTgt1, toM1) := allocTarget targetOffs; targetOffs := toM1
            let (afterTgt1, toA1) := allocTarget targetOffs; targetOffs := toA1
            let tbl0 := if g0.writable then arm64WrWinTblOff else arm64RoWinTblOff
            let tbl1 := if g1.writable then arm64WrWinTblOff else arm64RoWinTblOff
            buf := emitArm64IndexedWinGuard buf g0 tbl0 missTgt0 true
            (buf, targetOffs) := buf.recordTarget targetOffs afterTgt0
            islandWinMisses := islandWinMisses.push
              { targetId := missTgt0, deoptTarget := deoptTgt0, resumeAfterGuard := afterTgt0, guard := g0 }
            buf := emitArm64IndexedWinGuard buf g1 tbl1 missTgt1 true
            (buf, targetOffs) := buf.recordTarget targetOffs afterTgt1
            islandWinMisses := islandWinMisses.push
              { targetId := missTgt1, deoptTarget := deoptTgt1, resumeAfterGuard := afterTgt1, guard := g1 }
          let (start, body) := sliceBodyStart buf
          buf := start
          let endPc := sl.endPc.toNat
          let ⟨out, offs', faults', mcs', last', _, _⟩ := walkSlots ir ⟨slotEnv, blk.startPc.toNat, blk.blockMaxCu.toNat, endPc⟩ (endPc - sl.startPc.toNat)
            ⟨buf, targetOffs, islandFaultStubs, islandMemCalls, last, sl.startPc.toNat, sl.cuConsumedBefore.toNat⟩
          buf := out
          targetOffs := offs'
          islandFaultStubs := faults'
          islandMemCalls := mcs'
          last := last'
          -- The checks of this slice serve the next block too: enter it behind its own. A cold replay goes on at the original branch.
          if si == 0 && edges[bi]!.reuseNext && isNearInIsland (bi + 1).toUInt32 then
            let pc := sl.endPc.toNat
            buf := emitSharedEdgeToBuf buf (baseEnv.inIsland isNearInIsland) pc (ir.getSlot pc)
              plan.blocks[bi+1]!.blockMaxCu (bi + 1).toUInt32 (nBlks + 29 + (bi + 1)).toUInt32
          -- Mark resume point immediately after slice
          (buf, targetOffs) := buf.recordTarget targetOffs resumeTgt
          if si == 0 then targetOffs := targetOffs.set! (nBlks + 29 + bi) body
        targetOffs := targetOffs.set! (lastBase + bi) last
        -- The next block of the plan starts elsewhere, or behind this island's stubs: jump to the one this block falls into.
        let fallPc := blk.endPc.toNat
        if bi + 1 == isl.endBlk || plan.blocks[bi+1]!.startPc != blk.endPc then
          if fallPc ≥ nSlots then
            buf := emitBToTarget buf epOverrunId
          else
            buf := emitBToTarget buf (pcToBlk fallPc)
      return ⟨buf, targetOffs, islandOocTargets, islandFaultStubs, islandWinMisses, islandDeopts,
        islandMemCalls, hasGuardedLoad, hasGuardedStore⟩
    for isl in islands do
      let width := if workers ≤ 1 || nBlks < 512 then 0 else
        max 256 ((isl.endBlk - isl.startBlk + workers - 1) / workers)
      let ⟨out, offs, islandOocTargets, islandFaultStubs, islandWinMisses, islandDeopts, islandMemCalls, ld, wr⟩ :=
        parallelIsland (nBlks + 29) lastBase dynBase width isl (emitHot isl) buf targetOffs
      buf := out
      targetOffs := offs
      hasGuardedLoad := hasGuardedLoad || ld
      hasGuardedStore := hasGuardedStore || wr
      let isNearInIsland (tgtId : UInt32) : Bool :=
        tgtId.toNat < blkToIsland.size && blkToIsland[tgtId.toNat]! == isl.islandId
      -- Flush this island's ultra-compact cold footer (`2` words/fault stub, `2` words/OOC, `5` words/deopt!)
      let coldEnv : EmitEnv := (baseEnv.inIsland isNearInIsland)
      (buf, targetOffs, faultTableBytes, faultCount) :=
        emitFaultStubs coldEnv helperFaultTableId islandFaultStubs buf targetOffs faultTableBytes faultCount
      for (oocTgt, desc) in islandOocTargets do
        (buf, targetOffs) := buf.recordTarget targetOffs oocTgt
        let sp := desc.startPc.toNat
        let ep := desc.endPc.toNat
        let mcu := desc.blockMaxCu.toNat
        if mcu ≤ 1 then
          let idx := faultCount
          faultCount := faultCount + 1
          faultTableBytes := pushFaultTableEntry faultTableBytes sp mcu .outOfCompute 0 0
          buf := emitArm64CompactIdxJump buf idx helperFaultTableId
        else if isPureSingleSlotBlock ir sp ep then
          let idx := oocPureCount
          oocPureCount := oocPureCount + 1
          oocPureBytes := pushTableU32LE (pushTableU32LE oocPureBytes desc.startPc) desc.blockMaxCu
          buf := emitArm64CompactIdxJump buf idx helperOocPureId
        else
          let (p, poolOff, compact) := if X64ColdMacro.replays ir sp ep then coldRawPool.appendAt ir sp ep mcu else (coldRawPool, 0, false)
          coldRawPool := p
          if compact then
            let idx := oocStepCount
            oocStepCount := oocStepCount + 1
            oocStepBytes := pushTableU32LE (pushTableU32LE (pushTableU32LE oocStepBytes poolOff) desc.startPc) desc.blockMaxCu
            buf := emitArm64CompactIdxJump buf idx helperColdOocId
          else
            let t := chainOoc ir coldEnv helperColdOocId (pcToBlk ep) (lastBase + desc.blockId.toNat).toUInt32 ep (ep - sp + 1) sp
              ⟨emitRefundToBuf buf mcu, coldRawPool, oocStepBytes, oocStepCount⟩
            buf := t.buf
            coldRawPool := t.pool
            oocStepBytes := t.table
            oocStepCount := t.count
      for wm in islandWinMisses do
        (buf, targetOffs) := buf.recordTarget targetOffs wm.targetId
        let wReg := winRegOf wm.guard.winSlot
        let extH := if wm.guard.writable then helperWinExtStoreId else helperWinExtLoadId
        buf := buf.emitArm64Word (encodeMovReg64 xTmp1 wReg)
        buf := emitMovImm64ToBuf buf xTmp2 wm.guard.span.toUInt64
        buf := buf.emitArm64Word (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))
        buf := emitBlToTarget buf extH
        buf := buf.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
        buf := emitCbzToTarget buf xTmp1 wm.deoptTarget true
        buf := buf.emitArm64Word (encodeMovReg64 wReg xTmp1)
        buf := emitBToTarget buf wm.resumeAfterGuard
      for deopt in islandDeopts do
        (buf, targetOffs) := buf.recordTarget targetOffs deopt.targetId
        let sp := deopt.slice.startPc.toNat
        let ep := deopt.slice.endPc.toNat
        let t := chainReplay ir coldEnv helperColdDeoptId deopt.resumeTarget ep (ep - sp + 1) sp (deopt.blockMaxCu - deopt.slice.cuConsumedBefore.toNat)
          ⟨buf, coldRawPool, deoptStepBytes, deoptStepCount⟩
        buf := t.buf
        coldRawPool := t.pool
        deoptStepBytes := t.table
        deoptStepCount := t.count
      for mc in islandMemCalls do
        (buf, targetOffs) := buf.recordTarget targetOffs mc.targetId
        buf := emitArm64MemCallStub buf (pcToBlk mc.key.callee.toNat) mc.key
    -- 3. Encode cold mid-block `callReg` (`callx`) runs & shared `.empty` descriptor into `coldRawPool`
    --    (ZERO interior native machine code, ZERO per-slot OOC stubs, ZERO interior fixups!)
    let mut emptyWordOff : UInt32 := 0
    let mut midSlotWordOffs : Array UInt32 := #[]
    if plan.hasCallReg then
      let (p', eOff, mOffs) := coldRawPool.addMidEntries ir plan.callxTable
      coldRawPool := p'
      emptyWordOff := eOff
      midSlotWordOffs := mOffs
    -- 4. Shared epilogues & runtime helpers (emitted ONCE per program!)
    (buf, targetOffs) := buf.recordTarget targetOffs epOkId
    buf := emitEpEntry epCommonId buf .ok
    (buf, targetOffs) := buf.recordTarget targetOffs epOocId
    buf := emitEpEntry epCommonId buf .outOfCompute
    (buf, targetOffs) := buf.recordTarget targetOffs epDivId
    buf := emitEpEntry epCommonId buf .divByZeroOrOverflow
    (buf, targetOffs) := buf.recordTarget targetOffs epAvId
    buf := emitEpEntry epCommonId buf .accessViolation
    (buf, targetOffs) := buf.recordTarget targetOffs epCallDepthId
    buf := emitEpEntry epCommonId buf .callDepthExceeded
    (buf, targetOffs) := buf.recordTarget targetOffs epInvalidCallId
    buf := emitEpEntry epCommonId buf .invalidCallTarget
    (buf, targetOffs) := buf.recordTarget targetOffs epOverrunId
    buf := emitStopEntry buf epCommonId epOocId (if ir.getSlot ir.entryPc == .empty then ir.entryPc else nSlots) (ir.getSlot ir.entryPc == .empty)
    -- `epSyscallAbort`: `ctx->exit_code` already set by syscall callback -> jump straight to `epCommon`
    (buf, targetOffs) := buf.recordTarget targetOffs epSyscallAbortId
    buf := emitBToTarget buf epCommonId
    (buf, targetOffs) := buf.recordTarget targetOffs epCommonId
    buf := emitCommonEpilogueToBuf buf
    -- Shared runtime helpers
    (buf, targetOffs) := buf.recordTarget targetOffs helperLoadId
    buf := emitSlowMemHelperToBuf (emitArm64ExtFast buf false) plan.version plan.cfg false
    (buf, targetOffs) := buf.recordTarget targetOffs helperStoreId
    buf := emitSlowMemHelperToBuf (emitArm64ExtFast buf true) plan.version plan.cfg true
    if plan.hasSyscalls then
      (buf, targetOffs) := buf.recordTarget targetOffs helperSyscallId
      buf := emitSyscallHelperToBuf buf plan.version plan.cfg
    if plan.hasInternalCalls || plan.hasCallReg then
      (buf, targetOffs) := buf.recordTarget targetOffs helperCalleeId
      buf := emitCalleeRetHelperToBuf buf
    if hasGuardedLoad then
      (buf, targetOffs) := buf.recordTarget targetOffs helperWinExtLoadId
      buf := emitArm64ResolveWindowExtHelper (emitArm64ExtFast buf false) false
    if hasGuardedStore then
      (buf, targetOffs) := buf.recordTarget targetOffs helperWinExtStoreId
      buf := emitArm64ResolveWindowExtHelper (emitArm64ExtFast buf true) true
    -- Compact shared cold dispatchers + data tables (each table IMMEDIATELY follows its helper so `ADR < 1.5 KiB`!)
    if faultCount > 0 then
      (buf, targetOffs) := buf.recordTarget targetOffs helperFaultTableId
      buf := emitArm64FaultTableHelper buf faultTableId epCommonId
      (buf, targetOffs) := buf.recordTarget targetOffs faultTableId
      buf := buf.emitByteArray faultTableBytes
    if oocPureCount > 0 then
      (buf, targetOffs) := buf.recordTarget targetOffs helperOocPureId
      buf := emitArm64OocPureHelper buf oocPureTableId epOocId
      (buf, targetOffs) := buf.recordTarget targetOffs oocPureTableId
      buf := buf.emitByteArray oocPureBytes
    if oocStepCount > 0 then
      (buf, targetOffs) := buf.recordTarget targetOffs helperColdOocId
      buf := emitArm64ColdOocEntry buf oocStepTableId helperColdStepId
      (buf, targetOffs) := buf.recordTarget targetOffs oocStepTableId
      buf := buf.emitByteArray oocStepBytes
    if deoptStepCount > 0 then
      (buf, targetOffs) := buf.recordTarget targetOffs helperColdDeoptId
      buf := emitArm64ColdDeoptEntry buf deoptStepTableId helperColdStepId
      (buf, targetOffs) := buf.recordTarget targetOffs deoptStepTableId
      buf := buf.emitByteArray deoptStepBytes
    if oocStepCount > 0 || deoptStepCount > 0 || plan.hasCallReg then
      let midCfg? : Option Arm64ColdMidConfig :=
        if plan.hasCallReg then
          some {
            ver := plan.version, cfg := plan.cfg, numSlots := nSlots,
            hasSyscalls := plan.hasSyscalls, helperResolvePc := helperResolvePcId,
            helperCalleeRet := helperCalleeId, helperSyscall := helperSyscallId,
            epOk := epOkId, epCallDepth := epCallDepthId, epInvalidCall := epInvalidCallId,
            epOverrun := epOverrunId, epSyscallAbort := epSyscallAbortId
          }
        else none
      (buf, targetOffs) := buf.recordTarget targetOffs helperColdStepId
      let (bStep, oStep) := emitArm64ColdStepperCore buf targetOffs coldRawPoolId
        helperLoadId helperStoreId epOocId epDivId epAvId midCfg? coldRawPool.words.size (fixedFrame4K ir.version plan.cfg)
      buf := bStep
      targetOffs := oStep
      (buf, targetOffs) := buf.recordTarget targetOffs coldRawPoolId
      buf := (buf.emitByteArray coldRawPool.words).emitByteArray coldRawPool.refs
      -- The next instruction must still be four-byte aligned.
      if coldRawPool.refs.size % 4 == 2 then buf := buf.emitU16LE 0
    -- `helperColdMid` + `helperCallx` + `helperResolvePc` + `.pc_table` (all adjacent so every `ADR < 256 B << 1 MiB`!)
    if plan.hasCallReg then
      (buf, targetOffs) := buf.recordTarget targetOffs helperColdMidId
      buf := emitArm64ColdMidEntry buf helperColdStepId
      (buf, targetOffs) := buf.recordTarget targetOffs helperCallxId
      let exactTableOff := (buf.bytes.size + 4 * measureCallxHelperWords plan.cfg nSlots +
        4 * measureResolvePcHelperWords).toUInt64
      buf := emitCallxHelperToBuf buf plan.cfg nSlots pcTableId helperColdMidId exactTableOff
      (buf, targetOffs) := buf.recordTarget targetOffs helperResolvePcId
      buf := emitResolvePcHelperToBuf buf pcTableId helperColdMidId exactTableOff
      (buf, targetOffs) := buf.recordTarget targetOffs pcTableId
      -- Emit `.pc_table` (`4 * nSlots` bytes; bit 31 = 0 hot leader byteOff, bit 31 = 1 tagged `ColdOp64` wordOff)
      for pc in IdxRange.mk 0 nSlots do
        let off : UInt32 :=
          if pc < plan.callxTable.size then
            match plan.callxTable[pc]! with
            | .directLeader bid =>
              if bid.toNat < targetOffs.size then targetOffs[bid.toNat]!
              else 0x80000000 ||| emptyWordOff
            | .invalidTarget =>
              0x80000000 ||| emptyWordOff
            | .coldMidBlock midPc _ =>
              let wOff := if midPc.toNat < midSlotWordOffs.size then midSlotWordOffs[midPc.toNat]! else emptyWordOff
              0x80000000 ||| wOff
          else
            0x80000000 ||| emptyWordOff
        buf := buf.emitU32LE off
    return (buf, targetOffs)

def compileArm64Body (ir : PackedIrProg) (plan : MachPlan) : CodeBuf × Array UInt32 :=
  compileArm64BodyWithWorkers 1 ir plan

/-- Reconstruct the optional leader PC map from the block targets in emission order. -/
def compileArm64Full (ir : PackedIrProg) (plan : MachPlan) : CodeBuf × Array UInt32 :=
  let (buf, offs) := compileArm64Body ir plan
  let pcOffs := Id.run do
    let mut pcs := Array.replicate ir.numSlots (0xFFFFFFFF : UInt32)
    for i in IdxRange.mk 0 plan.blocks.size do
      let pc := plan.blocks[i]!.startPc.toNat
      if pc < pcs.size then pcs := pcs.set! pc offs[i]!
    return pcs
  ({ buf with pcOffs }, offs)

/-- Single-source `CodeBuf` ARMv8-A compilation entrypoint (`compileArm64CodeBuf`). -/
def compileArm64CodeBuf (ir : PackedIrProg) (plan : MachPlan) : CodeBuf :=
  (compileArm64Full ir plan).1

/-- Finalize a `CodeBuf` with its resolved `targetByteOffs` into executable ARMv8-A machine bytes. -/
def finalizeArm64CodeBuf (buf : CodeBuf) (targetByteOffs : Array UInt32) : ByteArray :=
  applyArm64Fixups buf targetByteOffs

/-- Production single-source ARMv8-A compiler producing `CompiledArtifact` (`entryOffset = 0`). -/
def compileArm64 (ir : PackedIrProg) (plan : MachPlan) : CompiledArtifact :=
  let (buf, targetOffs) := compileArm64Full ir plan
  {
    code := finalizeArm64CodeBuf buf targetOffs
    entryOffset := 0
    pcOffsets := buf.pcOffs
  }

#trjitt_verify_axioms emitCmp32FlagsToBuf_size
#trjitt_verify_axioms emitSlowLoadToBuf_size
#trjitt_verify_axioms emitSlowStoreRegToBuf_size
#trjitt_verify_axioms emitSlowStoreImmToBuf_size
#trjitt_verify_axioms emitCallFrameToBuf_size
#trjitt_verify_axioms emitCallPushToBuf_size
#trjitt_verify_axioms emitCalleeRetHelperToBuf_size
#trjitt_verify_axioms emitImmJcc_size
#trjitt_verify_axioms emitOpToBuf_size
#trjitt_verify_axioms emitSliceGuardToBuf_size
#trjitt_verify_axioms emitSlotRangeToBuf_size
#trjitt_verify_axioms emitSlice_words_eq_measure
#trjitt_verify_axioms emitBlockHeaderToBuf_size
#trjitt_verify_axioms emitSlicesToBuf_size
#trjitt_verify_axioms emitBlock_words_eq_measure
#trjitt_verify_axioms emitCallxHelperToBuf_size
#trjitt_verify_axioms emitResolvePcHelperToBuf_size
#trjitt_verify_axioms applyArm64Fixups_size

#trjitt_verify_axioms rungsOf_eq_loop

end Trjitt.Backend.Arm64Emit
