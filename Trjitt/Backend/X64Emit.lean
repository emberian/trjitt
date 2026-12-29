import Trjitt.Backend.FrameSaves
import Trjitt.Backend.ParallelEmit
import Trjitt.Backend.X64DirectPro
import Trjitt.Backend.X64FundedWideCore
import Trjitt.Backend.X64FundedMulti3Core
import Trjitt.Backend.X64MemCall
import Trjitt.Backend.WindowEdges
import Trjitt.Backend.X64XmmFast
import Trjitt.Backend.HostSim
import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Ir.PackedIr
import Trjitt.Backend.MachPlan
import Trjitt.Backend.HostSim
import Trjitt.Backend.X64IsaLemmas
import Trjitt.Backend.X64CodeBuf
import Trjitt.Backend.X64MemRoutine
import Trjitt.Backend.X64EmitOps
import Trjitt.Backend.ColdOp
import Trjitt.Backend.X64MidTable
import Trjitt.Backend.X64Replay
import Trjitt.Backend.X64ColdStepper
import Trjitt.Backend.X64Meter

/-!
# Zen 5 Single-Source Native Code Generator (`Trjitt.Backend.X64Emit`)

Ultra-compact (`< 18 B/insn`), single-source Zen 5 x86-64 machine-code generator operating directly
on `PackedIrProg` + `MachPlan` into `FrameSpec.CodeBuf` (`0` `String` labels, `0` `HashMap String`,
`0` intermediate `List Byte` block chains). Blocks that qualify (`canUseColdLinearOoc`) need no second native
copy for a guest short of units; the others are copied slot by slot:

1. **Zen 5 Register ABI & 16-Byte-Aligned Hardware RSB Frames:**
   - `r0..r9` in `rbx, rdi, rsi, r8..r14`; `rbp` = `x64FrameTop`; `r15` = `x64Cu`;
     `rdx` = `x64Win0`, `rcx` = `x64Win1`; uniform `[rsp + 0..48]` header at every depth.
   - Native `CALL rel32` / `CALL rax` and 1-byte `RET` (`0xC3`) feed Zen 5's 32-entry Return Stack
     Buffer directly; leaf functions elide the depth check on `.exit`.
   - Shared register-aware `tgtSyscallTramp` (`15 B` per `callSyscall` site), shared out-of-line
     `tgtTranslateLoad`/`tgtTranslateStore` (`~22 B` per unoptimized mem op, full `rodata_vaddr`,
     RO `*_wlen`, v0 stack gaps, and `ext_regions` support), and shared `tgtFaultShared` reading a
     compact 8-byte `.fault_table` (`10 B` per trap site).
2. **Zero Basic-Block Duplication:**
   - At a block's entry what the meter's plan has for it (`X64Meter`): nothing, `sub r15, n`, a test, or both.
   - Pure/1-CU blocks share one 10-byte OOC descriptor path with zero duplicated body; side-effecting
     blocks emit a compact per-slot OOC stepper only up to their last side-effecting slot.
3. **2-Pass O(N) Monotonic `rel8`/`rel32` Branch Relaxation (`finalizeX64CodeBuf`):**
   - Shrinks every `JMP rel32` (`5 B`) → `JMP rel8` (`2 B`) and `Jcc rel32` (`6 B`) → `Jcc rel8`
     (`2 B`) whose Pass-1 signed offset lies in `[-128, 127]` (monotonicity guarantees zero `Int8`
     overflow in one O(N) pass!), remapping all target offsets, `pcOffs`, and `.pc_table` entries.
   - Also exports non-shrinking `applyX64Rel32Fixups` using `CodeBuf.patchI32LE` directly for
     disjoint-slice preservation proofs in `Trjitt.Backend.X64Proofs`.
-/

namespace Trjitt.Backend.X64Emit

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.ColdOp
open Trjitt.Backend.X64ColdStepper

/-! ## 1. Fixup Kinds, Integer Target-ID Table & Emitter State (`0` `String` Labels!) -/

@[inline] def emitJmpRelaxFixup (b : CodeBuf) (targetId : UInt32) : CodeBuf :=
  (b.emitU8 0xE9).emitRel32Fixup targetId fixupKindJmpRelax

@[inline] def emitJccRelaxFixup (b : CodeBuf) (cc : X64Cond) (targetId : UInt32) : CodeBuf :=
  ((b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)).emitRel32Fixup targetId fixupKindJccRelax

@[inline] def emitJmpRelaxFixupFast (b : CodeBuf) (id : UInt32) := pushBranch5 b 0xE9 id fixupKindJmpRelax
@[inline] def emitJccRelaxFixupFast (b : CodeBuf) (cc : X64Cond) (id : UInt32) := pushBranch6 b cc id fixupKindJccRelax

@[csimp] theorem emitJmpRelaxFixup_eq_fast : emitJmpRelaxFixup = emitJmpRelaxFixupFast := by
  funext b id; exact pushBranch5_eq _ _ _ _
@[csimp] theorem emitJccRelaxFixup_eq_fast : emitJccRelaxFixup = emitJccRelaxFixupFast := by
  funext b cc id; exact pushBranch6_eq _ _ _ _

#trjitt_verify_axioms emitJmpRelaxFixup_eq_fast
#trjitt_verify_axioms emitJccRelaxFixup_eq_fast

/-- Fixed target IDs allocated in `targetOffs : Array UInt32` right after `[0 .. numSlots)`. -/
structure FixedTargets where
  -- Workers store just [firstPC,lastPC) followed by dynamic labels.
  -- The final layout uses the identity map (skip = 0).
  firstPC : Nat := 0
  lastPC : Nat := 0
  skip : Nat := 0
  frameBias          : Nat := 0
  numSlots          : Nat
  epilogueCommon    : UInt32
  translateLoad     : UInt32
  translateStore    : UInt32
  faultShared       : UInt32
  faultTable        : UInt32
  oocPureShared     : UInt32
  oocPureWide      : UInt32
  pcTable           : UInt32
  syscallTramp      : UInt32
  overrunStub         : UInt32
  winExtLoad          : UInt32 := 0
  winExtStore         : UInt32 := 0
  coldOocStepShared   : UInt32 := 0
  oocStepWide        : UInt32 := 0
  coldDeoptStepShared : UInt32 := 0
  directDepthFault    : UInt32 := 0
  coldStepCore        : UInt32 := 0
  coldRawPool         : UInt32 := 0
  refreshWinTables    : UInt32 := 0
  coldMidShared       : UInt32 := 0
  epilogueTested      : UInt32
  directProMap        : Array UInt32 := #[]
  /-- What frames hold, slot by slot (`FrameSaves`). Empty: everything. -/
  frameCodes          : ByteArray := .empty
  /-- Raw targets whose optimized bodies also pass the four path checks. -/
  multi3              : List (Nat × X64FundedMulti3.Shape) := []
  /-- Callees that divide, with the checked host code of the 64-bit cases. -/
  div64               : List (Nat × X64FundedWide.Plan) := []
  deriving Inhabited

/-- Direct-call inline prologue target ID for guest PC `tgtPc`, or `0xFFFFFFFF` if none. -/
@[inline] def FixedTargets.directProFor (t : FixedTargets) (tgtPc : Nat) : UInt32 :=
  if h : tgtPc < t.directProMap.size then t.directProMap[tgtPc] else 0xFFFFFFFF

@[inline] def targetIndex (t : FixedTargets) (id : Nat) : Nat :=
  if t.skip == 0 then id
  else if t.firstPC ≤ id && id < t.lastPC then id - t.firstPC
  else if id ≥ t.skip + (t.lastPC - t.firstPC) then id - t.skip
  else 0xffffffff

theorem privateLabel_index (t : FixedTargets) (k : Nat)
    (h : t.lastPC ≤ t.skip + (t.lastPC - t.firstPC)) (hk : t.lastPC - t.firstPC ≤ k) :
    targetIndex t (k + t.skip) = k := by
  simp only [targetIndex, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  split
  · omega
  split
  · omega
  split <;> omega

#trjitt_verify_axioms privateLabel_index

def mkFixedTargets (numSlots : Nat) : FixedTargets where
  numSlots            := numSlots
  epilogueCommon      := (numSlots + 0).toUInt32
  translateLoad       := (numSlots + 1).toUInt32
  translateStore      := (numSlots + 2).toUInt32
  faultShared         := (numSlots + 3).toUInt32
  faultTable          := (numSlots + 4).toUInt32
  oocPureShared       := (numSlots + 5).toUInt32
  oocPureWide        := (numSlots + 6).toUInt32
  pcTable             := (numSlots + 7).toUInt32
  syscallTramp        := (numSlots + 8).toUInt32
  overrunStub         := (numSlots + 9).toUInt32
  winExtLoad          := (numSlots + 10).toUInt32
  winExtStore         := (numSlots + 11).toUInt32
  coldOocStepShared   := (numSlots + 12).toUInt32
  oocStepWide        := (numSlots + 13).toUInt32
  coldDeoptStepShared := (numSlots + 14).toUInt32
  directDepthFault    := (numSlots + 15).toUInt32
  coldStepCore        := (numSlots + 16).toUInt32
  coldRawPool         := (numSlots + 17).toUInt32
  refreshWinTables    := (numSlots + 18).toUInt32
  coldMidShared       := (numSlots + 19).toUInt32
  epilogueTested      := (numSlots + 20).toUInt32

/-- Deferred cold slice deopt task emitted out-of-line after hot blocks. -/
structure ColdDeoptTask where
  targetId         : UInt32
  blockEndPc       : UInt32
  /-- What the block has paid beyond what the guest had used at its label (`Meter.At.paid`). -/
  paid             : Int
  startPc          : UInt32
  endPc            : UInt32
  cuConsumedBefore : UInt32
  rejoinTgt        : UInt32
  /-- No replay but a second look at the meter: a guest behind this mark has run out, any other goes back into the block. -/
  look             : Option Int32 := none
  deriving Inhabited

/-- Deferred trap stub (`mov eax, faultIdx; jmp faultShared`, 10 bytes). A `FaultDesc` holds
    the low 16 bits of the meter refund, with their sign. `refundHigh` is the rest, which the stub adds to the
    meter itself; it is zero for every refund of less than 32768 units either way. -/
structure FaultStubTask where
  targetId   : UInt32
  faultIdx   : UInt32
  refundHigh : UInt32 := 0
  deriving Inhabited

/-- Deferred top-level exit stub (`mov ecx, haltPc; add r15, refund; xor eax, eax; jmp epilogueCommon`). -/
structure ExitStubTask where
  targetId : UInt32
  haltPc   : UInt32
  cuRefund : UInt32
  deriving Inhabited

/-- Same guard and code certificate in either layout. -/
def shareMulti3 : Bool := true

/-- Each distinct guard gets one shared body. The call site supplies the effective address and the fault PC. -/
inductive SharedStub where
  | singleton (write : Bool) (span : UInt32)
  | window (slot : UInt8) (write : Bool) (span : UInt32)
  | mem (key : X64MemCall.Key) (deepest : UInt8)
  | callx (step maxD : Int32) (textVaddr numSlots : UInt64)
  | multi3 (callee : UInt32) (shape : X64FundedMulti3.Shape) (disp : Int32)
  | div64 (callee : UInt32) (disp : Int32)
  deriving BEq, Hashable, Inhabited

deriving instance ReflBEq, LawfulBEq for SharedStub

/-- Target bindings, shared stubs and cold work survive runs of ordinary ALU ops intact. -/
structure EmitTasks where
  targets       : FixedTargets
  targetOffs    : Array UInt32
  faultDescs    : Array FaultDesc
  faultStubs    : Array FaultStubTask
  exitStubs     : Array ExitStubTask
  coldDeopts     : Array ColdDeoptTask
  sharedStubs    : Std.HashMap SharedStub UInt32 := {}
  coldRawPool    : ColdPool := ColdPool.init 0
  hasWinExtLoad  : Bool := false
  hasWinExtStore : Bool := false
  deriving Inhabited

structure EmitState extends EmitTasks where
  cb : CodeBuf
  deriving Inhabited

namespace EmitState

@[inline] def setTargetOff (st : EmitState) (tid : UInt32) (off : Nat) : EmitState :=
  let idx := targetIndex st.targets tid.toNat
  match st with
  | ⟨⟨targets, targetOffs, faultDescs, faultStubs, exitStubs,
     coldDeopts, sharedStubs, coldRawPool, hasWinExtLoad, hasWinExtStore⟩, cb⟩ =>
    if idx < targetOffs.size then
      ⟨⟨targets, targetOffs.set! idx off.toUInt32, faultDescs, faultStubs, exitStubs,
       coldDeopts, sharedStubs, coldRawPool, hasWinExtLoad, hasWinExtStore⟩, cb⟩
    else
      ⟨⟨targets, targetOffs, faultDescs, faultStubs, exitStubs,
       coldDeopts, sharedStubs, coldRawPool, hasWinExtLoad, hasWinExtStore⟩, cb⟩

/-- `setTargetOff` with one result: both records are written in place, and only the table changes. -/
@[inline] def setTargetOffFast (st : EmitState) (tid : UInt32) (off : Nat) : EmitState :=
  match st with
  | ⟨⟨targets, targetOffs, faultDescs, faultStubs, exitStubs,
     coldDeopts, sharedStubs, coldRawPool, hasWinExtLoad, hasWinExtStore⟩, cb⟩ =>
    let idx := targetIndex targets tid.toNat
    let targetOffs := if idx < targetOffs.size then targetOffs.set! idx off.toUInt32 else targetOffs
    ⟨⟨targets, targetOffs, faultDescs, faultStubs, exitStubs,
      coldDeopts, sharedStubs, coldRawPool, hasWinExtLoad, hasWinExtStore⟩, cb⟩

@[csimp] theorem setTargetOff_eq_fast : @setTargetOff = @setTargetOffFast := by
  funext st tid off
  unfold setTargetOff setTargetOffFast
  dsimp only
  split <;> rfl

#trjitt_verify_axioms setTargetOff_eq_fast

@[inline] def markTargetHere (st : EmitState) (tid : UInt32) : EmitState :=
  let off := st.cb.bytes.size
  st.setTargetOff tid off

@[inline] def allocTarget (st : EmitState) : EmitState × UInt32 :=
  match st with
  | ⟨⟨targets, targetOffs, faultDescs, faultStubs, exitStubs,
     coldDeopts, sharedStubs, coldRawPool, hasWinExtLoad, hasWinExtStore⟩, cb⟩ =>
    let tid := (targetOffs.size + targets.skip).toUInt32
    (⟨⟨targets, targetOffs.push 0, faultDescs, faultStubs, exitStubs,
      coldDeopts, sharedStubs, coldRawPool, hasWinExtLoad, hasWinExtStore⟩, cb⟩, tid)

@[inline] def allocFaultStub (st : EmitState) (haltPc : UInt32) (cuRefund : Int)
    (exitCode : ExitCode) (faultLen : UInt8 := 0) (faultKind : UInt8 := 0) : EmitState × UInt32 :=
  let aux : UInt8 := (faultLen &&& (0x0F : UInt8)) ||| ((faultKind &&& (0x0F : UInt8)) <<< 4)
  let desc : FaultDesc := {
    haltPc   := haltPc
    cuRefund := (Int16.ofInt cuRefund).toUInt16
    exitCode := exitCode.toUInt32.toUInt8
    auxInfo  := aux
  }
  match st with
  | ⟨⟨targets, targetOffs, faultDescs, faultStubs, exitStubs,
     coldDeopts, sharedStubs, coldRawPool, hasWinExtLoad, hasWinExtStore⟩, cb⟩ =>
    let tid := (targetOffs.size + targets.skip).toUInt32
    let fIdx := faultDescs.size.toUInt32
    (⟨⟨targets, targetOffs.push 0, faultDescs.push desc,
      faultStubs.push { targetId := tid, faultIdx := fIdx,
                        refundHigh := (Int32.ofInt (cuRefund - (Int16.ofInt cuRefund).toInt)).toUInt32 }, exitStubs,
      coldDeopts, sharedStubs, coldRawPool, hasWinExtLoad, hasWinExtStore⟩, cb⟩, tid)

@[inline] def allocExitStub (st : EmitState) (haltPc : UInt32) (cuRefund : Int) : EmitState × UInt32 :=
  match st with
  | ⟨⟨targets, targetOffs, faultDescs, faultStubs, exitStubs,
     coldDeopts, sharedStubs, coldRawPool, hasWinExtLoad, hasWinExtStore⟩, cb⟩ =>
    let tid := (targetOffs.size + targets.skip).toUInt32
    (⟨⟨targets, targetOffs.push 0, faultDescs, faultStubs,
      exitStubs.push { targetId := tid, haltPc := haltPc, cuRefund := (Int32.ofInt cuRefund).toUInt32 },
      coldDeopts, sharedStubs, coldRawPool, hasWinExtLoad, hasWinExtStore⟩, cb⟩, tid)

@[inline] def withCb (st : EmitState) (f : CodeBuf → CodeBuf) : EmitState :=
  match st with
  | ⟨tasks, cb⟩ => ⟨tasks, f cb⟩

/-- Emission that jumps to a shared body. The buffer is handed on, not shared. -/
@[inline] def withTargets (st : EmitState) (f : CodeBuf → FixedTargets → CodeBuf) : EmitState :=
  match st with
  | ⟨tasks, cb⟩ => ⟨tasks, f cb tasks.targets⟩

def stubFor (st : EmitState) (key : SharedStub) : EmitState × UInt32 :=
  match st.sharedStubs[key]? with
  | some tid => (st, tid)
  | none =>
    let (st, tid) := st.allocTarget
    match st with
    | ⟨⟨tgts, toffs, fds, fss, ess, cds, stubs, pool, hwl, hws⟩, cb⟩ =>
      let load := match key with
        | .window _ false _ => true
        | .mem k _ => k.len == 0 && k.kind != .set
        | _ => false
      let store := match key with
        | .window _ true _ => true
        | .mem k _ => k.len == 0 && k.kind != .cmp
        | _ => false
      (⟨⟨tgts, toffs, fds, fss, ess, cds, stubs.insert key tid,
        pool, hwl || load, hws || store⟩, cb⟩, tid)

@[inline] def pushColdDeopt (st : EmitState) (task : ColdDeoptTask) : EmitState :=
  match st with
  | ⟨⟨targets, targetOffs, faultDescs, faultStubs, exitStubs,
     coldDeopts, sharedStubs, coldRawPool, hasWinExtLoad, hasWinExtStore⟩, cb⟩ =>
    ⟨⟨targets, targetOffs, faultDescs, faultStubs, exitStubs,
     coldDeopts.push task, sharedStubs, coldRawPool, hasWinExtLoad, hasWinExtStore⟩, cb⟩

/-- Consume the pool linearly, including on the native fallback branch. -/
@[inline] def offerColdRun (st : EmitState) (ir : PackedIrProg) (sp ep cost : Nat) :
    EmitState × UInt32 × Bool :=
  match st with
  | ⟨⟨tgts, toffs, fds, fss, ess, cds, wms, pool, hwl, hws⟩, cb⟩ =>
    let (pool', off, ok) := pool.appendAt ir sp ep cost
    (⟨⟨tgts, toffs, fds, fss, ess, cds, wms, pool', hwl, hws⟩, cb⟩, off, ok)

/-- The pool is offered only a run the shared stepper replays as the guest runs it. -/
@[inline] def appendColdRun (st : EmitState) (ir : PackedIrProg) (sp ep cost : Nat) :
    EmitState × UInt32 × Bool :=
  if X64ColdMacro.replays ir sp ep then st.offerColdRun ir sp ep cost else (st, 0, false)

end EmitState

/-! ## 2. Function Prologue, Shared Epilogue, Fault Dispatcher & Syscall Trampoline -/

/-- Emit SysV x86-64 function prologue (`rdi = TrjittNativeCtx*`):
    saves 6 callee-saved regs, allocates 216-byte 16B-aligned frame header + `(roTbl, wrTbl)` tables,
    populates both 5-entry indexed region tables via `refreshWinTablesTgt` (BEFORE `rdi` is
    overwritten by guest `r1`!), pins `rbp` (`x64FrameTop`), `r15` (`x64Cu`), and loads guest
    `r0..r9` into `rbx, rdi, rsi, r8..r14`. -/
def emitX64Prologue (b : CodeBuf) (entryTgt refreshWinTablesTgt : UInt32)
    (fallthroughEntry : Bool) (bias : Nat) : CodeBuf :=
  let b := emitPush64 b rbx
  let b := emitPush64 b rbp
  let b := emitPush64 b r12
  let b := emitPush64 b r13
  let b := emitPush64 b r14
  let b := emitPush64 b r15
  let b := emitAlu64ri32 b .sub rsp entryFrameBytes
  -- Store uniform frame header: `[rsp+0]=0`, `[rsp+8]=ctx`, `[rsp+32]=r10`, `[rsp+40]=0`, `[rsp+48]=rsp`.
  let b := emitMov64mr b rsp frameOffCtx rdi
  let b := emitAlu32rr b .xor rax rax
  let b := emitMov64mr b rsp frameOffRetAddr rax
  let b := emitMov64mr b rsp frameOffCallDepth rax
  let b := emitMov64mr b rsp frameOffEntryRsp rsp
  -- Populate 5-entry indexed region tables `[rsp + 56..216)` (`rdi = ctx`, `rsi = entry_rsp`)!
  let b := emitMov64rr b rsi rsp
  let b := emitCallFixup b refreshWinTablesTgt
  -- Load guest `r10` from `[rdi + 80]`, cache in `[rsp + 32]`, and pin `rbp := stack_ptr + (r10 - 0x200000000) - frame bias`
  -- in 64 bits: programs that move `r10` themselves may point it outside the stack.
  let b := emitMov64rm b rax rdi 80
  let b := emitMov64mr b rsp frameOffGuestR10 rax
  let b := emitMov64ri b rbp 0xFFFFFFFE00000000
  let b := emitAlu64rr b .add rbp rax
  let b := emitMov64rm b rcx rdi ctxOffStackPtr
  let b := emitX64PinFrame b rcx bias
  -- Pin `r15 := ctx.cu` (`+0x58`).
  let b := emitMov64rm b r15 rdi ctxOffCu
  -- Load guest `r0..r9` (load `r1 = rdi` LAST!).
  let b := emitMov64rm b rbx rdi 0
  let b := emitMov64rm b rsi rdi 16
  let b := emitMov64rm b r8  rdi 24
  let b := emitMov64rm b r9  rdi 32
  let b := emitMov64rm b r10 rdi 40
  let b := emitMov64rm b r11 rdi 48
  let b := emitMov64rm b r12 rdi 56
  let b := emitMov64rm b r13 rdi 64
  let b := emitMov64rm b r14 rdi 72
  let b := emitMov64rm b rdi rdi 8
  if fallthroughEntry then b else emitJmpRelaxFixup b entryTgt

/-- What follows the prologue of a program entered at an empty slot, the second one of an `lddw`. The guest halts in
    its first step, out of compute or at the slot, so the code reports that and enters no block. -/
def emitX64EmptyEntry (b : CodeBuf) (pc epilogueCommon : UInt32) : CodeBuf :=
  let b := emitMov32ri b rcx pc
  let b := emitTest64rr b x64Cu x64Cu
  let b := emitJccRel8 b .g 10                            -- over the next two instructions
  let b := emitMov32ri b rax ExitCode.outOfCompute.toUInt32
  let b := emitJmpFixup b epilogueCommon
  let b := emitAlu64ri32 b .sub x64Cu 1
  let b := emitMov64rm b rdx rsp frameOffCtx
  let b := emitMov32mi b rdx ctxOffFaultLen 0
  let b := emitMov32mi b rdx ctxOffFaultKind faultKindUnsupported.toUInt32
  let b := emitMov32ri b rax ExitCode.invalidCallTarget.toUInt32
  emitJmpFixup b epilogueCommon

/-- The prologue and the way to the first operation. -/
def emitX64Entry (ir : PackedIrProg) (targets : FixedTargets) (entryTgt : UInt32) (fallthroughEntry : Bool)
    (b : CodeBuf) : CodeBuf :=
  if ir.getSlot ir.entryPc == .empty then
    emitX64EmptyEntry (emitX64Prologue b entryTgt targets.refreshWinTables true targets.frameBias)
      ir.entryPc.toUInt32 targets.epilogueCommon
  else emitX64Prologue b entryTgt targets.refreshWinTables fallthroughEntry targets.frameBias

/-- Emit shared epilogue (`tgtEpilogueCommon`):
    Entry: `eax = exit_code`, `rcx = halt_pc`, `r15 = final cu`, guest regs live, `[rsp+8] = ctx`,
    `[rsp+32] = current guest_r10`, `[rsp+48] = entry_rsp`.
    Unwinds arbitrary call depth in 1 instruction (`mov rsp, [rsp+48]`), writes back `ctx`, returns to C! -/
def emitX64EpilogueCommon (b : CodeBuf) : CodeBuf :=
  let b := emitMov64rm b rdx rsp frameOffCtx
  -- Store guest `r0..r9` + current `guest_r10` before unwinding `rsp`.
  let b := emitMov64mr b rdx 0  rbx
  let b := emitMov64mr b rdx 8  rdi
  let b := emitMov64mr b rdx 16 rsi
  let b := emitMov64mr b rdx 24 r8
  let b := emitMov64mr b rdx 32 r9
  let b := emitMov64mr b rdx 40 r10
  let b := emitMov64mr b rdx 48 r11
  let b := emitMov64mr b rdx 56 r12
  let b := emitMov64mr b rdx 64 r13
  let b := emitMov64mr b rdx 72 r14
  let b := emitMov64rm b r8  rsp frameOffGuestR10
  let b := emitMov64mr b rdx 80 r8
  let b := emitMov64mr b rdx ctxOffCu r15
  let b := emitMov32mr b rdx ctxOffExitCode rax
  let b := emitMov64mr b rdx ctxOffHaltPc rcx
  -- 1-instruction O(1) unwind from arbitrary call depth!
  let b := emitMov64rm b rsp rsp frameOffEntryRsp
  let b := emitAlu64ri32 b .add rsp entryFrameBytes
  let b := emitPop64 b r15
  let b := emitPop64 b r14
  let b := emitPop64 b r13
  let b := emitPop64 b r12
  let b := emitPop64 b rbp
  let b := emitPop64 b rbx
  emitRet b


/-! ## 10. Pre-Baked Epilogue Template -/

private def epilogueCommonBytes : ByteArray :=
  (emitX64EpilogueCommon emptyCodeBuf).bytes

private def emitX64EpilogueCommonFast (b : CodeBuf) : CodeBuf :=
  b.emitByteArray epilogueCommonBytes

@[csimp] theorem emitX64EpilogueCommon_eq_fast :
    @emitX64EpilogueCommon = @emitX64EpilogueCommonFast := by
  funext b
  have hS : ShiftedFx b id (emitX64EpilogueCommon emptyCodeBuf) (emitX64EpilogueCommon b) := by
    unfold emitX64EpilogueCommon
    infer_instance
  have hfx : NoFixups (emitX64EpilogueCommon emptyCodeBuf) := by
    unfold emitX64EpilogueCommon
    infer_instance
  exact hS.to_emitByteArray hfx.eq

#trjitt_verify_axioms emitX64EpilogueCommon_eq_fast


/-- Emit shared cold fault dispatcher (`tgtFaultShared`):
    Entry: `eax = faultIdx` (`0 .. faultDescs.size - 1`).
    Reads 8-byte `FaultDesc` at `.fault_table + 8 * rax`, refunds `cuRefund` to `r15`,
    writes `fault_len` & `fault_kind` to `ctx + 0x100/0x104`, sets `eax = exitCode`, `rcx = haltPc`,
    and jumps to `epilogue`. -/
def emitX64FaultShared (b : CodeBuf) (targets : FixedTargets) (epilogue : UInt32) : CodeBuf :=
  let b := emitLeaRipFixup b rdx targets.faultTable
  let b := emitLea64Sib b rdx rdx rax ⟨3, by decide⟩ 0   -- `rdx := &faultTable[faultIdx]`
  let b := emitMov32rm b rcx rdx 0                        -- `rcx := haltPc` (zero-extended)
  let b := emitMovzx16rm b rax rdx 4                      -- `rax := cuRefund`
  let b := emitMovsx16_64 b rax rax                       -- with its sign
  let b := emitAlu64rr b .add r15 rax                     -- `r15 += cuRefund`
  -- Unpack `auxInfo` byte at `[rdx + 7]`: low nibble = `fault_len`, high nibble = `fault_kind`.
  let b := emitMovzx8rm b rax rdx 7
  let b := emitPush64 b rdx                               -- save `&faultDesc` across ctx writes
  let b := emitMov64rm b rdx rsp (frameOffCtx + 8)        -- `rdx := ctx`
  let b := emitPush64 b rax
  let b := emitAlu32ri32 b .and rax 0x0F
  let b := emitMov32mr b rdx ctxOffFaultLen rax
  let b := emitPop64 b rax
  let b := emitShift32imm b .shr rax 4
  let b := emitMov32mr b rdx ctxOffFaultKind rax
  let b := emitPop64 b rdx                                -- restore `&faultDesc`
  let b := emitMovzx8rm b rax rdx 6                       -- `eax := exitCode`
  emitJmpFixup b epilogue

def packColdArgs (pc cu : UInt32) : UInt32 := pc + (cu <<< 22)

/-- The mask and logical shift used by the shared entries recover both
    arguments. Larger pairs take the two-immediate path. -/
theorem unpack_packColdArgs (pc cu : UInt32) (hp : pc < 0x400000) (hc : cu < 1024) :
    packColdArgs pc cu &&& 0x3fffff = pc ∧ packColdArgs pc cu >>> 22 = cu := by
  have hpc : pc.toNat < 4194304 := hp
  have hcu : cu.toNat < 1024 := hc
  have h : (packColdArgs pc cu).toNat = pc.toNat + cu.toNat * 4194304 := by
    rw [packColdArgs, UInt32.toNat_add, UInt32.toNat_shiftLeft, Nat.shiftLeft_eq]
    change (pc.toNat + (cu.toNat * 4194304) % 4294967296) % 4294967296 = _
    omega
  constructor
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, h]
    change (pc.toNat + cu.toNat * 4194304) &&& (2 ^ 22 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, h, Nat.shiftRight_eq_div_pow]
    change (pc.toNat + cu.toNat * 4194304) / 4194304 = _
    omega

#trjitt_verify_axioms unpack_packColdArgs

/-- Into the shared stepper with the units to give back, which may be negative: the packed word holds them 256 too large. -/
def emitDeoptTransfer (b : CodeBuf) (pc : UInt32) (refund : Int) (short wide : UInt32) : CodeBuf :=
  if pc < 0x400000 && decide (-256 ≤ refund) && decide (refund < 768) then
    emitCallFixup (emitMov32ri b rdx (packColdArgs pc (refund + 256).toNat.toUInt32)) short
  else
    emitCallFixup (emitMov64ri32 (emitMov32ri b rdx pc) rcx (Int32.ofInt refund)) wide

def emitDeoptEntry (b : CodeBuf) (core : UInt32) : CodeBuf :=
  let b := emitMov32rr b rcx rdx
  let b := emitShift32imm b .shr rcx 22
  let b := emitAlu64ri32 b .sub rcx 256
  let b := emitAlu32ri32 b .and rdx 0x3fffff
  emitJmpFixup b core

/-- In front of the epilogue, for every exit but a system call's: a run that comes here with less than nothing has run out of units, whatever it
    came for. What it ran into behind the end is nobody's business. `oocPureShared` is the second part, for a run that is known to be out. -/
def emitEpilogueTest (b : CodeBuf) (epilogue : UInt32) : CodeBuf :=
  emitJccFixup (emitTest64rr b x64Cu x64Cu) .ge epilogue

def emitOocExit (b : CodeBuf) : CodeBuf :=
  let b := emitMov64rm b rdx rsp frameOffCtx
  let b := emitAlu32rr b .xor rcx rcx
  let b := emitMov32mr b rdx ctxOffFaultKind rcx
  let b := emitMov32mr b rdx ctxOffFaultLen rcx
  let b := emitMov64mr b rdx ctxOffFaultVaddr rcx
  let b := emitAlu32rr b .xor x64Cu x64Cu
  emitMov32ri b rax ExitCode.outOfCompute.toUInt32

/-- Whether the image can answer memory system calls itself: its lookup takes the stack as one
    piece. -/
def answersMem (cfg : AgaveConfig) (hasSyscalls : Bool) : Bool := hasSyscalls && !cfg.enableStackFrameGaps

/-- Where a system call goes that the guest cannot pay for. The way out reads the frame header, so the return address goes first. -/
def emitSyscallOoc (b : CodeBuf) (targets : FixedTargets) : CodeBuf :=
  emitJmpFixup (emitAlu64ri32 b .add rsp 8) targets.oocPureShared

/-- In front of the trampoline: a look at the meter, whose way out lies 9 bytes in front of the label (`emitSyscallOoc`), then the memory system
    calls that need no host. -/
def emitSyscallFront (cfg : AgaveConfig) (b : CodeBuf) (targets : FixedTargets) : CodeBuf :=
  let b := emitJccRel8 (emitTest64rr b x64Cu x64Cu) .s (-14)
  if cfg.enableStackFrameGaps then b
  else X64MemRoutine.emitX64MemFront b targets.winExtLoad targets.winExtStore targets.translateLoad

/-- Emit shared register-aware SysV C `syscall_trampoline` stub (`tgtSyscallTramp`):
    - Entry (via `CALL rel32`): `eax = syscall_hash`, `ecx = call_pc`.
    - `rsp` entered `≡ 8 mod 16`; `PUSH rcx` aligns `rsp ≡ 0 mod 16` for SysV C call!
    - Syncs `ctx.regs[0..10]`, `ctx.cu`, `ctx.syscall_id`, `ctx.exit_code := 0`; calls `ctx.syscall_trampoline(ctx)`.
    - Reloads `ctx.regs[0..9]` & `ctx.cu` (callee-saved `rbx, rbp, r12..r15` stay intact across C,
      and are refreshed from `ctx` in case the syscall modified `r0`/`cu`/`regs`); on non-zero
      `ctx.exit_code` (or NULL trampoline), unwinds cleanly to `tgtEpilogueCommon` with `halt_pc = call_pc`! -/
def emitX64SyscallTramp (b : CodeBuf) (targets : FixedTargets) : CodeBuf :=
  -- Stack on entry: `[rsp+0] = retIp`, `[rsp+16] = ctx`, `[rsp+40] = guest_r10`, `[rsp+56] = entry_rsp`.
  -- After `PUSH rcx` (`call_pc`): `rsp ≡ 0 mod 16`! `[rsp+0]=call_pc`, `[rsp+24]=ctx`, `[rsp+48]=guest_r10`, `[rsp+64]=entry_rsp`.
  let ctxOff : Int32 := frameOffCtx + 16
  let r10Off : Int32 := frameOffGuestR10 + 16
  let entryRspOff : Int32 := frameOffEntryRsp + 16
  let b := emitPush64 b rcx
  let b := emitMov64rm b rdx rsp ctxOff
  -- Only the opt-in flat mapping can call the native leaf. Misses
  -- preserve eax (hash), rdx (context) and every guest register.
  -- The leaf returns CF=1 on success. The inline jumps span 20 and 10 bytes.
  let b := b.withBytes fun bs =>
    bs |>.push 0x48 |>.push 0x83 |>.push 0xba |>.push 8 |>.push 1 |>.push 0 |>.push 0 |>.push 0xff
       |>.push 0x75 |>.push 20 -- cmpq $-1,0x108(%rdx) / jne slow
       |>.push 0x48 |>.push 0x83 |>.push 0xba |>.push 16 |>.push 1 |>.push 0 |>.push 0 |>.push 0
       |>.push 0x75 |>.push 10 -- cmpq $0,0x110(%rdx) / jne slow
       |>.push 0xff |>.push 0x92 |>.push 0xb8 |>.push 0 |>.push 0 |>.push 0 -- call *0xb8(%rdx)
       |>.push 0x73 |>.push 2 -- jnc slow
       |>.push 0x59 |>.push 0xc3 -- pop rcx / ret
  -- Store `syscall_id`, clear `exit_code` & `fault_kind`, write `regs[0..10]` & `cu` into `ctx`.
  let b := emitMov32mr b rdx ctxOffSyscallId rax
  let b := emitMov32mi b rdx ctxOffExitCode 0
  let b := emitMov32mi b rdx ctxOffFaultKind 0
  let b := emitMov64mr b rdx 0  rbx
  let b := emitMov64mr b rdx 8  rdi
  let b := emitMov64mr b rdx 16 rsi
  let b := emitMov64mr b rdx 24 r8
  let b := emitMov64mr b rdx 32 r9
  let b := emitMov64mr b rdx 40 r10
  let b := emitMov64mr b rdx 48 r11
  let b := emitMov64mr b rdx 56 r12
  let b := emitMov64mr b rdx 64 r13
  let b := emitMov64mr b rdx 72 r14
  let b := emitMov64rm b rax rsp r10Off
  let b := emitMov64mr b rdx 80 rax
  let b := emitMov64mr b rdx ctxOffCu r15
  -- Load `syscall_trampoline` (`+0xB0`); abort (`exit_code = 7`) if NULL!
  let b := emitMov64rm b rax rdx ctxOffSyscallTramp
  let b := emitTest64rr b rax rax
  let nullPatch := b.bytes.size + 2
  let b := emitJccRel32 b .e 0
  -- SysV C call: `rdi := ctx`, `rsp ≡ 0 mod 16`, `CALL rax`.
  let b := emitMov64rr b rdi rdx
  let b := emitCallReg b rax
  -- Only TRJITT_HOST_REGIONS_UNCHANGED can reuse the entry frame's tables.
  -- Consume the hint here. Legacy callbacks see and leave a zero fault kind.
  let b := emitMov64rm b rdi rsp ctxOff
  let b := emitMov32rm b rax rdi ctxOffFaultKind
  let b := emitAlu32ri32 b .cmp rax (Int32.ofInt (-2147483648))
  let refreshPatch := b.bytes.size + 2
  let b := emitJccRel32 b .ne 0
  let b := emitMov32mi b rdi ctxOffFaultKind 0
  let resumeOff := b.bytes.size
  -- Reload `ctx` into `rdx`, refresh `regs[0..9]`, `r15 = ctx.cu`, and `rbp = stack_ptr + (r10 - 0x200000000) - frame bias`.
  let b := emitMov64rr b rdx rdi
  let b := emitMov64rm b rbx rdx 0
  let b := emitMov64rm b rdi rdx 8
  let b := emitMov64rm b rsi rdx 16
  let b := emitMov64rm b r8  rdx 24
  let b := emitMov64rm b r9  rdx 32
  let b := emitMov64rm b r10 rdx 40
  let b := emitMov64rm b r11 rdx 48
  let b := emitMov64rm b r12 rdx 56
  let b := emitMov64rm b r13 rdx 64
  let b := emitMov64rm b r14 rdx 72
  let b := emitMov64rm b r15 rdx ctxOffCu
  let b := emitMov64rm b rax rsp r10Off
  let b := emitMov64ri b rbp 0xFFFFFFFE00000000
  let b := emitAlu64rr b .add rbp rax
  let b := emitMov64rm b rcx rdx ctxOffStackPtr
  let b := emitX64PinFrame b rcx targets.frameBias
  -- Check `ctx.exit_code != 0`.
  let b := emitMov32rm b rax rdx ctxOffExitCode
  let b := emitTest32rr b rax rax
  let abortPatch := b.bytes.size + 2
  let b := emitJccRel32 b .ne 0
  -- Clean return to caller!
  let b := emitAlu64ri32 b .add rsp 8
  let b := emitRet b
  -- An abort needs the register reload for the epilogue but no table updates.
  let refreshOff := b.bytes.size
  let b := emitMov32rm b rax rdi ctxOffExitCode
  let b := emitTest32rr b rax rax
  let b := emitJccRel32 b .ne (Int32.ofInt ((resumeOff : Int) - (b.bytes.size + 6 : Nat)))
  let b := emitMov64rm b rsi rsp entryRspOff
  let b := emitCallFixup b targets.refreshWinTables
  let b := emitJmpRel32 b (Int32.ofInt ((resumeOff : Int) - (b.bytes.size + 5 : Nat)))
  -- NULL trampoline sets `eax := syscallAbort (7)`.
  let nullLandOff := b.bytes.size
  let b := emitMov32ri b rax ExitCode.syscallAbort.toUInt32
  -- Abort landing pad: pop `rcx = call_pc`, drop return IP (`add rsp, 8`), jump to `epilogueCommon`!
  let abortLandOff := b.bytes.size
  let b := emitPop64 b rcx
  let b := emitAlu64ri32 b .add rsp 8
  let b := emitJmpFixup b targets.epilogueCommon
  let patchRel32 (buf : ByteArray) (patchOff tgtOff : Nat) : ByteArray :=
    let delta : Int := (tgtOff : Int) - ((patchOff + 4 : Nat) : Int)
    CodeBuf.patchI32LE buf patchOff (Int32.ofInt delta)
  b.withBytes fun bytes0 =>
    let bytes := patchRel32 bytes0 nullPatch nullLandOff
    let bytes := patchRel32 bytes refreshPatch refreshOff
    patchRel32 bytes abortPatch abortLandOff

/-! ## 3. Calls and returns -/

/-- Compute per-call frame pointer increment (`0` for v1/v2 manual frames, `2*frameSize` if gaps, else `frameSize`). -/
@[inline] def callFrameStep (ver : Version) (cfg : AgaveConfig) : Int32 :=
  x64CallFrameStep ver cfg

/-- The registers of the caller that a frame holds when it holds `n`, as they are pushed: `r6..r9`, then the pinned
    frame pointer. The first of them is always at `rsp + 96`, whatever `n` is. -/
def heldRegs : Nat → List X64Reg
  | 0 => []
  | 1 => [r11]
  | 2 => [r11, r12]
  | 3 => [r11, r12, r13]
  | 4 => [r11, r12, r13, r14]
  | _ => [r11, r12, r13, r14, rbp]

theorem heldRegs_at : heldRegs 0 = [] ∧ heldRegs 1 = [r11] ∧ heldRegs 2 = [r11, r12] ∧ heldRegs 3 = [r11, r12, r13] ∧
    heldRegs 4 = [r11, r12, r13, r14] ∧ heldRegs 5 = [r11, r12, r13, r14, rbp] := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- From the last one of them down to the callee's `rsp`: the header of the callee and the room of the others. -/
def frameGap : Nat → Int32
  | 0 => 104
  | 1 => 96
  | 2 => 88
  | 3 => 80
  | 4 => 72
  | _ => calleeHeaderBytes + 16

/-- How far `exit` moves the pinned frame pointer back when the frame does not hold it. -/
def backStep : Nat → Int32 → Int32
  | 0, step | 1, step | 2, step | 3, step | 4, step => step
  | _, _ => 0

theorem backStep_at (step : Int32) : backStep 0 step = step ∧ backStep 1 step = step ∧ backStep 2 step = step ∧ backStep 3 step = step ∧
    backStep 4 step = step ∧ backStep 5 step = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `exit` below the outermost frame: take off the frame of a call that moved the guest's frame pointer by `step`, give back
    the `n` registers it holds, and return to the call site. The return address is the one the site's `CALL` pushed, so
    the return predictor pairs them. -/
def emitX64ExitPopRet (n : Nat) (step : Int32) (b : CodeBuf) : CodeBuf :=
  let b := if backStep n step == 0 then b else emitAlu64ri32 b .sub rbp (backStep n step)
  let b := emitAlu64ri32 b .add rsp (frameGap n)
  emitRet ((heldRegs n).reverse.foldl emitPop64 b)

theorem emitX64ExitPopRet_five (step : Int32) (b : CodeBuf) : emitX64ExitPopRet 5 step b =
    emitRet (emitPop64 (emitPop64 (emitPop64 (emitPop64 (emitPop64 (emitAlu64ri32 b .add rsp (calleeHeaderBytes + 16)) rbp) r14) r13)
      r12) r11) := rfl

/-- The frame of a call, 112 bytes with the return address above it: `n` registers of the caller (`heldRegs`), then the
    callee's header, whose words come from the caller's header at `rsp + 112`. `rax` is the caller's depth, `step` how far the
    guest's frame pointer moves. `rsp` is 16-byte aligned behind it. A host reads off the native stack how deep a program
    called, so every call takes the same number of bytes. -/
def emitX64CalleeFrame (n : Nat) (step : Int32) (b : CodeBuf) : CodeBuf :=
  let b := (heldRegs n).foldl emitPush64 b
  let b := emitAlu64ri32 b .sub rsp (frameGap n)
  let b := emitMov64rm b rcx rsp (112 + frameOffCtx)
  let b := emitMov64mr b rsp frameOffCtx rcx
  let b := emitMov64rm b rcx rsp (112 + frameOffEntryRsp)
  let b := emitMov64mr b rsp frameOffEntryRsp rcx
  let b := emitAlu64ri32 b .add rax 1
  let b := emitMov64mr b rsp frameOffCallDepth rax
  let b := emitMov64rm b rcx rsp (112 + frameOffGuestR10)
  let b := if step == 0 then b else emitAlu64ri32 b .add rcx step
  let b := emitMov64mr b rsp frameOffGuestR10 rcx
  if step == 0 then b else emitAlu64ri32 b .add rbp step

/-- The prologue of a direct callee, in front of the label of its first block, which it falls into. A direct
    call enters here with its pc in `ecx`, for the fault path. -/
def emitX64CalleePrologue (n : Nat) (ver : Version) (cfg : AgaveConfig) (depthFault : UInt32)
    (b : CodeBuf) : CodeBuf :=
  let maxD := cfg.maxCallDepth - 1
  let b := emitMov64rm b rax rsp (frameOffCallDepth + 8)
  let b := emitAlu64ri32 b .cmp rax (Int32.ofInt maxD)
  let b := emitJccFixup b .ae depthFault
  emitX64CalleeFrame n (callFrameStep ver cfg) b

/-- Behind a comparison: go on if `ok`, else take the return address into the call site off the stack and end the
    program with `invalidCallTarget`. The branch jumps over the 14 bytes behind it. -/
def emitX64TargetCheck (b : CodeBuf) (ok : X64Cond) (epilogue : UInt32) : CodeBuf :=
  let b := emitJccRel8 b ok 14
  let b := emitAlu64ri32 b .add rsp 8
  let b := emitMov32ri b rax ExitCode.invalidCallTarget.toUInt32
  emitJmpFixup b epilogue

/-- A signed imm32 encodes the positive slot limit, and the text interval
    does not wrap. Subtraction below the base then yields a slot past the end. -/
def compactCallx (text slots : UInt64) : Bool :=
  decide (text.toNat + 8 * slots.toNat ≤ 2^64) &&
    ((Int32.ofUInt32 slots.toUInt32).toBitVec.signExtend 64 == slots.toBitVec)

/-- What all `callx` sites of an image share. A site calls it with the target address in `rdx` and its own pc in
    `ecx`, for the fault path, so the return address of the frame is the one its `CALL` pushed and the callee's
    `RET` is predicted. The checks come in the order of the interpreter: call depth, start of the text, end of the
    text; the low three bits of the address are dropped. The cell of the pc table is a leader's displacement from
    the table (negative), or a word offset into the cold pool, which `coldMidShared` gets with the slot. -/
def emitX64CallxStub (b : CodeBuf) (step maxD : Int32) (textVaddr numSlots : UInt64)
    (targets : FixedTargets) : CodeBuf :=
  -- Normalize the address before loading the depth. The depth branch still
  -- comes first, and neither the range test nor the shift uses the PC in ecx.
  let b := if compactCallx textVaddr numSlots then
    let b := emitImm64Compact b rax textVaddr
    let b := emitAlu64rr b .sub rdx rax
    let b := emitShift64imm b .shr rdx 3
    let b := emitMov64rm b rax rsp (frameOffCallDepth + 8)
    let b := emitAlu64ri32 b .cmp rax maxD
    let b := emitJccFixup b .ae targets.directDepthFault
    emitX64TargetCheck (emitAlu64ri32 b .cmp rdx (Int32.ofUInt32 numSlots.toUInt32)) .b targets.epilogueTested
  else
    let b := emitMov64rm b rax rsp (frameOffCallDepth + 8)
    let b := emitAlu64ri32 b .cmp rax maxD
    let b := emitJccFixup b .ae targets.directDepthFault
    let b := emitImm64Compact b rax textVaddr
    let b := emitX64TargetCheck (emitAlu64rr b .sub rdx rax) .ae targets.epilogueTested
    let b := emitShift64imm b .shr rdx 3
    let b := emitImm64Compact b rax numSlots
    let b := emitX64TargetCheck (emitAlu64rr b .cmp rdx rax) .b targets.epilogueTested
    emitMov64rm b rax rsp (frameOffCallDepth + 8)
  let b := emitX64CalleeFrame 5 step b
  let b := lookupCallPc b rdx targets.pcTable
  let b := emitTest32rr b rax rax
  let b := emitJccRel8 b .ns 8
  let b := emitMovsxd b rdx rax
  let b := emitAlu64rr b .add rdx rcx
  let b := emitJmpRel8 b 27
  let b := emitAlu32ri32 b .and rax 0x3FFFFFFF
  let b := emitShift64imm b .shl rax 3
  let b := emitMov64mr b rsp 16 rax
  let b := emitMov64mr b rsp 24 rdx
  let b := emitLeaRipFixup b rdx targets.coldMidShared
  emitJmpReg b rdx

/-- The length of `emitX64CalleePrologue`: it holds no branch that relaxation shortens. -/
def calleePrologueLen (n : Nat) (ver : Version) (cfg : AgaveConfig) : Nat :=
  (emitX64CalleePrologue n ver cfg 0 (CodeBuf.emptyWithCapacity 0 0)).bytes.size

/-- Precomputed prologue byte length for layout block `i` in `parallelBlocks`. -/
def calleePrologueLenAt (ver : Version) (cfg : AgaveConfig) (frameCodes : ByteArray)
    (headers : Array X64Stream.Header) : Nat → UInt32 :=
  let lens := (Array.range 6).map fun k => (calleePrologueLen k ver cfg).toUInt32
  fun i => lens[FrameSaves.count (FrameSaves.codeAt frameCodes headers[i]!.startPc.toNat)]!

/-! ## 4. Per-Op Zen 5 Emission (Shared by Hot Slices, Cold Deopts & Mid-Block `callx` Pads) -/

/-- Exact slot advance & CU cost of one `IrOpView` inside a basic block. -/
@[inline] def opSlotAdvance : IrOpView → Nat
  | .lddw _ _ => 2
  | .fusedCmpBranch .. => 2
  | .macroOp _ span .. => if span.toNat == 0 then 1 else span.toNat
  | _ => 1

@[inline] def opCuMax (op : IrOpView) : Nat :=
  machOpMaxCu op

/-- Check whether an `IrOpView` clobbers `rdx` (`win0`) or `rcx` (`win1`) when lowered on Zen 5. -/
def opClobbersWinRegs (op : IrOpView) : Bool × Bool :=
  match op with
  | .alu64Imm .uhmul .. | .alu64Imm .shmul .. => (true, false)
  | .alu64Imm .div .. | .alu64Imm .mod .. | .alu64Imm .sdiv .. | .alu64Imm .smod .. => (true, true)
  | .alu32Imm .div .. | .alu32Imm .mod .. | .alu32Imm .sdiv .. | .alu32Imm .smod .. => (true, true)
  | .alu64Reg .uhmul .. | .alu64Reg .shmul .. => (true, true)
  | .alu64Reg .lsh .. | .alu64Reg .rsh .. | .alu64Reg .arsh .. => (false, true)
  | .alu32Reg .lsh .. | .alu32Reg .rsh .. | .alu32Reg .arsh .. => (false, true)
  | .alu64Reg .div .. | .alu64Reg .mod .. | .alu64Reg .sdiv .. | .alu64Reg .smod .. => (true, true)
  | .alu32Reg .div .. | .alu32Reg .mod .. | .alu32Reg .sdiv .. | .alu32Reg .smod .. => (true, true)
  | .ldx .. | .stx .. | .stImm .. => (false, true)
  | .callImm .. | .callReg .. | .callSyscall .. => (true, true)
  | .macroOp .constUdiv64 .. | .macroOp .constUdiv32 .. => (true, false)
  | .macroOp .u128Add .. | .macroOp .u128Sub .. => (false, true)
  | _ => (false, false)

/-- Check if any op in `[startPc, endPc)` clobbers `win0` (`rdx`) or `win1` (`rcx`). -/
def sliceClobbersWinRegs (ir : PackedIrProg) (startPc endPc : Nat) : Bool × Bool :=
  let rec go (pc fuel : Nat) (c0 c1 : Bool) : Bool × Bool :=
    match fuel with
    | 0 => (c0, c1)
    | fuel' + 1 =>
      if pc ≥ endPc then (c0, c1)
      else
        let op := ir.getSlot pc
        let (o0, o1) := opClobbersWinRegs op
        go (pc + opSlotAdvance op) fuel' (c0 || o0) (c1 || o1)
  go startPc (endPc - startPc + 1) false false

/-- The clobber test only inspects the opcode and the ALU or macro kind.
    Pass constant operands to the same table, so register division and
    high multiplication retain their distinct spill rules. -/
@[inline] private def clobberWord (lo : UInt64) : Bool × Bool :=
  let a := IrOpView.byte1 lo
  match IrOpView.byte0 lo with
  | 1 => inline (opClobbersWinRegs (.alu64Imm (aluOpOfU8 a) 0 0))
  | 2 => inline (opClobbersWinRegs (.alu64Reg (aluOpOfU8 a) 0 0))
  | 3 => inline (opClobbersWinRegs (.alu32Imm (aluOpOfU8 a) 0 0))
  | 4 => inline (opClobbersWinRegs (.alu32Reg (aluOpOfU8 a) 0 0))
  | 7 | 8 | 9 => (false, true)
  | 15 | 16 | 17 => (true, true)
  | 0 | 5 | 6 | 10 | 11 | 12 | 13 | 14 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 => (false, false)
  | _ => inline (opClobbersWinRegs (.macroOp (MacroKind.ofU8 a) 0 0 0 0 0 0 0 0 0))

private theorem clobberWord_eq (lo hi : UInt64) :
    clobberWord lo = opClobbersWinRegs (IrOpView.decodeSlot lo hi) := by
  unfold clobberWord IrOpView.decodeSlot
  dsimp only
  generalize IrOpView.byte0 lo = t
  split <;> first | rfl | (cases aluOpOfU8 (IrOpView.byte1 lo) <;> rfl) |
    (split <;> first | contradiction | (cases MacroKind.ofU8 (IrOpView.byte1 lo) <;> rfl))

private def clobberLoop (ir : PackedIrProg) (endPc : Nat) :
    Nat → Nat → Bool → Bool → Bool × Bool
  | _, 0, a, b => (a, b)
  | pc, k+1, a, b =>
    if pc ≥ endPc then (a, b) else
    let lo := rawLoAt ir pc
    let (x, y) := clobberWord lo
    clobberLoop ir endPc (pc + rawStrideOf lo) k (a || x) (b || y)

private def clobberScan (ir : PackedIrProg) (startPc endPc : Nat) : Bool × Bool :=
  clobberLoop ir endPc startPc (endPc - startPc + 1) false false

@[csimp] theorem sliceClobbersWinRegs_eq_scan : sliceClobbersWinRegs = clobberScan := by
  funext ir startPc endPc
  have loop : ∀ pc k a b, sliceClobbersWinRegs.go ir endPc pc k a b = clobberLoop ir endPc pc k a b := by
    intro pc k
    induction k generalizing pc with
    | zero => intros; rfl
    | succ k ih =>
      intro a b
      rw [sliceClobbersWinRegs.go, clobberLoop]
      split
      · rfl
      have stride : ∀ op, opSlotAdvance op = op.slotStride := by intro op; cases op <;> rfl
      dsimp only
      rw [rawStrideOf_rawLoAt, stride, rawLoAt_eq_getSlotRaw, clobberWord_eq _ (ir.getSlotRaw pc).2]
      unfold PackedIrProg.getSlot
      cases ir.getSlotRaw pc
      exact ih _ _ _
  exact loop _ _ _ _

#trjitt_verify_axioms sliceClobbersWinRegs_eq_scan

/-- Resolve a guest jump target PC into a target ID (clamping out-of-bounds targets to `overrunStub`). -/
@[inline] def resolveJumpTarget (targets : FixedTargets) (tgtPc : Nat) : UInt32 :=
  if tgtPc < targets.numSlots then tgtPc.toUInt32 else targets.overrunStub

/-- Relaxation may move the branch and its target by different amounts. Freeze
    just the intervening branch widths before emitting a final displacement.
    Fixups are ordered and disjoint, so the walk covers at most 126 bytes. -/
def pinBranchWidths (target : Nat) : Nat → FixupSlab → FixupSlab
  | 0, fs => fs
  | i + 1, fs =>
    let atByte := 9 * i
    if (Trjitt.FastByteSlab.baReadU32LE fs.data atByte).toNat < target then fs
    else
      let kind := fs.data.get! (atByte + 8)
      let fs' : FixupSlab :=
        if kind == fixupKindJmpRelax || kind == fixupKindJccRelax then
          ⟨fs.data.set! (atByte + 8) fixupKindRel32, by rw [ByteArray.size_set!]; exact fs.aligned⟩
        else fs
      pinBranchWidths target i fs'

/-- Offset zero is the unresolved sentinel. Guest PC labels follow the
    prologue. Test the distance from the end of the *short* instruction. -/
@[inline] def shortBackEdge (target : UInt32) (start : Nat) : Bool :=
  target != 0 && target.toNat ≤ start && start + 2 ≤ target.toNat + 128

theorem shortBackEdge_range (target : UInt32) (start : Nat) :
    shortBackEdge target start = true ↔
      target ≠ 0 ∧ target.toNat ≤ start ∧
      -128 ≤ (target.toNat : Int) - (start + 2 : Nat) ∧
      (target.toNat : Int) - (start + 2 : Nat) ≤ 127 := by
  simp only [shortBackEdge, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨nz, le⟩, reach⟩
    exact ⟨nz, le, by omega, by omega⟩
  · rintro ⟨nz, le, lo, hi⟩
    exact ⟨⟨nz, le⟩, by omega⟩

#trjitt_verify_axioms shortBackEdge_range

def emitBackEdge (b : CodeBuf) (cc : Option X64Cond) (target : UInt32) : CodeBuf :=
  match b with
  | ⟨bytes, pcs, fs⟩ =>
    let d := Int8.ofInt ((target.toNat : Int) - (bytes.size + 2 : Nat))
    let b : CodeBuf := ⟨bytes, pcs, pinBranchWidths target.toNat fs.size fs⟩
    match cc with
    | none => emitJmpRel8 b d
    | some c => emitJccRel8 b c d

@[inline] def emitLocalBranch (b : CodeBuf) (cc : Option X64Cond)
    (tid target : UInt32) : CodeBuf :=
  if shortBackEdge target b.bytes.size then emitBackEdge b cc target
  else match cc with
    | none => emitJmpRelaxFixup b tid
    | some c => emitJccRelaxFixup b c tid

theorem pinBranchWidths_size (target n : Nat) (fs : FixupSlab) :
    (pinBranchWidths target n fs).size = fs.size := by
  induction n generalizing fs with
  | zero => rfl
  | succ n ih =>
    rw [pinBranchWidths]
    dsimp only
    split
    · rfl
    · rw [ih]
      split
      · simp only [FixupSlab.size, ByteArray.size_set!]
      · rfl

/-- Immediate branches append exactly the reference two bytes and no fixup. -/
theorem emitLocalBranch_short (b : CodeBuf) (cc : Option X64Cond) (id target : UInt32)
    (h : shortBackEdge target b.bytes.size = true) :
    let d := Int8.ofInt ((target.toNat : Int) - (b.bytes.size + 2 : Nat))
    let out := emitLocalBranch b cc id target
    out.fixupCount = b.fixupCount ∧
    out.bytes = (b.bytes.push (match cc with
      | none => 0xEB
      | some c => (0x70 + c.code).toUInt8)).push d.toUInt8 := by
  cases b with
  | mk bytes pcs fs =>
    simp only [emitLocalBranch, h, ↓reduceIte, CodeBuf.fixupCount_eq]
    cases cc <;> constructor
    · exact pinBranchWidths_size _ _ _
    · simp [emitBackEdge, emitJmpRel8, CodeBuf.withBytes, imm8U8_eq, imm8U8Fast]
    · exact pinBranchWidths_size _ _ _
    · simp [emitBackEdge, emitJccRel8, CodeBuf.withBytes, imm8U8_eq, imm8U8Fast]

#trjitt_verify_axioms pinBranchWidths_size
#trjitt_verify_axioms emitLocalBranch_short

@[inline] def boundOffset (st : EmitState) (id : UInt32) : UInt32 :=
  let i := targetIndex st.targets id.toNat
  if h : i < st.targetOffs.size then st.targetOffs[i] else 0

/-- The overrun paths both end with a fixed-width jump. -/
def emitOverrun (b : CodeBuf) (numSlots : Nat) (targets : FixedTargets) : CodeBuf :=
  let b := emitMov32ri b rcx numSlots.toUInt32
  let b := emitTest64rr b x64Cu x64Cu
  let jgOff := b.bytes.size
  let b := emitJccRel8 b .g 0
  let b := emitMov32ri b rax ExitCode.outOfCompute.toUInt32
  let b := emitJmpFixup b targets.epilogueTested
  let ovrOff := b.bytes.size
  let delta : Int := (ovrOff : Int) - ((jgOff + 2 : Nat) : Int)
  let b := b.withBytes fun bytes => bytes.set! (jgOff + 1) (Int8.ofInt delta).toUInt8
  let b := emitAlu64ri32 b .sub x64Cu 1
  let b := emitMov32ri b rax ExitCode.executionOverrun.toUInt32
  emitJmpFixup b targets.epilogueCommon

/-- Bytes that must stay contiguous in front of the common exit. -/
def epilogueLead : Nat := (emitOocExit (emitEpilogueTest {} 0)).bytes.size

/-- Count the bytes that relaxation will remove before the runtime. Guest
    labels still at zero get the same overrun substitution as the final table.
    The only forward short-branch candidate in the runtime is the meter
    exit. Keep it outside rel8 range to break the dependence of the width
    on the padding. The overrun and test already contribute 34 + 9 bytes
    of the required 128. A distant meter branch needs no extra space. -/
def runtimeShift (st : EmitState) (t : FixedTargets) (callReg : Bool) : Nat × Nat :=
  let start := st.cb.bytes.size
  st.cb.foldFixups (fun acc (patch, id, kind) =>
    if kind == fixupKindJmpRelax || kind == fixupKindJccRelax then
      let next := patch.toNat + 4
      if id == t.oocPureShared then
        (acc.1, max acc.2 (85 - (start - next)))
      else
        let off := (boundOffset st id).toNat
        let dest := if id == t.overrunStub || (!callReg && id.toNat < t.numSlots && off == 0)
          then start else off
        if next ≤ dest + 128 && dest ≤ next + 127 then
          (acc.1 + (if kind == fixupKindJmpRelax then 3 else 4), acc.2)
        else acc
    else acc) (0,0)

/-- The same walk over the packed entries, `at_` nine times the index, with both sums as arguments. -/
private def shiftLoop (st : EmitState) (t : FixedTargets) (callReg : Bool) (start : Nat) :
    Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, saved, gap => (saved, gap)
  | k + 1, at_, saved, gap =>
    let kind := st.cb.fixupData.data.get! (at_ + 8)
    if kind == fixupKindJmpRelax || kind == fixupKindJccRelax then
      let next := (FastByteSlab.baReadU32LE st.cb.fixupData.data at_).toNat + 4
      let id := FastByteSlab.baReadU32LE st.cb.fixupData.data (at_ + 4)
      if id == t.oocPureShared then shiftLoop st t callReg start k (at_ + 9) saved (max gap (85 - (start - next)))
      else
        let off := (boundOffset st id).toNat
        let dest := if id == t.overrunStub || (!callReg && id.toNat < t.numSlots && off == 0)
          then start else off
        if next ≤ dest + 128 && dest ≤ next + 127 then
          shiftLoop st t callReg start k (at_ + 9) (saved + (if kind == fixupKindJmpRelax then 3 else 4)) gap
        else shiftLoop st t callReg start k (at_ + 9) saved gap
    else shiftLoop st t callReg start k (at_ + 9) saved gap

/-- `shiftLoop` for labels without a gap: one read gives the position and the label, and the distances are words. -/
private def shiftWords (fx : ByteArray) (offs : Array UInt32) (ooc overrun : UInt32) (n start : Nat) (callReg : Bool) :
    Nat → UInt64 → Nat → Nat → Nat × Nat
  | 0, _, saved, gap => (saved, gap)
  | k + 1, at_, saved, gap =>
    let kind := fx.get! (at_ + 8).toNat
    if kind == fixupKindJmpRelax || kind == fixupKindJccRelax then
      let pair := FastByteSlab.baReadU64LE fx at_.toNat
      let next := pair.toUInt32.toUInt64 + 4
      let id := (pair >>> 32).toUInt32
      if id == ooc then shiftWords fx offs ooc overrun n start callReg k (at_ + 9) saved (max gap (85 - (start - next.toNat)))
      else
        let off := if h : id.toNat < offs.size then offs[id.toNat] else 0
        let dest := if id == overrun || (off == 0 && !callReg && id.toNat < n) then start.toUInt64 else off.toUInt64
        if next ≤ dest + 128 && dest ≤ next + 127 then
          shiftWords fx offs ooc overrun n start callReg k (at_ + 9) (saved + (if kind == fixupKindJmpRelax then 3 else 4)) gap
        else shiftWords fx offs ooc overrun n start callReg k (at_ + 9) saved gap
    else shiftWords fx offs ooc overrun n start callReg k (at_ + 9) saved gap

private theorem fixup_pair (fx : ByteArray) (at_ : Nat) (h : at_ + 8 ≤ fx.size) :
    (FastByteSlab.baReadU64LE fx at_).toUInt32 = FastByteSlab.baReadU32LE fx at_ ∧
    (FastByteSlab.baReadU64LE fx at_ >>> 32).toUInt32 = FastByteSlab.baReadU32LE fx (at_ + 4) := by
  simp only [FastByteSlab.baReadU64LE, h, ↓reduceIte]
  constructor <;> apply UInt32.eq_of_toBitVec_eq <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp (disch := omega) [BitVec.getLsbD_of_ge]

private theorem shiftWords_eq (st : EmitState) (t : FixedTargets) (callReg : Bool) (start : Nat)
    (hs : st.targets.skip = 0) (hb : start < 2 ^ 32) (hf : st.cb.fixupData.data.size < 2 ^ 32) :
    ∀ (k i saved gap : Nat), (i + k) * 9 ≤ st.cb.fixupData.data.size →
      shiftWords st.cb.fixupData.data st.targetOffs t.oocPureShared t.overrunStub t.numSlots start callReg k (i * 9).toUInt64 saved gap =
        shiftLoop st t callReg start k (i * 9) saved gap
  | 0, _, _, _, _ => rfl
  | k + 1, i, saved, gap, room => by
    have e0 : (i * 9).toUInt64.toNat = i * 9 := Nat.mod_eq_of_lt (by omega)
    have e8 : ((i * 9).toUInt64 + 8).toNat = i * 9 + 8 := by
      rw [UInt64.toNat_add, e0]; exact Nat.mod_eq_of_lt (by show i * 9 + 8 < _; omega)
    have e9 : (i * 9).toUInt64 + 9 = ((i + 1) * 9).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, e0, show ((i + 1) * 9).toUInt64.toNat = (i + 1) * 9 from Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt (by show i * 9 + 9 < _; omega)]; show i * 9 + 9 = _; omega
    obtain ⟨p1, p2⟩ := fixup_pair st.cb.fixupData.data (i * 9) (by omega)
    have ih := fun s g => shiftWords_eq st t callReg start hs hb hf k (i + 1) s g (by omega)
    rw [shiftWords, shiftLoop]
    dsimp only
    rw [e8, e0, e9, p1, p2, show i * 9 + 9 = (i + 1) * 9 by omega]
    simp only [ih]
    generalize FastByteSlab.baReadU32LE st.cb.fixupData.data (i * 9) = pos
    generalize FastByteSlab.baReadU32LE st.cb.fixupData.data (i * 9 + 4) = id
    have en : (pos.toUInt64 + 4).toNat = pos.toNat + 4 := by
      have := pos.toNat_lt
      rw [UInt64.toNat_add, UInt32.toNat_toUInt64]; exact Nat.mod_eq_of_lt (by show pos.toNat + 4 < _; omega)
    have eo : boundOffset st id = if h : id.toNat < st.targetOffs.size then st.targetOffs[id.toNat] else 0 := by
      unfold boundOffset targetIndex
      simp only [hs, beq_self_eq_true, ↓reduceIte]
    rw [en, ← eo]
    generalize boundOffset st id = off
    have ez : (off == 0) = (off.toNat == 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact UInt32.toNat_inj.symm
    have ed : (if id == t.overrunStub || (off == 0 && !callReg && decide (id.toNat < t.numSlots)) then start.toUInt64 else off.toUInt64).toNat =
        if id == t.overrunStub || (!callReg && decide (id.toNat < t.numSlots) && off.toNat == 0) then start else off.toNat := by
      rw [show (off == 0 && !callReg && decide (id.toNat < t.numSlots)) = (!callReg && decide (id.toNat < t.numSlots) && off.toNat == 0) by
        rw [ez, Bool.and_assoc, Bool.and_comm]]
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · exact UInt32.toNat_toUInt64 off
    have db : (if id == t.overrunStub || (!callReg && decide (id.toNat < t.numSlots) && off.toNat == 0) then start else off.toNat) < 2 ^ 32 := by
      have := off.toNat_lt; split <;> omega
    generalize (if id == t.overrunStub || (off == 0 && !callReg && decide (id.toNat < t.numSlots)) then start.toUInt64 else off.toUInt64) = d at ed
    rw [← ed] at db ⊢
    have := pos.toNat_lt
    have c1 : (pos.toUInt64 + 4 ≤ d + 128) = (pos.toNat + 4 ≤ d.toNat + 128) := by
      rw [UInt64.le_iff_toNat_le, en, UInt64.toNat_add, Nat.mod_eq_of_lt (by show d.toNat + 128 < _; omega)]; rfl
    have c2 : (d ≤ pos.toUInt64 + 4 + 127) = (d.toNat ≤ pos.toNat + 4 + 127) := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, en, Nat.mod_eq_of_lt (by show pos.toNat + 4 + 127 < _; omega)]; rfl
    simp only [c1, c2]

private def runtimeShiftFast (st : EmitState) (t : FixedTargets) (callReg : Bool) : Nat × Nat :=
  if st.targets.skip == 0 && st.cb.bytes.size < 0x100000000 && st.cb.fixupData.data.size < 0x100000000 then
    shiftWords st.cb.fixupData.data st.targetOffs t.oocPureShared t.overrunStub t.numSlots st.cb.bytes.size callReg st.cb.fixupData.size 0 0 0
  else shiftLoop st t callReg st.cb.bytes.size st.cb.fixupData.size 0 0 0

private theorem runtimeShiftFast_loop (st : EmitState) (t : FixedTargets) (callReg : Bool) :
    runtimeShiftFast st t callReg = shiftLoop st t callReg st.cb.bytes.size st.cb.fixupData.size 0 0 0 := by
  unfold runtimeShiftFast
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have := shiftWords_eq st t callReg st.cb.bytes.size h.1.1 h.1.2 h.2 st.cb.fixupData.size 0 0 0
      (by unfold FixupSlab.size; omega)
    rw [Nat.zero_mul] at this; exact this
  · rfl

private def shiftStep (st : EmitState) (t : FixedTargets) (callReg : Bool) (start : Nat) (acc : Nat × Nat) :
    FixupSlab.Entry → Nat × Nat
  | (patch, id, kind) =>
    if kind == fixupKindJmpRelax || kind == fixupKindJccRelax then
      let next := patch.toNat + 4
      if id == t.oocPureShared then (acc.1, max acc.2 (85 - (start - next)))
      else
        let off := (boundOffset st id).toNat
        let dest := if id == t.overrunStub || (!callReg && id.toNat < t.numSlots && off == 0)
          then start else off
        if next ≤ dest + 128 && dest ≤ next + 127 then
          (acc.1 + (if kind == fixupKindJmpRelax then 3 else 4), acc.2)
        else acc
    else acc

@[csimp] theorem runtimeShift_eq_fast : runtimeShift = runtimeShiftFast := by
  funext st t callReg
  have named : runtimeShift st t callReg = st.cb.foldFixups (shiftStep st t callReg st.cb.bytes.size) (0, 0) := rfl
  rw [named, CodeBuf.foldFixups_eq, runtimeShiftFast_loop]
  unfold CodeBuf.foldPacked
  have loop : ∀ k i a g, Fin.foldl k (fun acc (j : Fin k) =>
        shiftStep st t callReg st.cb.bytes.size acc (st.cb.fixupData.read (i + j.val))) (a, g) =
      shiftLoop st t callReg st.cb.bytes.size k (i * 9) a g := by
    intro k
    induction k with
    | zero => intro i a g; rw [Fin.foldl_zero, shiftLoop]
    | succ k ih =>
      intro i a g
      rw [Fin.foldl_succ]
      have shift : (fun acc (j : Fin k) => shiftStep st t callReg st.cb.bytes.size acc (st.cb.fixupData.read (i + j.succ.val))) =
          fun acc (j : Fin k) => shiftStep st t callReg st.cb.bytes.size acc (st.cb.fixupData.read (i + 1 + j.val)) := by
        funext acc j
        rw [Fin.val_succ, show i + (j.val + 1) = i + 1 + j.val by omega]
      rw [shift, ← Prod.eta (shiftStep _ _ _ _ _ _), ih (i + 1), shiftLoop]
      unfold shiftStep FixupSlab.read
      dsimp only
      rw [show i * 9 + 9 = (i + 1) * 9 by omega, show i + (0 : Fin (k + 1)).val = i from rfl]
      (repeat' split) <;> rfl
  have := loop st.cb.fixupData.size 0 0 0
  simp only [Nat.zero_add, Nat.zero_mul] at this
  exact this

#trjitt_verify_axioms runtimeShift_eq_fast

/-- The runtime contains no relaxable branches. Once the epilogue lands
    on a 32-byte boundary its raw offset is an origin for the rest. -/
def runtimeOrigin (st : EmitState) : Nat := (boundOffset st st.targets.epilogueCommon).toNat

def alignPadding (offset alignment : Nat) : Nat :=
  (alignment - offset % alignment) % alignment

/-- Use the same unboxed buffer as the preceding instructions. -/
def emitNops : Nat → CodeBuf → CodeBuf
  | 0, b => b
  | n+1, b => emitNops n (emitNop b)

theorem emitNops_size (n : Nat) (b : CodeBuf) :
    (emitNops n b).bytes.size = b.bytes.size + n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [emitNops, ih]
    have hs : (emitNop b).bytes.size = b.bytes.size + 1 := by
      rcases b with ⟨bs, _, _⟩
      simp only [emitNop, CodeBuf.withBytes, ByteArray.size_push]
    omega

/-- Append unreachable NOPs after a terminator. The label to align is
    ahead bytes past the padding, measured relative to origin. -/
def alignCodeBuf (b : CodeBuf) (origin alignment ahead gap : Nat) : CodeBuf :=
  let n := gap + alignPadding (b.bytes.size - origin + gap + ahead) alignment
  emitNops n b

theorem alignCodeBuf_size (b : CodeBuf) (origin alignment ahead gap : Nat) :
    (alignCodeBuf b origin alignment ahead gap).bytes.size = b.bytes.size + (gap +
      alignPadding (b.bytes.size - origin + gap + ahead) alignment) := by
  unfold alignCodeBuf
  exact emitNops_size _ _

theorem alignCodeBuf_bound (b : CodeBuf) (origin alignment ahead gap : Nat) (hp : 0 < alignment) :
    (alignCodeBuf b origin alignment ahead gap).bytes.size < b.bytes.size + gap + alignment := by
  rw [alignCodeBuf_size, Nat.add_assoc b.bytes.size gap alignment]
  unfold alignPadding
  exact Nat.add_lt_add_left (Nat.add_lt_add_left (Nat.mod_lt _ hp) gap) b.bytes.size

theorem alignCodeBuf_aligned (b : CodeBuf) (origin alignment ahead gap : Nat) (hp : 0 < alignment)
    (ho : origin ≤ b.bytes.size) :
    ((alignCodeBuf b origin alignment ahead gap).bytes.size - origin + ahead) % alignment = 0 := by
  rw [alignCodeBuf_size]
  generalize hx : b.bytes.size - origin + gap + ahead = x
  rw [show b.bytes.size + (gap + alignPadding x alignment) - origin + ahead =
    x + alignPadding x alignment by omega]
  unfold alignPadding
  rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod,
    Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt x hp)), Nat.mod_self]

/-- Worst case for all four gaps, including a nearby meter branch. -/
theorem runtimePadding_bound (a b c d : Nat) (sys : Bool) (gap : Nat) :
    min 85 gap + alignPadding a 32 + alignPadding b 16 + alignPadding c 16 +
      alignPadding d (if sys then 32 else 1) < 192 := by
  have lt (x n : Nat) (hn : 0 < n) : alignPadding x n < n := by unfold alignPadding; exact Nat.mod_lt _ hn
  have := lt a 32 (by decide)
  have := lt b 16 (by decide)
  have := lt c 16 (by decide)
  have hd := lt d 32 (by decide)
  have he := lt d 1 (by decide)
  split <;> omega

/-- The near-branch allowance and the backwards syscall test depend
    on these fixed lengths. -/
theorem runtimeWidths :
    (emitOverrun {} 0 (mkFixedTargets 0)).bytes.size = 34 ∧
    (emitEpilogueTest {} 0).bytes.size = 9 ∧
    (emitSyscallOoc {} (mkFixedTargets 0)).bytes.size = 9 := by
  exact ⟨rfl, rfl, rfl⟩

#trjitt_verify_axioms runtimeWidths
#trjitt_verify_axioms emitNops_size
#trjitt_verify_axioms alignCodeBuf_size
#trjitt_verify_axioms alignCodeBuf_bound
#trjitt_verify_axioms alignCodeBuf_aligned
#trjitt_verify_axioms runtimePadding_bound

/-- Emit CU refund + jump to target when exiting a block early (`refund > 0` rare path). -/
def emitBranchWithOptionalRefund (b : CodeBuf) (cc? : Option X64Cond) (tgtId : UInt32)
    (refund : Nat) (target : UInt32) : CodeBuf :=
  match cc? with
  | none =>
    let b := if refund == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt refund)
    emitLocalBranch b none tgtId target
  | some cc =>
    if refund == 0 then
      emitLocalBranch b (some cc) tgtId target
    else
      -- Rare mid-block conditional exit with non-zero refund: skip refund + jmp if `!cc`.
      let skipOff := b.bytes.size
      let b := emitJccRel8 b (invertCond cc) 0
      let b := emitAlu64ri32 b .add x64Cu (Int32.ofInt refund)
      let b := if shortBackEdge target b.bytes.size then emitBackEdge b none target else emitJmpFixup b tgtId
      let landOff := b.bytes.size
      let delta : Int := (landOff : Int) - ((skipOff + 2 : Nat) : Int)
      let ⟨bytes0, pcOffs0, fixups0⟩ := b
      { bytes := bytes0.set! (skipOff + 1) (Int8.ofInt delta).toUInt8, pcOffs := pcOffs0, fixupData := fixups0 }

/-- SSE2 unaligned loads use only the two guarded window pointers. Each bit
    of the mask is set iff the corresponding bytes in *both* halves agree.
    MOVQ restores the full scratch register without changing ZF. -/
def emitSsePubkey (b : CodeBuf) (wa wb : UInt8) (da db : UInt16) : CodeBuf :=
  let load (bs : ByteArray) (dst : Nat) (w : UInt8) (d : Int32) :=
    pushMemRMFast ((bs.push 0x0f).push 0x10) dst (winHostReg w) d
  b.withBytes fun bs =>
    let a := Int32.ofInt da.toNat
    let b := Int32.ofInt db.toNat
    let bs := load (load (load (load bs 0 wa a) 1 wb b) 2 wa (a+16)) 3 wb (b+16)
    bs |>.push 0x66 |>.push 0x0f |>.push 0x74 |>.push 0xc1 -- PCMPEQB xmm0,xmm1
       |>.push 0x66 |>.push 0x0f |>.push 0x74 |>.push 0xd3 -- PCMPEQB xmm2,xmm3
       |>.push 0x66 |>.push 0x0f |>.push 0xdb |>.push 0xc2 -- PAND xmm0,xmm2
       |>.push 0x66 |>.push 0x48 |>.push 0x0f |>.push 0x6e |>.push 0xe0 -- MOVQ xmm4,rax
       |>.push 0x66 |>.push 0x0f |>.push 0xd7 |>.push 0xc0 -- PMOVMSKB eax,xmm0
       |>.push 0x66 |>.push 0x83 |>.push 0xf8 |>.push 0xff -- CMP ax,-1
       |>.push 0x66 |>.push 0x48 |>.push 0x0f |>.push 0x7e |>.push 0xe0 -- MOVQ rax,xmm4

/-- Shared ALU emission for a plain slot and the first half of a fused
    branch. Only signed division can overflow. Unsigned forms use the zero
    id for both arguments, so no unused descriptor or stub enters the pool.
    Keeping this nonrecursive also makes the dispatcher kernel reducible. -/
@[inline] def emitAluAt (st : EmitState) (ver : Version) (pc : UInt32) (refund : Int)
    (spill0 spill1 is32 isImm : Bool) (op : AluOp) (dst src : Reg) (imm : Int32) : EmitState :=
  let emit (s : EmitState) (zero overflow : UInt32) := s.withCb fun b =>
    if is32 then
      if isImm then emitX64Alu32ImmToBuf ver b op dst imm zero overflow spill0 spill1
      else emitX64Alu32RegToBuf ver b op dst src zero overflow spill0 spill1
    else
      if isImm then emitX64Alu64ImmToBuf ver b op dst imm zero overflow spill0 spill1
      else emitX64Alu64RegToBuf b op dst src zero overflow spill0 spill1
  match op with
  | .div | .mod =>
    let (st, zero) := st.allocFaultStub pc refund .divByZeroOrOverflow 0 faultKindDivZero
    emit st zero zero
  | .sdiv | .smod =>
    let (st, zero) := st.allocFaultStub pc refund .divByZeroOrOverflow 0 faultKindDivZero
    let (st, overflow) := st.allocFaultStub pc refund .divByZeroOrOverflow 0 faultKindDivOverflow
    emit st zero overflow
  | _ => emit st 0 0

/-- Whether the flags the ALU half of a fused compare-and-branch leaves already decide its
    branch, so that no compare follows. The half must end in an instruction that sets them: the
    64-bit `add`, `sub`, `or` and `xor` with immediate `0` emit nothing, and the flags are then
    those of some earlier instruction. -/
@[inline] def fusedFlagsExact (ver : Version) (is32 isImm : Bool) (aluOp : AluOp) (cond : JmpCond)
    (dst : Reg) (aluImm cmpImm : Int32) : Bool :=
  cmpImm == 0 && cond != .set && dst.toNat < 10 &&
  (aluOp == .or || aluOp == .xor ||
   ((aluOp == .add || aluOp == .sub) && (cond == .eq || cond == .ne))) &&
  (!is32 || ver.explicitSignExt) && (is32 || !isImm || aluImm != 0)

/-- Emit one `IrOpView` at slot `pc` inside a hot slice (or deopt/cold slice when `forceSlowWin = true`).
    `cuBefore` = CUs consumed before `pc` inside the enclosing block, `paid` = what the meter lacks of the guest's units at the block's label. -/
def emitX64Op (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc : Nat) (op : IrOpView)
    (paid : Int) (cuBefore : Nat) (win0Spilled win1Spilled : Bool) (forceSlowWin : Bool := false)
    (redirect : Option (UInt32 × Bool) := none) (memStart : Option Nat := none) :
    EmitState :=
  let conditional (b : CodeBuf) (cond : JmpCond) (id : UInt32) (off : UInt32) :=
    let cc := jmpCondToX64 cond
    match redirect with
    | none => emitLocalBranch b (some cc) id off
    | some (dest, inv) =>
      emitJccRelaxFixup b (if inv then invertCond cc else cc) dest
  let ver := ir.version
  let cfg := plan.cfg
  let pcU32 := pc.toUInt32
  let trapRefund := paid - (cuBefore + 1)
  let reloadWins (b : CodeBuf) (c0 c1 : Bool) : CodeBuf :=
    reloadWindows b c0 c1 win0Spilled win1Spilled
  let targets := st.targets
  match op with
  | .nop _ => st
  | .empty =>
    let (st, invTgt) := st.allocFaultStub pcU32 trapRefund .invalidCallTarget 0 faultKindUnsupported
    st.withCb fun b => emitJmpFixup b invTgt
  | .lddw dst imm64 => st.withCb fun b => emitX64Lddw b dst imm64
  | .endian kind dst => st.withCb fun b => emitX64Endian b kind dst
  | .alu64Imm op dst imm =>
    emitAluAt st ver pcU32 trapRefund win0Spilled win1Spilled false true op dst 0 imm
  | .alu64Reg op dst src =>
    emitAluAt st ver pcU32 trapRefund win0Spilled win1Spilled false false op dst src 0
  | .alu32Imm op dst imm =>
    emitAluAt st ver pcU32 trapRefund win0Spilled win1Spilled true true op dst 0 imm
  | .alu32Reg op dst src =>
    emitAluAt st ver pcU32 trapRefund win0Spilled win1Spilled true false op dst src 0
  | .ldx w dst src off =>
    let (st, avTgt) := st.allocFaultStub pcU32 trapRefund .accessViolation w.bytes.toUInt8 faultKindLoadAv
    st.withCb fun cb =>
      let cb' := emitX64SlowLoad cb w dst src off targets.translateLoad avTgt
      reloadWins cb' false true
  | .stx w dst src off =>
    let (st, avTgt) := st.allocFaultStub pcU32 0 .accessViolation w.bytes.toUInt8 faultKindStoreAv
    st.withCb fun cb =>
      let cb := if trapRefund == 0 then cb else emitAlu64ri32 cb .add x64Cu (Int32.ofInt trapRefund)
      let cb' := emitX64SlowStoreReg cb w dst src off targets.translateStore avTgt
      let cb' := if trapRefund == 0 then cb' else emitAlu64ri32 cb' .sub x64Cu (Int32.ofInt trapRefund)
      reloadWins cb' false true
  | .stImm w dst off imm =>
    let (st, avTgt) := st.allocFaultStub pcU32 0 .accessViolation w.bytes.toUInt8 faultKindStoreAv
    st.withCb fun cb =>
      let cb := if trapRefund == 0 then cb else emitAlu64ri32 cb .add x64Cu (Int32.ofInt trapRefund)
      let cb' := emitX64SlowStoreImm cb w dst off imm targets.translateStore avTgt
      let cb' := if trapRefund == 0 then cb' else emitAlu64ri32 cb' .sub x64Cu (Int32.ofInt trapRefund)
      reloadWins cb' false true
  | .frameBump delta =>
    st.withCb fun b =>
      let b := emitAlu64ri32 b .add x64FrameTop delta
      let b := emitMov64rm b rax rsp frameOffGuestR10
      let b := emitAlu64ri32 b .add rax delta
      emitMov64mr b rsp frameOffGuestR10 rax
  | .fastFrameLoad w dst off =>
    if forceSlowWin then
      let (st, avTgt) := st.allocFaultStub pcU32 trapRefund .accessViolation w.bytes.toUInt8 faultKindLoadAv
      st.withCb fun cb =>
        let cb' := emitX64SlowLoad cb w dst 10 off targets.translateLoad avTgt
        reloadWins cb' false true
    else
      st.withCb fun b => emitX64FastFrameLoad b w dst (x64FrameDisp targets.frameBias off)
  | .fastFrameStoreReg w src off =>
    if forceSlowWin then
      let (st, avTgt) := st.allocFaultStub pcU32 0 .accessViolation w.bytes.toUInt8 faultKindStoreAv
      st.withCb fun cb =>
        let cb := if trapRefund == 0 then cb else emitAlu64ri32 cb .add x64Cu (Int32.ofInt trapRefund)
        let cb' := emitX64SlowStoreReg cb w 10 src off targets.translateStore avTgt
        let cb' := if trapRefund == 0 then cb' else emitAlu64ri32 cb' .sub x64Cu (Int32.ofInt trapRefund)
        reloadWins cb' false true
    else
      st.withCb fun b => emitX64FastFrameStoreReg b w src (x64FrameDisp targets.frameBias off)
  | .fastFrameStoreImm w off imm =>
    if forceSlowWin then
      let (st, avTgt) := st.allocFaultStub pcU32 0 .accessViolation w.bytes.toUInt8 faultKindStoreAv
      st.withCb fun cb =>
        let cb := if trapRefund == 0 then cb else emitAlu64ri32 cb .add x64Cu (Int32.ofInt trapRefund)
        let cb' := emitX64SlowStoreImm cb w 10 off imm targets.translateStore avTgt
        let cb' := if trapRefund == 0 then cb' else emitAlu64ri32 cb' .sub x64Cu (Int32.ofInt trapRefund)
        reloadWins cb' false true
    else
      st.withCb fun b => emitX64FastFrameStoreImm b w (x64FrameDisp targets.frameBias off) imm
  | .checkedWindow .. => st -- handled at `MachSlice` header (`SliceKind.guarded1`/`guarded2`)!
  | .fastWinLoad ws w dst baseReg origOff delta =>
    if forceSlowWin then
      let (st, avTgt) := st.allocFaultStub pcU32 trapRefund .accessViolation w.bytes.toUInt8 faultKindLoadAv
      st.withCb fun cb =>
        let cb' := emitX64SlowLoad cb w dst baseReg origOff targets.translateLoad avTgt
        reloadWins cb' false true
    else
      st.withCb fun b => emitX64FastWinLoad b ws w dst delta
  | .fastWinStoreReg ws w baseReg src origOff delta =>
    if forceSlowWin then
      let (st, avTgt) := st.allocFaultStub pcU32 0 .accessViolation w.bytes.toUInt8 faultKindStoreAv
      st.withCb fun cb =>
        let cb := if trapRefund == 0 then cb else emitAlu64ri32 cb .add x64Cu (Int32.ofInt trapRefund)
        let cb' := emitX64SlowStoreReg cb w baseReg src origOff targets.translateStore avTgt
        let cb' := if trapRefund == 0 then cb' else emitAlu64ri32 cb' .sub x64Cu (Int32.ofInt trapRefund)
        reloadWins cb' false true
    else
      st.withCb fun b => emitX64FastWinStoreReg b ws w src delta
  | .fastWinStoreImm ws w baseReg origOff delta imm =>
    if forceSlowWin then
      let (st, avTgt) := st.allocFaultStub pcU32 0 .accessViolation w.bytes.toUInt8 faultKindStoreAv
      st.withCb fun cb =>
        let cb := if trapRefund == 0 then cb else emitAlu64ri32 cb .add x64Cu (Int32.ofInt trapRefund)
        let cb' := emitX64SlowStoreImm cb w baseReg origOff imm targets.translateStore avTgt
        let cb' := if trapRefund == 0 then cb' else emitAlu64ri32 cb' .sub x64Cu (Int32.ofInt trapRefund)
        reloadWins cb' false true
    else
      st.withCb fun b => emitX64FastWinStoreImm b ws w delta imm
  | .ja off =>
    let tgtId := resolveJumpTarget targets (jumpTargetPc pc off)
    let target := boundOffset st tgtId
    st.withCb fun b => emitLocalBranch b none tgtId target
  | .jcc64Imm cond dst off imm =>
    let tgtId := resolveJumpTarget targets (jumpTargetPc pc off)
    let target := boundOffset st tgtId
    st.withCb fun b =>
      let b := emitX64Cmp64Imm b cond dst imm
      conditional b cond tgtId target
  | .jcc64Reg cond dst src off =>
    let tgtId := resolveJumpTarget targets (jumpTargetPc pc off)
    let target := boundOffset st tgtId
    st.withCb fun b =>
      let b := emitX64Cmp64Reg b cond dst src
      conditional b cond tgtId target
  | .jcc32Imm cond dst off imm =>
    let tgtId := resolveJumpTarget targets (jumpTargetPc pc off)
    let target := boundOffset st tgtId
    st.withCb fun b =>
      let b := emitX64Cmp32Imm b cond dst imm
      conditional b cond tgtId target
  | .jcc32Reg cond dst src off =>
    let tgtId := resolveJumpTarget targets (jumpTargetPc pc off)
    let target := boundOffset st tgtId
    st.withCb fun b =>
      let b := emitX64Cmp32Reg b cond dst src
      conditional b cond tgtId target
  | .fusedCmpBranch is32 isImm aluOp cond dst src brOff aluImm cmpImm =>
    let tgtId := resolveJumpTarget targets (jumpTargetPc (pc + 1) brOff)
    let target := boundOffset st tgtId
    if fusedWritesDst aluOp then
      -- Emit the fused ALU op, eliding redundant `TEST` when flags are already exact for `cmpImm == 0`!
      let st := emitAluAt st ver pcU32 trapRefund win0Spilled win1Spilled
        is32 isImm aluOp dst src aluImm
      st.withCb fun b =>
        let b :=
          if fusedFlagsExact ver is32 isImm aluOp cond dst aluImm cmpImm then b
          else if is32 then emitX64Cmp32Imm b cond dst cmpImm
          else emitX64Cmp64Imm b cond dst cmpImm
        conditional b cond tgtId target
    else
      -- `and` only tests: flags for the branch, no guest register written.
      st.withCb fun b =>
        conditional (emitX64FusedAndTest b is32 isImm cond dst src aluImm cmpImm) cond tgtId target
  | .callImm tgtPc =>
    -- Every valid callee starts a planned block, so it has a prologue (`directProFor_valid`).
    let pro := targets.directProFor tgtPc.toNat
    if tgtPc.toNat ≥ ir.numSlots || ir.getSlot tgtPc.toNat == .empty || pro == 0xFFFFFFFF then
      let (st, invTgt) := st.allocFaultStub pcU32 trapRefund .invalidCallTarget 0 faultKindUnsupported
      st.withCb fun b => emitJmpFixup b invTgt
    else if trapRefund == 0 then
      match memStart.bind (fun start => X64MemCall.callAt ir start pc) with
      | some key =>
        let deepest : UInt8 := (if cfg.maxCallDepth > 0 then cfg.maxCallDepth - 1 else 0).toUInt8
        let (st, tid) := st.stubFor (.mem key deepest)
        st.withCb fun b => emitCallFixup (emitMov32ri b rcx pcU32) tid
      | none =>
        match X64FundedMulti3.Native.site ir targets.multi3 targets.frameBias memStart pc tgtPc.toNat with
        | some (q,d) =>
          if shareMulti3 then
            let (st, tid) := st.stubFor (.multi3 tgtPc q d)
            st.withCb fun b => emitCallFixup (emitMov32ri b rcx pcU32) tid
          else
            st.withCb fun b =>
              let bs := X64FundedMulti3.Native.guardedBytes q (Int32.ofInt targets.frameBias) d
              emitCallFixup (emitMov32ri (emitX64List b bs) rcx pcU32) pro
        | none =>
          match X64FundedWide.site ir targets.div64 targets.frameBias memStart pc tgtPc.toNat with
          | some (_, d) =>
            let (st, tid) := st.stubFor (.div64 tgtPc d)
            st.withCb fun b => emitCallFixup (emitMov32ri b rcx pcU32) tid
          | none => st.withCb fun b => emitCallFixup (emitMov32ri b rcx pcU32) pro
    else
      st.withCb fun b =>
        let b := emitMov32ri b rcx pcU32
        let b := emitAlu64ri32 b .add x64Cu (Int32.ofInt trapRefund)
        let b := emitCallFixup b pro
        emitAlu64ri32 b .sub x64Cu (Int32.ofInt trapRefund)
  | .callReg reg =>
    let maxD : Int32 := Int32.ofInt (if cfg.maxCallDepth > 0 then cfg.maxCallDepth - 1 else 0)
    let (st, stub) := st.stubFor (.callx (callFrameStep ver cfg) maxD cfg.textVaddr plan.numSlots.toUInt64)
    st.withCb fun b =>
      let b := emitLoadGuestReg b rdx reg
      let b := emitMov32ri b rcx pcU32
      let b := if trapRefund == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt trapRefund)
      let b := emitCallFixup b stub
      let b := if trapRefund == 0 then b else emitAlu64ri32 b .sub x64Cu (Int32.ofInt trapRefund)
      reloadWins b true true
  | .callSyscall hash =>
    st.withCb fun b =>
      let b := if trapRefund == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt trapRefund)
      let b := emitMov32ri b rax hash
      let b := emitMov32ri b rcx pcU32
      let b := emitCallFixup b targets.syscallTramp
      let b := if trapRefund == 0 then b else emitAlu64ri32 b .sub x64Cu (Int32.ofInt trapRefund)
      reloadWins b true true
  | .exit =>
    if !plan.hasInternalCalls then
      -- Leaf function optimization: zero `call_depth` check!
      st.withCb fun b =>
        let b := if trapRefund == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt trapRefund)
        let b := emitMov32ri b rcx pcU32
        let b := emitAlu32rr b .xor rax rax
        emitJmpFixup b targets.epilogueTested
    else
      let code := FrameSaves.codeAt targets.frameCodes pc
      let step := callFrameStep ver cfg
      if FrameSaves.outer code then
        let (st, exitTopTgt) := st.allocExitStub pcU32 trapRefund
        st.withCb fun b =>
          let b := emitMov64rm b rax rsp frameOffCallDepth
          let b := emitTest64rr b rax rax
          let b := emitJccFixup b .e exitTopTgt
          let b := if trapRefund == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt trapRefund)
          emitX64ExitPopRet (FrameSaves.count code) step b
      else
        st.withCb fun b =>
          let b := if trapRefund == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt trapRefund)
          emitX64ExitPopRet (FrameSaves.count code) step b
  | .macroOp kind spanSlots cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 =>
    if forceSlowWin && kind == .winLoadPair64 then
      match ir.getSlot (pc + 1) with
      | .fastWinLoad _ .b8 _ base origOff2 _ =>
        let o1 := Int16.ofInt (origOff2.toInt - 8)
        let r1Ref := paid - (cuBefore + 1)
        let r2Ref := paid - (cuBefore + 2)
        let (st, av1) := st.allocFaultStub pcU32 r1Ref .accessViolation 8 faultKindLoadAv
        let (st, av2) := st.allocFaultStub (pc + 1).toUInt32 r2Ref .accessViolation 8 faultKindLoadAv
        st.withCb fun cb =>
          let cb := emitX64SlowLoad cb .b8 r1 base o1 targets.translateLoad av1
          emitX64SlowLoad cb .b8 r2 base origOff2 targets.translateLoad av2
      | _ =>
        let (st, avTgt) := st.allocFaultStub pcU32 trapRefund .accessViolation 8 faultKindLoadAv
        st.withCb fun b => emitJmpFixup b avTgt
    else if forceSlowWin && kind == .winStorePair64 then
      match ir.getSlot (pc + 1) with
      | .fastWinStoreReg _ .b8 base _ origOff2 _ =>
        let o1 := Int16.ofInt (origOff2.toInt - 8)
        let r1Ref := paid - (cuBefore + 1)
        let r2Ref := paid - (cuBefore + 2)
        let (st, av1) := st.allocFaultStub pcU32 0 .accessViolation 8 faultKindStoreAv
        let (st, av2) := st.allocFaultStub (pc + 1).toUInt32 0 .accessViolation 8 faultKindStoreAv
        st.withCb fun cb =>
          let cb := if r1Ref == 0 then cb else emitAlu64ri32 cb .add x64Cu (Int32.ofInt r1Ref)
          let cb := emitX64SlowStoreReg cb .b8 base r1 o1 targets.translateStore av1
          let cb := if r1Ref == 0 then cb else emitAlu64ri32 cb .sub x64Cu (Int32.ofInt r1Ref)
          let cb := if r2Ref == 0 then cb else emitAlu64ri32 cb .add x64Cu (Int32.ofInt r2Ref)
          let cb := emitX64SlowStoreReg cb .b8 base r2 origOff2 targets.translateStore av2
          if r2Ref == 0 then cb else emitAlu64ri32 cb .sub x64Cu (Int32.ofInt r2Ref)
      | _ =>
        let (st, avTgt) := st.allocFaultStub pcU32 trapRefund .accessViolation 8 faultKindStoreAv
        st.withCb fun b => emitJmpFixup b avTgt
    else if kind == .pubkeyEqBranch then
      -- `pubkeyEqBranch`: `targetPc = pc + spanSlots + sext16(arg1)`!
      let deltaA : UInt16 := arg0.toUInt16
      let deltaB : UInt16 := (arg0 >>> 16).toUInt16
      let brOff : Int16 := Int16.ofUInt16 arg1.toUInt16
      let tgtPc : Nat := ((pc : Int) + spanSlots.toNat + brOff.toInt).toNat
      let tgtId := resolveJumpTarget targets tgtPc
      let target := boundOffset st tgtId
      let cc : X64Cond := if r2 != 0 then .ne else .e
      let ct := decodeMacroCuX64 cuTaken
      let ca := decodeMacroCuX64 cuAlt
      let maxCu := max ct ca
      let takenRefund := maxCu - ct
      let altRefund := maxCu - ca
      if forceSlowWin then
        match ir.getSlot (pc + 3), ir.getSlot (pc + 1) with
        | .fastWinLoad _ .b8 _ baseA offA1 _, .fastWinLoad _ .b8 _ baseB offB0 _ =>
          let slotIdxs : Array (Nat × Bool × Nat) :=
            #[(0, true, 0), (1, false, 0), (3, true, 8), (4, false, 8),
              (7, true, 16), (8, false, 16), (11, true, 24), (12, false, 24)]
          let (st, diffTgt) := st.allocTarget
          -- The guest loads all eight words before it branches, so a word outside its region faults
          -- even after a difference. XMM5 accumulates the differences, XMM6 holds the left word.
          let st := st.withCb fun b => emitMovqXmmFromGpr (emitAlu32rr b .xor rax rax) 5 rax
          let st := Id.run do
            let mut s := st
            for k in [0 : 4] do
              let (idxA, _, dispA) := slotIdxs[2 * k]!
              let (idxB, _, dispB) := slotIdxs[2 * k + 1]!
              let refA := paid - (cuBefore + idxA + 1)
              let refB := paid - (cuBefore + idxB + 1)
              let (s1, avA) := s.allocFaultStub (pc + idxA).toUInt32 refA .accessViolation 8 faultKindLoadAv
              let (s2, avB) := s1.allocFaultStub (pc + idxB).toUInt32 refB .accessViolation 8 faultKindLoadAv
              let oA := Int32.ofInt (offA1.toInt - 8 + (dispA : Int))
              let oB := Int32.ofInt (offB0.toInt + (dispB : Int))
              s := s2.withCb fun b =>
                let b := emitCheckedLoadPtr b .b8 baseA oA targets.translateLoad avA
                let b := emitMovqXmmFromGpr (emitMov64rm b rdx rax 0) 6 rdx
                let b := emitCheckedLoadPtr b .b8 baseB oB targets.translateLoad avB
                let b := emitMovqGprFromXmm b rcx 6
                let b := emitMov64rm b rax rax 0
                let b := emitAlu64rr b .xor rcx rax
                let b := emitMovqGprFromXmm b rdx 5
                let b := emitAlu64rr b .or rcx rdx
                emitMovqXmmFromGpr b 5 rcx
            return s
          -- `MOVQ` keeps the flags of the last `OR`.
          let st := st.withCb fun b => emitJccFixup b .ne diffTgt
          -- All 4 8-byte words equal (`allEq = true`)!
          let st := st.withCb fun b =>
            if r2 != 0 then
              -- `isNe`: not taken (`ca` CUs)
              let b := if altRefund == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt altRefund)
              emitJmpFixup b (resolveJumpTarget targets (pc + spanSlots.toNat))
            else
              emitBranchWithOptionalRefund b none tgtId takenRefund target
          let st := st.markTargetHere diffTgt
          st.withCb fun b =>
            if r2 != 0 then
              emitBranchWithOptionalRefund b none tgtId takenRefund target
            else
              if altRefund == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt altRefund)
        | _, _ =>
          let (st, avTgt) := st.allocFaultStub pcU32 trapRefund .accessViolation 8 faultKindLoadAv
          st.withCb fun b => emitJmpFixup b avTgt
      else
        st.withCb fun b =>
          let b := emitSsePubkey b r0 r1 deltaA deltaB
          let b := emitBranchWithOptionalRefund b (some cc) tgtId takenRefund target
          if altRefund == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt altRefund)
    else
      st.withCb fun cb =>
        emitX64MacroStraightLineToBuf cb kind cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 win0Spilled win1Spilled

/-! ## 5. Straight-Line Slice, Basic Block, Cold OOC, & `.pc_table` Emission -/

@[inline] def trapsOnDiv : AluOp → Bool
  | .div | .mod | .sdiv | .smod => true
  | _ => false

/-- Emit straight-line ops `[startPc, endPc)` inside one `MachSlice`. -/
def emitX64SliceBody (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (startPc endPc : Nat) (paid : Int) (cuStart : Nat)
    (win0Spilled win1Spilled forceSlowWin : Bool) (xmm : X64Xmm.Plan := #[])
    (memStart : Option Nat := none) : EmitState :=
  -- Ordinary operations thread the cursor directly. Only operations that
  -- can schedule cold work or consult labels reassemble the full state.
  let rec go (pc cuCur fuel : Nat) (tasks : EmitTasks) (cb : CodeBuf) : EmitState :=
    match fuel with
    | 0 => ⟨tasks, cb⟩
    | fuel' + 1 =>
      if pc ≥ endPc then ⟨tasks, cb⟩
      else
        let op := ir.getSlot pc
        let next := pc + opSlotAdvance op
        let cu := cuCur + opCuMax op
        let step (out : CodeBuf) := go next cu fuel' tasks out
        let slow (_ : Unit) :=
          let ⟨ts, out⟩ := emitX64Op ir plan ⟨tasks, cb⟩ pc op paid cuCur
            win0Spilled win1Spilled forceSlowWin none memStart
          go next cu fuel' ts out
        match op with
        | .fastFrameStoreReg .b8 src off =>
          if forceSlowWin then slow () else
          let x := (X64Xmm.hint xmm pc).frame
          let out := emitX64FastFrameStoreReg cb .b8 src (x64FrameDisp tasks.targets.frameBias off)
          step (if x == 0 then out else emitMovqXmmFromGpr out x (hostRegOf src))
        | .fastFrameLoad .b8 dst off =>
          if forceSlowWin then slow () else
          let x := (X64Xmm.hint xmm pc).frame
          if x == 0 then step (emitX64FastFrameLoad cb .b8 dst (x64FrameDisp tasks.targets.frameBias off))
          else step (emitMovqGprFromXmm cb (hostRegOf dst) x)
        | .nop _ | .checkedWindow .. => step cb
        | .lddw dst imm => step (emitX64Lddw cb dst imm)
        | .endian k dst => step (emitX64Endian cb k dst)
        | .alu64Imm a d x =>
          if trapsOnDiv a then slow ()
          else step (emitX64Alu64ImmToBuf ir.version cb a d x 0 0 win0Spilled win1Spilled)
        | .alu64Reg a d x =>
          if trapsOnDiv a then slow ()
          else step (emitX64Alu64RegToBuf cb a d x 0 0 win0Spilled win1Spilled)
        | .alu32Imm a d x =>
          if trapsOnDiv a then slow ()
          else step (emitX64Alu32ImmToBuf ir.version cb a d x 0 0 win0Spilled win1Spilled)
        | .alu32Reg a d x =>
          if trapsOnDiv a then slow ()
          else step (emitX64Alu32RegToBuf ir.version cb a d x 0 0 win0Spilled win1Spilled)
        | _ => slow ()
  go startPc cuStart (endPc - startPc + 1) st.toEmitTasks st.cb

/-! ### The packed slot loop

One slot costs the loop two loads, a dispatch on the tag and one call. What a call emits is out of
line, by class of operation, so the loop and the few classes that make up most of a program stay in
the instruction cache together. Everything that needs the tasks goes through `emitPackedOther`. -/

/-- Keep the complete decoder out of the packed loop. Only the fallback
    in that loop passes a boxed operation to the general emitter. -/
@[noinline] private def uncommonOp (lo hi : UInt64) : IrOpView := IrOpView.decodeSlot lo hi

@[inline] def boundOffsetTasks (tasks : EmitTasks) (id : UInt32) : UInt32 :=
  let i := targetIndex tasks.targets id.toNat
  if h : i < tasks.targetOffs.size then tasks.targetOffs[i] else 0

/-- `jumpTargetPc` in machine words, for a slot below 2^30. -/
@[inline] private def target32 (pc : UInt32) (off : Int16) : UInt32 :=
  let t := pc + 1 + off.toInt32.toUInt32
  if t < 0x80000000 then t else 0

private theorem target32_eq (pc : UInt32) (off : Int16) (h : pc.toNat < 2 ^ 30) :
    (target32 pc off).toNat = jumpTargetPc pc.toNat off := by
  have c := int32_toInt_cases off.toInt32
  rw [Int16.toInt_toInt32] at c
  have l := off.le_toInt
  have u := off.toInt_lt
  have b := off.toInt32.toUInt32.toNat_lt
  have s : (pc + 1 + off.toInt32.toUInt32).toNat = (pc.toNat + 1 + off.toInt32.toUInt32.toNat) % 2 ^ 32 := by
    rw [UInt32.toNat_add, UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega
  unfold target32 jumpTargetPc
  dsimp only
  split <;> rename_i t
  · rw [UInt32.lt_iff_toNat_lt, s, show (0x80000000 : UInt32).toNat = 2147483648 from rfl] at t
    rw [s]
    split at c <;> omega
  · rw [UInt32.lt_iff_toNat_lt, s, show (0x80000000 : UInt32).toNat = 2147483648 from rfl] at t
    rw [show (0 : UInt32).toNat = 0 from rfl]
    split at c <;> omega

@[noinline] private def emitPackedCond (b : CodeBuf) (cond : JmpCond) (id target : UInt32) : CodeBuf :=
  emitLocalBranch b (some (jmpCondToX64 cond)) id target

@[noinline] private def emitPackedJump (b : CodeBuf) (id target : UInt32) : CodeBuf :=
  emitLocalBranch b none id target

/-- The compare in front of a conditional branch. -/
@[noinline] private def emitPackedCmp (b : CodeBuf) (tag : UInt8) (lo hi : UInt64) : CodeBuf :=
  let cond := jmpCondOfU8 (IrOpView.byte1 lo)
  let dst := IrOpView.byte2 lo
  match tag with
  | 11 => emitX64Cmp64Imm b cond dst (Int32.ofUInt32 (IrOpView.word0 hi))
  | 12 => emitX64Cmp64Reg b cond dst (IrOpView.byte3 lo)
  | 13 => emitX64Cmp32Imm b cond dst (Int32.ofUInt32 (IrOpView.word0 hi))
  | _ => emitX64Cmp32Reg b cond dst (IrOpView.byte3 lo)

@[noinline] private def emitPackedFrameLoad (b : CodeBuf) (w : MemWidth) (dst : Reg) (disp : Int16) (x : UInt8) : CodeBuf :=
  if x == 0 then emitX64FastFrameLoad b w dst disp else emitMovqGprFromXmm b (hostRegOf dst) x

@[noinline] private def emitPackedFrameStore (b : CodeBuf) (w : MemWidth) (src : Reg) (disp : Int16) (x : UInt8) : CodeBuf :=
  let out := emitX64FastFrameStoreReg b w src disp
  if x == 0 then out else emitMovqXmmFromGpr out x (hostRegOf src)

@[noinline] private def emitPackedFrameImm (b : CodeBuf) (w : MemWidth) (disp : Int16) (imm : Int32) : CodeBuf :=
  emitX64FastFrameStoreImm b w disp imm

@[noinline] private def emitPackedWinLoad (b : CodeBuf) (s : UInt8) (w : MemWidth) (dst : Reg) (d : UInt16) : CodeBuf :=
  emitX64FastWinLoad b s w dst d

@[noinline] private def emitPackedWinStore (b : CodeBuf) (s : UInt8) (w : MemWidth) (src : Reg) (d : UInt16) : CodeBuf :=
  emitX64FastWinStoreReg b s w src d

@[noinline] private def emitPackedWinImm (b : CodeBuf) (s : UInt8) (w : MemWidth) (d : UInt16) (imm : Int32) : CodeBuf :=
  emitX64FastWinStoreImm b s w d imm

@[noinline] private def emitPackedLddw (b : CodeBuf) (dst : Reg) (v : UInt64) : CodeBuf := emitX64Lddw b dst v

/-- A nonempty callee whose first instruction rules out every memory wrapper.
    The check deliberately leaves both forms of immediate store to the full recognizer. -/
@[inline] private def plainCallee (lo : UInt64) : Bool :=
  match IrOpView.byte0 lo with
  | 0 | 9 | 23 => false
  | 2 => !(aluOpOfU8 (IrOpView.byte1 lo) == .mov && IrOpView.byte2 lo == 6 && IrOpView.byte3 lo == 1)
  | _ => true

private theorem plainCallee_spec (ir : PackedIrProg) (t : Nat) (h : plainCallee (Meter.loAt ir t) = true) :
    (ir.getSlot t == .empty) = false ∧ X64MemCall.shapeAt ir t = none := by
  let test : IrOpView → Bool
    | .empty | .stImm .. | .fastFrameStoreImm .. => false
    | .alu64Reg a d s => !(a == .mov && d == 6 && s == 1)
    | _ => true
  have eq : test (ir.getSlot t) = plainCallee (Meter.loAt ir t) := by
    rw [Meter.slot_words]
    unfold IrOpView.decodeSlot plainCallee
    generalize IrOpView.byte0 _ = tag
    split <;> first | rfl | (split <;> first | contradiction | rfl)
  rw [← eq] at h
  have a : ir.getSlot t ≠ .alu64Reg .mov 6 1 := by intro e; rw [e] at h; contradiction
  have b : ir.getSlot t ≠ .stImm .b4 10 (-4) 0 := by intro e; rw [e] at h; contradiction
  have c : ir.getSlot t ≠ .fastFrameStoreImm .b4 (-4) 0 := by intro e; rw [e] at h; contradiction
  constructor
  · cases e : ir.getSlot t <;> first | rfl | (rw [e] at h; contradiction)
  · simp [X64MemCall.shapeAt, a, b, c]

/-- Only the ordinary zero-refund direct call can skip scheduling. Test the packed callee
    before doing any wrapper analysis. A candidate in either funded table goes through
    the full recognizer, so an ordinary call never needs the boxed block start. -/
private def plainCall (ir : PackedIrProg) (targets : FixedTargets) (t : Nat) (pro : UInt32)
    (paid : Int) (cu : UInt64) : Bool :=
  t < ir.numSlots && pro != 0xFFFFFFFF && paid == (↑(cu.toNat + 1) : Int) &&
  plainCallee (Meter.loAt ir t) &&
  (targets.multi3.lookup t).isNone && (targets.div64.lookup t).isNone

private def emitPackedDirect (cb : CodeBuf) (pc pro : UInt32) : CodeBuf :=
  emitCallFixup (emitMov32ri cb rcx pc) pro

private theorem emitPackedDirect_eq (ir : PackedIrProg) (plan : MachPlan) (tasks : EmitTasks) (cb : CodeBuf)
    (pc t : UInt32) (paid : Int) (cu : UInt64) (w0 w1 slow : Bool) (memStart : Option Nat)
    (op : ir.getSlot pc.toNat = .callImm t)
    (ok : plainCall ir tasks.targets t.toNat (tasks.targets.directProFor t.toNat) paid cu = true) :
    emitX64Op ir plan ⟨tasks, cb⟩ pc.toNat (.callImm t) paid cu.toNat w0 w1 slow none memStart =
      ⟨tasks, emitPackedDirect cb pc (tasks.targets.directProFor t.toNat)⟩ := by
  simp only [plainCall, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨⟨lt, pro⟩, refund⟩, first⟩, multi⟩, wide⟩ := ok
  obtain ⟨live, shape⟩ := plainCallee_spec _ _ first
  have kind : X64MemCall.kindAt ir pc.toNat = none := by simp [X64MemCall.kindAt, op, shape]
  have mem : memStart.bind (fun start => X64MemCall.callAt ir start pc.toNat) = none := by
    cases memStart <;> simp [X64MemCall.callAt, kind]
  cases memStart <;>
    simp [emitX64Op, Nat.not_le_of_lt lt, live, pro, refund, mem, X64FundedMulti3.Native.site,
      X64FundedWide.site, multi, wide, emitPackedDirect, EmitState.withCb]

/-- Zero means absent. An unbounded successor preserves every start, including PC zero. -/
@[inline] private def packStart : Option Nat → Nat
  | none => 0
  | some pc => pc + 1

private def unpackStart : Nat → Option Nat
  | 0 => none
  | pc + 1 => some pc

private theorem unpack_packStart (s : Option Nat) : unpackStart (packStart s) = s := by
  cases s <;> rfl

/-- General fallback for operations that can schedule work or require the full decoder. -/
@[noinline] private def emitPackedOther (ir : PackedIrProg) (plan : MachPlan) (state : EmitState) (cb : CodeBuf)
    (pc : UInt32) (lo hi : UInt64) (paid : Int) (cu : UInt64) (w0 w1 slow : Bool) (memStart : Nat) : EmitState :=
  let op := uncommonOp lo hi
  let start := match op with | .callImm _ => unpackStart memStart | _ => none
  emitX64Op ir plan ⟨state.toEmitTasks, cb⟩ pc.toNat op paid cu.toNat w0 w1 slow none start

private theorem emitPackedOther_eq (ir : PackedIrProg) (plan : MachPlan) (state : EmitState) (cb : CodeBuf)
    (pc : UInt32) (lo hi : UInt64) (paid : Int) (cu : UInt64) (w0 w1 slow : Bool) (memStart : Nat) :
    emitPackedOther ir plan state cb pc lo hi paid cu w0 w1 slow memStart =
    emitX64Op ir plan ⟨state.toEmitTasks, cb⟩ pc.toNat (uncommonOp lo hi) paid cu.toNat w0 w1 slow none
      (unpackStart memStart) := by
  unfold emitPackedOther
  cases uncommonOp lo hi <;> rfl

private theorem rawStrideOf_range (lo : UInt64) : 1 ≤ rawStrideOf lo ∧ rawStrideOf lo ≤ 255 := by
  unfold rawStrideOf
  have := (IrOpView.byte2 lo).toNat_lt
  dsimp only
  repeat' split
  all_goals first | decide | (rename_i h; simp only [beq_iff_eq] at h; omega) | omega

/-- Read the upper word only in arms that consume it. Its own bounds check
    covers the entire slot, even when only the lower word is present. -/
@[inline] private def packedHi (ir : PackedIrProg) (pc : UInt32) : UInt64 :=
  FastByteSlab.baReadU64LE ir.slots (16 * pc.toNat + 8)

private theorem packedHi_eq (ir : PackedIrProg) (pc : UInt32) :
    packedHi ir pc = Meter.hiAt ir pc.toNat := by
  unfold packedHi Meter.hiAt
  split
  · rfl
  · unfold FastByteSlab.baReadU64LE
    rw [ite_eq_right (by omega : ¬ 16 * pc.toNat + 8 + 8 ≤ ir.slots.size)]

/- Keep the writable buffer separate from the state while stepping. The state carries
   a constant empty buffer in its place. This lets Lean reuse the incoming state at
   the end of the slice and at a fallback, without retaining a second reference to
   the live bytes or rebuilding the state at each ordinary instruction. -/
private def emitPackedLoop (ir : PackedIrProg) (plan : MachPlan) (endPc : UInt32) (bound : endPc.toNat < 2 ^ 30) (paid : Int)
    (w0 w1 slow : Bool) (xmm : X64Xmm.Plan) (memStart : Nat)
    (pc : UInt32) (cu : UInt64) (state : EmitState) (cb : CodeBuf) : EmitState :=
  if inside : pc < endPc then
    let tasks := state.toEmitTasks
    let lo := Meter.loAt ir pc.toNat
    let a := IrOpView.byte1 lo
    let dst := IrOpView.byte2 lo
    let src := IrOpView.byte3 lo
    let step (out : CodeBuf) :=
      emitPackedLoop ir plan endPc bound paid w0 w1 slow xmm memStart (pc + 1) (cu + 1) state out
    let other (_ : Unit) :=
      let next := pc + (rawStrideOf lo).toUInt32
      let units := cu + (rawMaxCuOf lo).toUInt64
      let ⟨ts, out⟩ := emitPackedOther ir plan state cb pc lo (packedHi ir pc) paid cu w0 w1 slow memStart
      emitPackedLoop ir plan endPc bound paid w0 w1 slow xmm memStart next units ⟨ts, default⟩ out
    match IrOpView.byte0 lo with
    | 1 =>
      if trapsOnDiv (aluOpOfU8 a) then other () else
        step (emitX64Alu64ImmToBuf ir.version cb (aluOpOfU8 a) dst (Int32.ofUInt32 (IrOpView.word0 (packedHi ir pc))) 0 0 w0 w1)
    | 2 =>
      if trapsOnDiv (aluOpOfU8 a) then other () else
        step (emitX64Alu64RegToBuf cb (aluOpOfU8 a) dst src 0 0 w0 w1)
    | 3 =>
      if trapsOnDiv (aluOpOfU8 a) then other () else
        step (emitX64Alu32ImmToBuf ir.version cb (aluOpOfU8 a) dst (Int32.ofUInt32 (IrOpView.word0 (packedHi ir pc))) 0 0 w0 w1)
    | 4 =>
      if trapsOnDiv (aluOpOfU8 a) then other () else
        step (emitX64Alu32RegToBuf ir.version cb (aluOpOfU8 a) dst src 0 0 w0 w1)
    | 5 => step (emitX64Endian cb (endianOfU8 a) dst)
    | 6 => emitPackedLoop ir plan endPc bound paid w0 w1 slow xmm memStart (pc + 2) (cu + 1) state (emitPackedLddw cb dst (packedHi ir pc))
    | 10 =>
      let id := resolveJumpTarget tasks.targets (target32 pc (Int16.ofUInt16 (IrOpView.half2 lo))).toNat
      step (emitPackedJump cb id (boundOffsetTasks tasks id))
    | 11 | 12 | 13 | 14 =>
      let id := resolveJumpTarget tasks.targets (target32 pc (Int16.ofUInt16 (IrOpView.half2 lo))).toNat
      let target := boundOffsetTasks tasks id
      step (emitPackedCond (emitPackedCmp cb (IrOpView.byte0 lo) lo (packedHi ir pc)) (jmpCondOfU8 a) id target)
    | 15 =>
      let t := IrOpView.word0 (packedHi ir pc)
      let pro := tasks.targets.directProFor t.toNat
      if plainCall ir tasks.targets t.toNat pro paid cu then
        step (emitPackedDirect cb pc pro)
      else other ()
    | 19 => emitPackedLoop ir plan endPc bound paid w0 w1 slow xmm memStart (pc + 1)
        (cu + if a == 0 then 1 else a.toUInt64) state cb
    | 21 =>
      if slow then other () else
      let w := memWidthOfU8 a
      let x := if w == .b8 then (X64Xmm.hint xmm pc.toNat).frame else 0
      step (emitPackedFrameLoad cb w dst (x64FrameDisp tasks.targets.frameBias (Int16.ofUInt16 (IrOpView.half2 lo))) x)
    | 22 =>
      if slow then other () else
      let w := memWidthOfU8 a
      let x := if w == .b8 then (X64Xmm.hint xmm pc.toNat).frame else 0
      step (emitPackedFrameStore cb w dst (x64FrameDisp tasks.targets.frameBias (Int16.ofUInt16 (IrOpView.half2 lo))) x)
    | 23 =>
      if slow then other () else
      step (emitPackedFrameImm cb (memWidthOfU8 a) (x64FrameDisp tasks.targets.frameBias (Int16.ofUInt16 (IrOpView.half2 lo)))
        (Int32.ofUInt32 (IrOpView.word0 (packedHi ir pc))))
    | 24 => step cb
    | 25 =>
      if slow then other () else
      step (emitPackedWinLoad cb (a &&& 1) (memWidthOfU8 (a >>> 1)) dst (IrOpView.half3 lo))
    | 26 =>
      if slow then other () else
      step (emitPackedWinStore cb (a &&& 1) (memWidthOfU8 (a >>> 1)) src (IrOpView.half3 lo))
    | 27 =>
      if slow then other () else
      step (emitPackedWinImm cb (a &&& 1) (memWidthOfU8 (a >>> 1)) (IrOpView.half3 lo) (Int32.ofUInt32 (IrOpView.word0 (packedHi ir pc))))
    | 29 =>
      let kind := MacroKind.ofU8 a
      if slow || kind == .pubkeyEqBranch then other () else
      let hi := packedHi ir pc
      let r01 := IrOpView.half2 lo
      let r23 := IrOpView.half3 lo
      let out := emitX64MacroStraightLineToBuf cb kind (src &&& 0x0F) (src >>> 4)
        r01.toUInt8 (r01 >>> 8).toUInt8 r23.toUInt8 (r23 >>> 8).toUInt8
        (IrOpView.word0 hi) (IrOpView.word1 hi) w0 w1
      emitPackedLoop ir plan endPc bound paid w0 w1 slow xmm memStart
        (pc + (rawStrideOf lo).toUInt32) (cu + (rawMaxCuOf lo).toUInt64) state out
    | _ => other ()
  else ⟨state.toEmitTasks, cb⟩
termination_by endPc.toNat - pc.toNat
decreasing_by
  all_goals
    have hp := UInt32.lt_iff_toNat_lt.mp inside
    have hs := rawStrideOf_range (Meter.loAt ir pc.toNat)
    simp only [UInt32.toNat_add, Nat.toUInt32, UInt32.toNat_ofNat', show (1 : UInt32).toNat = 1 from rfl,
      show (2 : UInt32).toNat = 2 from rfl]
    omega

/-- With enough fuel the reference loop always leaves through the end of the slice. -/
private theorem emitPackedLoop_eq (ir : PackedIrProg) (plan : MachPlan) (endPc : UInt32) (bound : endPc.toNat < 2 ^ 30) (paid : Int)
    (w0 w1 slow : Bool) (xmm : X64Xmm.Plan) (memStart : Nat)
    (fuel : Nat) (pc : UInt32) (cu : UInt64) (tasks : EmitTasks) (cb : CodeBuf)
    (enough : endPc.toNat < fuel + pc.toNat) (units : cu.toNat + 256 * (endPc.toNat - pc.toNat) < 2 ^ 64) :
    emitX64SliceBody.go ir plan endPc.toNat paid w0 w1 slow xmm (unpackStart memStart) pc.toNat cu.toNat fuel tasks cb =
    emitPackedLoop ir plan endPc bound paid w0 w1 slow xmm memStart pc cu ⟨tasks, default⟩ cb := by
  induction fuel generalizing pc cu tasks cb with
  | zero =>
    rw [emitX64SliceBody.go, emitPackedLoop, dite_eq_right]
    rw [UInt32.lt_iff_toNat_lt]; omega
  | succ k ih =>
    rw [emitX64SliceBody.go, emitPackedLoop]
    by_cases inside : pc < endPc
    case neg =>
      rw [dite_eq_right inside, ite_eq_left]
      rw [UInt32.lt_iff_toNat_lt] at inside; omega
    have hp := UInt32.lt_iff_toNat_lt.mp inside
    rw [dite_eq_left inside, ite_eq_right (by omega)]
    have hop : ir.getSlot pc.toNat = IrOpView.decodeSlot (Meter.loAt ir pc.toNat) (Meter.hiAt ir pc.toNat) := Meter.slot_words ir pc.toNat
    have next : ∀ ts out, emitX64SliceBody.go ir plan endPc.toNat paid w0 w1 slow xmm (unpackStart memStart)
        (pc.toNat + opSlotAdvance (ir.getSlot pc.toNat)) (cu.toNat + opCuMax (ir.getSlot pc.toNat)) k ts out =
        emitPackedLoop ir plan endPc bound paid w0 w1 slow xmm memStart
          (pc + (opSlotAdvance (ir.getSlot pc.toNat)).toUInt32) (cu + (opCuMax (ir.getSlot pc.toNat)).toUInt64) ⟨ts, default⟩ out := by
      intro ts out
      have adv : opSlotAdvance (ir.getSlot pc.toNat) = rawStrideOf (Meter.loAt ir pc.toNat) := by
        rw [rawStrideOf_decodeSlot _ (Meter.hiAt ir pc.toNat), ← hop]
        cases ir.getSlot pc.toNat <;> rfl
      have hs := rawStrideOf_range (Meter.loAt ir pc.toNat)
      have hc : opCuMax (ir.getSlot pc.toNat) ≤ 255 := maxCu_le_255 _
      have e1 : (pc + (opSlotAdvance (ir.getSlot pc.toNat)).toUInt32).toNat = pc.toNat + opSlotAdvance (ir.getSlot pc.toNat) := by
        simp only [UInt32.toNat_add, Nat.toUInt32, UInt32.toNat_ofNat']
        omega
      have e2 : (cu + (opCuMax (ir.getSlot pc.toNat)).toUInt64).toNat = cu.toNat + opCuMax (ir.getSlot pc.toNat) := by
        simp only [UInt64.toNat_add, Nat.toUInt64, UInt64.toNat_ofNat']
        omega
      rw [← e1, ← e2]
      apply ih
      · rw [e1]; omega
      · rw [e1, e2]; omega
    have stride : rawStrideOf (Meter.loAt ir pc.toNat) = opSlotAdvance (ir.getSlot pc.toNat) := by
      rw [rawStrideOf_decodeSlot _ (Meter.hiAt ir pc.toNat), ← hop]
      cases ir.getSlot pc.toNat <;> rfl
    have units' : rawMaxCuOf (Meter.loAt ir pc.toNat) = opCuMax (ir.getSlot pc.toNat) := by
      rw [rawMaxCuOf_decodeSlot _ (Meter.hiAt ir pc.toNat), ← hop]; rfl
    have jump : ∀ off, (target32 pc off).toNat = jumpTargetPc pc.toNat off := fun off => target32_eq pc off (by omega)
    have nop : ∀ a : UInt8, (if (a == 0) = true then 1 else a.toUInt64) = (if (a == 0) = true then 1 else a.toNat).toUInt64 := by
      intro a
      split
      · rfl
      · simp [Nat.toUInt64]
    simp only [packedHi_eq, next, stride, units', jump, nop, emitPackedOther_eq, uncommonOp]
    rw [← hop]
    generalize emitPackedLoop ir plan endPc bound paid w0 w1 slow xmm memStart = rec
    rw [hop]
    clear next stride units' jump nop ih
    generalize Meter.loAt ir pc.toNat = lo at hop ⊢
    generalize Meter.hiAt ir pc.toNat = hi at hop ⊢
    generalize decoded : IrOpView.decodeSlot lo hi = op at hop ⊢
    unfold IrOpView.decodeSlot at decoded
    generalize ht : IrOpView.byte0 lo = t at *
    split at decoded <;> subst decoded
    all_goals first | rfl | skip
    all_goals first | (cases slow <;> rfl) | skip
    all_goals first
      | (cases memWidthOfU8 (IrOpView.byte1 lo) <;> cases slow <;>
          first | rfl | exact (apply_ite (rec (pc + 1) (cu + 1) ⟨tasks, default⟩) _ _ _).symm)
      | skip
    all_goals first | (symm; split <;> first | rfl | contradiction) | skip
    · by_cases h : plainCall ir tasks.targets (IrOpView.word0 hi).toNat
          (tasks.targets.directProFor (IrOpView.word0 hi).toNat) paid cu = true
      · rw [emitPackedDirect_eq ir plan tasks cb pc _ paid cu w0 w1 slow (unpackStart memStart) hop h]
        simp only [h, ↓reduceIte]
        rfl
      · simp only [h, ↓reduceIte]
        rfl
    · symm
      split <;> first | rfl | contradiction | skip
      cases slow
      · by_cases h : (MacroKind.ofU8 (IrOpView.byte1 lo) == .pubkeyEqBranch) = true
        · simp only [h, Bool.false_or, ↓reduceIte]
        · simp only [h, emitX64Op, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          rfl
      · rfl

/-- A program has far fewer than 2^30 slots. Other bounds only occur in the statement. -/
private def emitPackedSlice (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (startPc endPc : Nat) (paid : Int) (cuStart : Nat)
    (w0 w1 slow : Bool) (xmm : X64Xmm.Plan) (memStart : Nat) : EmitState :=
  if h : endPc.toUInt32.toNat < 2 ^ 30 ∧ endPc < 2 ^ 32 ∧ startPc < 2 ^ 32 ∧ cuStart < 2 ^ 32 then
    emitPackedLoop ir plan endPc.toUInt32 h.1 paid w0 w1 slow xmm memStart startPc.toUInt32 cuStart.toUInt64 ⟨st.toEmitTasks, default⟩ st.cb
  else emitX64SliceBody.go ir plan endPc paid w0 w1 slow xmm (unpackStart memStart) startPc cuStart (endPc - startPc + 1) st.toEmitTasks st.cb

/-- Inline only the option conversion at the slice boundary. -/
@[inline] private def emitPackedBody (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (startPc endPc : Nat) (paid : Int) (cuStart : Nat)
    (w0 w1 slow : Bool) (xmm : X64Xmm.Plan) (memStart : Option Nat) : EmitState :=
  emitPackedSlice ir plan st startPc endPc paid cuStart w0 w1 slow xmm (packStart memStart)

@[csimp] theorem emitX64SliceBody_eq_packed : @emitX64SliceBody = @emitPackedBody := by
  funext ir plan st s e paid cu w0 w1 slow xmm memStart
  unfold emitX64SliceBody emitPackedBody emitPackedSlice
  split
  · rename_i h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have es : s.toUInt32.toNat = s := by simp only [Nat.toUInt32, UInt32.toNat_ofNat']; omega
    have ee : e.toUInt32.toNat = e := by simp only [Nat.toUInt32, UInt32.toNat_ofNat']; omega
    have ec : cu.toUInt64.toNat = cu := by simp only [Nat.toUInt64, UInt64.toNat_ofNat']; omega
    have := emitPackedLoop_eq ir plan e.toUInt32 h1 paid w0 w1 slow xmm (packStart memStart) (e - s + 1) s.toUInt32 cu.toUInt64
      st.toEmitTasks st.cb (by omega) (by omega)
    rw [es, ee, ec, unpack_packStart] at this
    exact this
  · rw [unpack_packStart]

#trjitt_verify_axioms emitX64SliceBody_eq_packed

/-- Keep the virtual address in the window register until a successful
    translation. The probe returns ZF set on failure, preserving its sibling. -/
def emitProbeSite (st : EmitState) (g : WindowGuardPlan) (spill : Bool)
    (deopt : UInt32) : EmitState :=
  let (st, tid) := st.stubFor (.window g.winSlot g.writable g.span)
  st.withCb fun b =>
    let w := winHostReg g.winSlot
    let b := emitX64WinStart b w g.baseReg g.minOff
    let b := emitCallFixup b tid
    let b := emitJccFixup b .e deopt
    if spill then
      emitMovqXmmFromGpr b (winSpillXmm g.winSlot) w
    else b

/-- Shared table path for window and single-access probes. After checking the tag,
    compare the exclusive end against the row length once. The zero-extended offset
    and the span are both at most 32 bits, so their 64-bit sum cannot wrap. On a
    miss the original address is still in `w` and the sibling is still saved. -/
@[inline] abbrev emitProbeHit (b : CodeBuf) (w other : X64Reg) (tbl : Int32)
    (span miss : UInt32) : CodeBuf :=
  let b := emitPush64 b other
  let b := emitMov64rr b other w
  let b := emitShift64imm b .shr other 32
  let b := emitAlu32ri32 b .cmp other 4
  let b := emitJccRelaxFixup b .a miss
  let b := emitMov32rr b rax w
  let b := emitShift32imm b .shl other 4
  let b := emitX64AddSpanChunks b (if span == 1 then [] else x64SpanSubChunks span)
  let b := emitAdd64rm b other rsp (frameOffEntryRsp + 16)
  let b := emitCmp64rm b rax other (tbl + 8)
  let b := emitJccRelaxFixup b (if span == 1 then .ae else .a) miss
  let b := emitAdd64rm b w other tbl
  let b := emitPop64 b other
  emitRet b

/-- Share both halves of a window check. The saved sibling is scratch for
    the table entry pointer. It is restored on every path. A window outside the
    flat regions, which every account is, is tried against the guessed region entry
    (`emitGuessTry`) before the resolver, which checks wrap, access rights, zero
    count and pending COW. -/
def emitProbe (st : EmitState) (slot : UInt8) (write : Bool) (span : UInt32) : EmitState :=
  let (st, miss) := st.allocTarget
  let w := winHostReg slot
  let other := if slot == 0 then x64Win1 else x64Win0
  let tbl := if write then frameOffWrWinTbl else frameOffRoWinTbl
  let resolver := if write then st.targets.winExtStore else st.targets.winExtLoad
  let st := st.withCb fun b => emitProbeHit b w other tbl span miss
  (st.markTargetHere miss).withCb fun b =>
    let b := emitGuessTry b write span w other
    let b := emitMov64rr b rax w
    let b := emitMov32ri b rcx span
    let b := emitCallFixup b resolver
    let b := emitPop64 b other
    let b := emitMov64rr b w rax
    emitRet (emitTest64rr b rax rax)

/-- The head of a block. `r15 < 0` says that the guest cannot pay what was taken; where it might still meet a fault first, a second look out of
    line decides, and goes back into the block if the guest is not surely out of units. -/
def Meter.emit (st : EmitState) (m : Meter.At) : EmitState :=
  let st := if m.charge == 0 then st else st.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofInt m.charge)
  if !m.test then st else
  let st := if m.charge == 0 then st.withCb fun b => emitTest64rr b x64Cu x64Cu else st
  if m.paid ≤ m.sure then st.withTargets fun b t => emitJccRelaxFixup b .l t.oocPureShared else
  let (st, look) := st.allocTarget
  let (st, back) := st.allocTarget
  let st := (st.withCb fun b => emitJccRelaxFixup b .l look).markTargetHere back
  st.pushColdDeopt { targetId := look, blockEndPc := 0, paid := 0, startPc := 0, endPc := 0, cuConsumedBefore := 0, rejoinTgt := back,
                     look := some (Int32.ofInt (m.sure - m.paid)) }

/-- Successful loads branch before the child's head. Replay rejoins
    immediately after this sequence at the original branch. -/
def emitCoveredEdge (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (pc : Nat) (route : Option (UInt32 × Meter.At)) : EmitState :=
  match route with
  | none => st
  | some (body, m) =>
    let st := emitX64Op ir plan st pc (ir.getSlot pc) 1 0 false false false
    (Meter.emit st m).withCb fun b => emitJmpRelaxFixup b body

/-- A singleton owns both scratch registers. EDX carries the address
    (full RDX), ECX the packed fault PC and CU refund, `low` too large. On a miss the
    return address itself occupies the saved qword expected by translate.
    An address outside the flat regions is first tried against the guessed
    region entry (`emitGuessTry`), which returns by itself.
    Refund before COW and re-debit only on successful continuation. -/
def emitSingleton (st : EmitState) (write : Bool) (span : UInt32) (epilogue : UInt32) (low : UInt32) : EmitState :=
  let (st, miss) := st.allocTarget
  let (st, fault) := st.allocTarget
  let tbl := if write then frameOffWrWinTbl else frameOffRoWinTbl
  let helper := if write then st.targets.translateStore else st.targets.translateLoad
  let st := st.withCb fun b => emitProbeHit b rdx rcx tbl span miss
  let st := (st.markTargetHere miss).withCb fun b =>
    let b := emitGuessTry b write span rdx rcx
    let b := emitPop64 b rcx
    let b := emitMovqXmmFromGpr b 6 rcx
    let b := emitShift32imm b .shr rcx 22
    let b := emitAlu64rr b .add x64Cu rcx
    let b := if low == 0 then b else emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 low)
    let b := emitMov64rr b rax rdx
    let b := emitMov32ri b rcx span
    let b := emitCallFixup b helper
    let b := emitMovqGprFromXmm b rcx 6
    let b := emitJccRelaxFixup (emitTest64rr b rax rax) .e fault
    let b := emitMov64rr b rdx rax
    let b := emitShift32imm b .shr rcx 22
    let b := emitAlu64rr b .sub x64Cu rcx
    emitRet (if low == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 low))
  (st.markTargetHere fault).withCb fun b =>
    let b := emitAlu64ri32 b .add rsp 8
    let b := emitMov64rm b rax rsp frameOffCtx
    let b := emitMov64mr b rax ctxOffFaultVaddr rdx
    let b := emitMov32mi b rax ctxOffFaultLen span
    let b := emitMov32mi b rax ctxOffFaultKind (if write then 2 else 1)
    let b := emitAlu32ri32 b .and rcx 0x3fffff
    emitJmpFixup (emitMov32ri b rax ExitCode.accessViolation.toUInt32) epilogue

def restoreWindow (st : EmitState) (g : WindowGuardPlan) (u : X64Xmm.Use)
    (spill : Bool) (miss : UInt32) : EmitState :=
  st.withCb fun b =>
    let w := winHostReg g.winSlot
    let b := emitMovqGprFromXmm b w u.xmm
    let b := emitJccRelaxFixup (emitTest64rr b w w) .e miss
    let b := if u.delta == 0 then b else emitLea64Disp b w w u.delta
    if spill then emitMovqXmmFromGpr b (winSpillXmm g.winSlot) w else b

def saveWindows (st : EmitState) (h : X64Xmm.Hint) : EmitState :=
  if h.save0 == 0 && h.save1 == 0 then st else
  st.withCb fun b =>
    let b := if h.save0 != 0 then emitMovqXmmFromGpr b h.save0 x64Win0 else b
    if h.save1 != 0 then emitMovqXmmFromGpr b h.save1 x64Win1 else b

def clearWindows (st : EmitState) (mask : UInt16) : EmitState :=
  if mask == 0 then st else
  st.withCb fun b => Id.run do
    let mut b := emitAlu32rr b .xor rax rax
    for i in [7:13] do
      if mask &&& (1 <<< i.toUInt16) != 0 then b := emitMovqXmmFromGpr b i.toUInt8 rax
    return b

def repairReplay (st : EmitState) (h : X64Xmm.Hint) : EmitState :=
  let bias := st.targets.frameBias
  h.repair.foldl (fun s f => s.withCb fun b =>
    let disp := Int32.ofInt (x64FrameDisp bias f.off).toInt
    emitMovqXmmFromGpr (emitMov64rm b rax rbp disp) f.xmm rax) (clearWindows st h.invalidate)

section

/-- Finish binding the label before unpacking the state for the next update. This
    keeps both records available for reuse on guarded paths. -/
@[noinline] private def markSliceTarget (st : EmitState) (id : UInt32) : EmitState :=
  st.markTargetHere id

@[local csimp] private theorem markSliceTarget_eq : EmitState.markTargetHere = markSliceTarget := rfl

#trjitt_verify_axioms markSliceTarget_eq

/-- Constant lookup keys for the four widths of a singleton memory operation.
    Keep the pairs closed so Lean shares them across slices. -/
private def singleton1 : SharedStub × SharedStub := (.singleton false 1, .singleton true 1)
private def singleton2 : SharedStub × SharedStub := (.singleton false 2, .singleton true 2)
private def singleton4 : SharedStub × SharedStub := (.singleton false 4, .singleton true 4)
private def singleton8 : SharedStub × SharedStub := (.singleton false 8, .singleton true 8)

private def singletonKey (write : Bool) (span : UInt32) : SharedStub :=
  let pick (p : SharedStub × SharedStub) := if write then p.2 else p.1
  match span with
  | 1 => pick singleton1
  | 2 => pick singleton2
  | 4 => pick singleton4
  | 8 => pick singleton8
  | _ => .singleton write span

/-- A hit can return the target directly. Zero is also a valid target,
    so use the full lookup for both a zero binding and an absent key. -/
@[inline] private def stubHit (st : EmitState) (key : SharedStub) : EmitState × UInt32 :=
  let tid := st.sharedStubs.getD key 0
  if tid == 0 then st.stubFor key else (st, tid)

private theorem stubHit_eq (st : EmitState) (key : SharedStub) :
    st.stubFor key = stubHit st key := by
  unfold stubHit
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases h : st.sharedStubs[key]? with
  | none => rfl
  | some tid =>
    dsimp only [Option.getD]
    split
    · rfl
    · simp only [EmitState.stubFor, h]

#trjitt_verify_axioms stubHit_eq

@[inline] private def sliceStubFor (st : EmitState) (key : SharedStub) : EmitState × UInt32 :=
  let key := match key with
    | .singleton write span => singletonKey write span
    | _ => key
  stubHit st key

@[local csimp] private theorem sliceStubFor_eq : EmitState.stubFor = sliceStubFor := by
  funext st key
  unfold sliceStubFor
  rw [← stubHit_eq]
  cases key <;> try rfl
  rename_i write span
  change st.stubFor (.singleton write span) = st.stubFor (singletonKey write span)
  congr 1
  unfold singletonKey
  dsimp only
  split <;> cases write <;> rfl

#trjitt_verify_axioms sliceStubFor_eq

/-- Emit one `MachSlice` (with 1-branch `WindowGuardPlan` header when `guarded1` / `guarded2`,
    scheduling an out-of-line `ColdDeoptTask` on guard miss so the hot path stays straight-line!). -/
def emitX64Slice (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (blk : MachBlock) (sl : MachSlice) (paid : Int) (body : Option UInt32 := none)
    (route : Option (UInt32 × Meter.At) := none) (xmm : X64Xmm.Plan := #[]) : EmitState :=
  let sPc := sl.startPc.toNat
  let ePc := sl.endPc.toNat
  let cuBef := sl.cuConsumedBefore.toNat
  let h := X64Xmm.hint xmm sPc
  match sl.kind with
  | .plain =>
    emitX64SliceBody ir plan st sPc ePc paid cuBef false false false xmm (some blk.startPc.toNat)
  | .guarded1 g0 =>
    let single := route.isNone && body.isNone && h.repair.isEmpty && X64Xmm.singletonHead ir sPc ePc
    let refund := paid - (cuBef + 1)
    if h.first.xmm == 0 && route.isNone && body.isNone && (single || sPc+1 == ePc) &&
        X64Xmm.singletonHeadFits ir blk sl g0 then
      let (st, tid) := st.stubFor (.singleton g0.writable g0.span)
      let st := st.withCb fun b =>
        let fits := decide (-256 ≤ refund) && decide (refund < 768)
        let b := if fits then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt refund)
        let b := emitX64WinStart b rdx g0.baseReg g0.minOff
        let b := emitCallFixup (emitMov32ri b rcx (packColdArgs sl.startPc ((if fits then refund else 0) + 256).toNat.toUInt32)) tid
        if fits then b else emitAlu64ri32 b .sub x64Cu (Int32.ofInt refund)
      emitX64SliceBody ir plan (saveWindows st h) sPc ePc paid cuBef false false false xmm (some blk.startPc.toNat)
    else
    let stop := if single then sPc + 1 else ePc
    let (sc0, sc1) := sliceClobbersWinRegs ir sPc stop
    let needSpill0 := (!single && g0.clobbersHostReg) || (if g0.winSlot == 0 then sc0 else sc1)
    let w0Spill := if g0.winSlot == 0 then needSpill0 else false
    let w1Spill := if g0.winSlot == 1 then needSpill0 else false
    let (st, deoptTgt) := st.allocTarget
    let (st, rejoinTgt) := st.allocTarget
    let st := if h.first.xmm == 0 then emitProbeSite st g0 needSpill0 deoptTgt
      else restoreWindow st g0 h.first needSpill0 deoptTgt
    let st := saveWindows st h
    let st := match body with | some id => st.markTargetHere id | none => st
    let st := emitX64SliceBody ir plan st sPc stop paid cuBef w0Spill w1Spill false xmm
    let st := emitCoveredEdge ir plan st ePc route
    let st := st.markTargetHere rejoinTgt
    let st := st.pushColdDeopt {
      targetId := deoptTgt, blockEndPc := blk.endPc, paid := paid,
      startPc := sl.startPc, endPc := stop.toUInt32, cuConsumedBefore := sl.cuConsumedBefore,
      rejoinTgt := rejoinTgt
    }
    if single then emitX64SliceBody ir plan st stop ePc paid (cuBef+1) false false false xmm (some blk.startPc.toNat)
    else st
  | .guarded2 g0 g1 =>
    let (sc0, sc1) := sliceClobbersWinRegs ir sPc ePc
    let needSpill0 := g0.clobbersHostReg || (if g0.winSlot == 0 then sc0 else sc1)
    let needSpill1 := g1.clobbersHostReg || (if g1.winSlot == 0 then sc0 else sc1)
    let w0Spill := (g0.winSlot == 0 && needSpill0) || (g1.winSlot == 0 && needSpill1)
    let w1Spill := (g0.winSlot == 1 && needSpill0) || (g1.winSlot == 1 && needSpill1)
    let (st, deoptTgt) := st.allocTarget
    let (st, rejoinTgt) := st.allocTarget
    let st := if h.first.xmm == 0 then emitProbeSite st g0 needSpill0 deoptTgt
      else restoreWindow st g0 h.first needSpill0 deoptTgt
    let st := if h.second.xmm == 0 then emitProbeSite st g1 needSpill1 deoptTgt
      else restoreWindow st g1 h.second needSpill1 deoptTgt
    let st := saveWindows st h
    let st := match body with | some id => st.markTargetHere id | none => st
    let st := emitX64SliceBody ir plan st sPc ePc paid cuBef w0Spill w1Spill false xmm
    let st := emitCoveredEdge ir plan st ePc route
    let st := st.markTargetHere rejoinTgt
    st.pushColdDeopt {
      targetId := deoptTgt, blockEndPc := blk.endPc, paid := paid,
      startPc := sl.startPc, endPc := sl.endPc, cuConsumedBefore := sl.cuConsumedBefore,
      rejoinTgt := rejoinTgt
    }

end

/-- Check if the last op in `blk` is an unconditional control transfer (`ja`/`exit`). -/
def blockEndsUnconditional (ir : PackedIrProg) (blk : MachBlock) : Bool :=
  let sPc := blk.startPc.toNat
  let ePc := blk.endPc.toNat
  let rec go (pc lastPc fuel : Nat) : Nat :=
    match fuel with
    | 0 => lastPc
    | fuel' + 1 =>
      if pc ≥ ePc then lastPc
      else
        let op := ir.getSlot pc
        go (pc + opSlotAdvance op) pc fuel'
  let last := go sPc sPc (ePc - sPc + 1)
  match ir.getSlot last with
  | .ja _ | .exit => true
  | _ => false

def emitOrdinaryBlock (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (blk : MachBlock) (m : Meter.At) (kind : SliceKind)
    (body : Option UInt32) (route : Option (UInt32 × Meter.At)) (xmm : X64Xmm.Plan) : EmitState :=
  let startPc := blk.startPc.toNat
  let st := Meter.emit st m
  -- Emit all slices of `blk` (or direct body if `blk.slices` is empty).
  let st :=
    if blk.slices.isEmpty then
      emitX64SliceBody ir plan st startPc blk.endPc.toNat m.paid 0 false false false xmm (some startPc)
    else
      blk.slices.foldl (fun acc sl =>
        if sl.startPc == blk.startPc then emitX64Slice ir plan acc blk { sl with kind } m.paid body route xmm
        else emitX64Slice ir plan acc blk sl m.paid (xmm := xmm)) st
  st

/-- The first kind normally comes from the slice itself. Borrow the original
    slice in that case. Window edges can select a genuinely different kind. -/
@[inline] private def selectSlice (sl : MachSlice) (kind : SliceKind) : MachSlice :=
  letI : Decidable (sl.kind = kind) := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl)
    sl.kind kind (fun _ => decEq sl.kind kind)
  if sl.kind = kind then sl else { sl with kind }

private theorem selectSlice_eq (sl : MachSlice) (kind : SliceKind) :
    selectSlice sl kind = { sl with kind } := by
  unfold selectSlice
  split
  · subst kind; rfl
  · rfl

private def emitOrdinaryFast (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (blk : MachBlock) (m : Meter.At) (kind : SliceKind)
    (body : Option UInt32) (route : Option (UInt32 × Meter.At)) (xmm : X64Xmm.Plan) : EmitState :=
  let st := Meter.emit st m
  let paid := m.paid
  if blk.slices.isEmpty then
    emitX64SliceBody ir plan st blk.startPc.toNat blk.endPc.toNat paid 0 false false false xmm (some blk.startPc.toNat)
  else
    blk.slices.foldl (fun acc sl =>
      if sl.startPc == blk.startPc then emitX64Slice ir plan acc blk (selectSlice sl kind) paid body route xmm
      else emitX64Slice ir plan acc blk sl paid none none xmm) st

@[csimp] private theorem emitOrdinaryBlock_eq_fast : emitOrdinaryBlock = emitOrdinaryFast := by
  funext ir plan st blk m kind body route xmm
  simp only [emitOrdinaryBlock, emitOrdinaryFast, selectSlice_eq]

#trjitt_verify_axioms emitOrdinaryBlock_eq_fast

/-- The taken edge of a plain conditional. A fused branch consumes the second
    slot for the jump. A pubkey macro has independent edge refunds. -/
def condTarget (pc : Nat) : IrOpView → Option Nat
  | .jcc64Imm _ _ off _ | .jcc32Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Reg _ _ _ off =>
    some (jumpTargetPc pc off)
  | .fusedCmpBranch _ _ _ _ _ _ off _ _ => some (jumpTargetPc (pc + 1) off)
  | _ => none

/-- The layout driver already suppresses `next?` before a direct prologue.
    Only fall through to an ordinary public label. A window route or an incoming
    clear has different semantics at the private and public entries. -/
def invertAt (ir : PackedIrProg) (blk : MachBlock) (next? : Option Nat)
    (kind : SliceKind) (route : Option (UInt32 × Meter.At)) (xmm : X64Xmm.Plan) : Option Nat :=
  let e := blk.endPc.toNat
  match next? with
  | none => none
  | some next =>
    if next != e && route.isNone && (X64Xmm.hint xmm next).incoming == 0 then
      let start? := match blk.slices.back? with
        | none => some blk.startPc.toNat
        | some sl =>
          match (if sl.startPc == blk.startPc then kind else sl.kind) with
          | .plain => if sl.endPc == blk.endPc then some sl.startPc.toNat else none
          | _ => none
      match start? with
      | none => none
      | some s =>
        let q := blockEndsUnconditional.go ir e s s (e - s + 1)
        let op := ir.getSlot q
        if q < e && q + opSlotAdvance op == e && condTarget q op == some next then some q else none
    else none

/-- Stop the final plain slice in front of its conditional. Retain the enclosing
    block end for earlier deopt descriptors and the full debit for the meter. -/
def beforeCond (blk : MachBlock) (pc : Nat) : MachBlock :=
  if blk.slices.isEmpty then { blk with endPc := pc.toUInt32 }
  else { blk with slices := blk.slices.modify (blk.slices.size - 1) fun sl => { sl with endPc := pc.toUInt32 } }

/-- Branch to the lexical successor on the complement. The taken edge now
    continues at the end of the instruction, even after relaxation. -/
def emitInverted (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (pc endPc : Nat) (paid : Int) (cu : Nat) : EmitState :=
  emitX64Op ir plan st pc (ir.getSlot pc) paid cu false false false
    (some (resolveJumpTarget st.targets endPc, true))

/-- Emit one hot `MachBlock`: its label, what the meter's plan has for its head, its slices. -/
def emitX64Block (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (blkIdx : Nat)
    (blk : MachBlock) (nextBlockStartPc? : Option Nat) (m : Meter.At)
    (kind : SliceKind) (body : Option UInt32) (route : Option (UInt32 × Meter.At))
    (xmm : X64Xmm.Plan := #[]) (proId? : Option UInt32 := none)
    (invertNext : Bool := false) : EmitState :=
  let startPc := blk.startPc.toNat
  let incoming := (X64Xmm.hint xmm startPc).incoming
  -- Only physical fallthrough skips invalidation. The PC table, direct
  -- branches, lazy entries and cold dispatch all target the public label.
  let (st, direct) := if incoming == 0 then (st, none) else
    let (s, id) := st.allocTarget
    (s.withCb (fun b => emitJmpRelaxFixup b id), some id)
  let st := match proId? with
    | some pid =>
      -- Read in front of the write: a function that holds `st` would make `markTargetHere` copy the whole target table.
      let depthFault := st.targets.directDepthFault
      let held := FrameSaves.count (FrameSaves.codeAt st.targets.frameCodes startPc)
      (st.markTargetHere pid).withCb fun b =>
        emitX64CalleePrologue held ir.version plan.cfg depthFault b
    | none => st
  let st := st.markTargetHere blk.startPc
  let st := st.withCb fun b => b.markPc startPc
  let st := match direct with
    | some id => (clearWindows st incoming).markTargetHere id
    | none => st
  match (match invertNext with | true => invertAt ir blk nextBlockStartPc? kind route xmm | false => none) with
  | some pc =>
    let st := emitOrdinaryBlock ir plan st (beforeCond blk pc) m kind body route xmm
    emitInverted ir plan st pc blk.endPc.toNat m.paid (blk.blockMaxCu.toNat - opCuMax (ir.getSlot pc))
  | none =>
    let st := emitOrdinaryBlock ir plan st blk m kind body route xmm
    -- Fallthrough handling: if next block in layout isn't `blk.endPc` and block didn't end with `ja`/`exit`, emit `JMP`.
    let endPc := blk.endPc.toNat
    if nextBlockStartPc? == some endPc || blockEndsUnconditional ir blk then st
    else
      let tgtId := resolveJumpTarget st.targets endPc
      let target := boundOffset st tgtId
      st.withCb fun b => emitLocalBranch b none tgtId target

/-- Decode raw 8-byte sBPF instruction at slot `pc` from `ir.rawText` for mid-block `callx`. -/
def decodeRawSlot (ir : PackedIrProg) (pc : Nat) : IrOpView :=
  if 8 * pc + 8 ≤ ir.rawText.size then
    match decodeAt ir.version ir.rawText pc with
    | .ok insn => IrOpView.ofInsn insn
    | .error _ => ir.getSlot pc
  else ir.getSlot pc

/-! ## 6. Pass 1: Full-Program `compileX64CodeBuf` -/

/-- Preserve virtual label IDs without replicating the full PC, helper
and OOC table per worker. Offset zero means unbound, so reserve one byte
before the first leader. The merged queues feed one program-wide pool. -/
private def privateHot (startPcOf : Nat → Nat) (targets : FixedTargets) (fixed : Nat)
    (r : ParallelEmit.Span) : EmitState := Id.run do
  let mut firstPC := targets.numSlots
  let mut lastPC := 0
  for i in [r.lo:r.hi] do
    let pc := startPcOf i
    firstPC := min firstPC pc
    lastPC := max lastPC (pc + 1)
  let width := lastPC - firstPC
  let count := r.hi - r.lo
  return { targets := { targets with firstPC, lastPC, skip := fixed - width }
           targetOffs := Array.replicate width 0
           cb := (CodeBuf.emptyWithCapacity (count * 120 + 1) count (count * 5)).emitU8 0
           faultDescs := #[], faultStubs := #[], exitStubs := #[], coldDeopts := #[] }

/-- A short backward jump can pin earlier relaxation sites. Only the
leading 128 bytes can see a previous chunk. Inspect the original fixups
before rebasing and keep the serial layout if a short edge crosses a cut. -/
private def crossesCut (prev cur : EmitState) : Bool := Id.run do
  let n := prev.cb.bytes.size
  if n ≤ 128 then return true
  for i in [:cur.cb.fixupData.size] do
    let (p,id,_) := cur.cb.fixupData.read i
    if p > 130 then break
    if id.toNat < prev.targets.numSlots then
      let off := boundOffset prev id
      if off != 0 && n + p.toNat ≤ off.toNat + 129 then return true
  return false

private def independent : List (ParallelEmit.Span × EmitState) → Bool
  | a :: b :: cs => !crossesCut a.2 b.2 && independent (b :: cs)
  | _ => true

private def relocateFixupsLoop (src : FixupSlab) (base fixed : UInt32) (ids : Array UInt32) :
    Nat → Nat → FixupSlab → FixupSlab
  | 0, _, out => out
  | rem + 1, i, out =>
    let (pos, id, k) := src.read i
    let newId := if id < fixed then id else ids[(id - fixed).toNat]!
    relocateFixupsLoop src base fixed ids rem (i + 1) (CodeBuf.pushFixup out (pos + base) newId k)

private def linkBlockOffsLoop (startPcOf : Nat → Nat) (proIdOf : Nat → Option UInt32)
    (proLen : Nat → UInt32) (srcOffs : Array UInt32) (firstPC : Nat) (shift : UInt32) :
    Nat → Nat → Array UInt32 → Array UInt32 → Array UInt32 × Array UInt32
  | 0, _, offsets, pcs => (offsets, pcs)
  | rem + 1, i, offsets, pcs =>
    let pc := startPcOf i
    let off := srcOffs[pc - firstPC]! + shift
    let offsets1 := offsets.set! pc off
    let offsets' := match proIdOf i with
      | some pid => offsets1.set! pid.toNat (off - proLen i)
      | none => offsets1
    let pcs' := if pc < pcs.size then pcs.set! pc off else pcs.push off
    linkBlockOffsLoop startPcOf proIdOf proLen srcOffs firstPC shift rem (i + 1) offsets' pcs'

/-- Replay stub insertions by local allocation order. Hash table iteration
order later controls the physical placement of the shared bodies. -/
private def linkHot (startPcOf : Nat → Nat) (proIdOf : Nat → Option UInt32) (proLen : Nat → UInt32)
    (fixed : Nat) (dst : EmitState) (base : Nat)
    (part : ParallelEmit.Span × EmitState) : EmitState := Id.run do
  let (r,src) := part
  let shift := (base - 1).toUInt32
  let ⟨⟨tgts, offsets0, descs, faults0, exits0, deopts0, stubs0, pool, loads, stores⟩, cb⟩ := dst
  let (offsets1, pcs) :=
    linkBlockOffsLoop startPcOf proIdOf proLen src.targetOffs src.targets.firstPC shift
      (r.hi - r.lo) r.lo offsets0 cb.pcOffs
  let mut offsets := offsets1
  let mut stubs := stubs0
  let entries := src.sharedStubs.toArray.qsort fun a b => a.2 < b.2
  let mut j := 0
  let start := fixed - src.targets.skip
  let mut ids := Array.emptyWithCapacity (src.targetOffs.size - start)
  for i in [start:src.targetOffs.size] do
    let fresh := offsets.size.toUInt32
    let mut id := fresh
    if j < entries.size && entries[j]!.2.toNat == i + src.targets.skip then
      let key := entries[j]!.1
      j := j+1
      match stubs[key]? with
      | some existing => id := existing
      | none => stubs := stubs.insert key fresh
    if id == fresh then
      let off := src.targetOffs[i]!
      offsets := offsets.push (if off == 0 then 0 else off + shift)
    ids := ids.push id
  let fixedU32 := fixed.toUInt32
  let rename := fun (id : UInt32) => if id < fixedU32 then id else ids[(id - fixedU32).toNat]!
  let fs := relocateFixupsLoop src.cb.fixupData shift fixedU32 ids src.cb.fixupData.size 0 cb.fixupData
  let faultBase := descs.size.toUInt32
  let mut faults := faults0
  for t in src.faultStubs do
    faults := faults.push { t with targetId := rename t.targetId, faultIdx := t.faultIdx + faultBase }
  let mut exits := exits0
  for t in src.exitStubs do exits := exits.push { t with targetId := rename t.targetId }
  let mut deopts := deopts0
  for t in src.coldDeopts do
    deopts := deopts.push { t with targetId := rename t.targetId, rejoinTgt := rename t.rejoinTgt }
  return ⟨⟨tgts, offsets, descs ++ src.faultDescs, faults, exits, deopts, stubs, pool,
    loads || src.hasWinExtLoad, stores || src.hasWinExtStore⟩, ⟨cb.bytes, pcs, fs⟩⟩

private def repairCuts (startPcOf : Nat → Nat) (targets : FixedTargets) (fixed : Nat)
    (emit : EmitState → ParallelEmit.Span → EmitState) :
    List (ParallelEmit.Span × EmitState) → List (ParallelEmit.Span × EmitState)
  | a :: b :: cs =>
    if crossesCut a.2 b.2 then
      let merged : ParallelEmit.Span := ⟨a.1.lo, b.1.hi⟩
      repairCuts startPcOf targets fixed emit
        ((merged, emit (privateHot startPcOf targets fixed merged) merged) :: cs)
    else
      a :: repairCuts startPcOf targets fixed emit (b :: cs)
  | cs => cs
termination_by cs => cs.length

/-- Generic parallel block-range x86-64 emitter shared by `compileX64LayoutWithWorkers`
    and `X64Lazy.compactWithWorkers`, guaranteeing bit-exact output vs `workers = 1`. -/
def parallelBlocks (numBlocks : Nat) (startPcOf : Nat → Nat) (workers fixed : Nat)
    (cut : Nat → Nat) (emit : EmitState → ParallelEmit.Span → EmitState)
    (st : EmitState) (proIdOf : Nat → Option UInt32 := fun _ => none) (proLen : Nat → UInt32 := fun _ => 0) : EmitState :=
  let effWorkers := min workers 8
  if effWorkers ≤ 1 || numBlocks < 512 then emit st ⟨0, numBlocks⟩ else
  let width := max 256 ((numBlocks + effWorkers - 1) / effWorkers)
  let targets := st.targets
  let rawChunks := ParallelEmit.orderedMap (fun (r : ParallelEmit.Span) =>
    (r, emit (privateHot startPcOf targets fixed r) r)) (ParallelEmit.spans cut width 0 numBlocks)
  let chunks := repairCuts startPcOf targets fixed emit rawChunks
  if !independent chunks then emit st ⟨0, numBlocks⟩ else
  let ⟨tasks, ⟨buf, pcs, fs⟩⟩ := st
  let (out, s) := chunks.foldl
    (fun (acc : ByteArray × EmitState) (c : ParallelEmit.Span × EmitState) =>
      let (curBuf, curSt) := acc
      let base := curBuf.size
      let bs := c.2.cb.bytes
      let nextBuf := if bs.size > 1 then bs.copySlice 1 curBuf base (bs.size - 1) false else curBuf
      (nextBuf, linkHot startPcOf proIdOf proLen fixed curSt base c))
    (buf, ⟨tasks, ⟨ByteArray.empty, pcs, fs⟩⟩)
  ⟨s.toEmitTasks, ⟨out, s.cb.pcOffs, s.cb.fixupData⟩⟩

/-- The shared bodies in the order in which the code first asked for them: blocks that run together were laid out together, and so are
    the bodies they call. -/
def stubList (st : EmitState) : List (SharedStub × UInt32) :=
  st.sharedStubs.toList.mergeSort fun a b => a.2 ≤ b.2

/-- As in WindowEdges.plan, widen from the right. Keep only the adjacent
    child while crossing a block boundary. -/
def streamEdges (ir : PackedIrProg) (hs : Array X64Stream.Header) (get : Nat → MachBlock) :
    Array WindowEdges.Entry := Id.run do
  let n := hs.size
  let mut out := Array.replicate n (⟨.plain, false⟩ : WindowEdges.Entry)
  let mut child : Option MachBlock := none
  for j in [:n] do
    let i := n-1-j
    -- Only explicit guards (24), window ops and macros can start a
    -- guarded slice. A plain head breaks the chain in both directions.
    let off := 16 * hs[i]!.startPc.toNat
    if off + 16 ≤ ir.slots.size && ir.slots.get! off >= 24 then
      let b := get i
      let next := child.bind fun c => WindowEdges.edge? ir b c out[i+1]!.kind
      let k := next.getD (WindowEdges.firstKind b)
      out := out.set! i ⟨k, next.isSome⟩
      child := some b
    else
      child := none
  return out

/-- `streamEdges` from the last block down. The block behind is `c` where `has` says that there is one, so nothing is wrapped for it. -/
private def edgesLoop (ir : PackedIrProg) (hs : Array X64Stream.Header) (get : Nat → MachBlock) :
    Nat → Bool → MachBlock → Array WindowEdges.Entry → Array WindowEdges.Entry
  | 0, _, _, out => out
  | i + 1, has, c, out =>
    let off := 16 * hs[i]!.startPc.toNat
    if off + 16 ≤ ir.slots.size && ir.slots.get! off >= 24 then
      let b := get i
      match (if has then WindowEdges.edge? ir b c out[i+1]!.kind else none) with
      | some k => edgesLoop ir hs get i true b (out.set! i ⟨k, true⟩)
      | none => edgesLoop ir hs get i true b (out.set! i ⟨WindowEdges.firstKind b, false⟩)
    else edgesLoop ir hs get i false c out

private def streamEdgesFast (ir : PackedIrProg) (hs : Array X64Stream.Header) (get : Nat → MachBlock) : Array WindowEdges.Entry :=
  edgesLoop ir hs get hs.size false default (Array.replicate hs.size ⟨.plain, false⟩)

@[csimp] theorem streamEdges_eq_fast : @streamEdges = @streamEdgesFast := by
  funext ir hs get
  unfold streamEdges streamEdgesFast
  let step := fun (j : Nat) (r : Array WindowEdges.Entry × Option MachBlock) =>
    let i := hs.size - 1 - j
    let off := 16 * hs[i]!.startPc.toNat
    if off + 16 ≤ ir.slots.size && ir.slots.get! off >= 24 then
      let b := get i
      let next := r.2.bind fun c => WindowEdges.edge? ir b c r.1[i+1]!.kind
      (pure (.yield (r.1.set! i ⟨next.getD (WindowEdges.firstKind b), next.isSome⟩, some b)) : Id (ForInStep (Array WindowEdges.Entry × Option MachBlock)))
    else pure (.yield (r.1, none))
  have loop : ∀ k j has c out, j + k = hs.size →
      (forIn (List.range' j k) (out, if has then some c else none) step : Id _).run.1 = edgesLoop ir hs get k has c out := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro j has c out e
      have ei : hs.size - 1 - j = k := by omega
      rw [List.range'_succ, List.forIn_cons, edgesLoop]
      dsimp only [step]
      rw [ei]
      split
      · have bind_ : (if has = true then some c else none).bind (fun c => WindowEdges.edge? ir (get k) c out[k + 1]!.kind) =
            if has = true then WindowEdges.edge? ir (get k) c out[k + 1]!.kind else none := by cases has <;> rfl
        rw [bind_]
        generalize (if has = true then WindowEdges.edge? ir (get k) c out[k + 1]!.kind else none) = next
        cases next with
        | some x => exact ih (j + 1) true (get k) _ (by omega)
        | none => exact ih (j + 1) true (get k) _ (by omega)
      · exact ih (j + 1) false c out (by omega)
  have h := loop hs.size 0 false default (Array.replicate hs.size ⟨.plain, false⟩) (by omega)
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, Id.run_bind, Id.run_pure]
  exact h

#trjitt_verify_axioms streamEdges_eq_fast

/-- The blocks of a range, in layout order. A block whose conditional fallthrough goes into the next
    block's body passes that body's private label on. -/
abbrev hotBlocks (ir : PackedIrProg) (plan : MachPlan) (n : Nat) (headers : Array X64Stream.Header)
    (directProMap : Array UInt32) (edges : Array WindowEdges.Entry) (meter : Array Meter.At) (getBlock : Nat → MachBlock)
    (xmm : X64Xmm.Plan) (invertNext : Bool) (start : EmitState) (r : ParallelEmit.Span) : EmitState := Id.run do
  let mut s := start
  let mut body := none
  for i in [r.lo:r.hi] do
    let blk := getBlock i
    let nextStart? :=
      if i + 1 < n && (X64DirectPro.proIdAt directProMap headers (i + 1)).isNone then
        some headers[i + 1]!.startPc.toNat
      else none
    let edge := edges[i]!
    let mut route := none
    if edge.reuseNext && i+1 < n then
      let (s', dest) := s.allocTarget
      s := s'
      route := some (dest, meter[i+1]!)
    let kind := if edge.reuseNext then edge.kind else WindowEdges.firstKind blk
    let proId? := X64DirectPro.proIdAt directProMap headers i
    s := emitX64Block ir plan s i blk nextStart? meter[i]! kind body route (xmm := xmm) (proId? := proId?) (invertNext := invertNext)
    body := route.map Prod.fst
  return s

/-- No successor is outside the 32-bit guest PC space. -/
@[inline] private def nextPc? (p : Nat) : Option Nat :=
  if p < 2^32 then some p else none

private theorem nextPc?_eq (cond : Bool) (p : UInt32) :
    nextPc? (if cond then p.toNat else 2^32) = if cond then some p.toNat else none := by
  have hp : p.toNat < 2^32 := p.toNat_lt
  cases cond <;> simp [nextPc?, hp]

/-- The label of slot `pc` and its entry in the map, in both records in place. -/
@[noinline] private def bindStart (st : EmitState) (pc : UInt32) : EmitState :=
  match st with
  | ⟨⟨targets, targetOffs, faultDescs, faultStubs, exitStubs,
     coldDeopts, sharedStubs, coldRawPool, hasWinExtLoad, hasWinExtStore⟩, ⟨bytes, pcOffs, fixups⟩⟩ =>
    let off := bytes.size.toUInt32
    let idx := targetIndex targets pc.toNat
    let targetOffs := if idx < targetOffs.size then targetOffs.set! idx off else targetOffs
    let pcOffs := if pc.toNat < pcOffs.size then pcOffs.set! pc.toNat off else pcOffs.push off
    ⟨⟨targets, targetOffs, faultDescs, faultStubs, exitStubs,
      coldDeopts, sharedStubs, coldRawPool, hasWinExtLoad, hasWinExtStore⟩, ⟨bytes, pcOffs, fixups⟩⟩

private theorem bindStart_eq (st : EmitState) (pc : UInt32) :
    bindStart st pc = (st.markTargetHere pc).withCb (fun b => b.markPc pc.toNat) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _⟩⟩ := st
  simp only [bindStart, EmitState.markTargetHere, EmitState.setTargetOff, EmitState.withCb, CodeBuf.markPc]
  split <;> rfl

/-- Bind the public entry even when the previous block falls through. Only the
    fallthrough jump skips invalidation. Read the prologue inputs before passing
    ownership of the state to the label binder. -/
private def bindEntry (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (pc : UInt32) (xmm : X64Xmm.Plan) (pro : Option UInt32) : EmitState :=
  let incoming := (X64Xmm.hint xmm pc.toNat).incoming
  let (st, direct) := if incoming == 0 then (st, none) else
    let (s, id) := st.allocTarget
    (s.withCb (fun b => emitJmpRelaxFixup b id), some id)
  let st := match pro with
    | some pid =>
      let depthFault := st.targets.directDepthFault
      let held := FrameSaves.count (FrameSaves.codeAt st.targets.frameCodes pc.toNat)
      (markSliceTarget st pid).withCb fun b =>
        emitX64CalleePrologue held ir.version plan.cfg depthFault b
    | none => st
  let st := bindStart st pc
  match direct with
  | some id => markSliceTarget (clearWindows st incoming) id
  | none => st

/-- An immediate successor rules out both branch inversion and the final jump.
    Only construct an optional successor on the general path. -/
@[inline] private def emitAtNext (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (i : Nat)
    (blk : MachBlock) (next : Nat) (m : Meter.At) (kind : SliceKind)
    (body : Option UInt32) (route : Option (UInt32 × Meter.At))
    (xmm : X64Xmm.Plan) (pro : Option UInt32) (inv : Bool) : EmitState :=
  if next = blk.endPc.toNat then
    emitOrdinaryBlock ir plan (bindEntry ir plan st blk.startPc xmm pro) blk m kind body route xmm
  else emitX64Block ir plan st i blk (nextPc? next) m kind body route xmm pro inv

private theorem emitAtNext_eq (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (i : Nat)
    (blk : MachBlock) (next : Nat) (m : Meter.At) (kind : SliceKind)
    (body : Option UInt32) (route : Option (UInt32 × Meter.At))
    (xmm : X64Xmm.Plan) (pro : Option UInt32) (inv : Bool) :
    emitAtNext ir plan st i blk next m kind body route xmm pro inv =
      emitX64Block ir plan st i blk (nextPc? next) m kind body route xmm pro inv := by
  unfold emitAtNext
  split
  · rename_i h
    subst next
    have hb : blk.endPc.toNat < 2^32 := blk.endPc.toNat_lt
    cases inv <;> simp [emitX64Block, invertAt, nextPc?, hb, bindEntry, bindStart_eq,
      markSliceTarget]
  · rfl

#trjitt_verify_axioms emitAtNext_eq

/-- The same with the state and the label as separate arguments, so no iteration allocates a pair for them. -/
@[specialize getBlock] private def hotLoop (ir : PackedIrProg) (plan : MachPlan) (n : Nat) (headers : Array X64Stream.Header)
    (directProMap : Array UInt32) (edges : Array WindowEdges.Entry) (meter : Array Meter.At) (getBlock : Nat → MachBlock)
    (xmm : X64Xmm.Plan) (invertNext : Bool) :
    Nat → Nat → EmitState → Option UInt32 → EmitState
  | 0, _, s, _ => s
  | k + 1, i, s, body =>
    let blk := getBlock i
    let nextStart :=
      if i + 1 < n && (X64DirectPro.proIdAt directProMap headers (i + 1)).isNone then
        headers[i + 1]!.startPc.toNat
      else 2^32
    let edge := edges[i]!
    let kind := if edge.reuseNext then edge.kind else WindowEdges.firstKind blk
    let proId? := X64DirectPro.proIdAt directProMap headers i
    if edge.reuseNext && i+1 < n then
      let (s, dest) := s.allocTarget
      hotLoop ir plan n headers directProMap edges meter getBlock xmm invertNext k (i + 1)
        (emitAtNext ir plan s i blk nextStart meter[i]! kind body (some (dest, meter[i+1]!)) xmm proId? invertNext)
        (some dest)
    else
      hotLoop ir plan n headers directProMap edges meter getBlock xmm invertNext k (i + 1)
        (emitAtNext ir plan s i blk nextStart meter[i]! kind body none xmm proId? invertNext)
        none

@[inline] private def hotBlocksFast (ir : PackedIrProg) (plan : MachPlan) (n : Nat) (headers : Array X64Stream.Header)
    (directProMap : Array UInt32) (edges : Array WindowEdges.Entry) (meter : Array Meter.At) (getBlock : Nat → MachBlock)
    (xmm : X64Xmm.Plan) (invertNext : Bool) (start : EmitState) (r : ParallelEmit.Span) : EmitState :=
  hotLoop ir plan n headers directProMap edges meter getBlock xmm invertNext (r.hi - r.lo) r.lo start none

@[csimp] theorem hotBlocks_eq_fast : hotBlocks = hotBlocksFast := by
  funext ir plan n headers directProMap edges meter getBlock xmm invertNext start r
  unfold hotBlocks hotBlocksFast
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.add_one_sub_one, Nat.div_one]
  generalize (none : Option UInt32) = body
  generalize r.lo = i
  generalize r.hi - i = k
  induction k generalizing i start body with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_succ, hotLoop]
    simp only [List.forIn_cons, emitAtNext_eq, nextPc?_eq]
    by_cases h : (edges[i]!.reuseNext && decide (i + 1 < n)) = true
    · simp only [h, ↓reduceIte]
      exact ih _ _ _
    · simp only [h, ↓reduceIte, Bool.false_eq_true]
      exact ih _ _ _

#trjitt_verify_axioms hotBlocks_eq_fast

/-- Where an indirect call enters each block: at the block, or at a cold `add; jmp` when the block wants another meter. -/
def emitDoors (headers : Array ColdOocBlockDesc) (meter : Array Meter.At) (doorBase n : Nat) (st : EmitState) : EmitState × Array UInt32 := Id.run do
  let mut s := st
  let mut doors := Array.emptyWithCapacity n
  for i in [0:n] do
    let phi := meter[i]!.phi
    let pc := headers[i]!.startPc
    if phi == 0 then doors := doors.push pc else
      let id := (doorBase + i).toUInt32
      s := (s.markTargetHere id).withCb fun b => emitJmpRelaxFixup (emitAlu64ri32 b .add x64Cu (Int32.ofInt phi)) pc
      doors := doors.push id
  return (s, doors)

/-- `emitDoors` with only what changes as arguments: the state would be taken apart and put together for every block. -/
private def doorsLoop (headers : Array ColdOocBlockDesc) (meter : Array Meter.At) (doorBase : Nat) (t : FixedTargets) :
    Nat → Nat → Array UInt32 → ByteArray → Array UInt32 → FixupSlab → Array UInt32 → (Array UInt32 × CodeBuf) × Array UInt32
  | 0, _, offs, bytes, pcs, fixups, doors => ((offs, ⟨bytes, pcs, fixups⟩), doors)
  | k + 1, i, offs, bytes, pcs, fixups, doors =>
    let phi := meter[i]!.phi
    let pc := headers[i]!.startPc
    if phi == 0 then doorsLoop headers meter doorBase t k (i + 1) offs bytes pcs fixups (doors.push pc) else
      let id := (doorBase + i).toUInt32
      let idx := targetIndex t id.toNat
      let offs := if idx < offs.size then offs.set! idx bytes.size.toUInt32 else offs
      match emitJmpRelaxFixup (emitAlu64ri32 ⟨bytes, pcs, fixups⟩ .add x64Cu (Int32.ofInt phi)) pc with
      | ⟨bytes, pcs, fixups⟩ => doorsLoop headers meter doorBase t k (i + 1) offs bytes pcs fixups (doors.push id)

private def emitDoorsFast (headers : Array ColdOocBlockDesc) (meter : Array Meter.At) (doorBase n : Nat) : EmitState → EmitState × Array UInt32
  | ⟨⟨targets, offs, fds, fss, ess, cds, stubs, pool, hwl, hws⟩, ⟨bytes, pcs, fixups⟩⟩ =>
    match doorsLoop headers meter doorBase targets n 0 offs bytes pcs fixups (Array.emptyWithCapacity n) with
    | ((offs, cb), doors) => (⟨⟨targets, offs, fds, fss, ess, cds, stubs, pool, hwl, hws⟩, cb⟩, doors)

@[csimp] theorem emitDoors_eq_fast : @emitDoors = @emitDoorsFast := by
  funext headers meter doorBase n st
  rcases st with ⟨⟨targets, offs, fds, fss, ess, cds, stubs, pool, hwl, hws⟩, ⟨bytes, pcs, fixups⟩⟩
  let step := fun (i : Nat) (r : EmitState × Array UInt32) =>
    let phi := meter[i]!.phi
    let pc := headers[i]!.startPc
    if phi == 0 then (pure (.yield (r.1, r.2.push pc)) : Id (ForInStep (EmitState × Array UInt32))) else
      let id := (doorBase + i).toUInt32
      pure (.yield ((r.1.markTargetHere id).withCb fun b => emitJmpRelaxFixup (emitAlu64ri32 b .add x64Cu (Int32.ofInt phi)) pc, r.2.push id))
  have loop : ∀ k i offs bytes pcs fixups doors,
      (forIn (List.range' i k) ((⟨⟨targets, offs, fds, fss, ess, cds, stubs, pool, hwl, hws⟩, ⟨bytes, pcs, fixups⟩⟩ : EmitState), doors) step : Id _).run =
      match doorsLoop headers meter doorBase targets k i offs bytes pcs fixups doors with
      | ((offs, cb), doors) => ((⟨⟨targets, offs, fds, fss, ess, cds, stubs, pool, hwl, hws⟩, cb⟩ : EmitState), doors) := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro i offs bytes pcs fixups doors
      rw [List.range'_succ, List.forIn_cons, doorsLoop]
      dsimp only [step]
      split
      · exact ih ..
      · unfold EmitState.markTargetHere EmitState.setTargetOff
        dsimp only
        split <;> exact ih ..
  have h := loop n 0 offs bytes pcs fixups (Array.emptyWithCapacity n)
  unfold emitDoors emitDoorsFast
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, Id.run_bind, Id.run_pure]
  exact h

#trjitt_verify_axioms emitDoors_eq_fast

/-- Every unbound target below `n` goes to `overrun`. -/
def fillUnbound (offs : Array UInt32) (n : Nat) (overrun : UInt32) : Array UInt32 := Id.run do
  let mut offs := offs
  for pc in [:n] do
    if offs[pc]! == 0 then offs := offs.set! pc overrun
  return offs

private def fillFrom (overrun : UInt32) : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, offs => offs
  | k + 1, pc, offs =>
    if h : pc < offs.size then fillFrom overrun k (pc + 1) (if offs[pc] == 0 then offs.set pc overrun h else offs) else offs

private theorem fillFrom_eq (overrun : UInt32) (k pc : Nat) (offs : Array UInt32) :
    (List.range' pc k).foldl (fun offs pc => if offs[pc]! == 0 then offs.set! pc overrun else offs) offs = fillFrom overrun k pc offs := by
  induction k generalizing pc offs with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_succ, List.foldl_cons, ih, fillFrom]
    by_cases h : pc < offs.size
    · rw [dite_eq_left h, getElem!_pos offs pc h, Array.set!_eq_setIfInBounds, Array.setIfInBounds_def, dite_eq_left h]
    · have out : ∀ k pc, ¬ pc < offs.size → fillFrom overrun k pc offs = offs := by
        intro k pc h; cases k with | zero => rfl | succ k => rw [fillFrom, dite_eq_right h]
      rw [dite_eq_right h, Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt h), ite_self]
      exact out _ _ (by omega)

private def fillFast (offs : Array UInt32) (n : Nat) (overrun : UInt32) : Array UInt32 := fillFrom overrun n 0 offs

@[csimp] theorem fillUnbound_eq_fast : @fillUnbound = @fillFast := by
  funext offs n overrun
  unfold fillUnbound fillFast
  rw [← fillFrom_eq]
  have h : ∀ (l : List Nat) (offs : Array UInt32), (forIn (m := Id) l offs fun pc r =>
      if r[pc]! == 0 then pure (ForInStep.yield (r.set! pc overrun)) else pure (ForInStep.yield r)) =
      pure (l.foldl (fun offs pc => if offs[pc]! == 0 then offs.set! pc overrun else offs) offs) := by
    intro l
    induction l with
    | nil => intro offs; rfl
    | cons pc l ih =>
      intro offs
      rw [List.forIn_cons, List.foldl_cons]
      split <;> exact ih _
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  exact congrArg Id.run (h _ _)

#trjitt_verify_axioms fillUnbound_eq_fast

/-- Both recognizers visit the same raw call words. Keep their filters independent:
    the multiply hint uses the decoded call, the divide hint uses the packed target.
    Neither view has to agree with the other, even on malformed inputs. -/
private def fundedScan (ir : PackedIrProg) (n : UInt32) :
    Nat → UInt32 → List Nat → List (Nat × Bool) → List Nat × List (Nat × Bool)
  | 0, _, ms, ds => (ms, ds)
  | k + 1, pc, ms, ds =>
    let q := SlotWord.nextCall ir.rawText n n.toNat pc
    if q < n then
      let ms :=
        let w := SlotWord.raw ir q
        let to := (w >>> 32).toUInt32 + q + 1
        let first := (SlotWord.raw ir to).toUInt8
        if n < 0x80000000 && (((w >>> 12) &&& 0xF) != 1 || first != (if ir.version.moveMemClasses then 0x9f else 0x7b)) then ms
        else match X64FundedMulti3.raw ir.version ir.rawText q.toNat with
          | some (.callImm f) =>
            if !ms.contains f && (X64FundedMulti3.guess ir.version ir.rawText f).isSome then f :: ms else ms
          | _ => ms
      let ds :=
        if IrOpView.byte0 (SlotWord.lo ir q) != 15 then ds else
        let f := (IrOpView.word0 (FastByteSlab.baReadU64LE ir.slots (16 * q.toNat + 8))).toNat
        match X64FundedDiv64.hint ir.rawText f with
        | some r => if ds.any (·.1 == f) then ds else (f, r) :: ds
        | none => ds
      fundedScan ir n k (q + 1) ms ds
    else (ms, ds)

private theorem fundedScan_eq (ir : PackedIrProg) (n : UInt32) (k : Nat) (pc : UInt32)
    (ms : List Nat) (ds : List (Nat × Bool)) :
    fundedScan ir n k pc ms ds =
      (X64FundedMulti3.callees ir.version ir.rawText n k pc ms, X64FundedDiv64.scan ir n k pc ds) := by
  induction k generalizing pc ms ds with
  | zero => rfl
  | succ k ih =>
    rw [fundedScan, X64FundedMulti3.callees, X64FundedDiv64.scan]
    dsimp only [SlotWord.raw]
    generalize SlotWord.nextCall ir.rawText n n.toNat pc = q
    split
    · rw [ih, Prod.mk.injEq]
      constructor
      · rw [apply_ite (X64FundedMulti3.callees ir.version ir.rawText n k (q + 1))]
        cases X64FundedMulti3.raw ir.version ir.rawText q.toNat with
        | none => rfl
        | some op => cases op <;> rfl
      · rw [apply_ite (X64FundedDiv64.scan ir n k (q + 1))]
        cases X64FundedDiv64.hint ir.rawText
          (IrOpView.word0 (FastByteSlab.baReadU64LE ir.slots (16 * q.toNat + 8))).toNat <;> rfl
    · rfl

private def fundedTargets (ir : PackedIrProg) :=
  (X64FundedMulti3.Native.targets ir, X64FundedWide.targets ir)

@[noinline] private def fundedTargetsFast (ir : PackedIrProg) :=
  if X64FundedWide.live then
    let k := ir.rawText.size / 8
    let (ms, ds) := fundedScan ir k.toUInt32 k 0 [] []
    let shapes := ms.filterMap fun f => (X64FundedMulti3.atEntry ir f).map (f, ·)
    (shapes.filter fun (f,q) => X64FundedMulti3.packedCert ir f q,
     ds.filterMap fun x => (X64FundedWide.select ir x.1 x.2).map (x.1, ·))
  else (X64FundedMulti3.Native.targets ir, [])

@[csimp] private theorem fundedTargets_eq_fast : fundedTargets = fundedTargetsFast := by
  funext ir
  unfold fundedTargets fundedTargetsFast X64FundedWide.targets
  split
  · dsimp only
    rw [fundedScan_eq] <;> rfl
  · rfl

#trjitt_verify_axioms fundedScan_eq
#trjitt_verify_axioms fundedTargets_eq_fast

/-- The slots inside blocks go into the cold pool. Behind it, what writes the table once the labels are known. -/
@[inline] def midStage (callReg : Bool) (mid : MidTable) (st : EmitState) : EmitState × (Array UInt32 → CodeBuf → CodeBuf) :=
  if callReg then
    match st with
    | ⟨⟨tgts, toffs, fds, fss, ess, cds, wms, crp, hwl, hws⟩, cb⟩ =>
      let (poolFin, write) := mid crp
      (⟨⟨tgts, toffs, fds, fss, ess, cds, wms, poolFin, hwl, hws⟩, cb⟩, write)
  else (st, fun _ b => b)

/-- The layout with the meter's plan that `meterOf` makes, once it is known which slots have a prologue of their own.
    The resume directory consumes the same checked meter and frame bias as the body. Return them with the layout so it need not plan twice. -/
def layoutWith (workers : Nat) (ir : PackedIrProg) (plan : MachPlan) (headers : Array X64Stream.Header) (getBlock : Nat → MachBlock) (mid : MidTable)
    (meterOf : FixedTargets → Array Meter.At) (invertNext : Bool := true) :
    ((CodeBuf × Array UInt32) × UInt32) × Array Meter.At × Nat :=
  let n := headers.size
  let numSlots := ir.numSlots
  let proBase := numSlots + 21
  let (directProMap, numPros) := X64DirectPro.buildDirectProMap ir headers proBase
  let funded := fundedTargets ir
  let targets := { mkFixedTargets numSlots with
    frameBias := x64FrameBias ir plan.cfg, directProMap := directProMap, frameCodes := FrameSaves.frameSaves ir,
    multi3 := funded.1, div64 := funded.2 }
  let doorBase := proBase + numPros
  let initTargetsCount := doorBase + n
  let meter := meterOf targets
  -- Capacity hints for pass one, including shared helpers and cold streams.
  -- The indirect-call table costs four bytes per slot. Only direct leaders
  -- need a fixup because interior entries are already dictionary indices.
  let tableBytes := if plan.hasCallReg then numSlots * 4 else 0
  let fixupsPerBlock := if plan.hasCallReg then 7 else 6
  let initCb := CodeBuf.emptyWithCapacity
    (byteCap := numSlots * 20 + n * 48 + tableBytes + 6144)
    (fixupCap := n * fixupsPerBlock + 128)
  let initState : EmitState := {
    cb           := initCb
    targets      := targets
    targetOffs   := Array.replicate initTargetsCount 0
    coldRawPool  := ColdPool.init numSlots
    -- Fault stubs index the descriptors
    -- appended during emission. No emitted index refers to the plan's copy.
    faultDescs   := #[]
    faultStubs   := #[]
    exitStubs    := #[]
    coldDeopts   := #[]
    -- The routine in front of the trampoline calls both resolvers.
    hasWinExtLoad  := answersMem plan.cfg plan.hasSyscalls
    hasWinExtStore := answersMem plan.cfg plan.hasSyscalls
  }
  -- 1. Function prologue (falls straight into block 0 if block 0 starts at `entryPc` and has no prologue of its own).
  let entryTgt := resolveJumpTarget targets plan.entryPc.toNat
  let fallthroughEntry :=
    if n > 0 then headers[0]!.startPc == plan.entryPc && (X64DirectPro.proIdAt directProMap headers 0).isNone else false
  let st := initState.withCb (emitX64Entry ir targets entryTgt fallthroughEntry)
  let edges := streamEdges ir headers getBlock
  let xmm := X64Xmm.plan ir n getBlock edges (fun pc => targets.directProFor pc != 0xFFFFFFFF)
  -- 2. Emit all hot `MachBlock`s in layout order.
  -- Do not hand the indirect-call table or cold descriptors to the task
  -- manager. Neither is read in hot emission.
  let hotPlan := { plan with coldOocDescs := #[], faultDescs := #[], callxTable := #[] }
  let emit := hotBlocks ir hotPlan n headers directProMap edges meter getBlock xmm invertNext
  let cut := ParallelEmit.afterChain (fun i => edges[i]!.reuseNext) n
  let st := if workers ≤ 1 then emit st ⟨0, n⟩
            else parallelBlocks n (fun i => headers[i]!.startPc.toNat) workers initTargetsCount cut emit st
              (fun i => X64DirectPro.proIdAt directProMap headers i)
              (calleePrologueLenAt ir.version plan.cfg targets.frameCodes headers)
  let hotEnd := st.cb.bytes.size.toUInt32
  -- 3. Deopt through the shared stepper for linear slices, native replay otherwise.
  let st := Id.run do
    let mut s := st
    let tasks := s.coldDeopts
    for t in tasks do
      s := s.markTargetHere t.targetId
      if let some mark := t.look then
        s := s.withCb fun b => emitJmpRelaxFixup (emitJccRelaxFixup (emitAlu64ri32 b .cmp x64Cu mark) .l targets.oocPureShared) t.rejoinTgt
      else
        let sp := t.startPc.toNat
        let ep := t.endPc.toNat
        -- The stepper would leave the loads of a pubkey comparison in the guest's registers, which the comparison does not write.
        let (s0, poolOff, compact) :=
          if linearDeoptEnd ir sp ep == ep then s.appendColdRun ir sp ep 0 else (s, 0, false)
        s := s0
        if compact then
          s := s.withCb fun b =>
            emitDeoptTransfer (emitMov32ri b rax poolOff) t.startPc (t.paid - t.cuConsumedBefore.toNat)
              targets.coldDeoptStepShared targets.coldStepCore
        else
          -- Replay optimized `ir.getSlot pc` slice ops via slow-path memory helpers (never touches uninitialized `x64Win0/1`!)
          s := emitX64SliceBody ir plan s sp ep t.paid t.cuConsumedBefore.toNat false false true
        s := repairReplay s (X64Xmm.hint xmm sp)
        s := s.withCb fun b => emitJmpRelaxFixup b t.rejoinTgt
    return s
  -- 4. Encode cold mid-block `callx` runs & shared `.empty` descriptor into `.cold_raw_pool`
  --    (ZERO interior native machine code, ZERO per-slot OOC fault stubs, ZERO interior fixups!).
  let (st, writeTable) := midStage plan.hasCallReg mid st
  -- An indirect call comes with the true meter: where a block wants another, its door is a cold `add; jmp`.
  let (st, doors) : EmitState × Array UInt32 := if !plan.hasCallReg then (st, #[]) else emitDoors headers meter doorBase n st
  -- The shared guard bodies, then the depth fault: RCX holds the pc of the call, and only its return address
  -- is on the stack.
  let st := Id.run do
    let depthFault := targets.directDepthFault
    let mut s := st
    let stubs := stubList s
    for (key, tid) in stubs do
      s := s.markTargetHere tid
      match key with
      | .singleton wr span => s := emitSingleton s wr span targets.epilogueTested 256
      | .window slot wr span => s := emitProbe s slot wr span
      | .mem k deepest =>
        s := s.withCb fun b =>
          X64MemCall.emit b k deepest s.targets.frameBias s.targets.winExtLoad s.targets.winExtStore
            (s.targets.directProFor k.callee.toNat)
      | .multi3 f q d =>
        s := s.withCb fun b =>
          emitJmpFixup (X64FundedMulti3.Native.emitStub b q
            (Int32.ofInt s.targets.frameBias) d) (s.targets.directProFor f.toNat)
      | .div64 f d =>
        s := s.withCb fun b =>
          emitJmpFixup (X64FundedWide.emitShared b s.targets.div64 s.targets.frameBias f.toNat d) (s.targets.directProFor f.toNat)
      | .callx step maxD textVaddr numSlots =>
        s := s.withCb fun b => emitX64CallxStub b step maxD textVaddr numSlots s.targets
    s := s.markTargetHere depthFault
    return s.withCb fun b =>
      let b := emitAlu64ri32 b .add rsp 8
      let b := emitMov32ri b rax ExitCode.callDepthExceeded.toUInt32
      emitJmpFixup b targets.epilogueTested
  -- 5. Emit compact deferred exit stubs & 10-byte fault stubs.
  let st := Id.run do
    let mut s := st
    let exitStubs := s.exitStubs
    for es in exitStubs do
      s := s.markTargetHere es.targetId
      s := s.withCb fun b =>
        let b := if es.cuRefund == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 es.cuRefund)
        let b := emitMov32ri b rcx es.haltPc
        let b := emitAlu32rr b .xor rax rax
        emitJmpFixup b targets.epilogueTested
    let faultStubs := s.faultStubs
    for fs in faultStubs do
      s := s.markTargetHere fs.targetId
      s := s.withCb fun b =>
        let b := if fs.refundHigh == 0 then b
          else emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 fs.refundHigh)
        let b := emitMov32ri b rax fs.faultIdx
        emitJmpFixup b targets.faultShared
    return s
  -- 6. Emit shared runtime stubs (`overrunStub`, `epilogueCommon`, `faultShared`, `oocPureShared`,
  --    `translateLoad`, `translateStore`, `syscallTramp`).
  -- Keep the test and both fallthroughs together. Only the overrun
  -- jumps can precede the padding here.
  let shift := runtimeShift st targets plan.hasCallReg
  let st := st.markTargetHere targets.overrunStub
  let st := st.withCb fun b =>
    alignCodeBuf (emitOverrun b numSlots targets) shift.1 32 epilogueLead (min 85 shift.2)
  let st := st.markTargetHere targets.epilogueTested
  let st := st.withCb fun b => emitEpilogueTest b targets.epilogueCommon
  let st := st.markTargetHere targets.oocPureShared
  let st := st.withCb emitOocExit
  let st := st.markTargetHere targets.epilogueCommon
  let st := st.withCb emitX64EpilogueCommon
  let st := st.markTargetHere targets.faultShared
  let st := st.withCb fun b => emitX64FaultShared b targets targets.epilogueTested
  let origin := runtimeOrigin st
  let st := st.markTargetHere targets.refreshWinTables
  let st := st.withCb fun b =>
    let b := emitX64InitRegionTables ir.version plan.cfg b rdi frameOffRoWinTbl frameOffWrWinTbl rsi
    alignCodeBuf (emitRet b) origin 16 0 0
  let origin := runtimeOrigin st
  let st := st.markTargetHere targets.translateLoad
  let st := st.withCb fun b =>
    alignCodeBuf (emitX64TranslateHelper ir.version plan.cfg false (emitX64ExtFast false b (frameOffCtx + 16))
      (some targets.refreshWinTables)) origin 16 0 0
  let origin := runtimeOrigin st
  let st := st.markTargetHere targets.translateStore
  let st := st.withCb fun b =>
    -- The signed meter test at the syscall label branches back over
    -- itself and the nine-byte exit. Never split that pair.
    alignCodeBuf (emitX64TranslateHelper ir.version plan.cfg true (emitX64ExtFast true b (frameOffCtx + 16))
      (some targets.refreshWinTables)) origin (if plan.hasSyscalls then 32 else 1) 9 0
  let st :=
    if plan.hasSyscalls then
      let s0 := st.withCb fun b => emitSyscallOoc b targets
      let s1 := s0.markTargetHere targets.syscallTramp
      s1.withCb fun b => emitX64SyscallTramp (emitSyscallFront plan.cfg b targets) targets
    else st
  let st :=
    if st.hasWinExtLoad then
      let s1 := st.markTargetHere targets.winExtLoad
      s1.withCb fun b => emitX64ResolveWindowExtHelper false (emitX64ExtFast false b (frameOffCtx + 24))
    else st
  let st :=
    if st.hasWinExtStore then
      let s1 := st.markTargetHere targets.winExtStore
      s1.withCb fun b => emitX64ResolveWindowExtHelper true (emitX64ExtFast true b (frameOffCtx + 24))
    else st
  let hasRuns := !st.coldRawPool.refs.isEmpty
  let st :=
    if hasRuns then
      let st := st.markTargetHere targets.coldDeoptStepShared
      st.withCb fun b => emitDeoptEntry b targets.coldStepCore
    else st
  let st :=
    if plan.hasCallReg then
      let s1 := st.markTargetHere targets.coldMidShared
      s1.withCb fun b => emitX64ColdMidEntry b targets.coldStepCore
    else st
  let st :=
    if hasRuns || plan.hasCallReg then
      let midCfg? : Option X64ColdMidConfig :=
        if plan.hasCallReg then
          some {
            ver := ir.version, cfg := plan.cfg, numSlots := numSlots,
            hasSyscalls := plan.hasSyscalls, pcTableTgt := targets.pcTable,
            coldMidTgt := targets.coldMidShared, coldStepCoreTgt := targets.coldStepCore,
            syscallTrampTgt := targets.syscallTramp, overrunStubTgt := targets.overrunStub
          }
        else none
      let s1 := st.markTargetHere targets.coldStepCore
      match s1 with
      | ⟨⟨tgts, toffs0, fds, fss, ess, cds, wms, crp, hwl, hws⟩, cb0⟩ =>
        let (cbStep, offsStep) := emitX64ColdStepperCore cb0 toffs0 targets.coldRawPool
          targets.translateLoad targets.translateStore targets.epilogueTested midCfg? crp.words.size targets.frameBias
        ⟨⟨tgts, offsStep, fds, fss, ess, cds, wms, crp, hwl, hws⟩, cbStep⟩
    else st
  -- 7. Fault descriptors, instruction dictionary, token streams and PC table.
  let st := st.markTargetHere targets.faultTable
  let faultDescs := st.faultDescs
  let st := st.withCb fun b =>
    faultDescs.foldl (fun acc fd =>
      ((acc.emitU32LE fd.haltPc).emitU16LE fd.cuRefund).emitU8 fd.exitCode |>.emitU8 fd.auxInfo) b
  let st := st.markTargetHere targets.coldRawPool
  let coldRawPool := st.coldRawPool
  let st := st.withCb fun b => (b.emitByteArray coldRawPool.words).emitByteArray coldRawPool.refs
  let st := st.markTargetHere targets.pcTable
  let st :=
    if plan.hasCallReg then
      st.withCb (writeTable doors)
    else st
  -- No guest block starts at byte zero (the prologue). A cold stub can
  -- still contain a fixup to a dead lexical successor after a terminator.
  let offs := if plan.hasCallReg then st.targetOffs else fillUnbound st.targetOffs numSlots st.targetOffs[targets.overrunStub.toNat]!
  (((st.cb, offs), hotEnd), meter, targets.frameBias)

def layoutGiven (workers : Nat) (ir : PackedIrProg) (input : X64Stream.Input) (meterOf : FixedTargets → Array Meter.At) (invertNext : Bool := true) :
    ((CodeBuf × Array UInt32) × UInt32) × Array Meter.At × Nat :=
  layoutWith workers ir input.info input.headers input.block (midTable ir input.headers.size input.targets) meterOf invertNext

def layoutWithMeter (workers : Nat) (ir : PackedIrProg) (input : X64Stream.Input) (invertNext : Bool := true) :
    ((CodeBuf × Array UInt32) × UInt32) × Array Meter.At × Nat :=
  layoutGiven workers ir input (fun targets => Meter.checked ir input.headers (fun pc => targets.directProFor pc != 0xFFFFFFFF)) invertNext

def layout (workers : Nat) (ir : PackedIrProg) (input : X64Stream.Input) (invertNext : Bool := true) :
    (CodeBuf × Array UInt32) × UInt32 :=
  (layoutWithMeter workers ir input invertNext).1

def compileX64LayoutWithWorkers (workers : Nat) (ir : PackedIrProg) (plan : MachPlan) :
    (CodeBuf × Array UInt32) × UInt32 :=
  layout workers ir (X64Stream.ofPlan plan)

/-- Plan slices at the point of consumption, with no program-wide block
    array or speculative fault table. -/
def compileX64FusedWithWorkers (workers : Nat) (ir : PackedIrProg) (cfg : CfgSummary) :
    (CodeBuf × Array UInt32) × UInt32 :=
  layout workers ir (X64Stream.build ir cfg)

theorem compileX64FusedWithWorkers_eq (workers : Nat) (ir : PackedIrProg) (cfg : CfgSummary) :
    compileX64FusedWithWorkers workers ir cfg =
      compileX64LayoutWithWorkers workers ir (buildMachPlan ir cfg) := by
  unfold compileX64FusedWithWorkers compileX64LayoutWithWorkers
  rw [X64Stream.build_eq]

#trjitt_verify_axioms compileX64FusedWithWorkers_eq

def compileX64Layout (ir : PackedIrProg) (plan : MachPlan) : (CodeBuf × Array UInt32) × UInt32 :=
  compileX64LayoutWithWorkers 1 ir plan

/-- Normal emission discards the section boundary used by the benchmark. -/
def compileX64Body (ir : PackedIrProg) (plan : MachPlan) : CodeBuf × Array UInt32 :=
  (compileX64Layout ir plan).1

/-- Materialize the public PC map only for callers that request an artifact. -/
def pcPrefix (n : Nat) (offs : Array UInt32) : Array UInt32 :=
  if n ≤ offs.size then offs.extract 0 n
  else Array.ofFn (n := n) fun i => if i.val < offs.size then offs[i.val]! else 0

def compileX64CodeBuf (ir : PackedIrProg) (plan : MachPlan) : CodeBuf × Array UInt32 :=
  let (cb, offs) := compileX64Body ir plan
  ({ cb with pcOffs := pcPrefix ir.numSlots offs }, offs)

/-! ## 7. Non-Shrinking `applyX64Rel32Fixups` & 2-Pass Monotonic `rel8`/`rel32` `finalizeX64CodeBuf` -/

/-- Pure non-shrinking in-place `CodeBuf.patchI32LE` pass resolving every fixup in `cb.fixups`.
    Used both as a verified reference and directly by `Trjitt.Backend.X64Proofs` via
    `CodeBuf.sliceAt_patchI32LE_disjoint` & `CodeBuf.readI32LE_patchI32LE_self`! -/
def applyX64Rel32Fixups (cb : CodeBuf) (targetOffs : Array UInt32) (pcTableTargetId : UInt32 := 0) : ByteArray :=
  let pcTableOff : Int :=
    if pcTableTargetId.toNat < targetOffs.size then (targetOffs[pcTableTargetId.toNat]!.toNat : Int) else 0
  cb.foldFixups (fun buf (patchOff, tgtId, kind) =>
    let tgtOff : Int :=
      if tgtId.toNat < targetOffs.size then (targetOffs[tgtId.toNat]!.toNat : Int) else 0
    let disp : Int32 :=
      if kind == fixupKindPcTableEntry then
        Int32.ofInt (tgtOff - pcTableOff)
      else
        Int32.ofInt (tgtOff - ((patchOff.toNat + 4 : Nat) : Int))
    CodeBuf.patchI32LE buf patchOff.toNat disp) cb.bytes

private def checkpointSearch (ck : Array (UInt32 × UInt32)) (off : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo ≥ hi then lo
    else
      let mid := (lo + hi) / 2
      if ck[mid]!.1.toNat ≤ off then checkpointSearch ck off fuel (mid + 1) hi
      else checkpointSearch ck off fuel lo mid

/-- The search interval strictly shrinks. Its width is a reduction bound
    for the kernel. Native code uses the equivalent unbounded loop. -/
def remapShrunkOffset.bsearch (ck : Array (UInt32 × UInt32)) (off lo hi : Nat) :=
  checkpointSearch ck off (hi - lo) lo hi

private def checkpointSearchFast (ck : Array (UInt32 × UInt32)) (off lo hi : Nat) : Nat :=
  if lo ≥ hi then lo
  else
    let mid := (lo + hi) / 2
    if ck[mid]!.1.toNat ≤ off then checkpointSearchFast ck off (mid + 1) hi
    else checkpointSearchFast ck off lo mid

private theorem checkpointSearch_exact (ck : Array (UInt32 × UInt32)) (off fuel lo hi : Nat)
    (bound : hi - lo ≤ fuel) :
    checkpointSearch ck off fuel lo hi = checkpointSearchFast ck off lo hi := by
  induction fuel generalizing lo hi with
  | zero =>
    rw [checkpointSearch, checkpointSearchFast, ite_eq_left (by omega)]
  | succ fuel ih =>
    rw [checkpointSearch, checkpointSearchFast]
    split
    · rfl
    · dsimp only
      split <;> apply ih <;> omega

@[csimp] theorem remapShrunkOffset.bsearch_eq_fast :
    remapShrunkOffset.bsearch = checkpointSearchFast := by
  funext ck off lo hi
  exact checkpointSearch_exact _ _ _ _ _ (Nat.le_refl _)

theorem remapShrunkOffset.bsearch_step (ck : Array (UInt32 × UInt32)) (off lo hi : Nat) :
    remapShrunkOffset.bsearch ck off lo hi =
      if lo ≥ hi then lo
      else
        let mid := (lo + hi) / 2
        if ck[mid]!.1.toNat ≤ off then remapShrunkOffset.bsearch ck off (mid + 1) hi
        else remapShrunkOffset.bsearch ck off lo mid := by
  rw [remapShrunkOffset.bsearch_eq_fast, checkpointSearchFast]

#trjitt_verify_axioms checkpointSearch_exact
#trjitt_verify_axioms remapShrunkOffset.bsearch_eq_fast
#trjitt_verify_axioms remapShrunkOffset.bsearch_step

/-- Compute exact new byte offset after monotonic `rel8` shrinkage via binary search on the
    sorted array of `(oldEndOff, cumulativeSaved)` checkpoints (`O(log F)` per lookup). -/
def remapShrunkOffset (checkpoints : Array (UInt32 × UInt32)) (oldOff : Nat) : Nat :=
  if checkpoints.isEmpty then oldOff
  else
    let idx := remapShrunkOffset.bsearch checkpoints oldOff 0 checkpoints.size
    if idx == 0 then oldOff
    else oldOff - checkpoints[idx - 1]!.2.toNat

/-- Total bulk-`memcpy` byte-slice copier appending `src[cursor .. limit)` onto `out`
    (`exact := false` reuses pre-allocated capacity with zero intermediate reallocations, and
    unlike `while`, this definition is 100% kernel-transparent for `finalizeX64CodeBuf` proofs). -/
@[inline] def appendByteSlice (out src : ByteArray) (cursor limit : Nat) : ByteArray :=
  if cursor < limit then
    if limit ≤ src.size then
      src.copySlice cursor out out.size (limit - cursor) false
    else
      let rec go (rem idx : Nat) (acc : ByteArray) : ByteArray :=
        match rem with
        | 0 => acc
        | rem' + 1 => go rem' (idx + 1) (acc.push (src.get! idx))
      go (limit - cursor) cursor out
  else out

/-- **2-Pass O(N) Monotonic `rel8`/`rel32` Branch Relaxation (`finalizeX64CodeBuf`):**
    1. Identifies every relaxable `JMP rel32` (`kind = 2`, saves 3 B) and `Jcc rel32` (`kind = 3`,
       saves 4 B) whose Pass-1 offset fits in signed `[-128, 127]`.
       Because shrinking earlier/later branches only decreases branch spans, every chosen branch is
       mathematically guaranteed to stay inside `[-128, 127]` in a single pass!
    2. Streams `cb.bytes` once into a compact `ByteArray`, rewriting shrunk branches to 2-byte
       `0xEB rel8` / `(0x70+cc) rel8` and patching every remaining `rel32` & `.pc_table` entry
       with exact post-shrink displacements!
    Returns `(finalCodeBytes, remappedPcOffs)`. -/
def finalizeX64CodeBuf (cb : CodeBuf) (targetOffs : Array UInt32) (pcTableTargetId : UInt32) :
    ByteArray × Array UInt32 :=
  let nFix := cb.fixupCount
  -- Pass 2A: identify qualifying `rel8` shrink sites (sorted by `patchOff`!).
  let (shrinkFlags, checkpoints) := Id.run do
    let mut flags := Array.replicate nFix false
    let mut ckpts : Array (UInt32 × UInt32) := Array.emptyWithCapacity (nFix / 2 + 1)
    let mut saved : Nat := 0
    for i in [:nFix] do
      let (patchOff, tgtId, kind) := cb.fixupAt i
      if kind == fixupKindJmpRelax || kind == fixupKindJccRelax then
        let tgtOff : Int :=
          if tgtId.toNat < targetOffs.size then (targetOffs[tgtId.toNat]!.toNat : Int) else 0
        let delta : Int := tgtOff - ((patchOff.toNat + 4 : Nat) : Int)
        if -128 ≤ delta && delta ≤ 127 then
          flags := flags.set! i true
          let s := if kind == fixupKindJmpRelax then 3 else 4
          saved := saved + s
          -- Record cumulative bytes saved right at `patchOff + 4` (end of the old instruction).
          ckpts := ckpts.push (patchOff + 4, saved.toUInt32)
    return (flags, ckpts)
  -- Fast path: if no branch shrank, apply in-place `rel32` fixups directly (`0` extra copy!).
  if checkpoints.isEmpty then
    (applyX64Rel32Fixups cb targetOffs pcTableTargetId, cb.pcOffs)
  else
    let newTargets := targetOffs.map fun off => (remapShrunkOffset checkpoints off.toNat).toUInt32
    let newPcOffs  := cb.pcOffs.map fun off => (remapShrunkOffset checkpoints off.toNat).toUInt32
    let newPcTableOff : Int :=
      if pcTableTargetId.toNat < newTargets.size then (newTargets[pcTableTargetId.toNat]!.toNat : Int) else 0
    -- Pass 2B: single O(N) streaming rewrite from `cb.bytes` into `out`.
    let totalSaved := checkpoints[checkpoints.size - 1]!.2.toNat
    let finalBytes := Id.run do
      let mut out := ByteArray.emptyWithCapacity (cb.bytes.size - totalSaved)
      let mut cursor : Nat := 0
      for i in [:nFix] do
        let (patchOffU, tgtId, kind) := cb.fixupAt i
        let patchOff := patchOffU.toNat
        let tgtNew : Int :=
          if tgtId.toNat < newTargets.size then (newTargets[tgtId.toNat]!.toNat : Int) else 0
        if shrinkFlags[i]! then
          if kind == fixupKindJmpRelax then
            -- Replace `[patchOff - 1 .. patchOff + 4)` (`0xE9 disp32`, 5 B) with `0xEB rel8` (2 B).
            let opcOff := patchOff - 1
            out := appendByteSlice out cb.bytes cursor opcOff
            let rel8Off : Int := tgtNew - ((out.size + 2 : Nat) : Int)
            out := (out.push 0xEB).push (Int8.ofInt rel8Off).toUInt8
            cursor := patchOff + 4
          else
            -- Replace `[patchOff - 2 .. patchOff + 4)` (`0x0F (0x80+cc) disp32`, 6 B) with `(0x70+cc) rel8` (2 B).
            let opcOff := patchOff - 2
            out := appendByteSlice out cb.bytes cursor opcOff
            let ccByte := cb.bytes.get! (patchOff - 1) - 0x10
            let rel8Off : Int := tgtNew - ((out.size + 2 : Nat) : Int)
            out := (out.push ccByte).push (Int8.ofInt rel8Off).toUInt8
            cursor := patchOff + 4
        else
          -- Non-shrunk 4-byte fixup: copy verbatim up to `patchOff`, then emit patched `Int32` LE!
          out := appendByteSlice out cb.bytes cursor patchOff
          let disp : Int32 :=
            if kind == fixupKindPcTableEntry then
              Int32.ofInt (tgtNew - newPcTableOff)
            else
              Int32.ofInt (tgtNew - ((out.size + 4 : Nat) : Int))
          let u := disp.toUInt32
          out := out
            |>.push u.toUInt8
            |>.push (u >>> 8).toUInt8
            |>.push (u >>> 16).toUInt8
            |>.push (u >>> 24).toUInt8
          cursor := patchOff + 4
      out := appendByteSlice out cb.bytes cursor cb.bytes.size
      return out
    (finalBytes, newPcOffs)

/-! ## 8. Public `X64Emit` Production Entrypoints (Matching `Arm64Emit` & `VerifiedTarget`) -/

/-- Compile a `PackedIrProg` + `MachPlan` to a finalized Zen 5 x86-64 `CompiledArtifact`. -/
def compileX64 (ir : PackedIrProg) (plan : MachPlan) : CompiledArtifact :=
  let (cb, targetOffs) := compileX64CodeBuf ir plan
  let targets := mkFixedTargets ir.numSlots
  let (code, pcOffsets) := finalizeX64CodeBuf cb targetOffs targets.pcTable
  { code := code, entryOffset := 0, pcOffsets := pcOffsets }

/-- Convenience wrapper returning finalized Zen 5 native machine-code bytes. -/
@[inline] def compileX64Bytes (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  (compileX64 ir plan).code

/-! ## 9. Pure-Kernel `applyX64Rel32Fixups` Preservation Lemmas -/

private theorem foldl_patchI32LE_size (fixups : List (UInt32 × UInt32 × UInt8))
    (targetOffs : Array UInt32) (pcTableOff : Int) (buf : ByteArray) :
    (fixups.foldl (fun b (patchOff, tgtId, kind) =>
      let tgtOff : Int :=
        if tgtId.toNat < targetOffs.size then (targetOffs[tgtId.toNat]!.toNat : Int) else 0
      let disp : Int32 :=
        if kind == fixupKindPcTableEntry then Int32.ofInt (tgtOff - pcTableOff)
        else Int32.ofInt (tgtOff - ((patchOff.toNat + 4 : Nat) : Int))
      CodeBuf.patchI32LE b patchOff.toNat disp) buf).size = buf.size := by
  induction fixups generalizing buf with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨po, ti, kd⟩
    dsimp only [List.foldl]
    rw [ih, CodeBuf.patchI32LE, CodeBuf.patchU32LE_size]

/-- `applyX64Rel32Fixups` preserves buffer size identically (`0` reallocations, in-place patch). -/
theorem applyX64Rel32Fixups_size (cb : CodeBuf) (targetOffs : Array UInt32) (pcTableTargetId : UInt32 := 0) :
    (applyX64Rel32Fixups cb targetOffs pcTableTargetId).size = cb.bytes.size := by
  unfold applyX64Rel32Fixups
  unfold CodeBuf.foldFixups
  rw [← Array.foldl_toList]
  exact foldl_patchI32LE_size cb.fixups.toList targetOffs _ cb.bytes

private theorem foldl_patchI32LE_sliceAt_disjoint (fixups : List (UInt32 × UInt32 × UInt8))
    (targetOffs : Array UInt32) (pcTableOff : Int) (buf : ByteArray) (off : Nat) (slice : List UInt8)
    (hs : CodeBuf.SliceAt buf off slice)
    (hdisj : ∀ f ∈ fixups, f.1.toNat + 4 ≤ off ∨ off + slice.length ≤ f.1.toNat) :
    CodeBuf.SliceAt
      (fixups.foldl (fun b (patchOff, tgtId, kind) =>
        let tgtOff : Int :=
          if tgtId.toNat < targetOffs.size then (targetOffs[tgtId.toNat]!.toNat : Int) else 0
        let disp : Int32 :=
          if kind == fixupKindPcTableEntry then Int32.ofInt (tgtOff - pcTableOff)
          else Int32.ofInt (tgtOff - ((patchOff.toNat + 4 : Nat) : Int))
        CodeBuf.patchI32LE b patchOff.toNat disp) buf) off slice := by
  induction fixups generalizing buf with
  | nil => exact hs
  | cons f fs ih =>
    rcases f with ⟨po, ti, kd⟩
    dsimp only [List.foldl]
    have hhead := hdisj (po, ti, kd) (List.mem_cons_self ..)
    have htail : ∀ g ∈ fs, g.1.toNat + 4 ≤ off ∨ off + slice.length ≤ g.1.toNat :=
      fun g hg => hdisj g (List.mem_cons_of_mem _ hg)
    exact ih _ (CodeBuf.sliceAt_patchI32LE_disjoint _ hhead.symm hs) htail

/-- **Universal Disjoint-Slice Preservation Across `applyX64Rel32Fixups`:**
    Every emitted instruction slice `SliceAt cb.bytes off slice` disjoint from all 4-byte fixup
    patch slots survives `applyX64Rel32Fixups` byte-for-byte intact! -/
theorem sliceAt_applyX64Rel32Fixups_disjoint (cb : CodeBuf) (targetOffs : Array UInt32)
    (pcTableTargetId : UInt32) (off : Nat) (slice : List UInt8)
    (hs : CodeBuf.SliceAt cb.bytes off slice)
    (hdisj : ∀ f ∈ cb.fixups.toList, f.1.toNat + 4 ≤ off ∨ off + slice.length ≤ f.1.toNat) :
    CodeBuf.SliceAt (applyX64Rel32Fixups cb targetOffs pcTableTargetId) off slice := by
  unfold applyX64Rel32Fixups
  unfold CodeBuf.foldFixups
  rw [← Array.foldl_toList]
  exact foldl_patchI32LE_sliceAt_disjoint cb.fixups.toList targetOffs _ cb.bytes off slice hs hdisj

#trjitt_verify_axioms applyX64Rel32Fixups_size
#trjitt_verify_axioms sliceAt_applyX64Rel32Fixups_disjoint

end Trjitt.Backend.X64Emit
