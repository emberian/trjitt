import Trjitt.Backend.X64PlanDefs
import Trjitt.Backend.X64DriverTableEmit

/-!
# The sequential driver, phase by phase

`layout 1` is one function of two hundred lines. Here each phase is a definition of its own and
each loop a recursion on the iteration count, so the emitter state in front of every hot block,
every door and every shared helper has a name. `layout_phases` says the
composition of the phases is `layout 1`.
-/

namespace Trjitt.Backend.X64DriverTotal
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.ColdOp
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- The number of ids the driver reserves: guest pcs and shared helpers. -/
def fixedIds (ir : PackedIrProg) (_inp : X64Stream.Input) : Nat := ir.numSlots + 21

section Phases

variable (ir : PackedIrProg) (inp : X64Stream.Input)

/-! ## Hot blocks -/

/-- Upper bound of reserved + inline-callee-prologue ids. -/
def proBound : Nat := fixedIds ir inp + (drvPro ir inp).2

/-- Upper bound of reserved + prologue + indirect-call door ids. -/
def doorBound : Nat := proBound ir inp + inp.headers.size

/-- The state behind the prologue, in front of block 0. -/
def hotStart : EmitState :=
  let tableBytes := if inp.info.hasCallReg then ir.numSlots * 4 else 0
  let fixupsPerBlock := if inp.info.hasCallReg then 7 else 6
  let init : EmitState := {
    cb           := CodeBuf.emptyWithCapacity
      (byteCap := ir.numSlots * 20 + inp.headers.size * 48 + tableBytes + 6144)
      (fixupCap := inp.headers.size * fixupsPerBlock + 128)
    targets      := drvTargets ir inp
    targetOffs   := Array.replicate (doorBound ir inp) 0
    coldRawPool  := ColdPool.init ir.numSlots
    faultDescs   := #[]
    faultStubs   := #[]
    exitStubs    := #[]
    coldDeopts   := #[]
    hasWinExtLoad  := answersMem inp.info.cfg inp.info.hasSyscalls
    hasWinExtStore := answersMem inp.info.cfg inp.info.hasSyscalls
  }
  init.withCb (emitX64Entry ir (drvTargets ir inp) (resolveJumpTarget (drvTargets ir inp) inp.info.entryPc.toNat)
    (if inp.headers.size > 0 then inp.headers[0]!.startPc == inp.info.entryPc && (proIdAt ir inp 0).isNone else false))

/-- The plan hot emission sees: descriptors and tables stripped. -/
def hotPlan : MachPlan :=
  { inp.info with coldOocDescs := #[], faultDescs := #[], callxTable := #[] }

def nextPcAt (i : Nat) : Option Nat :=
  if i + 1 < inp.headers.size && (proIdAt ir inp (i + 1)).isNone then
    some inp.headers[i + 1]!.startPc.toNat else none

/-- The state `emitX64Block` is entered with, from the state the previous block left. -/
def blockIn (i : Nat) (s : EmitState) : EmitState :=
  if routedAt ir inp i then s.allocTarget.1 else s

def routeAt (i : Nat) (s : EmitState) : Option (UInt32 × Meter.At) :=
  if routedAt ir inp i then
    some (s.allocTarget.2, (drvMeter ir inp)[i + 1]!)
  else none

/-- One iteration of the block loop. -/
def hotNext (i : Nat) (r : EmitState × Option UInt32) : EmitState × Option UInt32 :=
  (emitX64Block ir (hotPlan inp) (blockIn ir inp i r.1) i (inp.block i) (nextPcAt ir inp i)
    (drvMeter ir inp)[i]! (kindAt ir inp i) r.2 (routeAt ir inp i r.1)
    (drvXmm ir inp) (proIdAt ir inp i) true,
   (routeAt ir inp i r.1).map Prod.fst)

/-- The state in front of block `i`, and the private label the previous block branches to. -/
def hot : Nat → EmitState × Option UInt32
  | 0 => (hotStart ir inp, none)
  | i + 1 => hotNext ir inp i (hot i)

/-! ## Cold phases -/

/-- One cold deopt slice, or a second look at the meter. -/
def deoptNext (t : ColdDeoptTask) (s0 : EmitState) : EmitState := Id.run do
  let plan := inp.info
  let mut s := s0
  s := s.markTargetHere t.targetId
  if let some mark := t.look then
    s := s.withCb fun b => emitJmpRelaxFixup (emitJccRelaxFixup (emitAlu64ri32 b .cmp x64Cu mark) .l
      (drvTargets ir inp).oocPureShared) t.rejoinTgt
  else
    let sp := t.startPc.toNat
    let ep := t.endPc.toNat
    let (s0, poolOff, compact) := if linearDeoptEnd ir sp ep == ep then s.appendColdRun ir sp ep 0 else (s, 0, false)
    s := s0
    if compact then
      s := s.withCb fun b =>
        emitDeoptTransfer (emitMov32ri b rax poolOff) t.startPc (t.paid - t.cuConsumedBefore.toNat)
          (drvTargets ir inp).coldDeoptStepShared (drvTargets ir inp).coldStepCore
    else
      s := emitX64SliceBody ir plan s sp ep t.paid t.cuConsumedBefore.toNat false false true
    s := repairReplay s (X64Xmm.hint (drvXmm ir inp) sp)
    s := s.withCb fun b => emitJmpRelaxFixup b t.rejoinTgt
  return s

def deoptPhase (st : EmitState) : EmitState :=
  st.coldDeopts.foldl (fun s t => deoptNext ir inp t s) st

/-- Mid-block landing words, appended to the cold pool. -/
def midPhase (st : EmitState) : EmitState × UInt32 × Array UInt32 :=
  if inp.info.hasCallReg then
    match st with
    | ⟨⟨tgts, toffs, fds, fss, ess, cds, wms, crp, hwl, hws⟩, cb⟩ =>
      let (poolFin, emptyOff, midOffs) := crp.addMidEntriesBy ir inp.targets.size
            (fun pc => inp.targets[pc]! >= X64Stream.midBase)
      (⟨⟨tgts, toffs, fds, fss, ess, cds, wms, poolFin, hwl, hws⟩, cb⟩, emptyOff, midOffs)
  else (st, 0, #[])

/-- What the pc table has for block `i`: its label, or a door in front of it that sets the meter. -/
def doorNext (i : Nat) (r : EmitState × Array UInt32) : EmitState × Array UInt32 :=
  if (drvMeter ir inp)[i]!.phi == 0 then (r.1, r.2.push inp.headers[i]!.startPc) else
    let id := (proBound ir inp + i).toUInt32
    ((r.1.markTargetHere id).withCb fun b =>
      emitJmpRelaxFixup (emitAlu64ri32 b .add x64Cu (Int32.ofInt (drvMeter ir inp)[i]!.phi)) inp.headers[i]!.startPc,
     r.2.push id)

/-- The state in front of the door of block `i`, and the table's entries before it. -/
def doorState (st : EmitState) : Nat → EmitState × Array UInt32
  | 0 => (st, #[])
  | i + 1 => doorNext ir inp i (doorState st i)

def doorsPhase (st : EmitState) : EmitState × Array UInt32 :=
  if inp.info.hasCallReg then doorState ir inp st inp.headers.size else (st, #[])

/-- One shared stub. -/
def sharedNext (key : SharedStub) (tid : UInt32) (s : EmitState) : EmitState :=
  let s := s.markTargetHere tid
  match key with
  | .singleton wr span => emitSingleton s wr span (drvTargets ir inp).epilogueTested 256
  | .window slot wr span => emitProbe s slot wr span
  | .mem k deepest =>
    s.withCb fun b =>
      X64MemCall.emit b k deepest s.targets.frameBias s.targets.winExtLoad s.targets.winExtStore
        (s.targets.directProFor k.callee.toNat)
  | .multi3 f q d =>
    s.withCb fun b =>
      emitJmpFixup (emitX64List b (X64FundedMulti3.Native.stubBytes q
        (Int32.ofInt s.targets.frameBias) d)) (s.targets.directProFor f.toNat)
  | .div64 f d =>
    s.withCb fun b =>
      emitJmpFixup (emitX64List b (X64FundedWide.shared s.targets.div64 s.targets.frameBias f.toNat d)) (s.targets.directProFor f.toNat)
  | .callx step maxD textVaddr numSlots => s.withCb fun b => emitX64CallxStub b step maxD textVaddr numSlots s.targets

def sharedPhase (st : EmitState) : EmitState :=
  let s := (stubList st).foldl (fun s kt => sharedNext ir inp kt.1 kt.2 s) st
  (s.markTargetHere (drvTargets ir inp).directDepthFault).withCb fun b =>
    let b := emitAlu64ri32 b .add rsp 8
    let b := emitMov32ri b rax ExitCode.callDepthExceeded.toUInt32
    emitJmpFixup b (drvTargets ir inp).epilogueTested

/-- One top-level exit stub. -/
def exitNext (es : ExitStubTask) (s : EmitState) : EmitState :=
  (s.markTargetHere es.targetId).withCb fun b =>
    let b := if es.cuRefund == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 es.cuRefund)
    let b := emitMov32ri b rcx es.haltPc
    let b := emitAlu32rr b .xor rax rax
    emitJmpFixup b (drvTargets ir inp).epilogueTested

/-- One trap stub. -/
def faultNext (fs : FaultStubTask) (s : EmitState) : EmitState :=
  (s.markTargetHere fs.targetId).withCb fun b =>
    let b := if fs.refundHigh == 0 then b
      else emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 fs.refundHigh)
    let b := emitMov32ri b rax fs.faultIdx
    emitJmpFixup b (drvTargets ir inp).faultShared

def exitPhase (st : EmitState) : EmitState :=
  st.exitStubs.foldl (fun s e => exitNext ir inp e s) st

def faultPhase (st : EmitState) : EmitState :=
  st.faultStubs.foldl (fun s f => faultNext ir inp f s) st

/-! ## Shared runtime code -/

def overrunPhase (st : EmitState) : EmitState :=
  (st.markTargetHere (drvTargets ir inp).overrunStub).withCb fun b =>
    let shift := runtimeShift st (drvTargets ir inp) inp.info.hasCallReg
    alignCodeBuf (emitOverrun b ir.numSlots (drvTargets ir inp)) shift.1 32 epilogueLead (min 85 shift.2)

/-- In front of the epilogue: the test every exit but a system call's comes through. -/
def testedPhase (st : EmitState) : EmitState :=
  (st.markTargetHere (drvTargets ir inp).epilogueTested).withCb fun b => emitEpilogueTest b (drvTargets ir inp).epilogueCommon

/-- The way out of a guest without units. -/
def oocPurePhase (st : EmitState) : EmitState :=
  (st.markTargetHere (drvTargets ir inp).oocPureShared).withCb emitOocExit

def epiloguePhase (st : EmitState) : EmitState :=
  (st.markTargetHere (drvTargets ir inp).epilogueCommon).withCb emitX64EpilogueCommon

def faultSharedPhase (st : EmitState) : EmitState :=
  (st.markTargetHere (drvTargets ir inp).faultShared).withCb fun b =>
    emitX64FaultShared b (drvTargets ir inp) (drvTargets ir inp).epilogueTested

def refreshPhase (st : EmitState) : EmitState :=
  (st.markTargetHere (drvTargets ir inp).refreshWinTables).withCb fun b =>
    alignCodeBuf (emitRet (emitX64InitRegionTables ir.version inp.info.cfg b rdi frameOffRoWinTbl
      frameOffWrWinTbl rsi)) (runtimeOrigin st) 16 0 0

def loadPhase (st : EmitState) : EmitState :=
  (st.markTargetHere (drvTargets ir inp).translateLoad).withCb fun b =>
    alignCodeBuf (emitX64TranslateHelper ir.version inp.info.cfg false
      (emitX64ExtFast false b (frameOffCtx + 16)) (some (drvTargets ir inp).refreshWinTables))
      (runtimeOrigin st) 16 0 0

def storePhase (st : EmitState) : EmitState :=
  (st.markTargetHere (drvTargets ir inp).translateStore).withCb fun b =>
    alignCodeBuf (emitX64TranslateHelper ir.version inp.info.cfg true
      (emitX64ExtFast true b (frameOffCtx + 16)) (some (drvTargets ir inp).refreshWinTables))
      (runtimeOrigin st) (if inp.info.hasSyscalls then 32 else 1) 9 0

def syscallPhase (st : EmitState) : EmitState :=
  if inp.info.hasSyscalls then
    ((st.withCb fun b => emitSyscallOoc b (drvTargets ir inp)).markTargetHere (drvTargets ir inp).syscallTramp).withCb fun b =>
      emitX64SyscallTramp (emitSyscallFront inp.info.cfg b (drvTargets ir inp)) (drvTargets ir inp)
  else st

def extLoadPhase (st : EmitState) : EmitState :=
  if st.hasWinExtLoad then
    (st.markTargetHere (drvTargets ir inp).winExtLoad).withCb fun b =>
      emitX64ResolveWindowExtHelper false (emitX64ExtFast false b (frameOffCtx + 24))
  else st

def extStorePhase (st : EmitState) : EmitState :=
  if st.hasWinExtStore then
    (st.markTargetHere (drvTargets ir inp).winExtStore).withCb fun b =>
      emitX64ResolveWindowExtHelper true (emitX64ExtFast true b (frameOffCtx + 24))
  else st

/-- The program has cold runs for the shared stepper. -/
def hasRuns (st : EmitState) : Bool := !st.coldRawPool.refs.isEmpty

def runEntryPhase (st : EmitState) : EmitState :=
  if hasRuns st then
    (st.markTargetHere (drvTargets ir inp).coldDeoptStepShared).withCb fun b => emitDeoptEntry b (drvTargets ir inp).coldStepCore
  else st

def midEntryPhase (st : EmitState) : EmitState :=
  if inp.info.hasCallReg then
    (st.markTargetHere (drvTargets ir inp).coldMidShared).withCb fun b =>
      emitX64ColdMidEntry b (drvTargets ir inp).coldStepCore
  else st

def midConfig : Option X64ColdMidConfig :=
  if inp.info.hasCallReg then
    some {
      ver := ir.version, cfg := inp.info.cfg, numSlots := ir.numSlots,
      hasSyscalls := inp.info.hasSyscalls, pcTableTgt := (drvTargets ir inp).pcTable,
      coldMidTgt := (drvTargets ir inp).coldMidShared,
      coldStepCoreTgt := (drvTargets ir inp).coldStepCore,
      syscallTrampTgt := (drvTargets ir inp).syscallTramp,
      overrunStubTgt := (drvTargets ir inp).overrunStub
    }
  else none

/-- The shared cold stepper. -/
def corePhase (runs : Bool) (st : EmitState) : EmitState :=
  if runs || inp.info.hasCallReg then
    match st.markTargetHere (drvTargets ir inp).coldStepCore with
    | ⟨⟨tgts, toffs0, fds, fss, ess, cds, wms, crp, hwl, hws⟩, cb0⟩ =>
      let (cbStep, offsStep) := emitX64ColdStepperCore cb0 toffs0 (drvTargets ir inp).coldRawPool
        (drvTargets ir inp).translateLoad (drvTargets ir inp).translateStore
        (drvTargets ir inp).epilogueTested (midConfig ir inp) crp.words.size
        (drvTargets ir inp).frameBias
      ⟨⟨tgts, offsStep, fds, fss, ess, cds, wms, crp, hwl, hws⟩, cbStep⟩
  else st

/-! ## Data -/

def faultTablePhase (st : EmitState) : EmitState :=
  let st := st.markTargetHere (drvTargets ir inp).faultTable
  let faultDescs := st.faultDescs
  st.withCb fun b =>
    faultDescs.foldl (fun acc fd =>
      ((acc.emitU32LE fd.haltPc).emitU16LE fd.cuRefund).emitU8 fd.exitCode |>.emitU8 fd.auxInfo) b

def poolPhase (st : EmitState) : EmitState :=
  let st := st.markTargetHere (drvTargets ir inp).coldRawPool
  let coldRawPool := st.coldRawPool
  st.withCb fun b => (b.emitByteArray coldRawPool.words).emitByteArray coldRawPool.refs

/-- The indirect-call table. -/
def pcTablePhase (doors : Array UInt32) (emptyWordOff : UInt32) (midSlotWordOffs : Array UInt32) (st : EmitState) :
    EmitState :=
  let st := st.markTargetHere (drvTargets ir inp).pcTable
  let numSlots := ir.numSlots
  let n := inp.headers.size
  let callx := inp.targets
  if inp.info.hasCallReg then
    st.withCb fun b => Id.run do
      let groups := (numSlots + 255) / 256
      let base := b.bytes.size
      let mut cb := b.emitByteArray (Trjitt.ElfReloc.zeroByteArray (4 * groups))
      for group in [:groups] do
        let offset := (cb.bytes.size - base).toUInt32
        cb := cb.withBytes fun bytes =>
          Trjitt.FastByteSlab.baWriteU32LE bytes (base + 4 * group) offset
        let mut tail : Array UInt32 := #[]
        for pc in [group*256 : group*256+256] do
          let entry := if pc < callx.size then callx[pc]! else 0
          let value := if entry == 0 then 0x40000000 ||| emptyWordOff
            else if entry < X64Stream.midBase then
              let id := entry-1
              (if id < n then doors[id]! else pc.toUInt32) &&& 0x3fffffff
            else
              let p := entry - X64Stream.midBase
              0x40000000 ||| (if p < midSlotWordOffs.size then midSlotWordOffs[p]! else emptyWordOff)
          if value >= 0x40000000 && value < 0x4000ff00 then
            cb := cb.emitU16LE value.toUInt16
          else
            cb := cb.emitU16LE (0xff00 + tail.size.toUInt16)
            tail := tail.push value
        for value in tail do
          cb := if value >= 0x40000000 then cb.emitU32LE value else emitPcTableFixup cb value
      return cb
  else st

/-- Without an indirect-call table, unbound pcs are sent to the overrun stub. -/
def finalOffs (st : EmitState) : Array UInt32 :=
  if inp.info.hasCallReg then st.targetOffs else Id.run do
    let mut offs := st.targetOffs
    let overrun := offs[(drvTargets ir inp).overrunStub.toNat]!
    for pc in [:ir.numSlots] do
      if offs[pc]! == 0 then offs := offs.set! pc overrun
    return offs

/-! ## Composition -/

def sHot : EmitState := (hot ir inp inp.headers.size).1
def sDeopt : EmitState := deoptPhase ir inp (sHot ir inp)
def sMid : EmitState × UInt32 × Array UInt32 := midPhase ir inp (sDeopt ir inp)
def sDoors : EmitState × Array UInt32 := doorsPhase ir inp (sMid ir inp).1
def sShared : EmitState := sharedPhase ir inp (sDoors ir inp).1
def sExit : EmitState := exitPhase ir inp (sShared ir inp)
def sFault : EmitState := faultPhase ir inp (sExit ir inp)
def sOverrun : EmitState := overrunPhase ir inp (sFault ir inp)
def sTested : EmitState := testedPhase ir inp (sOverrun ir inp)
def sOocPure : EmitState := oocPurePhase ir inp (sTested ir inp)
def sEpilogue : EmitState := epiloguePhase ir inp (sOocPure ir inp)
def sFaultShared : EmitState := faultSharedPhase ir inp (sEpilogue ir inp)
def sRefresh : EmitState := refreshPhase ir inp (sFaultShared ir inp)
def sLoad : EmitState := loadPhase ir inp (sRefresh ir inp)
def sStore : EmitState := storePhase ir inp (sLoad ir inp)
def sSyscall : EmitState := syscallPhase ir inp (sStore ir inp)
def sExtLoad : EmitState := extLoadPhase ir inp (sSyscall ir inp)
def sExtStore : EmitState := extStorePhase ir inp (sExtLoad ir inp)
def sRunEntry : EmitState := runEntryPhase ir inp (sExtStore ir inp)
def sMidEntry : EmitState := midEntryPhase ir inp (sRunEntry ir inp)
def sCore : EmitState := corePhase ir inp (hasRuns (sExtStore ir inp)) (sMidEntry ir inp)
def sFaultTable : EmitState := faultTablePhase ir inp (sCore ir inp)
def sPool : EmitState := poolPhase ir inp (sFaultTable ir inp)
def sEnd : EmitState :=
  pcTablePhase ir inp (sDoors ir inp).2 (sMid ir inp).2.1 (sMid ir inp).2.2 (sPool ir inp)

end Phases

/-! ## Loops as recursion -/

/-- A `yield`-only loop over `[0, n)` that follows the states `g 0, g 1, …` ends in `g n`. -/
theorem forIn_range_states {β : Type} (n : Nat) (g : Nat → β)
    (f : Nat → β → Id (ForInStep β)) (hs : ∀ i, i < n → f i (g i) = pure (.yield (g (i + 1)))) :
    (forIn [0:n] (g 0) f : Id β).run = g n := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have key : ∀ m k, k + m = n →
      (forIn (List.range' k m 1) (g k) f : Id β).run = g n := by
    intro m
    induction m with
    | zero => intro k hk; rw [show k = n by omega]; rfl
    | succ m ih =>
      intro k hk
      rw [List.range'_succ, List.forIn_cons, hs k (by omega)]
      exact ih (k + 1) (by omega)
  have := key n 0 (by omega)
  simpa [Std.Legacy.Range.size] using this

theorem forIn_list_foldl {α β : Type} (g : β → α → β) (f : α → β → Id (ForInStep β))
    (hs : ∀ a s, f a s = pure (.yield (g s a))) (l : List α) (init : β) :
    (forIn l init f : Id β).run = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => rw [List.forIn_cons, hs]; exact ih _

theorem forIn_array_foldl {α β : Type} (g : β → α → β) (f : α → β → Id (ForInStep β))
    (hs : ∀ a s, f a s = pure (.yield (g s a))) (xs : Array α) (init : β) :
    (forIn xs init f : Id β).run = xs.foldl g init := by
  rw [← Array.forIn_toList, forIn_list_foldl g f hs, Array.foldl_toList]

theorem forIn_hashMap_foldl {α β γ : Type} [BEq α] [Hashable α] (g : γ → α × β → γ)
    (m : Std.HashMap α β) (f : α × β → γ → Id (ForInStep γ))
    (hs : ∀ a s, f a s = pure (.yield (g s a))) (init : γ) :
    (forIn m init f : Id γ).run = m.toList.foldl g init := by
  rw [Std.HashMap.forIn_eq_forIn_toList]
  exact forIn_list_foldl g f hs _ _

/-- The table phase with the writer that the layout keeps. -/
def writePhase (ir : PackedIrProg) (inp : X64Stream.Input) (write : Array UInt32 → CodeBuf → CodeBuf) (doors : Array UInt32) (st : EmitState) : EmitState :=
  let st := st.markTargetHere (drvTargets ir inp).pcTable
  if inp.info.hasCallReg then st.withCb (write doors) else st

theorem midStage_fst (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState) :
    (midStage inp.info.hasCallReg (midTable ir inp.headers.size inp.targets) st).1 = (midPhase ir inp st).1 := by
  unfold midStage midPhase
  split <;> rfl

theorem midStage_write (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState) (doors : Array UInt32) :
    writePhase ir inp (midStage inp.info.hasCallReg (midTable ir inp.headers.size inp.targets) st).2 doors =
      pcTablePhase ir inp doors (midPhase ir inp st).2.1 (midPhase ir inp st).2.2 := by
  funext s
  unfold writePhase pcTablePhase midStage midPhase
  dsimp only
  split <;> rfl

/-- **The phases compose to `layout 1`.** -/
theorem layout_phases (ir : PackedIrProg) (inp : X64Stream.Input) :
    layout 1 ir inp =
      (((sEnd ir inp).cb, finalOffs ir inp (sEnd ir inp)),
        (sHot ir inp).cb.bytes.size.toUInt32) := by
  rcases inp with ⟨plan, headers, callx, getBlock⟩
  let inp : X64Stream.Input := ⟨plan, headers, callx, getBlock⟩
  have hHot :
      (Id.run do
        let plan := hotPlan inp
        let mut s := hotStart ir inp
        let mut body := none
        for i in [0:headers.size] do
          let blk := getBlock i
          let nextStart? :=
            if i + 1 < headers.size && (X64DirectPro.proIdAt (drvPro ir inp).1 headers (i + 1)).isNone then
              some headers[i + 1]!.startPc.toNat
            else none
          let edge := (drvEdges ir inp)[i]!
          let mut route := none
          if edge.reuseNext && i+1 < headers.size then
            let (s', dest) := s.allocTarget
            s := s'
            route := some (dest, (drvMeter ir inp)[i+1]!)
          let kind := if edge.reuseNext then edge.kind else WindowEdges.firstKind blk
          let proId? := X64DirectPro.proIdAt (drvPro ir inp).1 headers i
          s := emitX64Block ir plan s i blk nextStart? (drvMeter ir inp)[i]! kind body route
            (xmm := drvXmm ir inp) (proId? := proId?) (invertNext := true)
          body := route.map Prod.fst
        return s) = sHot ir inp := by
    have key := forIn_range_states inp.headers.size
      (fun i => ((hot ir inp i).1, (hot ir inp i).2))
    refine congrArg Prod.fst (key _ ?_)
    intro i hi
    cases hr : routedAt ir inp i with
    | true =>
      have hr' : ((drvEdges ir inp)[i]!.reuseNext && decide (i + 1 < headers.size)) = true := hr
      change (if ((drvEdges ir inp)[i]!.reuseNext && decide (i + 1 < headers.size)) = true then _ else _) = _
      rw [ite_eq_left hr']
      have e : hot ir inp (i + 1) = hotNext ir inp i (hot ir inp i) := rfl
      rw [e]
      simp only [hotNext, blockIn, routeAt, hr, ↓reduceIte]
      rfl
    | false =>
      have hr' : ¬ ((drvEdges ir inp)[i]!.reuseNext && decide (i + 1 < headers.size)) = true := by
        intro h; exact absurd (hr.symm.trans h) (by decide)
      change (if ((drvEdges ir inp)[i]!.reuseNext && decide (i + 1 < headers.size)) = true then _ else _) = _
      rw [ite_eq_right hr']
      have e : hot ir inp (i + 1) = hotNext ir inp i (hot ir inp i) := rfl
      rw [e]
      simp only [hotNext, blockIn, routeAt, hr, Bool.false_eq_true, ↓reduceIte]
      rfl
  have hDeopt : ∀ st0 : EmitState,
      (Id.run do
        let mut s := st0
        let tasks := s.coldDeopts
        for t in tasks do
          s := s.markTargetHere t.targetId
          if let some mark := t.look then
            s := s.withCb fun b => emitJmpRelaxFixup (emitJccRelaxFixup (emitAlu64ri32 b .cmp x64Cu mark) .l (drvTargets ir inp).oocPureShared) t.rejoinTgt
          else
            let sp := t.startPc.toNat
            let ep := t.endPc.toNat
            let (s0, poolOff, compact) :=
              if linearDeoptEnd ir sp ep == ep then s.appendColdRun ir sp ep 0 else (s, 0, false)
            s := s0
            if compact then
              s := s.withCb fun b =>
                emitDeoptTransfer (emitMov32ri b rax poolOff) t.startPc (t.paid - t.cuConsumedBefore.toNat)
                  (drvTargets ir inp).coldDeoptStepShared (drvTargets ir inp).coldStepCore
            else
              s := emitX64SliceBody ir plan s sp ep t.paid t.cuConsumedBefore.toNat false false true
            s := repairReplay s (X64Xmm.hint (drvXmm ir inp) sp)
            s := s.withCb fun b => emitJmpRelaxFixup b t.rejoinTgt
        return s) = deoptPhase ir inp st0 := by
    intro st0
    refine forIn_array_foldl (fun s t => deoptNext ir inp t s) _ ?_ _ _
    intro t s
    unfold deoptNext
    cases hlook : t.look with
    | some mark => simp only [hlook, Id.run_pure, Id.run_bind]
    | none =>
      simp only [hlook, Id.run_pure, Id.run_bind]
      split <;> split <;> rfl
  have hDoors : ∀ st0 : EmitState,
      (if !plan.hasCallReg then (st0, #[]) else Id.run do
        let mut s := st0
        let mut doors := Array.emptyWithCapacity headers.size
        for i in [0:headers.size] do
          let phi := (drvMeter ir inp)[i]!.phi
          let pc := headers[i]!.startPc
          if phi == 0 then doors := doors.push pc else
            let id := (proBound ir inp + i).toUInt32
            s := (s.markTargetHere id).withCb fun b => emitJmpRelaxFixup (emitAlu64ri32 b .add x64Cu (Int32.ofInt phi)) pc
            doors := doors.push id
        return (s, doors)) = doorsPhase ir inp st0 := by
    intro st0
    unfold doorsPhase
    cases hcr : plan.hasCallReg with
    | false => rfl
    | true =>
      change (Id.run do
        let mut s := st0
        let mut doors := Array.emptyWithCapacity headers.size
        for i in [0:headers.size] do
          let phi := (drvMeter ir inp)[i]!.phi
          let pc := headers[i]!.startPc
          if phi == 0 then doors := doors.push pc else
            let id := (proBound ir inp + i).toUInt32
            s := (s.markTargetHere id).withCb fun b => emitJmpRelaxFixup (emitAlu64ri32 b .add x64Cu (Int32.ofInt phi)) pc
            doors := doors.push id
        return (s, doors)) = doorState ir inp st0 headers.size
      have key := forIn_range_states headers.size (doorState ir inp st0)
      refine key _ ?_
      intro i _
      change (if ((drvMeter ir inp)[i]!.phi == 0) = true then _ else _) =
        pure (ForInStep.yield (doorNext ir inp i (doorState ir inp st0 i)))
      unfold doorNext
      split <;> simp only [*, ↓reduceIte, Bool.false_eq_true] <;> rfl
  have hShared : ∀ st0 : EmitState,
      (Id.run do
        let depthFault := (drvTargets ir inp).directDepthFault
        let mut s := st0
        let stubs := stubList s
        for (key, tid) in stubs do
          s := s.markTargetHere tid
          match key with
          | .singleton wr span => s := emitSingleton s wr span (drvTargets ir inp).epilogueTested 256
          | .window slot wr span => s := emitProbe s slot wr span
          | .mem k deepest =>
            s := s.withCb fun b =>
              X64MemCall.emit b k deepest s.targets.frameBias s.targets.winExtLoad s.targets.winExtStore
                (s.targets.directProFor k.callee.toNat)
          | .multi3 f q d =>
            s := s.withCb fun b =>
              emitJmpFixup (emitX64List b (X64FundedMulti3.Native.stubBytes q
                (Int32.ofInt s.targets.frameBias) d)) (s.targets.directProFor f.toNat)
          | .div64 f d =>
            s := s.withCb fun b =>
              emitJmpFixup (emitX64List b (X64FundedWide.shared s.targets.div64 s.targets.frameBias f.toNat d)) (s.targets.directProFor f.toNat)
          | .callx step maxD textVaddr numSlots =>
            s := s.withCb fun b => emitX64CallxStub b step maxD textVaddr numSlots s.targets
        s := s.markTargetHere depthFault
        return s.withCb fun b =>
          let b := emitAlu64ri32 b .add rsp 8
          let b := emitMov32ri b rax ExitCode.callDepthExceeded.toUInt32
          emitJmpFixup b (drvTargets ir inp).epilogueTested) = sharedPhase ir inp st0 := by
    intro st0
    change Id.run _ = _
    simp only [Id.run_bind, Id.run_pure]
    rw [forIn_list_foldl (fun s kt => sharedNext ir inp kt.1 kt.2 s) _ ?_ (stubList st0) st0]
    · rfl
    rintro ⟨key, tid⟩ s
    cases key <;> rfl
  have hFault : ∀ st0 : EmitState,
      (Id.run do
        let mut s := st0
        let exitStubs := s.exitStubs
        for es in exitStubs do
          s := s.markTargetHere es.targetId
          s := s.withCb fun b =>
            let b := if es.cuRefund == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 es.cuRefund)
            let b := emitMov32ri b rcx es.haltPc
            let b := emitAlu32rr b .xor rax rax
            emitJmpFixup b (drvTargets ir inp).epilogueTested
        let faultStubs := s.faultStubs
        for fs in faultStubs do
          s := s.markTargetHere fs.targetId
          s := s.withCb fun b =>
            let b := if fs.refundHigh == 0 then b
              else emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 fs.refundHigh)
            let b := emitMov32ri b rax fs.faultIdx
            emitJmpFixup b (drvTargets ir inp).faultShared
        return s) = faultPhase ir inp (exitPhase ir inp st0) := by
    intro st0
    have e1 := forIn_array_foldl (fun s e => exitNext ir inp e s) _
      (fun a s => rfl) st0.exitStubs st0
    have e2 := fun s : EmitState => forIn_array_foldl
      (fun s e => faultNext ir inp e s) _
      (fun a s => rfl) s.faultStubs s
    refine Eq.trans ?_ (e2 _)
    unfold exitPhase
    rw [← e1]
    rfl
  let tail (stH stF : EmitState) (last : EmitState → EmitState) :
      (CodeBuf × Array UInt32) × UInt32 :=
    let s1 := overrunPhase ir inp stF
    let s2 := testedPhase ir inp s1
    let s3 := oocPurePhase ir inp s2
    let s4 := epiloguePhase ir inp s3
    let s5 := faultSharedPhase ir inp s4
    let s6 := refreshPhase ir inp s5
    let s7 := loadPhase ir inp s6
    let s8 := storePhase ir inp s7
    let s9 := syscallPhase ir inp s8
    let s10 := extLoadPhase ir inp s9
    let s11 := extStorePhase ir inp s10
    let s12 := runEntryPhase ir inp s11
    let s13 := midEntryPhase ir inp s12
    let s14 := corePhase ir inp (hasRuns s11) s13
    let s15 := faultTablePhase ir inp s14
    let s16 := poolPhase ir inp s15
    let st := last s16
    ((st.cb, finalOffs ir inp st), stH.cb.bytes.size.toUInt32)
  have hL : layout 1 ir inp =
      let stH := (Id.run do
        let plan := hotPlan inp
        let mut s := hotStart ir inp
        let mut body := none
        for i in [0:headers.size] do
          let blk := getBlock i
          let nextStart? :=
            if i + 1 < headers.size && (X64DirectPro.proIdAt (drvPro ir inp).1 headers (i + 1)).isNone then
              some headers[i + 1]!.startPc.toNat
            else none
          let edge := (drvEdges ir inp)[i]!
          let mut route := none
          if edge.reuseNext && i+1 < headers.size then
            let (s', dest) := s.allocTarget
            s := s'
            route := some (dest, (drvMeter ir inp)[i+1]!)
          let kind := if edge.reuseNext then edge.kind else WindowEdges.firstKind blk
          let proId? := X64DirectPro.proIdAt (drvPro ir inp).1 headers i
          s := emitX64Block ir plan s i blk nextStart? (drvMeter ir inp)[i]! kind body route
            (xmm := drvXmm ir inp) (proId? := proId?) (invertNext := true)
          body := route.map Prod.fst
        return s)
      let stD := (Id.run do
        let mut s := stH
        let tasks := s.coldDeopts
        for t in tasks do
          s := s.markTargetHere t.targetId
          if let some mark := t.look then
            s := s.withCb fun b => emitJmpRelaxFixup (emitJccRelaxFixup (emitAlu64ri32 b .cmp x64Cu mark) .l (drvTargets ir inp).oocPureShared) t.rejoinTgt
          else
            let sp := t.startPc.toNat
            let ep := t.endPc.toNat
            let (s0, poolOff, compact) :=
              if linearDeoptEnd ir sp ep == ep then s.appendColdRun ir sp ep 0 else (s, 0, false)
            s := s0
            if compact then
              s := s.withCb fun b =>
                emitDeoptTransfer (emitMov32ri b rax poolOff) t.startPc (t.paid - t.cuConsumedBefore.toNat)
                  (drvTargets ir inp).coldDeoptStepShared (drvTargets ir inp).coldStepCore
            else
              s := emitX64SliceBody ir plan s sp ep t.paid t.cuConsumedBefore.toNat false false true
            s := repairReplay s (X64Xmm.hint (drvXmm ir inp) sp)
            s := s.withCb fun b => emitJmpRelaxFixup b t.rejoinTgt
        return s)
      let pMid := midStage plan.hasCallReg (midTable ir headers.size callx) stD
      let pDoors := (if !plan.hasCallReg then (pMid.1, #[]) else Id.run do
        let mut s := pMid.1
        let mut doors := Array.emptyWithCapacity headers.size
        for i in [0:headers.size] do
          let phi := (drvMeter ir inp)[i]!.phi
          let pc := headers[i]!.startPc
          if phi == 0 then doors := doors.push pc else
            let id := (proBound ir inp + i).toUInt32
            s := (s.markTargetHere id).withCb fun b => emitJmpRelaxFixup (emitAlu64ri32 b .add x64Cu (Int32.ofInt phi)) pc
            doors := doors.push id
        return (s, doors))
      let stSh := (Id.run do
        let depthFault := (drvTargets ir inp).directDepthFault
        let mut s := pDoors.1
        let stubs := stubList s
        for (key, tid) in stubs do
          s := s.markTargetHere tid
          match key with
          | .singleton wr span => s := emitSingleton s wr span (drvTargets ir inp).epilogueTested 256
          | .window slot wr span => s := emitProbe s slot wr span
          | .mem k deepest =>
            s := s.withCb fun b =>
              X64MemCall.emit b k deepest s.targets.frameBias s.targets.winExtLoad s.targets.winExtStore
                (s.targets.directProFor k.callee.toNat)
          | .multi3 f q d =>
            s := s.withCb fun b =>
              emitJmpFixup (emitX64List b (X64FundedMulti3.Native.stubBytes q
                (Int32.ofInt s.targets.frameBias) d)) (s.targets.directProFor f.toNat)
          | .div64 f d =>
            s := s.withCb fun b =>
              emitJmpFixup (emitX64List b (X64FundedWide.shared s.targets.div64 s.targets.frameBias f.toNat d)) (s.targets.directProFor f.toNat)
          | .callx step maxD textVaddr numSlots =>
            s := s.withCb fun b => emitX64CallxStub b step maxD textVaddr numSlots s.targets
        s := s.markTargetHere depthFault
        return s.withCb fun b =>
          let b := emitAlu64ri32 b .add rsp 8
          let b := emitMov32ri b rax ExitCode.callDepthExceeded.toUInt32
          emitJmpFixup b (drvTargets ir inp).epilogueTested)
      let stF := (Id.run do
        let mut s := stSh
        let exitStubs := s.exitStubs
        for es in exitStubs do
          s := s.markTargetHere es.targetId
          s := s.withCb fun b =>
            let b := if es.cuRefund == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 es.cuRefund)
            let b := emitMov32ri b rcx es.haltPc
            let b := emitAlu32rr b .xor rax rax
            emitJmpFixup b (drvTargets ir inp).epilogueTested
        let faultStubs := s.faultStubs
        for fs in faultStubs do
          s := s.markTargetHere fs.targetId
          s := s.withCb fun b =>
            let b := if fs.refundHigh == 0 then b
              else emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 fs.refundHigh)
            let b := emitMov32ri b rax fs.faultIdx
            emitJmpFixup b (drvTargets ir inp).faultShared
        return s)
      tail stH stF (writePhase ir inp pMid.2 pDoors.2) := rfl
  have hMid := fun st => midStage_fst ir inp st
  have hWrite := fun st doors => midStage_write ir inp st doors
  rw [hL]
  simp only [hHot, hDeopt, show ∀ st, (midStage plan.hasCallReg (midTable ir headers.size callx) st).1 = (midPhase ir inp st).1 from hMid,
    show ∀ st doors, writePhase ir inp (midStage plan.hasCallReg (midTable ir headers.size callx) st).2 doors =
      pcTablePhase ir inp doors (midPhase ir inp st).2.1 (midPhase ir inp st).2.2 from hWrite, hDoors, hShared, hFault]
  rfl

#trjitt_verify_axioms layout_phases

end Trjitt.Backend.X64DriverTotal
