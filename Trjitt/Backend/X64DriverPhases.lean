import Trjitt.Backend.X64DriverTableEmit

/-!
# The sequential driver, phase by phase

`layout 1` is one function of two hundred lines. Here each phase is a definition of its own and
each loop a recursion on the iteration count, so the emitter state in front of every hot block,
every out-of-compute descriptor and every shared helper has a name. `layout_phases` says the
composition of the phases is `layout 1`.
-/

namespace Trjitt.Backend.X64DriverTotal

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

section Phases

variable (ir : PackedIrProg) (inp : X64Stream.Input)

/-! ## Hot blocks -/

/-- The number of ids the driver reserves: guest pcs, shared helpers, cold descriptors. -/
def fixedIds : Nat := ir.numSlots + 20 + inp.info.coldOocDescs.size

def drvTargets : FixedTargets :=
  { mkFixedTargets ir.numSlots with frameBias := x64FrameBias ir inp.info.cfg }

/-- The out-of-compute target of each block id, `0xFFFFFFFF` when it has no descriptor. -/
def oocMap : Array UInt32 := Id.run do
  let mut arr := Array.replicate inp.headers.size (0xFFFFFFFF : UInt32)
  for i in [:inp.info.coldOocDescs.size] do
    let d := inp.info.coldOocDescs[i]!
    if d.blockId.toNat < arr.size then
      arr := arr.set! d.blockId.toNat ((drvTargets ir inp).coldOocBase + i.toUInt32)
  return arr

/-- The state behind the prologue, in front of block 0. -/
def hotStart : EmitState :=
  let tableBytes := if inp.info.hasCallReg then ir.numSlots * 4 else 0
  let fixupsPerBlock := if inp.info.hasCallReg then 7 else 6
  let init : EmitState := {
    cb           := CodeBuf.emptyWithCapacity
      (byteCap := ir.numSlots * 20 + inp.headers.size * 48 + tableBytes + 6144)
      (fixupCap := inp.headers.size * fixupsPerBlock + 128)
    targets      := drvTargets ir inp
    targetOffs   := Array.replicate (fixedIds ir inp) 0
    coldRawPool  := ColdPool.init ir.numSlots
    faultDescs   := #[]
    faultStubs   := #[]
    exitStubs    := #[]
    coldDeopts   := #[]
  }
  init.withCb fun b =>
    emitX64Prologue b (resolveJumpTarget (drvTargets ir inp) inp.info.entryPc.toNat)
      (drvTargets ir inp).refreshWinTables
      (if inp.headers.size > 0 then inp.headers[0]!.startPc == inp.info.entryPc else false)
      (drvTargets ir inp).frameBias

/-- The plan hot emission sees: descriptors and tables stripped. -/
def hotPlan : MachPlan :=
  { inp.info with coldOocDescs := #[], faultDescs := #[], callxTable := #[] }

abbrev drvEdges := streamEdges ir inp.headers inp.block

abbrev drvXmm : X64Xmm.Plan := X64Xmm.plan ir inp.headers.size inp.block (drvEdges ir inp)

/-- The planned successor block handed to loop selection. -/
def childAt (i : Nat) : Option MachBlock :=
  if i + 1 < inp.headers.size then some (inp.block (i + 1)) else none

def nextPcAt (i : Nat) : Option Nat :=
  if i + 1 < inp.headers.size then some inp.headers[i + 1]!.startPc.toNat else none

def oocRawAt (i : Nat) : UInt32 :=
  if (inp.block i).blockId.toNat < (oocMap ir inp).size then
    (oocMap ir inp)[(inp.block i).blockId.toNat]! else 0xFFFFFFFF

/-- The out-of-compute target of block `i`. -/
def oocTgtAt (i : Nat) : Option UInt32 :=
  if oocRawAt ir inp i == 0xFFFFFFFF then none else some (oocRawAt ir inp i)

/-- Block `i` hands a private body label to block `i + 1`. -/
def routedAt (i : Nat) : Bool :=
  (drvEdges ir inp)[i]!.reuseNext && i + 1 < inp.headers.size &&
    (oocMap ir inp)[i + 1]! != 0xFFFFFFFF

def childOocAt (i : Nat) : UInt32 :=
  if i + 1 < (oocMap ir inp).size then (oocMap ir inp)[i + 1]! else 0xffffffff

def kindAt (i : Nat) : SliceKind :=
  if (drvEdges ir inp)[i]!.reuseNext then (drvEdges ir inp)[i]!.kind
  else WindowEdges.firstKind (inp.block i)

/-- The state `emitX64Block` is entered with, from the state the previous block left. -/
def blockIn (i : Nat) (s : EmitState) : EmitState :=
  if routedAt ir inp i then s.allocTarget.1 else s

def routeAt (i : Nat) (s : EmitState) : Option (UInt32 × UInt32 × UInt32) :=
  if routedAt ir inp i then
    some (s.allocTarget.2, inp.headers[i + 1]!.blockMaxCu, (oocMap ir inp)[i + 1]!)
  else none

/-- One iteration of the block loop. -/
def hotNext (i : Nat) (r : EmitState × Option UInt32) : EmitState × Option UInt32 :=
  (emitX64Block ir (hotPlan inp) (blockIn ir inp i r.1) i (inp.block i) (nextPcAt inp i)
    (oocTgtAt ir inp i) (kindAt ir inp i) r.2 (routeAt ir inp i r.1) (childOocAt ir inp i)
    (drvXmm ir inp) (childAt inp i),
   (routeAt ir inp i r.1).map Prod.fst)

/-- The state in front of block `i`, and the private label the previous block branches to. -/
def hot : Nat → EmitState × Option UInt32
  | 0 => (hotStart ir inp, none)
  | i + 1 => hotNext ir inp i (hot i)

/-! ## Cold phases -/

/-- One cold deopt slice. -/
def deoptNext (t : ColdDeoptTask) (s0 : EmitState) : EmitState := Id.run do
  let plan := inp.info
  let mut s := s0
  if t.loopOoc.isSome then
    s := s.markTargetHere t.rejoinTgt
    let pc := t.endPc.toNat
    let op := ir.getSlot pc
    s := emitX64Op ir plan s pc op op.maxCu 0 false false
    let dest := resolveJumpTarget (drvTargets ir inp) t.blockEndPc.toNat
    s := s.withCb fun b => emitJmpRelaxFixup b dest
  if let some (miss, after, helper) := t.external then
    s := s.markTargetHere miss
    s := s.withCb fun b => emitJccRelaxFixup (emitCallFixup b helper) .ne after
  s := s.markTargetHere t.targetId
  if let some ooc := t.loopOoc then s := debit s t.blockMaxCu ooc
  let sp := t.startPc.toNat
  let ep := t.endPc.toNat
  let stop := linearDeoptEnd ir sp ep
  let (s0, poolOff, compact) := s.appendColdRun ir sp stop 0
  s := s0
  if compact then
    let cuRefBase : UInt32 :=
      if t.blockMaxCu.toNat ≥ t.cuConsumedBefore.toNat then
        UInt32.ofNat (t.blockMaxCu.toNat - t.cuConsumedBefore.toNat)
      else 0
    s := s.withCb fun b =>
      emitColdTransfer (emitMov32ri b rax poolOff) t.startPc cuRefBase
        (drvTargets ir inp).coldDeoptStepShared (drvTargets ir inp).coldStepCore true
    if stop < ep then
      s := emitX64Op ir plan s stop (ir.getSlot stop) t.blockMaxCu.toNat
        (t.cuConsumedBefore.toNat + (stop - sp)) false false true
  else
    s := emitX64SliceBody ir plan s sp ep t.blockMaxCu.toNat t.cuConsumedBefore.toNat false false true
  s := repairReplay s (X64Xmm.hint (drvXmm ir inp) sp)
  return s.withCb fun b => emitJmpRelaxFixup b t.rejoinTgt

def deoptPhase (st : EmitState) : EmitState :=
  st.coldDeopts.foldl (fun s t => deoptNext ir inp t s) st

/-- The target id of cold descriptor `i`. -/
def oocId (i : Nat) : UInt32 := (drvTargets ir inp).coldOocBase + i.toUInt32

/-- The state in front of cold descriptor `i`. -/
def oocState (st : EmitState) : Nat → EmitState
  | 0 => st
  | i + 1 => emitX64ColdOocDesc ir inp.info (oocState st i) inp.info.coldOocDescs[i]! (oocId ir inp i)

/-- Mid-block landing words, appended to the cold pool. -/
def midPhase (st : EmitState) : EmitState × UInt32 × Array UInt32 :=
  if inp.info.hasCallReg then
    match st with
    | ⟨⟨tgts, toffs, fds, fss, ess, cds, wms, crp, hwl, hws⟩, cb⟩ =>
      let (poolFin, emptyOff, midOffs) := crp.addMidEntriesBy ir inp.targets.size
            (fun pc => inp.targets[pc]! >= X64Stream.midBase)
      (⟨⟨tgts, toffs, fds, fss, ess, cds, wms, poolFin, hwl, hws⟩, cb⟩, emptyOff, midOffs)
  else (st, 0, #[])

/-- One shared stub. -/
def sharedNext (key : SharedStub) (tid : UInt32) (s : EmitState) : EmitState :=
  let s := s.markTargetHere tid
  match key with
  | .singleton wr span => emitSingleton s wr span
  | .window slot wr span => emitProbe s slot wr span
  | .external slot wr span =>
    let other := if slot == 0 then x64Win1 else x64Win0
    let resolver := if wr then (drvTargets ir inp).winExtStore else (drvTargets ir inp).winExtLoad
    resolveExternal (s.withCb fun b => emitPush64 b other) (winHostReg slot) other span resolver
  | .direct callee =>
    s.withCb fun b =>
      let b := emitMov64rm b rax rsp (frameOffCallDepth + 8)
      let b := emitAlu64ri32 b .cmp rax (Int32.ofInt (inp.info.cfg.maxCallDepth - 1 : Nat))
      let b := emitJccFixup b .ae (drvTargets ir inp).directDepthFault
      emitRet (emitX64RsbCallSeq ir.version inp.info.cfg b callee)

def sharedPhase (st : EmitState) : EmitState :=
  let s := st.sharedStubs.toList.foldl (fun s kt => sharedNext ir inp kt.1 kt.2 s) st
  (s.markTargetHere (drvTargets ir inp).directDepthFault).withCb fun b =>
    let b := emitAlu64ri32 b .add rsp 8
    let b := emitMov32ri b rax ExitCode.callDepthExceeded.toUInt32
    emitJmpFixup b (drvTargets ir inp).epilogueCommon

/-- One top-level exit stub. -/
def exitNext (es : ExitStubTask) (s : EmitState) : EmitState :=
  (s.markTargetHere es.targetId).withCb fun b =>
    let b := if es.cuRefund == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 es.cuRefund)
    let b := emitMov32ri b rcx es.haltPc
    let b := emitAlu32rr b .xor rax rax
    emitJmpFixup b (drvTargets ir inp).epilogueCommon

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
    let b := emitMov32ri b rcx ir.numSlots.toUInt32
    let b := emitTest64rr b x64Cu x64Cu
    let jgOff := b.bytes.size
    let b := emitJccRel8 b .g 0
    let b := emitMov32ri b rax ExitCode.outOfCompute.toUInt32
    let b := emitJmpFixup b (drvTargets ir inp).epilogueCommon
    let ovrOff := b.bytes.size
    let delta : Int := (ovrOff : Int) - ((jgOff + 2 : Nat) : Int)
    let b := b.withBytes fun bytes => bytes.set! (jgOff + 1) (Int8.ofInt delta).toUInt8
    let b := emitAlu64ri32 b .sub x64Cu 1
    let b := emitMov32ri b rax ExitCode.executionOverrun.toUInt32
    emitJmpFixup b (drvTargets ir inp).epilogueCommon

def epiloguePhase (st : EmitState) : EmitState :=
  (st.markTargetHere (drvTargets ir inp).epilogueCommon).withCb emitX64EpilogueCommon

def faultSharedPhase (st : EmitState) : EmitState :=
  (st.markTargetHere (drvTargets ir inp).faultShared).withCb fun b =>
    emitX64FaultShared b (drvTargets ir inp)

def oocPurePhase (st : EmitState) : EmitState :=
  (unpackColdArgs st (drvTargets ir inp).oocPureShared (drvTargets ir inp).oocPureWide).withCb
    fun b => emitX64OocPureShared b (drvTargets ir inp)

def refreshPhase (st : EmitState) : EmitState :=
  (st.markTargetHere (drvTargets ir inp).refreshWinTables).withCb fun b =>
    emitRet (emitX64InitRegionTables ir.version inp.info.cfg b rdi frameOffRoWinTbl
      frameOffWrWinTbl rsi)

def loadPhase (st : EmitState) : EmitState :=
  (st.markTargetHere (drvTargets ir inp).translateLoad).withCb fun b =>
    emitX64TranslateHelper ir.version inp.info.cfg false
      (emitX64ExtFast false b (frameOffCtx + 16)) none

def storePhase (st : EmitState) : EmitState :=
  (st.markTargetHere (drvTargets ir inp).translateStore).withCb fun b =>
    emitX64TranslateHelper ir.version inp.info.cfg true
      (emitX64ExtFast true b (frameOffCtx + 16)) (some (drvTargets ir inp).refreshWinTables)

def syscallPhase (st : EmitState) : EmitState :=
  if inp.info.hasSyscalls then
    (st.markTargetHere (drvTargets ir inp).syscallTramp).withCb fun b =>
      emitX64SyscallTramp b (drvTargets ir inp)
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
    ((((unpackColdArgs st (drvTargets ir inp).coldOocStepShared
      (drvTargets ir inp).oocStepWide).withCb fun b =>
        emitX64ColdOocEntry b (drvTargets ir inp).coldStepCore).markTargetHere
          (drvTargets ir inp).coldDeoptStepShared).withCb fun b =>
            emitX64ColdDeoptEntry b (drvTargets ir inp).coldStepCore)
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
        (drvTargets ir inp).epilogueCommon (midConfig ir inp) crp.words.size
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
def pcTablePhase (emptyWordOff : UInt32) (midSlotWordOffs : Array UInt32) (st : EmitState) :
    EmitState :=
  let st := st.markTargetHere (drvTargets ir inp).pcTable
  let numSlots := ir.numSlots
  let n := inp.headers.size
  let callx := inp.targets
  let headers := inp.headers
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
              if id < n then headers[id]!.startPc else pc.toUInt32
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
def sOoc (i : Nat) : EmitState := oocState ir inp (sDeopt ir inp) i
def sMid : EmitState × UInt32 × Array UInt32 := midPhase ir inp (sOoc ir inp inp.info.coldOocDescs.size)
def sShared : EmitState := sharedPhase ir inp (sMid ir inp).1
def sExit : EmitState := exitPhase ir inp (sShared ir inp)
def sFault : EmitState := faultPhase ir inp (sExit ir inp)
def sOverrun : EmitState := overrunPhase ir inp (sFault ir inp)
def sEpilogue : EmitState := epiloguePhase ir inp (sOverrun ir inp)
def sFaultShared : EmitState := faultSharedPhase ir inp (sEpilogue ir inp)
def sOocPure : EmitState := oocPurePhase ir inp (sFaultShared ir inp)
def sRefresh : EmitState := refreshPhase ir inp (sOocPure ir inp)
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
  pcTablePhase ir inp (sMid ir inp).2.1 (sMid ir inp).2.2 (sPool ir inp)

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

/-- The block the loop carries into iteration `i`. -/
def blockOpt (inp : X64Stream.Input) (i : Nat) : Option MachBlock :=
  if i < inp.headers.size then some (inp.block i) else none

/-- **The phases compose to `layout 1`.** -/
theorem layout_phases (ir : PackedIrProg) (inp : X64Stream.Input) :
    layout 1 ir inp =
      (((sEnd ir inp).cb, finalOffs ir inp (sEnd ir inp)),
        (sHot ir inp).cb.bytes.size.toUInt32) := by
  rcases inp with ⟨plan, headers, callx, getBlock⟩
  unfold layout
  dsimp (config := {zeta := false}) only
  extract_lets n numSlots src targets numColdOoc initTargetsCount arr blockOocMap tableBytes
    fixupsPerBlock initCb initState entryTgt fallthroughEntry st34 edges xmm hotP planP body route
    emit cut st33 hotEnd s3 tasks st32 s2 st31 depthFault s1 maxD stubs st30 s0 exitStubs st29 st28
    st27 st26 st25 st24 st23 st22 st21 st20 st19 st18 st17 st16 st15 s14 st14 s13 st13 s12 st12
    runs st11 st10 st9 st8 s7 st7 midCfg s6 st6 st5 faultDescs st4 st3 pool st2 st1 groups tail st0
    offs1 overrun offs
  generalize hinp : (⟨plan, headers, callx, getBlock⟩ : X64Stream.Input) = inp
  have hT : targets = drvTargets ir inp := by subst hinp; rfl
  have h34 : st34 = hotStart ir inp := by subst hinp; rfl
  -- hot blocks
  have h33 : st33 = sHot ir inp := by
    have key := forIn_range_states inp.headers.size
      (fun i => ((hot ir inp i).1, (hot ir inp i).2, blockOpt inp i))
    subst hinp
    change (forIn [0:headers.size] (st34, none, if 0 < headers.size then some (getBlock 0) else none)
      _ : Id _).run.1 = _
    rw [h34]
    refine congrArg Prod.fst (key _ ?_)
    intro i hi
    have hb : blockOpt ⟨plan, headers, callx, getBlock⟩ i = some (getBlock i) := by
      simp only [blockOpt]; rw [ite_eq_left hi]
    simp only [hb, Option.getD_some]
    cases hr : routedAt ir ⟨plan, headers, callx, getBlock⟩ i with
    | true =>
      have hr' : (edges[i]!.reuseNext && decide (i + 1 < n) && blockOocMap[i + 1]! != 4294967295) = true := hr
      rw [ite_eq_left hr']
      have e : hot ir ⟨plan, headers, callx, getBlock⟩ (i + 1) = hotNext ir ⟨plan, headers, callx, getBlock⟩ i (hot ir ⟨plan, headers, callx, getBlock⟩ i) := rfl
      rw [e]
      simp only [hotNext, blockIn, routeAt, hr, ↓reduceIte]
      rfl
    | false =>
      have hr' : ¬ (edges[i]!.reuseNext && decide (i + 1 < n) && blockOocMap[i + 1]! != 4294967295) = true := by
        intro h; exact absurd (hr.symm.trans h) (by decide)
      rw [ite_eq_right hr']
      have e : hot ir ⟨plan, headers, callx, getBlock⟩ (i + 1) = hotNext ir ⟨plan, headers, callx, getBlock⟩ i (hot ir ⟨plan, headers, callx, getBlock⟩ i) := rfl
      rw [e]
      simp only [hotNext, blockIn, routeAt, hr, Bool.false_eq_true, ↓reduceIte]
      rfl
  -- deopt slices
  have h32 : st32 = deoptPhase ir inp st33 := by
    subst hinp
    refine forIn_array_foldl (fun s t => deoptNext ir ⟨plan, headers, callx, getBlock⟩ t s) _ ?_ _ _
    intro t s
    unfold deoptNext
    simp only [← hT]
    cases h1 : t.loopOoc <;> cases h2 : t.external <;>
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte] <;>
      (split <;> first | rfl | (split <;> rfl))
  -- cold descriptors
  have h31 : st31 = oocState ir inp st32 numColdOoc := by
    subst hinp
    exact forIn_range_states numColdOoc (oocState ir ⟨plan, headers, callx, getBlock⟩ st32) _
      (fun i _ => rfl)
  have h1 : s1 = (midPhase ir inp st31).1 := by subst hinp; rfl
  have h30 : st30 = sharedPhase ir inp s1 := by
    subst hinp
    change Id.run _ = _
    simp only [Id.run_bind, Id.run_pure]
    rw [forIn_hashMap_foldl
      (fun s kt => sharedNext ir ⟨plan, headers, callx, getBlock⟩ kt.1 kt.2 s) stubs _ ?_ s1]
    · rfl
    rintro ⟨key, tid⟩ s
    cases key <;> rfl
  have h29 : st29 = faultPhase ir inp (exitPhase ir inp st30) := by
    subst hinp
    have e1 := forIn_array_foldl (fun s e => exitNext ir ⟨plan, headers, callx, getBlock⟩ e s) _
      (fun a s => rfl) st30.exitStubs st30
    have e2 := fun s : EmitState => forIn_array_foldl
      (fun s e => faultNext ir ⟨plan, headers, callx, getBlock⟩ e s) _
      (fun a s => rfl) s.faultStubs s
    refine Eq.trans ?_ (e2 _)
    unfold exitPhase
    rw [← e1]
    rfl
  -- shared runtime code
  have h27 : st27 = overrunPhase ir inp st29 := by subst hinp; rfl
  have h25 : st25 = epiloguePhase ir inp st27 := by subst hinp; rfl
  have h23 : st23 = faultSharedPhase ir inp st25 := by subst hinp; rfl
  have h21 : st21 = oocPurePhase ir inp st23 := by subst hinp; rfl
  have h19 : st19 = refreshPhase ir inp st21 := by subst hinp; rfl
  have h17 : st17 = loadPhase ir inp st19 := by subst hinp; rfl
  have h15 : st15 = storePhase ir inp st17 := by subst hinp; rfl
  have h14 : st14 = syscallPhase ir inp st15 := by subst hinp; rfl
  have h13 : st13 = extLoadPhase ir inp st14 := by subst hinp; rfl
  have h12 : st12 = extStorePhase ir inp st13 := by subst hinp; rfl
  have h8 : st8 = runEntryPhase ir inp st12 := by subst hinp; rfl
  have h7 : st7 = midEntryPhase ir inp st8 := by subst hinp; rfl
  have h6 : st6 = corePhase ir inp (hasRuns st12) st7 := by subst hinp; rfl
  have h4 : st4 = faultTablePhase ir inp st6 := by subst hinp; rfl
  have h2 : st2 = poolPhase ir inp st4 := by subst hinp; rfl
  have h0 : st0 = pcTablePhase ir inp (midPhase ir inp st31).2.1 (midPhase ir inp st31).2.2 st2 := by
    subst hinp; rfl
  have ho : offs = finalOffs ir inp st0 := by subst hinp; rfl
  have hE : st0 = sEnd ir inp := by
    unfold sEnd sPool sFaultTable sCore sMidEntry sRunEntry sExtStore sExtLoad sSyscall sStore
      sLoad sRefresh sOocPure sFaultShared sEpilogue sOverrun sFault sExit sShared sMid sOoc sDeopt
    have hn : numColdOoc = inp.info.coldOocDescs.size := by subst hinp; rfl
    rw [h0, h2, h4, h6, h7, h8, h12, h13, h14, h15, h17, h19, h21, h23, h25, h27, h29, h30, h1, h31,
      h32, h33, hn]
  rw [← h33, ← hE, ← ho]

#trjitt_verify_axioms layout_phases

end Trjitt.Backend.X64DriverTotal
