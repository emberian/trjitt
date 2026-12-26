import Trjitt.Ir.FastFrontend
import Trjitt.Backend.FastFinalize

/-! Function-local x86-64 emission. The runtime and all functions use the
same guest register assignment and uniform native call frame as eager code.
Only the cold resolver crosses the SysV ABI. -/
namespace Trjitt.Backend.X64Lazy
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Emit.X64Encoder
open X64IsaLemmas X64Emit X64CodeBuf X64EmitOps

/-- Classify opcodes by decoding an exemplar for each version. The common
    exemplar uses width 16 so both endian opcodes decode when enabled.
    The resulting four tables are closed terms, shared by all scans. -/
inductive Check where
  | invalid | call | callx | divisor | endian | plain | store | jump | wide | shift32 | shift64 | exit
  deriving BEq

@[noinline] def straightClasses (ver : Version) : ByteArray := Id.run do
  let mut classes := ByteArray.emptyWithCapacity 256
  for op in [:256] do
    let probe := ByteArray.mk #[op.toUInt8, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    let kind : Check := match decodeAtWithMode ver probe 0 ver.staticSyscalls with
      | .ok (.ldx ..) | .ok (.alu32Reg ..) | .ok (.alu64Reg ..) => .plain
      | .ok (.stx ..) | .ok (.stImm ..) => .store
      | .ok (.lddw ..) => .wide
      | .ok (.ja ..) | .ok (.jcc64Imm ..) | .ok (.jcc64Reg ..)
      | .ok (.jcc32Imm ..) | .ok (.jcc32Reg ..) => .jump
      | .ok .exit => .exit
      | .ok (.alu32Imm .lsh ..) | .ok (.alu32Imm .rsh ..) | .ok (.alu32Imm .arsh ..) => .shift32
      | .ok (.alu64Imm .lsh ..) | .ok (.alu64Imm .rsh ..) | .ok (.alu64Imm .arsh ..) => .shift64
      | .ok (.alu32Imm a ..) | .ok (.alu64Imm a ..) =>
        match a with
        | .div | .mod | .sdiv | .smod => .divisor
        | _ => .plain
      | .ok (.callSyscall ..) | .ok (.callImm ..) => .call
      | .ok (.callReg ..) => .callx
      | .ok (.endian ..) => .endian
      | .error _ => .invalid
    classes := classes.push kind.ctorIdx.toUInt8
  return classes

-- A match with four identical applications is optimized into a dynamic
-- call, rebuilding the table for each ELF. Keep a single shared array.
def tables : Array ByteArray :=
  #[straightClasses .v0, straightClasses .v1, straightClasses .v2, straightClasses .v3]

def classes (ver : Version) := tables[ver.ctorIdx]!

/-- Run the same decoder and static checks without materializing IR slots.
    In a successfully decoded stream the only zero opcode is the second
    half of LDDW. This lets us check forward edges in one pass. On any
    failure the caller uses the full verifier for canonical error order. -/
def scan (ver : Version) (text tags : ByteArray) (n : Nat) :
    Nat → Nat → BitSet → Option BitSet
  | 0, _, bs => some bs
  | fuel+1, pc, bs =>
    if pc >= n then some bs else
    let raw := Trjitt.FastByteSlab.baReadU64LE text (8*pc)
    let kind := tags.get! raw.toUInt8.toNat
    let regs := (raw >>> 8).toUInt8
    let dst := regs &&& 15
    let next := pc+1
    let imm := (raw >>> 32).toUInt32
    if regs >= 0xb0 then none
    else if dst >= 10 then
      if dst == 10 && (kind == Check.store.ctorIdx.toUInt8 ||
          (raw.toUInt8 == 0x07 && ver.manualStackFrameBump && imm &&& 63 == 0)) then
        scan ver text tags n fuel next bs
      else none
    else if kind == Check.plain.ctorIdx.toUInt8 || kind == Check.store.ctorIdx.toUInt8 then
      scan ver text tags n fuel next bs
    else if kind == Check.wide.ctorIdx.toUInt8 then
      if next >= n || text.get! (8*next) != 0 then none
      else scan ver text tags n fuel (pc+2) bs
    else if kind == Check.jump.ctorIdx.toUInt8 ||
        (kind == Check.call.ctorIdx.toUInt8 && regs >>> 4 == 1) then
      let call := kind == Check.call.ctorIdx.toUInt8
      let off := if call then (Int32.ofUInt32 imm).toInt
                 else (Int16.ofUInt16 (raw >>> 16).toUInt16).toInt
      let dest := (next : Int) + off
      let bs := if next < n then bs.set next else bs
      if dest < 0 || dest.toNat >= n || text.get! (8*dest.toNat) == 0 then
        -- A v3 call out of the text traps at runtime. One into an LDDW is refused.
        if call && ver.staticSyscalls && (dest < 0 || dest.toNat >= n) then scan ver text tags n fuel next bs else none
      else scan ver text tags n fuel next (bs.set dest.toNat)
    else if kind == Check.exit.ctorIdx.toUInt8 || kind == Check.call.ctorIdx.toUInt8 ||
        (kind == Check.callx.ctorIdx.toUInt8 &&
          (if ver.callxUsesDst then true else if ver.callxUsesSrc then regs < 0xa0 else imm < 10)) then
      scan ver text tags n fuel next (if next < n then bs.set next else bs)
    else if (kind == Check.shift32.ctorIdx.toUInt8 && imm < 32) ||
        (kind == Check.shift64.ctorIdx.toUInt8 && imm < 64) ||
        (kind == Check.divisor.ctorIdx.toUInt8 && imm != 0) ||
        (kind == Check.endian.ctorIdx.toUInt8 && (imm == 16 || imm == 32 || imm == 64)) then
      scan ver text tags n fuel next bs
    else none

/-- Exposed separately so differential tests can detect any valid input
    routed to the diagnostic verifier. -/
def scan? (ver : Version) (text : ByteArray) (entry : Nat) : Option BitSet :=
  let n := text.size / 8
  if text.size % 8 == 0 && entry < n then
    scan ver text (classes ver) n n 0 (((BitSet.empty n).set 0).set entry)
  else none

def verify (ver : Version) (cfg : AgaveConfig) (text : ByteArray) (entry : Nat) :
    Except VerifyError PackedIrProg := do
  let n := text.size / 8
  let leaders ← match scan? ver text entry with
    | some bs => pure bs
    | none => do
      -- Preserve canonical error ordering. If the ISA grows before the
      -- table is updated, even the diagnostic path never lifts slots.
      let prog ← verifyProgramWithConfig ver text entry cfg
      let mut bs := BitSet.empty n
      for i in [:n] do
        if prog.isLeader[i]! then bs := bs.set i
      pure bs
  return ⟨ver, cfg, entry, n, ByteArray.empty, leaders, text⟩

def initial (n : Nat) : EmitState :=
  { targets := { mkFixedTargets n with skip := n }
    targetOffs := Array.replicate 32 0
    cb := CodeBuf.emptyWithCapacity 2048 0 128
    faultDescs := #[], faultStubs := #[], exitStubs := #[], coldDeopts := #[] }

def probeId (n : Nat) (wr : Bool) (w : MemWidth) : UInt32 :=
  (n + (if wr then 24 else 20) + match w with
    | .b1 => 0 | .b2 => 1 | .b4 => 2 | .b8 => 3).toUInt32

/-- Enter with the target PC in EDX. The fast lookup is a two-level array
    of immutable entry points with aligned, release-published pointers.
    x86 loads have acquire ordering. A miss saves all guest caller-saves.
    Slow entries are requested only when a block's CU check fails. -/
def resolver (st : EmitState) (owner callback table : UInt64) (slow : Bool) : EmitState :=
  let (st, miss) := st.allocTarget
  let (st, failed) := st.allocTarget
  let ep := st.targets.epilogueCommon
  let st := if slow then st else st.withCb fun b =>
    let b := emitMov64ri b rax table
    let b := emitMov32rr b rcx rdx
    let b := emitShift32imm b .shr rcx 8
    let b := emitMov64rmSib b rax rax rcx ⟨3, by decide⟩
    let b := emitJccFixup (emitTest64rr b rax rax) .e miss
    let b := emitMov32rr b rcx rdx
    let b := emitAlu32ri32 b .and rcx 255
    let b := emitMov64rmSib b rax rax rcx ⟨3, by decide⟩
    let b := emitJccFixup (emitTest64rr b rax rax) .e miss
    emitJmpReg b rax
  let st := (st.markTargetHere miss).withCb fun b =>
    let regs := [rdi, rsi, r8, r9, r10, r11, rdx, rcx]
    let b := regs.foldl emitPush64 b
    let b := emitMov64ri b rdi owner
    let b := emitMov32rr b rsi rdx
    let b := emitMov32ri b rdx (if slow then 1 else 0)
    let b := emitCallReg (emitMov64ri b rax callback) rax
    let b := regs.reverse.foldl emitPop64 b
    let b := emitJccFixup (emitTest64rr b rax rax) .e failed
    emitJmpReg b rax
  (st.markTargetHere failed).withCb fun b =>
    emitJmpFixup (emitMov32ri (emitMov32rr b rcx rdx) rax 0xffffffff) ep

def callThunk (st : EmitState) (ir : PackedIrProg) (indirect : Bool) (dest : UInt32) : EmitState :=
  let t := st.targets
  let (st, invalid) := st.allocTarget
  let st := st.withCb fun b =>
    let b := emitMov64rm b rax rsp (frameOffCallDepth + 8)
    let b := emitAlu64ri32 b .cmp rax (Int32.ofInt (ir.cfg.maxCallDepth - 1))
    let b := emitJccFixup b .ae t.directDepthFault
    let b := if !indirect then b else
      let b := emitImm64Compact b rax ir.cfg.textVaddr
      let b := emitAlu64rr b .sub rdx rax
      let b := emitJccFixup b .b invalid
      let b := emitShift64imm b .shr rdx 3
      let b := emitImm64Compact b rax ir.numSlots.toUInt64
      let b := emitAlu64rr b .cmp rdx rax
      let b := emitJccFixup b .ae invalid
      emitMov64rm b rax rsp (frameOffCallDepth + 8)
    emitJmpFixup (emitX64CalleeFrame 5 (callFrameStep ir.version ir.cfg) b) dest
  (st.markTargetHere invalid).withCb fun b =>
    let b := emitAlu64ri32 b .add rsp 8
    emitJmpFixup (emitMov32ri b rax ExitCode.invalidCallTarget.toUInt32) t.epilogueCommon

-- The three remaining fixed slots cover reads, writes and mixed runs.
def runProbe (n : Nat) (access : UInt8) : UInt32 :=
  (n + 28 + access.toNat).toUInt32

/-- RDX is the lowest virtual address, EAX the span, ECX the first PC
    and remaining debit. Only side-effect-free probes are speculative. In particular
    never translate a wider store through COW. On a miss restore the CU
    and restart at the first access in the precise single-step cache. -/
def emitRunProbe (st : EmitState) (access : UInt8) : EmitState :=
  let (st, miss) := st.allocTarget
  let (st, external) := st.allocTarget
  let slow := st.targets.coldStepCore
  let ext := if access == 1 then st.targets.coldOocStepShared else st.targets.coldDeoptStepShared
  let tbl := if access == 1 then frameOffRoWinTbl else frameOffWrWinTbl
  let st := st.withCb fun b =>
    let b := emitPush64 b rcx
    -- Check the exclusive end without carrying into another region.
    let b := emitAlu32rr b .add rax rdx
    let b := emitJccFixup b .b external
    let b := emitMov64rr b rcx rdx
    let b := emitShift64imm b .shr rcx 32
    let b := emitAlu32ri32 b .cmp rcx 4
    let b := emitJccFixup b .a external
    let b := emitShift32imm b .shl rcx 4
    let b := emitAdd64rm b rcx rsp (frameOffEntryRsp + 16)
    let b := emitJccFixup (emitCmp64rm b rax rcx (tbl + 8)) .a external
    let b := if access != 3 then b else
      let b := emitJccFixup (emitCmp64rm b rax rcx (frameOffRoWinTbl + 8)) .a miss
      let b := emitMov64rm b rax rcx frameOffRoWinTbl
      emitJccFixup (emitCmp64rm b rax rcx frameOffWrWinTbl) .ne miss
    emitRet (emitPop64 (emitAdd64rm b rdx rcx tbl) rcx)
  let st := (st.markTargetHere external).withCb fun b =>
    -- Recover span modulo 2^32. The external resolver also checks wrap
    -- and rejects pending COW without invoking the host.
    let b := emitAlu32rr b .sub rax rdx
    let b := emitMov32rr b rcx rax
    let b := emitCallFixup (emitMov64rr b rax rdx) ext
    let b := emitJccFixup (emitTest64rr b rax rax) .e miss
    emitRet (emitPop64 (emitMov64rr b rdx rax) rcx)
  (st.markTargetHere miss).withCb fun b =>
    let b := emitPop64 b rdx
    let b := emitAlu64ri32 b .add rsp 8
    let b := emitShift32imm (emitMov32rr b rcx rdx) .shr rcx 22
    let b := emitAlu64rr b .add x64Cu rcx
    emitJmpFixup (emitAlu32ri32 b .and rdx 0x3fffff) slow

/-- Construct the per-program helpers on first execution. -/
@[export trjitt_lazy_runtime]
def runtime (ir : PackedIrProg) (owner callback table : UInt64) : ByteArray × Array UInt32 := Id.run do
  let mut st := initial 0
  let t := st.targets
  st := st.withCb fun b =>
    let b := emitX64Prologue b 0 t.refreshWinTables true 0
    emitMov32ri b rdx ir.entryPc.toUInt32
  st := resolver (st.markTargetHere t.pcTable) owner callback table false
  st := (st.markTargetHere t.oocStepWide).withCb fun b =>
    let b := emitMov32rr b rcx rdx
    let b := emitShift32imm b .shr rcx 22
    let b := emitAlu64rr b .sub x64Cu rcx
    let b := emitJccRel8 b .l 1
    let b := emitRet b
    let b := emitAlu64rr b .add x64Cu rcx
    let b := emitAlu32ri32 b .and rdx 0x3fffff
    emitAlu64ri32 b .add rsp 8
  st := resolver (st.markTargetHere t.coldStepCore) owner callback table true
  st := callThunk (st.markTargetHere t.winExtLoad) ir false t.pcTable
  st := callThunk (st.markTargetHere t.winExtStore) ir true t.pcTable
  st := callThunk (st.markTargetHere t.coldMidShared) ir false 28
  st := (st.markTargetHere 28).withCb fun b => emitJmpReg b rdx
  st := (st.markTargetHere t.oocPureWide).withCb fun b =>
    let b := emitMov64rm b rax rsp frameOffCallDepth
    let b := emitJccFixup (emitTest64rr b rax rax) .e t.epilogueCommon
    emitX64ExitPopRet 5 0 b
  st := (st.markTargetHere t.directDepthFault).withCb fun b =>
    let b := emitAlu64ri32 b .add rsp 8
    emitJmpFixup (emitMov32ri b rax ExitCode.callDepthExceeded.toUInt32) t.epilogueCommon
  st := (st.markTargetHere t.epilogueCommon).withCb emitX64EpilogueCommon
  st := (st.markTargetHere t.refreshWinTables).withCb fun b =>
    emitRet (emitX64InitRegionTables ir.version ir.cfg b rdi frameOffRoWinTbl frameOffWrWinTbl rsi)
  st := (st.markTargetHere t.translateLoad).withCb fun b =>
    emitX64TranslateHelper ir.version ir.cfg false (emitX64ExtFast false b (frameOffCtx + 16))
      (some t.refreshWinTables)
  st := (st.markTargetHere t.translateStore).withCb fun b =>
    emitX64TranslateHelper ir.version ir.cfg true (emitX64ExtFast true b (frameOffCtx + 16))
      (some t.refreshWinTables)
  st := (st.markTargetHere t.syscallTramp).withCb fun b => emitX64SyscallTramp b t
  for wr in [false, true] do
    for w in [MemWidth.b1, .b2, .b4, .b8] do
      st := emitSingleton (st.markTargetHere (probeId 0 wr w)) wr w.bytes.toUInt32 t.epilogueCommon 0
  st := (st.markTargetHere t.coldOocStepShared).withCb fun b =>
    X64ColdStepper.emitX64ResolveWindowExtHelper false (emitX64ExtFast false b (frameOffCtx + 24))
  st := (st.markTargetHere t.coldDeoptStepShared).withCb fun b =>
    X64ColdStepper.emitX64ResolveWindowExtHelper true (emitX64ExtFast true b (frameOffCtx + 24))
  for access in [1, 2, 3] do
    st := emitRunProbe (st.markTargetHere (runProbe 0 access)) access
  st := (st.markTargetHere t.overrunStub).withCb fun b =>
    let b := emitMov32ri b rcx ir.numSlots.toUInt32
    let b := emitJccFixup (emitTest64rr b x64Cu x64Cu) .le t.oocPureShared
    let b := emitAlu64ri32 b .sub x64Cu 1
    emitJmpFixup (emitMov32ri b rax ExitCode.executionOverrun.toUInt32) t.epilogueCommon
  st := (st.markTargetHere t.oocPureShared).withCb fun b =>
    emitJmpFixup (emitMov32ri b rax ExitCode.outOfCompute.toUInt32) t.epilogueCommon
  return (applyX64Rel32Fixups st.cb st.targetOffs, st.targetOffs)

def decoded (ir : PackedIrProg) (pc : Nat) : IrOpView :=
  match decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls with
  | .ok i => .ofInsn i
  | .error _ => .empty

def nextBlock (ir : PackedIrProg) (pc : Nat) : BasicBlock := Id.run do
  let mut stop := pc
  let mut cost := 0
  for _ in [:min 1023 (ir.numSlots - pc)] do
    let opcode := ir.rawText.get! (8*stop)
    stop := stop + (if opcode == 0x18 then 2 else 1)
    cost := cost + 1
    if stop >= ir.numSlots || ir.leaders.test stop || opcode == 0 then break
  return ⟨pc, stop, cost⟩

private def nextBlockLoop (text : ByteArray) (leaders : BitSet) (n : Nat) :
    Nat → Nat → Nat → BasicBlock → BasicBlock
  | 0, stop, cost, b => ⟨b.startPc, stop, cost⟩
  | k + 1, stop, cost, b =>
    let opcode := text.get! (8*stop)
    let stop := stop + (if opcode == 0x18 then 2 else 1)
    if stop >= n || leaders.test stop || opcode == 0 then ⟨b.startPc, stop, cost + 1⟩
    else nextBlockLoop text leaders n k stop (cost + 1) b

private def nextBlockFast (ir : PackedIrProg) (pc : Nat) : BasicBlock :=
  nextBlockLoop ir.rawText ir.leaders ir.numSlots (min 1023 (ir.numSlots - pc)) pc 0 ⟨pc, pc, 0⟩

@[csimp] private theorem nextBlock_eq_fast : nextBlock = nextBlockFast := by
  funext ir pc
  unfold nextBlock nextBlockFast
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.add_one_sub_one, Nat.sub_zero, Nat.div_one]
  generalize min 1023 (ir.numSlots - pc) = k
  suffices ∀ i stop cost, (Id.run do
      let r ← forIn (List.range' i k 1) (stop, cost) fun _ r => do
        let opcode := ir.rawText.get! (8*r.1)
        let stop := r.1 + (if opcode == 0x18 then 2 else 1)
        if (stop >= ir.numSlots || ir.leaders.test stop || opcode == 0) = true then
          pure (ForInStep.done (stop, r.2 + 1))
        else pure (ForInStep.yield (stop, r.2 + 1))
      pure (⟨pc, r.1, r.2⟩ : BasicBlock)) =
      nextBlockLoop ir.rawText ir.leaders ir.numSlots k stop cost ⟨pc, pc, 0⟩ from this 0 pc 0
  induction k with
  | zero => intro i stop cost; rfl
  | succ k ih =>
    intro i stop cost
    rw [nextBlockLoop]
    simp only [List.range'_succ, List.forIn_cons, Id.run, Bind.bind, Pure.pure]
    generalize (stop + if (ir.rawText.get! (8 * stop) == 0x18) = true then 2 else 1) = stop'
    by_cases h : (decide (stop' ≥ ir.numSlots) || ir.leaders.test stop' ||
        ir.rawText.get! (8 * stop) == 0) = true
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, Bool.false_eq_true]
      exact ih _ _ _

def successors (op : IrOpView) (stop : Nat) : List Nat :=
  match op with
  | .exit | .empty => []
  | .ja d => [jumpTargetPc (stop-1) d]
  | .jcc64Imm _ _ d _ | .jcc64Reg _ _ _ d
  | .jcc32Imm _ _ d _ | .jcc32Reg _ _ _ d => [stop, jumpTargetPc (stop-1) d]
  | _ => [stop]

def memory (st : EmitState) (pc refund : Nat) (wr : Bool) (w : MemWidth)
    (base : Reg) (off : Int16) (access : CodeBuf → CodeBuf) : EmitState :=
  let id := probeId st.targets.numSlots wr w
  st.withCb fun b =>
    let b := emitX64WinStart b rdx base (Int32.ofInt off.toInt)
    let b := emitMov32ri b rcx (packColdArgs pc.toUInt32 refund.toUInt32)
    access (emitCallFixup b id)

def emitOp (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (pc refund : Nat) (op : IrOpView) (direct := false) : EmitState :=
  let t := st.targets
  let ordinary := fun (_ : Unit) => emitX64Op ir plan st pc op (refund+1) 0 false false
  let frame := fun (base : Reg) (off : Int16) (w : MemWidth) =>
    base == 10 && fixedFrame4K ir.version ir.cfg &&
    off.toInt ≥ -4096 && off.toInt + w.bytes.toNat ≤ 0
  match op with
  | .ldx w d r off =>
    if frame r off w then st.withCb fun b => emitX64FastFrameLoad b w d off
    else if pc >= 0x400000 then ordinary ()
    else memory st pc refund false w r off fun b => emitX64FastWinLoad b 0 w d 0
  | .stx w r src off =>
    if frame r off w then st.withCb fun b => emitX64FastFrameStoreReg b w src off
    else if pc >= 0x400000 then ordinary ()
    else memory st pc refund true w r off fun b => emitX64FastWinStoreReg b 0 w src 0
  | .stImm w r off imm =>
    if frame r off w then st.withCb fun b => emitX64FastFrameStoreImm b w off imm
    else if pc >= 0x400000 then ordinary ()
    else memory st pc refund true w r off fun b => emitX64FastWinStoreImm b 0 w 0 imm
  | .callImm dest =>
    if dest.toNat >= ir.numSlots || ir.rawText.get! (8 * dest.toNat) == 0 then ordinary ()
    else if direct then st.withCb fun b =>
      emitCallFixup (emitMov32ri (emitLeaRipFixup b rdx dest) rcx pc.toUInt32) t.coldMidShared
    else st.withCb fun b =>
      emitCallFixup (emitMov32ri (emitMov32ri b rdx dest) rcx pc.toUInt32) t.winExtLoad
  | .callReg reg => st.withCb fun b =>
    emitCallFixup (emitMov32ri (emitLoadGuestReg b rdx reg) rcx pc.toUInt32) t.winExtStore
  | .exit => st.withCb fun b => emitJmpFixup (emitMov32ri b rcx pc.toUInt32) t.oocPureWide
  | _ => ordinary ()

def faults (st : EmitState) : EmitState := Id.run do
  let t := st.targets
  let mut s := st
  for f in st.faultStubs do
    s := (s.markTargetHere f.targetId).withCb fun b =>
      emitJmpFixup (emitMov32ri b rax f.faultIdx) t.faultShared
  if !st.faultStubs.isEmpty then
    s := (s.markTargetHere t.faultShared).withCb fun b => emitX64FaultShared b t t.epilogueCommon
    s := (s.markTargetHere t.faultTable).withCb fun b =>
      st.faultDescs.foldl (fun b d =>
        (((b.emitU32LE d.haltPc).emitU16LE d.cuRefund).emitU8 d.exitCode).emitU8 d.auxInfo) b
  return s

def finish (st : EmitState) (labels : Std.HashMap Nat UInt32)
    (base dst : UInt64) (helpers : Array UInt32) : ByteArray := Id.run do
  let t := st.targets
  let mut s := faults st
  -- Local veneers keep fragments position independent even when independently
  -- mapped more than 2 GiB away from the shared runtime. JMP [RIP+0].
  let fs := s.cb.fixupData
  for i in [:fs.size] do
    let (_, id, _) := fs.read i
    if id.toNat < t.numSlots then
      if !labels.contains id.toNat then return ByteArray.empty
    else
      let k := id.toNat - t.numSlots
      if k < 32 && s.targetOffs[k]! == 0 then
        if helpers[k]! == 0 then return ByteArray.empty
        let addr := base + helpers[k]!.toUInt64
        if dst != 0 && addr + 0x70000000 >= dst && addr < dst + 0x70000000 then
          s := s.setTargetOff id (addr - dst).toUInt32.toNat
        else
          s := (s.markTargetHere id).withCb fun b =>
            let b := ((b.emitU8 0xff).emitU8 0x25).emitU32LE 0
            (b.emitU32LE addr.toUInt32).emitU32LE (addr >>> 32).toUInt32
  let offs := s.targetOffs
  let mut bytes := s.cb.bytes
  for i in [:fs.size] do
    let (pos, id, _) := fs.read i
    let dest := if id.toNat < t.numSlots then labels[id.toNat]!
                else offs[id.toNat - t.numSlots]!
    bytes := Trjitt.FastByteSlab.baWriteU32LE bytes pos.toNat (dest - pos - 4)
  return bytes

def debitBlock (s : EmitState) (pc cost : Nat) : EmitState :=
  let t := s.targets
  s.withCb fun b =>
    if pc < 0x400000 then
      emitCallFixup (emitMov32ri b rdx (packColdArgs pc.toUInt32 cost.toUInt32)) t.oocStepWide
    else
    let b := emitAlu64ri32 b .sub x64Cu (Int32.ofInt cost)
    let b := emitJccRel8 b .ge (if cost < 128 then 14 else 17)
    let b := emitAlu64ri32 b .add x64Cu (Int32.ofInt cost)
    emitJmpFixup (emitMov32ri b rdx pc.toUInt32) t.coldStepCore

def collectCompactBlocksLoop (ir : PackedIrProg) (n : Nat) :
    Nat → Nat → Array UInt32 → Array UInt64 → Array UInt32 × Array UInt64
  | 0, _, leaders, blkMeta => (leaders, blkMeta)
  | rem + 1, pc, leaders, blkMeta =>
    if pc >= n then (leaders, blkMeta)
    else
      let block := nextBlock ir pc
      let cost := block.insnCount
      collectCompactBlocksLoop ir n rem block.endPc
        (leaders.push pc.toUInt32)
        (blkMeta.push ((pc.toUInt64 <<< 32) ||| cost.toUInt64))

-- Only decoded ops enter this pass. Calls end blocks, so neither
-- aliases nor a translated pointer can survive a call or a branch.
def written : IrOpView → Reg
  | .alu64Reg _ d _ | .alu64Imm _ d _ | .alu32Reg _ d _ | .alu32Imm _ d _
  | .endian _ d | .lddw d _ | .ldx _ d .. => d
  | _ => 255

-- Use one out-of-range scalar for unknown. The immutable initial
-- array is shared until the first actual alias definition.
def unknownDelta : Int := 32768
def frameRoot : Array Int := (Array.replicate 11 unknownDelta).set! 10 0

def advanceAliases (a : Array Int) (op : IrOpView) : Array Int :=
  let d := (written op).toNat
  if d >= 10 then a else
  let cur := a[d]!
  let next := match op with
    | .alu64Reg .mov _ src => a[src.toNat]!
    -- Fixed frames exclude v2 (reversed immediate subtraction).
    | .alu64Imm .add _ k => if cur == unknownDelta then cur else cur + k.toInt
    | .alu64Imm .sub _ k => if cur == unknownDelta then cur else cur - k.toInt
    | _ => unknownDelta
  if cur == next then a
  else a.set! d (if -32768 ≤ next && next ≤ 32767 then next else unknownDelta)

structure MemAccess where
  base : Reg
  off : Int
  stop : Int
  mode : UInt8

def access? : IrOpView → Option MemAccess
  | .ldx w _ r o => some ⟨r, o.toInt, o.toInt + w.bytes.toNat, 1⟩
  | .stx w r _ o | .stImm w r o _ => some ⟨r, o.toInt, o.toInt + w.bytes.toNat, 2⟩
  | _ => none

structure AccessRun where
  last : Nat
  lo : Int
  hi : Int
  mode : UInt8

/-- Keep RDX live through ordinary arithmetic. Stop at any other
    probe (it could remap memory), scratch clobber, or base definition.
    A load into the base may itself be the last use. -/
def scanRun (ir : PackedIrProg) (pc refund : Nat) (first : MemAccess) : AccessRun := Id.run do
  let mut run : AccessRun := ⟨pc, first.off, first.stop, first.mode⟩
  let mut cur := pc + 1
  for _ in [:refund] do
    let op := decoded ir cur
    if let some m := access? op then
      if m.base != first.base then break
      let lo := min run.lo m.off
      let hi := max run.hi m.stop
      if hi - lo > 4096 then break
      run := ⟨cur, lo, hi, run.mode ||| m.mode⟩
    else if (opClobbersWinRegs op).1 then break
    if written op == first.base then break
    cur := cur + opSlotAdvance op
  return run

/-- `decoded` for loops that match on the op at once, so that no op is allocated. -/
@[inline] private def decodedInline (ir : PackedIrProg) (pc : Nat) : IrOpView :=
  match decodeSlotsFast ir.version ir.rawText pc ir.version.staticSyscalls with
  | .ok i => .ofInsn i
  | .error _ => .empty

private theorem decoded_eq_inline : decoded = decodedInline := by
  funext ir pc
  rw [decoded, decodeSlotsFast_eq, decodedInline]

private def scanRunLoop (ir : PackedIrProg) (base : Reg) :
    Nat → Nat → Nat → Int → Int → UInt8 → AccessRun
  | 0, _, last, lo, hi, mode => ⟨last, lo, hi, mode⟩
  | k + 1, cur, last, lo, hi, mode =>
    let op := decoded ir cur
    -- An access through another base ends the run, one that overwrites the base is its last.
    let mem := fun (r : Reg) (off : Int) (w : MemWidth) (m : UInt8) (_ : Unit) =>
      if r != base then ⟨last, lo, hi, mode⟩ else
      let lo' := min lo off
      let hi' := max hi (off + w.bytes.toNat)
      if hi' - lo' > 4096 then ⟨last, lo, hi, mode⟩
      else if written op == base then ⟨cur, lo', hi', mode ||| m⟩
      else scanRunLoop ir base k (cur + 1) cur lo' hi' (mode ||| m)
    match op with
    | .ldx w _ r o => mem r o.toInt w 1 ()
    | .stx w r _ o | .stImm w r o _ => mem r o.toInt w 2 ()
    | op =>
      if (opClobbersWinRegs op).1 || written op == base then ⟨last, lo, hi, mode⟩
      else scanRunLoop ir base k (cur + opSlotAdvance op) last lo hi mode

private def scanRunFast (ir : PackedIrProg) (pc refund : Nat) (first : MemAccess) : AccessRun :=
  scanRunLoop ir first.base refund (pc + 1) pc first.off first.stop first.mode

@[csimp] private theorem scanRun_eq_fast : scanRun = scanRunFast := by
  funext ir pc refund first
  unfold scanRun scanRunFast
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.add_one_sub_one, Nat.sub_zero, Nat.div_one]
  generalize pc + 1 = cur
  obtain ⟨base, lo, hi, mode⟩ := first
  dsimp only
  generalize pc = last, 0 = i
  induction refund generalizing i cur last lo hi mode with
  | zero => rfl
  | succ k ih =>
    rw [scanRunLoop]
    simp only [List.range'_succ, List.forIn_cons, Id.run, Bind.bind, Pure.pure] at ih ⊢
    cases decoded ir cur <;> dsimp only [access?, opSlotAdvance]
    case ldx w d r o | stx w r d o | stImm w r o d =>
      by_cases h1 : (r != base) = true
      · simp only [h1, ↓reduceIte]
      by_cases h2 : max hi (o.toInt + ↑w.bytes.toNat) - min lo o.toInt > 4096
      · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
      generalize (written _ == base) = c3
      cases c3
      · exact ih ..
      · rfl
    all_goals
      generalize (opClobbersWinRegs _).1 = c1
      generalize (written _ == base) = c2
      cases c1 <;> cases c2 <;> first | rfl | exact ih ..

def emitRunLoop (ir : PackedIrProg) (plan : MachPlan) (fixed : Bool)
    (published : Option BitSet) :
    Nat → Nat → Array Int → AccessRun → EmitState → EmitState × IrOpView
  | 0, _, _, _, s => (s, .empty)
  | refund+1, cur, aliases, active, st => Id.run do
    let mut run := active
    let mut s := st
    let op := decoded ir cur
    let mut lowered := op
    if let some m := access? op then
      let delta := if fixed then aliases[m.base.toNat]! else unknownDelta
      if delta != unknownDelta then
        if delta + m.off ≥ -4096 && delta + m.stop ≤ 0 then
          let adj := Int16.ofInt (delta + m.off)
          lowered := match op with
            | .ldx w d .. => .fastFrameLoad w d adj
            | .stx w _ src _ => .fastFrameStoreReg w src adj
            | .stImm w _ _ k => .fastFrameStoreImm w adj k
            | _ => op
      else if m.base < 10 && cur < 0x400000 then
        if cur > run.last || run.mode == 0 then
          if refund > 0 && written op != m.base then
            run := scanRun ir cur refund m
            if run.last > cur then
              let id := runProbe ir.numSlots run.mode
              s := s.withCb fun b =>
                let b := emitX64WinStart b rdx m.base (Int32.ofInt run.lo)
                let b := emitMov32ri b rax (run.hi - run.lo).toNat.toUInt32
                emitCallFixup (emitMov32ri b rcx (packColdArgs cur.toUInt32 (refund+1).toUInt32)) id
            else run := ⟨0, 0, 0, 0⟩
        if run.mode != 0 && cur ≤ run.last then
          let d := (m.off - run.lo).toNat.toUInt16
          lowered := match op with
            | .ldx w dst r off => .fastWinLoad 0 w dst r off d
            | .stx w r src off => .fastWinStoreReg 0 w r src off d
            | .stImm w r off k => .fastWinStoreImm 0 w r off d k
            | _ => op
    let direct := match op, published with
      | .callImm dest, some done =>
        dest == plan.entryPc || (dest.toNat < ir.numSlots && done.test dest.toNat)
      | _, none => true
      | _, _ => false
    s := emitOp ir plan s cur refund lowered direct
    if refund == 0 then return (s, op)
    let aliases := if fixed then advanceAliases aliases op else aliases
    return emitRunLoop ir plan fixed published refund (cur + opSlotAdvance op) aliases run s

/-! ### The per-instruction loop as compiled

`emitRunLoop` carries its run and emit state in structures, asks `access?` for a description of
each access and hands a rewritten op to `emitOp`, which matches on it again. The compiled loop
matches once, keeps the run in scalar arguments, and appends straight to the code buffer. Only
traps, calls and exits still go through `emitOp`. -/

@[inline] private def isDivision : AluOp → Bool
  | .div | .mod | .sdiv | .smod => true
  | _ => false

@[inline] private def windowCall (ts : EmitTasks) (cb : CodeBuf) (pc refund : Nat) (wr : Bool)
    (w : MemWidth) (base : Reg) (off : Int16) : CodeBuf :=
  let b := emitX64WinStart cb rdx base (Int32.ofInt off.toInt)
  let b := emitMov32ri b rcx (packColdArgs pc.toUInt32 refund.toUInt32)
  emitCallFixup b (probeId ts.targets.numSlots wr w)

@[inline] private def runProbeCall (ir : PackedIrProg) (cb : CodeBuf) (cur refund : Nat)
    (base : Reg) (run : AccessRun) : CodeBuf :=
  let b := emitX64WinStart cb rdx base (Int32.ofInt run.lo)
  let b := emitMov32ri b rax (run.hi - run.lo).toNat.toUInt32
  emitCallFixup (emitMov32ri b rcx (packColdArgs cur.toUInt32 (refund+1).toUInt32))
    (runProbe ir.numSlots run.mode)

private def emitRunLoopFast (ir : PackedIrProg) (plan : MachPlan) (fixed : Bool)
    (published : Option BitSet) :
    Nat → Nat → Array Int → Nat → Int → Int → UInt8 → EmitTasks → CodeBuf → EmitState × IrOpView
  | 0, _, _, _, _, _, _, ts, cb => (⟨ts, cb⟩, .empty)
  | refund+1, cur, aliases, last, lo, hi, mode, ts, cb =>
    let op := decodedInline ir cur
    let next := fun (last : Nat) (lo hi : Int) (mode : UInt8) (ts : EmitTasks) (cb : CodeBuf) =>
      if refund == 0 then ((⟨ts, cb⟩ : EmitState), op)
      else emitRunLoopFast ir plan fixed published refund (cur + opSlotAdvance op)
        (if fixed then inline (advanceAliases aliases op) else aliases) last lo hi mode ts cb
    let access := fun (r : Reg) (off : Int16) (w : MemWidth)
        (frame : Int16 → CodeBuf → CodeBuf) (direct : CodeBuf → CodeBuf)
        (window : UInt16 → CodeBuf → CodeBuf) (m : UInt8) =>
      let single := fun (last : Nat) (lo hi : Int) (mode : UInt8) =>
        if r == 10 && fixedFrame4K ir.version ir.cfg &&
            off.toInt ≥ -4096 && off.toInt + w.bytes.toNat ≤ 0 then
          next last lo hi mode ts (direct cb)
        else if cur >= 0x400000 then
          let ⟨ts, cb⟩ := emitOp ir plan ⟨ts, cb⟩ cur refund op true
          next last lo hi mode ts cb
        else next last lo hi mode ts (window 0 (windowCall ts cb cur refund (m == 2) w r off))
      let delta := if fixed then aliases[r.toNat]! else unknownDelta
      if delta != unknownDelta then
        if delta + off.toInt ≥ -4096 && delta + (off.toInt + w.bytes.toNat) ≤ 0 then
          next last lo hi mode ts (frame (Int16.ofInt (delta + off.toInt)) cb)
        else single last lo hi mode
      else if r < 10 && cur < 0x400000 then
        if cur > last || mode == 0 then
          if refund > 0 && written op != r then
            let run := scanRun ir cur refund ⟨r, off.toInt, off.toInt + w.bytes.toNat, m⟩
            if run.last > cur then
              let cb := runProbeCall ir cb cur refund r run
              if run.mode != 0 then
                next run.last run.lo run.hi run.mode ts (window (off.toInt - run.lo).toNat.toUInt16 cb)
              else
                let ⟨ts, cb⟩ := emitOp ir plan ⟨ts, cb⟩ cur refund op true
                next run.last run.lo run.hi run.mode ts cb
            else single 0 0 0 0
          else single last lo hi mode
        else next last lo hi mode ts (window (off.toInt - lo).toNat.toUInt16 cb)
      else single last lo hi mode
    let slow := fun (direct : Bool) =>
      let ⟨ts, cb⟩ := emitOp ir plan ⟨ts, cb⟩ cur refund op direct
      next last lo hi mode ts cb
    let bias := ts.targets.frameBias
    let branch := fun (cc : Option X64Cond) (off : Int16) (cb : CodeBuf) =>
      let id := resolveJumpTarget ts.targets (jumpTargetPc cur off)
      next last lo hi mode ts (emitLocalBranch cb cc id (boundOffset ⟨ts, cb⟩ id))
    match op with
    | .ldx w d r off =>
      access r off w (fun a b => emitX64FastFrameLoad b w d (x64FrameDisp bias a))
        (fun b => emitX64FastFrameLoad b w d off) (fun a b => emitX64FastWinLoad b 0 w d a) 1
    | .stx w r s off =>
      access r off w (fun a b => emitX64FastFrameStoreReg b w s (x64FrameDisp bias a))
        (fun b => emitX64FastFrameStoreReg b w s off) (fun a b => emitX64FastWinStoreReg b 0 w s a) 2
    | .stImm w r off k =>
      access r off w (fun a b => emitX64FastFrameStoreImm b w (x64FrameDisp bias a) k)
        (fun b => emitX64FastFrameStoreImm b w off k) (fun a b => emitX64FastWinStoreImm b 0 w a k) 2
    | .alu64Imm a d k =>
      if isDivision a then slow true
      else next last lo hi mode ts (emitX64Alu64ImmToBuf ir.version cb a d k 0 0 false false)
    | .alu64Reg a d r =>
      if isDivision a then slow true
      else next last lo hi mode ts (emitX64Alu64RegToBuf cb a d r 0 0 false false)
    | .alu32Imm a d k =>
      if isDivision a then slow true
      else next last lo hi mode ts (emitX64Alu32ImmToBuf ir.version cb a d k 0 0 false false)
    | .alu32Reg a d r =>
      if isDivision a then slow true
      else next last lo hi mode ts (emitX64Alu32RegToBuf ir.version cb a d r 0 0 false false)
    | .lddw d k => next last lo hi mode ts (emitX64Lddw cb d k)
    | .ja off => branch none off cb
    | .jcc64Imm c d off k => branch (some (jmpCondToX64 c)) off (emitX64Cmp64Imm cb c d k)
    | .jcc64Reg c d r off => branch (some (jmpCondToX64 c)) off (emitX64Cmp64Reg cb c d r)
    | .callImm dest => slow <| match published with
      | some done => dest == plan.entryPc || (dest.toNat < ir.numSlots && done.test dest.toNat)
      | none => true
    | _ => slow published.isNone

private theorem emitRunLoop_eq_loop (ir : PackedIrProg) (plan : MachPlan) (fixed : Bool)
    (published : Option BitSet) : ∀ (n cur : Nat) (aliases : Array Int) (run : AccessRun)
      (ts : EmitTasks) (cb : CodeBuf),
    emitRunLoop ir plan fixed published n cur aliases run ⟨ts, cb⟩ =
      emitRunLoopFast ir plan fixed published n cur aliases run.last run.lo run.hi run.mode ts cb := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ refund ih =>
    intro cur aliases run ts cb
    have hr : (refund + 1) - min (refund + 1) (0 + 1) = refund := by omega
    conv => lhs; unfold emitRunLoop
    rw [emitRunLoopFast, ← decoded_eq_inline]
    simp only [inline]
    obtain ⟨last, lo, hi, mode⟩ := run
    generalize decoded ir cur = op
    have back : ∀ cur aliases last lo hi mode ts cb,
        emitRunLoopFast ir plan fixed published refund cur aliases last lo hi mode ts cb =
          emitRunLoop ir plan fixed published refund cur aliases ⟨last, lo, hi, mode⟩ ⟨ts, cb⟩ :=
      fun cur aliases last lo hi mode ts cb => (ih cur aliases ⟨last, lo, hi, mode⟩ ts cb).symm
    cases op
    case alu64Imm a d k | alu64Reg a d k | alu32Imm a d k | alu32Reg a d k =>
      cases a <;> simp only [back, access?, emitOp, emitX64Op, emitAluAt, isDivision, EmitState.withCb,
        Id.run, Pure.pure, ↓reduceIte, Bool.false_eq_true]
    case lddw | ja | jcc64Imm | jcc64Reg =>
      simp only [back, access?, emitOp, emitX64Op, EmitState.withCb, boundOffset,
        opCuMax, machOpMaxCu, IrOpView.maxCu, hr, Id.run, Pure.pure]
    case ldx w d r off | stx w r d off | stImm w r off d =>
      simp only [back, access?, Id.run, Pure.pure]
      generalize (if fixed = true then aliases[r.toNat]! else unknownDelta) = δ
      generalize scanRun ir cur refund _ = run
      generalize emitRunLoop ir plan fixed published refund (cur + _) _ = rec
      by_cases c0 : (refund == 0) = true
      all_goals
        simp only [c0, ↓reduceIte, Bool.false_eq_true]
        by_cases f1 : (r == 10 && fixedFrame4K ir.version ir.cfg && decide (off.toInt ≥ -4096) &&
            decide (off.toInt + ↑w.bytes.toNat ≤ 0)) = true
        all_goals
          by_cases f2 : cur ≥ 0x400000
          all_goals
            by_cases c1 : (δ != unknownDelta) = true
            · simp only [c1, ↓reduceIte]
              by_cases c2 : (decide (δ + off.toInt ≥ -4096) &&
                  decide (δ + (off.toInt + ↑w.bytes.toNat) ≤ 0)) = true
              · simp only [c2, ↓reduceIte]
                rfl
              · simp only [c2, ↓reduceIte, Bool.false_eq_true, emitOp, memory, EmitState.withCb,
                  f1, f2] <;> rfl
            · simp only [c1, ↓reduceIte, Bool.false_eq_true]
              by_cases c3 : (decide (r < 10) && decide (cur < 0x400000)) = true
              · simp only [c3, ↓reduceIte]
                by_cases c4 : (decide (cur > last) || mode == 0) = true
                · have c8 : (mode != 0 && decide (cur ≤ last)) = false := by
                    rcases Bool.or_eq_true _ _ ▸ c4 with h | h
                    · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                      exact .inr (Nat.not_le_of_gt (of_decide_eq_true h))
                    · simp only [bne, h, Bool.not_true, Bool.false_and]
                  simp only [c4, ↓reduceIte]
                  generalize hc5 : (decide (refund > 0) && written _ != r) = c5
                  cases c5
                  case true =>
                    simp only [↓reduceIte]
                    by_cases c6 : run.last > cur
                    · have c7 : decide (cur ≤ run.last) = true := decide_eq_true (Nat.le_of_lt c6)
                      simp only [c6, c7, ↓reduceIte, Bool.and_true]
                      by_cases c9 : (run.mode != 0) = true
                      · simp only [c9, ↓reduceIte]
                        rfl
                      · simp only [c9, ↓reduceIte, Bool.false_eq_true]
                        rfl
                    · simp only [c6, ↓reduceIte, Bool.false_eq_true, bne_self_eq_false,
                        Bool.false_and, emitOp, memory, EmitState.withCb, f1, f2] <;> rfl
                  case false =>
                    simp only [c8, ↓reduceIte, Bool.false_eq_true, emitOp, memory,
                      EmitState.withCb, f1, f2] <;> rfl
                · have c8 : (mode != 0 && decide (cur ≤ last)) = true := by
                    have h := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr c4)
                    simp only [bne, h.2, Bool.not_false, Bool.true_and, decide_eq_true_eq]
                    exact Nat.le_of_not_lt (of_decide_eq_false h.1)
                  simp only [c4, c8, ↓reduceIte, Bool.false_eq_true]
                  rfl
              · simp only [c3, ↓reduceIte, Bool.false_eq_true, emitOp, memory, EmitState.withCb,
                  f1, f2] <;> rfl
    all_goals
      cases published <;> simp only [back, access?, Id.run, Pure.pure, Option.isNone] <;> rfl

private def emitRunLoopCompiled (ir : PackedIrProg) (plan : MachPlan) (fixed : Bool)
    (published : Option BitSet) (n cur : Nat) (aliases : Array Int) (run : AccessRun)
    (st : EmitState) : EmitState × IrOpView :=
  emitRunLoopFast ir plan fixed published n cur aliases run.last run.lo run.hi run.mode
    st.toEmitTasks st.cb

@[csimp] private theorem emitRunLoop_eq_compiled : @emitRunLoop = @emitRunLoopCompiled := by
  funext ir plan fixed published n cur aliases run st
  exact emitRunLoop_eq_loop ..

def emitCompactInsnLoop (ir : PackedIrProg) (plan : MachPlan) (cost pc : Nat)
    (st : EmitState) (published : Option BitSet) : EmitState × IrOpView :=
  emitRunLoop ir plan (fixedFrame4K ir.version ir.cfg) published cost pc frameRoot ⟨0, 0, 0, 0⟩ st

def emitCompactBlockLoop (ir : PackedIrProg) (plan : MachPlan) (blkMeta : Array UInt64) :
    Nat → Nat → EmitState → EmitState
  | 0, _, st => st
  | rem + 1, bi, st =>
    let pk := blkMeta[bi]!
    let bpc := (pk >>> 32).toUInt32
    let cost := pk.toUInt32.toNat
    let st1 := debitBlock (st.markTargetHere bpc) bpc.toNat cost
    let st2 := (emitCompactInsnLoop ir plan cost bpc.toNat st1 none).1
    emitCompactBlockLoop ir plan blkMeta rem (bi + 1) st2

/-- Every block in address order. Returns the leaders and the emitted state. -/
def compactBlocks (ir : PackedIrProg) (plan : MachPlan) (start : EmitState) :
    Array UInt32 × EmitState := Id.run do
  let mut leaders : Array UInt32 := #[]
  let mut s := start
  let mut pc := 0
  for _ in [:ir.numSlots] do
    if pc >= ir.numSlots then break
    let block := nextBlock ir pc
    let cost := block.insnCount
    s := s.markTargetHere pc.toUInt32
    leaders := leaders.push pc.toUInt32
    s := debitBlock s pc cost
    s := (emitCompactInsnLoop ir plan cost pc s none).1
    pc := block.endPc
  return (leaders, s)

private def compactBlocksLoop (ir : PackedIrProg) (plan : MachPlan) :
    Nat → Nat → Array UInt32 → EmitState → Array UInt32 × EmitState
  | 0, _, leaders, s => (leaders, s)
  | k + 1, pc, leaders, s =>
    if pc >= ir.numSlots then (leaders, s) else
    let block := nextBlock ir pc
    let cost := block.insnCount
    compactBlocksLoop ir plan k block.endPc (leaders.push pc.toUInt32)
      (emitCompactInsnLoop ir plan cost pc (debitBlock (s.markTargetHere pc.toUInt32) pc cost) none).1

private def compactBlocksFast (ir : PackedIrProg) (plan : MachPlan) (start : EmitState) :=
  compactBlocksLoop ir plan ir.numSlots 0 #[] start

@[csimp] private theorem compactBlocks_eq_fast : compactBlocks = compactBlocksFast := by
  funext ir plan start
  unfold compactBlocks compactBlocksFast
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.add_one_sub_one, Nat.sub_zero, Nat.div_one]
  suffices ∀ k i leaders s pc, (Id.run do
      let r ← forIn (List.range' i k 1) (leaders, s, pc) fun _ r => do
        if r.2.2 ≥ ir.numSlots then pure (ForInStep.done (r.1, r.2.1, r.2.2)) else
        pure (ForInStep.yield (r.1.push r.2.2.toUInt32,
          (emitCompactInsnLoop ir plan (nextBlock ir r.2.2).insnCount r.2.2
            (debitBlock (r.2.1.markTargetHere r.2.2.toUInt32) r.2.2
              (nextBlock ir r.2.2).insnCount) none).1, (nextBlock ir r.2.2).endPc))
      pure (r.1, r.2.1)) = compactBlocksLoop ir plan k pc leaders s from this ir.numSlots 0 #[] start 0
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro i leaders s pc
    rw [compactBlocksLoop]
    simp only [List.range'_succ, List.forIn_cons, Id.run, Bind.bind, Pure.pure]
    by_cases h : pc ≥ ir.numSlots
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      exact ih ..

/-- Two mask words and a stream offset per 64 PCs, then the leaders' code offsets. -/
def leaderIndex (n : Nat) (leaders positions : Array UInt32) : ByteArray × ByteArray := Id.run do
  let groups := (n+63)/64
  let mut index := CodeBuf.emptyWithCapacity (12*groups)
  let mut stream := CodeBuf.emptyWithCapacity (leaders.size+4*groups)
  let mut pos := 0
  for group in [:groups] do
    let offset := (12*groups + stream.bytes.size).toUInt32
    let mut mask : UInt64 := 0
    let mut prev := 0
    for _ in [:64] do
      if pos >= leaders.size || leaders[pos]!.toNat / 64 != group then break
      let addr := positions[pos]!
      if mask == 0 then stream := stream.emitU32LE addr
      else if addr-prev < 255 then stream := stream.emitU8 (addr-prev).toUInt8
      else stream := (stream.emitU8 255).emitU32LE addr
      mask := mask ||| (1 <<< (leaders[pos]!.toUInt64 &&& 63))
      prev := addr
      pos := pos + 1
    index := ((index.emitU32LE mask.toUInt32).emitU32LE (mask >>> 32).toUInt32).emitU32LE offset
  return (index.bytes, stream.bytes)

private def leaderGroup (leaders positions : Array UInt32) (group : Nat) :
    Nat → Nat → UInt64 → UInt32 → CodeBuf → CodeBuf × UInt64 × Nat
  | 0, pos, mask, _, stream => (stream, mask, pos)
  | k + 1, pos, mask, prev, stream =>
    if pos >= leaders.size || leaders[pos]!.toNat / 64 != group then (stream, mask, pos) else
    let addr := positions[pos]!
    leaderGroup leaders positions group k (pos + 1) (mask ||| (1 <<< (leaders[pos]!.toUInt64 &&& 63))) addr
      (if mask == 0 then stream.emitU32LE addr
       else if addr-prev < 255 then stream.emitU8 (addr-prev).toUInt8
       else (stream.emitU8 255).emitU32LE addr)

private def leaderGroups (leaders positions : Array UInt32) (total : Nat) :
    Nat → Nat → Nat → CodeBuf → CodeBuf → ByteArray × ByteArray
  | 0, _, _, index, stream => (index.bytes, stream.bytes)
  | k + 1, group, pos, index, stream =>
    let offset := (12*total + stream.bytes.size).toUInt32
    match leaderGroup leaders positions group 64 pos 0 0 stream with
    | (stream, mask, pos) =>
      leaderGroups leaders positions total k (group + 1) pos
        (((index.emitU32LE mask.toUInt32).emitU32LE (mask >>> 32).toUInt32).emitU32LE offset) stream

private def leaderIndexFast (n : Nat) (leaders positions : Array UInt32) : ByteArray × ByteArray :=
  let groups := (n+63)/64
  leaderGroups leaders positions groups groups 0 0 (CodeBuf.emptyWithCapacity (12*groups))
    (CodeBuf.emptyWithCapacity (leaders.size+4*groups))

private def leaderStep (leaders positions : Array UInt32) (group : Nat)
    (r : CodeBuf × Nat × UInt64 × UInt32) : Id (ForInStep (CodeBuf × Nat × UInt64 × UInt32)) :=
  if (decide (r.2.1 ≥ leaders.size) || leaders[r.2.1]!.toNat / 64 != group) = true then
    pure (.done r)
  else
    let mask := r.2.2.1 ||| 1 <<< (leaders[r.2.1]!.toUInt64 &&& 63)
    let addr := positions[r.2.1]!
    if (r.2.2.1 == 0) = true then pure (.yield (r.1.emitU32LE addr, r.2.1 + 1, mask, addr))
    else if addr - r.2.2.2 < 255 then
      pure (.yield (r.1.emitU8 (addr - r.2.2.2).toUInt8, r.2.1 + 1, mask, addr))
    else pure (.yield ((r.1.emitU8 255).emitU32LE addr, r.2.1 + 1, mask, addr))

private theorem leaderGroup_eq (leaders positions : Array UInt32) (group : Nat) :
    ∀ (k i : Nat) (r : CodeBuf × Nat × UInt64 × UInt32),
      leaderGroup leaders positions group k r.2.1 r.2.2.1 r.2.2.2 r.1 =
        (let s := Id.run (forIn (List.range' i k 1) r fun _ r => leaderStep leaders positions group r)
         (s.1, s.2.2.1, s.2.1))
  | 0, _, _ => rfl
  | k + 1, i, (stream, pos, mask, prev) => by
    rw [leaderGroup]
    simp only [List.range'_succ, List.forIn_cons, Id.run, Bind.bind]
    unfold leaderStep
    dsimp only
    by_cases h1 : (decide (pos ≥ leaders.size) || leaders[pos]!.toNat / 64 != group) = true
    · simp only [h1, ↓reduceIte, Pure.pure]
    by_cases h2 : (mask == 0) = true
    · simp only [h1, h2, ↓reduceIte, Pure.pure, Bool.false_eq_true]
      exact leaderGroup_eq leaders positions group k (i + 1) (_, _, _, _)
    by_cases h3 : positions[pos]! - prev < 255
    · simp only [h1, h2, h3, ↓reduceIte, Pure.pure, Bool.false_eq_true]
      exact leaderGroup_eq leaders positions group k (i + 1) (_, _, _, _)
    · simp only [h1, h2, h3, ↓reduceIte, Pure.pure, Bool.false_eq_true]
      exact leaderGroup_eq leaders positions group k (i + 1) (_, _, _, _)

@[csimp] private theorem leaderIndex_eq_fast : leaderIndex = leaderIndexFast := by
  funext n leaders positions
  unfold leaderIndex leaderIndexFast
  dsimp only
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.add_one_sub_one,
    Nat.sub_zero, Nat.div_one]
  generalize (n + 63) / 64 = total
  suffices ∀ k i index stream pos, (Id.run do
      let r ← forIn (List.range' i k 1) (index, stream, pos) fun group (r : CodeBuf × CodeBuf × Nat) => do
        let s ← forIn (List.range' 0 64 1) (r.2.1, r.2.2, (0 : UInt64), (0 : UInt32)) fun _ s =>
          leaderStep leaders positions group s
        pure (ForInStep.yield (((r.1.emitU32LE s.2.2.1.toUInt32).emitU32LE
          (s.2.2.1 >>> 32).toUInt32).emitU32LE (12*total + r.2.1.bytes.size).toUInt32, s.1, s.2.1))
      pure (r.1.bytes, r.2.1.bytes)) = leaderGroups leaders positions total k i pos index stream from
    this total 0 _ _ 0
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro i index stream pos
    rw [leaderGroups, leaderGroup_eq leaders positions i 64 0 (stream, pos, 0, 0)]
    rw [show List.range' i (k + 1) 1 = i :: List.range' (i + 1) k 1 from rfl, List.forIn_cons]
    exact ih ..

/-- Compact eager code covers every decoded instruction, including uncalled
    handlers. For each 64 PCs, two masks identify the leaders. A stream
    offset points at the first leader's absolute code offset followed by
    byte-sized deltas (255 escapes to a full offset). Only an interior
    indirect landing or interrupted block needs further emission.
    When `workers > 1` and `ir.numSlots ≥ 2048`, partitions block emission
    across `workers` ranges via `X64Emit.parallelBlocks` with bit-identical output. -/
def compactWithWorkers (workers : Nat) (ir : PackedIrProg) (owner callback table : UInt64) :
    ByteArray × Array UInt32 := Id.run do
  let (shared, helpers) := runtime ir owner callback table
  let n := ir.numSlots
  let plan : MachPlan := {
    version := ir.version, cfg := ir.cfg, numSlots := n.toUInt32,
    hasInternalCalls := true, hasSyscalls := true, hasCallReg := true, entryPc := ir.entryPc.toUInt32,
    entryBlockId := 0, blocks := #[], coldOocDescs := #[], faultDescs := #[], callxTable := #[] }
  let t := mkFixedTargets n
  let initTargets := Array.replicate n 0 ++ helpers
  let fixed := initTargets.size
  let mut s : EmitState := {
    targets := t, targetOffs := initTargets,
    cb := (CodeBuf.emptyWithCapacity (n*12+shared.size) 1 fixed).emitByteArray shared,
    faultDescs := #[], faultStubs := #[], exitStubs := #[], coldDeopts := #[] }
  let mut leaders : Array UInt32 := #[]
  if workers ≤ 1 || n < 2048 then
    (leaders, s) := compactBlocks ir plan s
  else
    let (ls, blkMeta) := collectCompactBlocksLoop ir n n 0
      (Array.emptyWithCapacity (n / 4 + 1)) (Array.emptyWithCapacity (n / 4 + 1))
    leaders := ls
    let numBlocks := blkMeta.size
    let startPcOf := fun (i : Nat) => (blkMeta[i]! >>> 32).toNat
    let hasNearBackEdge := fun (cutPc : Nat) => Id.run do
      let scanEnd := min n (cutPc + 40)
      for sIdx in [cutPc : scanEnd] do
        let raw := Trjitt.FastByteSlab.baReadU64LE ir.rawText (8 * sIdx)
        let opc := raw.toUInt8
        let cls := opc &&& 7
        if (cls == 5 || cls == 6) && opc != 0x85 && opc != 0x8d && opc != 0x95 then
          let off := Int16.ofUInt16 (raw >>> 16).toUInt16
          if off.toInt < 0 then
            let dest := (sIdx + 1 : Int) + off.toInt
            if dest < (cutPc : Int) && (cutPc : Int) - dest ≤ 64 then
              return true
      return false
    let cut := fun (idx : Nat) => Id.run do
      if idx == 0 || idx >= numBlocks then return idx
      let lim := min numBlocks (idx + 128)
      for j in [idx : lim] do
        let prevStart := startPcOf (j - 1)
        let curStart := startPcOf j
        if curStart > prevStart && ir.rawText.get! (8 * (curStart - 1)) == 0x95 &&
           !hasNearBackEdge curStart then
          return j
      for j in [idx : lim] do
        if !hasNearBackEdge (startPcOf j) then
          return j
      return idx
    let emitRange := fun (start : EmitState) (r : ParallelEmit.Span) =>
      emitCompactBlockLoop ir plan blkMeta (r.hi - r.lo) r.lo start
    s := X64Emit.parallelBlocks numBlocks startPcOf workers fixed cut emitRange s
  s := s.withCb fun b => emitJmpFixup b t.overrunStub
  s := faults s
  let offs := s.targetOffs
  let marks := leaders.map fun pc => offs[pc.toNat]!
  let (code, positions) := FastFinalize.finalizeX64CodeBufFast
    { s.cb with pcOffs := marks } offs t.pcTable
  let (index, stream) := leaderIndex n leaders positions
  return (code ++ index ++ stream, helpers.set! 17 code.size.toUInt32)

@[export trjitt_compact_runtime]
def compact (ir : PackedIrProg) (owner callback table : UInt64) : ByteArray × Array UInt32 :=
  compactWithWorkers 1 ir owner callback table

@[export trjitt_compact_runtime_workers]
def compactRuntimeWorkers (workers : UInt32) (ir : PackedIrProg) (owner callback table : UInt64) :
    ByteArray × Array UInt32 :=
  compactWithWorkers workers.toNat ir owner callback table

/-- Each link is a PC and a rel32 field offset. The publisher can bind
    these to immutable earlier fragments while the image is still private. -/
structure Fragment where
  code : ByteArray
  entries : ByteArray
  links : ByteArray

/-- Calls only enqueue their continuation. Both an interrupted debit
    and a speculative window miss enter the precise single-step cache.
    The latter may finish the block, including its outgoing edges. -/
@[export trjitt_lazy_function]
def compileFunction (ir : PackedIrProg) (entry : UInt32) (slow : UInt8)
    (base dst : UInt64) (helpers : Array UInt32) (published : ByteArray) :
    Fragment := Id.run do
  let n := ir.numSlots
  let done : BitSet := ⟨n, published⟩
  let plan : MachPlan := {
    version := ir.version, cfg := ir.cfg, numSlots := n.toUInt32,
    hasInternalCalls := true, hasSyscalls := true, hasCallReg := true, entryPc := entry,
    entryBlockId := 0, blocks := #[], coldOocDescs := #[], faultDescs := #[], callxTable := #[] }
  let mut s := initial n
  let t := s.targets
  let mut labels : Std.HashMap Nat UInt32 := {}
  -- Bound cold work in functions with large instruction dispatch trees.
  let limit := 24
  let mut todo := [entry.toNat]
  for _ in [:2*n+1] do
    let pc :: rest := todo | break
    todo := rest
    if labels.contains pc || pc >= n then continue
    if (done.test pc && slow == 0) || labels.size >= limit then continue
    labels := labels.insert pc s.cb.bytes.size.toUInt32
    let block := nextBlock ir pc
    let cost := block.insnCount
    let cur := block.endPc
    let mut last := IrOpView.empty
    if slow == 0 then
      let (st, op) := emitCompactInsnLoop ir plan cost pc (debitBlock s pc cost) (some done)
      s := st
      last := op
    else
      let mut pos := pc
      for _ in [:cost] do
        s := s.withCb fun b =>
          let b := emitMov32ri b rcx pos.toUInt32
          let b := emitJccFixup (emitTest64rr b x64Cu x64Cu) .le t.oocPureShared
          emitAlu64ri32 b .sub x64Cu 1
        last := decoded ir pos
        s := emitOp ir plan s pos 0 last
        pos := pos + opSlotAdvance last
    let succ := successors last cur
    -- Keep the linear trace and loop headers ahead of distant forward
    -- error paths. A displaced fallthrough always gets an explicit edge.
    let pending := match succ with
      | [fall, target] =>
        if target < cur && !labels.contains target && !done.test target then [target, fall]
        else if target > cur + 32 then [fall]
        else [fall, target]
      | _ => succ
    let needsJump := slow != 0 || cur >= n || labels.contains cur || done.test cur ||
      labels.size >= limit || pending.head? != some cur
    if succ.head? == some cur && needsJump && !(last matches .ja _) then
      s := s.withCb fun b => emitJmpFixup b (resolveJumpTarget t cur)
    if slow != 0 then break
    todo := pending ++ todo
  let mut entries := CodeBuf.emptyWithCapacity (8 * labels.size)
  for (pc, offset) in labels do
    entries := (entries.emitU32LE pc.toUInt32).emitU32LE offset
  -- A large function can contain many disjoint handlers. Continue at
  -- uncached edges through the same dispatcher as a call, without pushing
  -- another guest frame. Subsequent entries reuse all published leaders.
  let fs := s.cb.fixupData
  let mut links := CodeBuf.emptyWithCapacity 0
  for i in [:fs.size] do
    let (pos, id, _) := fs.read i
    if id.toNat < n && done.test id.toNat && slow == 0 then
      links := (links.emitU32LE id).emitU32LE pos
    if id.toNat < n && !labels.contains id.toNat then
      labels := labels.insert id.toNat s.cb.bytes.size.toUInt32
      s := s.withCb fun b => emitJmpFixup (emitMov32ri b rdx id) t.pcTable
  return ⟨finish s labels base dst helpers, entries.bytes, links.bytes⟩

#trjitt_verify_axioms nextBlock_eq_fast
#trjitt_verify_axioms scanRun_eq_fast
#trjitt_verify_axioms emitRunLoop_eq_compiled
#trjitt_verify_axioms compactBlocks_eq_fast
#trjitt_verify_axioms leaderIndex_eq_fast

end Trjitt.Backend.X64Lazy
