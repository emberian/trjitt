import Trjitt.Backend.X64LazyLayoutProofs
import Trjitt.Backend.X64LazyResolverMissProofs
import Trjitt.Backend.X64LazyPatchProofs

/-!
# Where each helper of the lazy runtime sits

`X64Lazy.runtime` marks a target id, emits that helper, and goes on. Here the whole image is one
list of stages (`rtSteps`), and `runtime_stage_offsets` states that the offset table `runtime`
returns holds, at the id of stage `i`, the byte offset at which the code of stage `i` starts, and
that the final buffer extends the buffer of every stage. The placement predicates the
resolver, meter and exit theorems assume (`ResolverFastLoaded`, `ResolverMissLoaded`,
`ResolverFailedLoaded`, `OocPureWideLoaded`, `SlowMeterLoaded`, `MovJmpLoaded`) follow for the
linked image.
-/

namespace Trjitt.Backend.X64Lazy
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Emit.X64Encoder
open X64IsaLemmas X64Emit X64CodeBuf X64EmitOps
open Trjitt.Backend.TargetCfgSim

/-! ## Target offsets through one stage -/

/-- The runtime's target ids are plain indices, and the table has room for the fixed ones. -/
structure RtOk (st : EmitState) : Prop where
  targets : st.targets = rtT
  lo : 32 ≤ st.targetOffs.size
  hi : st.targetOffs.size < 4096

/-- A stage body: it binds only labels it allocates itself, at most two of them. -/
structure StageBody (f : EmitState → EmitState) : Prop where
  targets : ∀ st, RtOk st → (f st).targets = rtT
  size : ∀ st, RtOk st → st.targetOffs.size ≤ (f st).targetOffs.size ∧
    (f st).targetOffs.size ≤ st.targetOffs.size + 2
  keep : ∀ st, RtOk st → ∀ k, k < st.targetOffs.size → (f st).targetOffs[k]! = st.targetOffs[k]!

theorem lazyTargets_rtT : LazyTargets rtT := ⟨rfl, rfl, rfl⟩

theorem mark_offs {st : EmitState} (h : st.targets = rtT) (tid : UInt32) :
    (st.markTargetHere tid).targetOffs =
      st.targetOffs.set! tid.toNat st.cb.bytes.size.toUInt32 := by
  have := markTargetHere_targetOffs st tid (by rw [h]; exact lazyTargets_rtT)
    (by rw [h]; exact Nat.zero_le _)
  rw [this, h]; rfl

theorem alloc_offs (st : EmitState) : st.allocTarget.1.targetOffs = st.targetOffs.push 0 := by
  rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl

theorem alloc_id {st : EmitState} (h : RtOk st) : st.allocTarget.2.toNat = st.targetOffs.size := by
  have h1 := h.targets
  have h2 := h.hi
  rcases st with ⟨⟨t, _, _, _, _, _, _, _, _, _⟩, _⟩
  dsimp only at h1 h2
  subst h1
  change (UInt32.ofNat _).toNat = _
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by change _ + 0 < _; omega)

theorem set_get_ne {a : Array UInt32} {i k : Nat} {v : UInt32} (h : i ≠ k) :
    (a.set! i v)[k]! = a[k]! := getElem_bang_set_bang_ne a i k v h

theorem set_get_self {a : Array UInt32} {i : Nat} {v : UInt32} (h : i < a.size) :
    (a.set! i v)[i]! = v := getElem_bang_set_bang_self a i v h

theorem push_get_lt {a : Array UInt32} {k : Nat} {v : UInt32} (h : k < a.size) :
    (a.push v)[k]! = a[k]! := by
  rw [getElem!_pos (a.push v) k (by simp; omega), getElem!_pos a k h, Array.getElem_push_lt h]

/-- Emitting code binds nothing. -/
theorem StageBody.code (f : CodeBuf → CodeBuf) : StageBody (fun st => st.withCb f) where
  targets st h := by simp [h.targets]
  size st _ := by simp
  keep st _ k _ := by simp

/-- Two fresh labels, each bound once between pieces of code: the shape of the dispatchers and
    of both probe helpers. -/
def twoLabels (f g h : UInt32 → UInt32 → CodeBuf → CodeBuf) (st : EmitState) : EmitState :=
  let a := st.allocTarget
  let b := a.1.allocTarget
  ((((b.1.withCb (f a.2 b.2)).markTargetHere a.2).withCb (g a.2 b.2)).markTargetHere b.2).withCb
    (h a.2 b.2)

/-- The same with the second label bound first. -/
def twoLabelsSwap (f g h : UInt32 → UInt32 → CodeBuf → CodeBuf) (st : EmitState) : EmitState :=
  let a := st.allocTarget
  let b := a.1.allocTarget
  ((((b.1.withCb (f a.2 b.2)).markTargetHere b.2).withCb (g a.2 b.2)).markTargetHere a.2).withCb
    (h a.2 b.2)

/-- One fresh label, bound once. -/
def oneLabel (f g : UInt32 → CodeBuf → CodeBuf) (st : EmitState) : EmitState :=
  let a := st.allocTarget
  ((a.1.withCb (f a.2)).markTargetHere a.2).withCb (g a.2)

theorem RtOk.alloc_targets {st : EmitState} (h : RtOk st) : st.allocTarget.1.targets = rtT := by
  rw [allocTarget_targets, h.targets]

theorem RtOk.alloc2 {st : EmitState} (h : RtOk st) :
    st.allocTarget.1.allocTarget.2.toNat = st.targetOffs.size + 1 ∧
    st.allocTarget.1.allocTarget.1.targets = rtT := by
  refine ⟨?_, by rw [allocTarget_targets, h.alloc_targets]⟩
  have h1 := h.targets
  have h2 := h.hi
  rcases st with ⟨⟨t, _, _, _, _, _, _, _, _, _⟩, _⟩
  dsimp only at h1 h2
  subst h1
  change (UInt32.ofNat _).toNat = _
  rw [UInt32.toNat_ofNat']
  rw [Array.size_push]
  exact Nat.mod_eq_of_lt (by change _ + 1 + 0 < _; omega)

/-- Offsets after a two-label stage: the old table, then the two labels' positions. -/
theorem twoLabels_offs (f g h : UInt32 → UInt32 → CodeBuf → CodeBuf) {st : EmitState}
    (hok : RtOk st) :
    let i := st.allocTarget.2
    let j := st.allocTarget.1.allocTarget.2
    (twoLabels f g h st).targetOffs =
      (((st.targetOffs.push 0).push 0).set! st.targetOffs.size
        (f i j st.cb).bytes.size.toUInt32).set! (st.targetOffs.size + 1)
        (g i j (f i j st.cb)).bytes.size.toUInt32 := by
  have h1 := alloc_id hok
  obtain ⟨h2, h3⟩ := hok.alloc2
  dsimp only [twoLabels]
  rw [withCb_targetOffs, mark_offs (by simp only [withCb_targets, markTargetHere_targets, h3]),
    withCb_targetOffs, mark_offs (by simp only [withCb_targets, h3]), withCb_targetOffs, alloc_offs,
    alloc_offs, h1, h2]
  simp only [withCb_cb, markTargetHere_cb, allocTarget_cb]

theorem twoLabelsSwap_offs (f g h : UInt32 → UInt32 → CodeBuf → CodeBuf) {st : EmitState}
    (hok : RtOk st) :
    let i := st.allocTarget.2
    let j := st.allocTarget.1.allocTarget.2
    (twoLabelsSwap f g h st).targetOffs =
      (((st.targetOffs.push 0).push 0).set! (st.targetOffs.size + 1)
        (f i j st.cb).bytes.size.toUInt32).set! st.targetOffs.size
        (g i j (f i j st.cb)).bytes.size.toUInt32 := by
  have h1 := alloc_id hok
  obtain ⟨h2, h3⟩ := hok.alloc2
  dsimp only [twoLabelsSwap]
  rw [withCb_targetOffs, mark_offs (by simp only [withCb_targets, markTargetHere_targets, h3]),
    withCb_targetOffs, mark_offs (by simp only [withCb_targets, h3]), withCb_targetOffs, alloc_offs,
    alloc_offs, h1, h2]
  simp only [withCb_cb, markTargetHere_cb, allocTarget_cb]

theorem oneLabel_offs (f g : UInt32 → CodeBuf → CodeBuf) {st : EmitState} (hok : RtOk st) :
    (oneLabel f g st).targetOffs =
      (st.targetOffs.push 0).set! st.targetOffs.size
        (f st.allocTarget.2 st.cb).bytes.size.toUInt32 := by
  dsimp only [oneLabel]
  rw [withCb_targetOffs, mark_offs (by simp only [withCb_targets, hok.alloc_targets]),
    withCb_targetOffs, alloc_offs, alloc_id hok]
  simp only [withCb_cb, allocTarget_cb]

theorem StageBody.two (f g h : UInt32 → UInt32 → CodeBuf → CodeBuf) :
    StageBody (twoLabels f g h) where
  targets st hok := by
    simp only [twoLabels, withCb_targets, markTargetHere_targets, allocTarget_targets, hok.targets]
  size st hok := by
    rw [twoLabels_offs f g h hok]; simp only [array_set_bang_size, Array.size_push]; omega
  keep st hok k hk := by
    rw [twoLabels_offs f g h hok]
    rw [set_get_ne (by omega), set_get_ne (by omega), push_get_lt (by rw [Array.size_push]; omega),
      push_get_lt hk]

theorem StageBody.twoSwap (f g h : UInt32 → UInt32 → CodeBuf → CodeBuf) :
    StageBody (twoLabelsSwap f g h) where
  targets st hok := by
    simp only [twoLabelsSwap, withCb_targets, markTargetHere_targets, allocTarget_targets,
      hok.targets]
  size st hok := by
    rw [twoLabelsSwap_offs f g h hok]; simp only [array_set_bang_size, Array.size_push]; omega
  keep st hok k hk := by
    rw [twoLabelsSwap_offs f g h hok]
    rw [set_get_ne (by omega), set_get_ne (by omega), push_get_lt (by rw [Array.size_push]; omega),
      push_get_lt hk]

theorem StageBody.one (f g : UInt32 → CodeBuf → CodeBuf) : StageBody (oneLabel f g) where
  targets st hok := by
    simp only [oneLabel, withCb_targets, markTargetHere_targets, allocTarget_targets, hok.targets]
  size st hok := by
    rw [oneLabel_offs f g hok]; simp only [array_set_bang_size, Array.size_push]; omega
  keep st hok k hk := by
    rw [oneLabel_offs f g hok, set_get_ne (by omega), push_get_lt hk]

theorem StageBody.congr {f g : EmitState → EmitState} (h : StageBody g)
    (heq : ∀ st, RtOk st → f st = g st) : StageBody f where
  targets st hok := by rw [heq st hok]; exact h.targets st hok
  size st hok := by rw [heq st hok]; exact h.size st hok
  keep st hok := by rw [heq st hok]; exact h.keep st hok

/-! ## The list of stages -/

section Runtime

variable (ir : PackedIrProg) (owner callback table : UInt64)

/-- Target id and body of every stage after the entry code, in emission order. -/
def rtSteps : List (UInt32 × (EmitState → EmitState)) :=
  [(rtT.pcTable, fun st => resolver st owner callback table false),
   (rtT.oocStepWide, fun st => st.withCb fun b =>
      let b := emitMov32rr b rcx rdx
      let b := emitShift32imm b .shr rcx 22
      let b := emitAlu64rr b .sub x64Cu rcx
      let b := emitJccRel8 b .l 1
      let b := emitRet b
      let b := emitAlu64rr b .add x64Cu rcx
      let b := emitAlu32ri32 b .and rdx 0x3fffff
      emitAlu64ri32 b .add rsp 8),
   (rtT.coldStepCore, fun st => resolver st owner callback table true),
   (rtT.winExtLoad, fun st => callThunk st ir false rtT.pcTable),
   (rtT.winExtStore, fun st => callThunk st ir true rtT.pcTable),
   (rtT.coldMidShared, fun st => callThunk st ir false 28),
   (28, fun st => st.withCb fun b => emitJmpReg b rdx),
   (rtT.oocPureWide, fun st => st.withCb fun b =>
      let b := emitMov64rm b rax rsp frameOffCallDepth
      let b := emitJccFixup (emitTest64rr b rax rax) .e rtT.epilogueCommon
      emitX64ExitPopRet 5 0 b),
   (rtT.directDepthFault, fun st => st.withCb fun b =>
      let b := emitAlu64ri32 b .add rsp 8
      emitJmpFixup (emitMov32ri b rax ExitCode.callDepthExceeded.toUInt32) rtT.epilogueCommon),
   (rtT.epilogueCommon, fun st => st.withCb emitX64EpilogueCommon),
   (rtT.refreshWinTables, fun st => st.withCb fun b =>
      emitRet (emitX64InitRegionTables ir.version ir.cfg b rdi frameOffRoWinTbl frameOffWrWinTbl rsi)),
   (rtT.translateLoad, fun st => st.withCb fun b =>
      emitX64TranslateHelper ir.version ir.cfg false (emitX64ExtFast false b (frameOffCtx + 16))
        (some rtT.refreshWinTables)),
   (rtT.translateStore, fun st => st.withCb fun b =>
      emitX64TranslateHelper ir.version ir.cfg true (emitX64ExtFast true b (frameOffCtx + 16))
        (some rtT.refreshWinTables)),
   (rtT.syscallTramp, fun st => st.withCb fun b => emitX64SyscallTramp b rtT),
   (probeId 0 false .b1, fun st => emitSingleton st false MemWidth.b1.bytes.toUInt32 rtT.epilogueCommon 0),
   (probeId 0 false .b2, fun st => emitSingleton st false MemWidth.b2.bytes.toUInt32 rtT.epilogueCommon 0),
   (probeId 0 false .b4, fun st => emitSingleton st false MemWidth.b4.bytes.toUInt32 rtT.epilogueCommon 0),
   (probeId 0 false .b8, fun st => emitSingleton st false MemWidth.b8.bytes.toUInt32 rtT.epilogueCommon 0),
   (probeId 0 true .b1, fun st => emitSingleton st true MemWidth.b1.bytes.toUInt32 rtT.epilogueCommon 0),
   (probeId 0 true .b2, fun st => emitSingleton st true MemWidth.b2.bytes.toUInt32 rtT.epilogueCommon 0),
   (probeId 0 true .b4, fun st => emitSingleton st true MemWidth.b4.bytes.toUInt32 rtT.epilogueCommon 0),
   (probeId 0 true .b8, fun st => emitSingleton st true MemWidth.b8.bytes.toUInt32 rtT.epilogueCommon 0),
   (rtT.coldOocStepShared, fun st => st.withCb fun b =>
      X64ColdStepper.emitX64ResolveWindowExtHelper false
        (emitX64ExtFast false b (frameOffCtx + 24))),
   (rtT.coldDeoptStepShared, fun st => st.withCb fun b =>
      X64ColdStepper.emitX64ResolveWindowExtHelper true
        (emitX64ExtFast true b (frameOffCtx + 24))),
   (runProbe 0 1, fun st => emitRunProbe st 1),
   (runProbe 0 2, fun st => emitRunProbe st 2),
   (runProbe 0 3, fun st => emitRunProbe st 3),
   (rtT.overrunStub, fun st => st.withCb fun b =>
      let b := emitMov32ri b rcx ir.numSlots.toUInt32
      let b := emitJccFixup (emitTest64rr b x64Cu x64Cu) .le rtT.oocPureShared
      let b := emitAlu64ri32 b .sub x64Cu 1
      emitJmpFixup (emitMov32ri b rax ExitCode.executionOverrun.toUInt32) rtT.epilogueCommon),
   (rtT.oocPureShared, fun st => st.withCb fun b =>
      emitJmpFixup (emitMov32ri b rax ExitCode.outOfCompute.toUInt32) rtT.epilogueCommon)]

/-- Bind the stage's id, then emit it. -/
def runStage (st : EmitState) (p : UInt32 × (EmitState → EmitState)) : EmitState :=
  p.2 (st.markTargetHere p.1)

/-- The emission state in front of stage `i`. -/
def rtStage (i : Nat) : EmitState :=
  ((rtSteps ir owner callback table).take i).foldl runStage (rtEntry ir)

theorem runtimeState_eq_fold :
    runtimeState ir owner callback table =
      (rtSteps ir owner callback table).foldl runStage (rtEntry ir) := by
  delta runtimeState rtProbes rtSingleton rtMemHelpers rtExits rtCalls rtSlowDispatch rtDebit
    rtDispatch
  dsimp only [rtSteps, List.foldl_cons, List.foldl_nil, runStage]

/-! ### Every stage body binds only its own labels -/

theorem withCb_id (st : EmitState) : st.withCb (fun b => b) = st := by cases st; rfl

theorem stageBody_resolver (slow : Bool) :
    StageBody (fun st => resolver st owner callback table slow) := by
  refine (StageBody.two (fun miss _ => if slow then fun b => b else resolverFastEmit table miss)
    (fun _ failed => resolverMissEmit owner callback slow failed)
    (fun _ _ => resolverFailedEmit rtT.epilogueCommon)).congr fun st hok => ?_
  unfold resolver twoLabels
  dsimp only
  rw [allocTarget_targets, allocTarget_targets, hok.targets]
  cases slow
  · rfl
  · simp only [↓reduceIte, withCb_id]; rfl

/-- The two pieces of a call thunk: the frame push and the refusal of an invalid target. -/
def callThunkMain (ir : PackedIrProg) (indirect : Bool) (dest : UInt32) (invalid : UInt32)
    (b : CodeBuf) : CodeBuf :=
  let b := emitMov64rm b rax rsp (frameOffCallDepth + 8)
  let b := emitAlu64ri32 b .cmp rax (Int32.ofInt (ir.cfg.maxCallDepth - 1))
  let b := emitJccFixup b .ae rtT.directDepthFault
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

def callThunkInvalid (b : CodeBuf) : CodeBuf :=
  let b := emitAlu64ri32 b .add rsp 8
  emitJmpFixup (emitMov32ri b rax ExitCode.invalidCallTarget.toUInt32) rtT.epilogueCommon

theorem stageBody_callThunk (indirect : Bool) (dest : UInt32) :
    StageBody (fun st => callThunk st ir indirect dest) := by
  refine (StageBody.one (callThunkMain ir indirect dest) (fun _ => callThunkInvalid)).congr
    fun st hok => ?_
  unfold callThunk oneLabel
  dsimp only
  rw [hok.targets]
  rfl

/-- The three pieces of a single-access probe: the table lookup, the slow translation, the fault. -/
def singletonHit (write : Bool) (span : UInt32) (miss : UInt32) (b : CodeBuf) : CodeBuf :=
  let tbl := if write then frameOffWrWinTbl else frameOffRoWinTbl
  let b := emitPush64 b rcx
  let b := emitMov64rr b rcx rdx
  let b := emitShift64imm b .shr rcx 32
  let b := emitAlu32ri32 b .cmp rcx 4
  let b := emitJccRelaxFixup b .a miss
  let b := emitShift32imm b .shl rcx 4
  let b := emitAdd64rm b rcx rsp (frameOffEntryRsp + 16)
  let b := emitMov64rm b rax rcx (tbl + 8)
  let b := emitX64SubSpanChunks b (x64SpanSubChunks span) miss
  let b := emitAlu32rr b .cmp rdx rax
  let b := emitJccRelaxFixup b .a miss
  let b := emitAdd64rm b rdx rcx tbl
  emitRet (emitPop64 b rcx)

def singletonMiss (write : Bool) (helper : UInt32) (span : UInt32) (fault : UInt32) (b : CodeBuf) : CodeBuf :=
  let b := emitGuessTry b write span rdx rcx
  let b := emitPop64 b rcx
  let b := emitMovqXmmFromGpr b 6 rcx
  let b := emitShift32imm b .shr rcx 22
  let b := emitAlu64rr b .add x64Cu rcx
  let b := emitMov64rr b rax rdx
  let b := emitMov32ri b rcx span
  let b := emitCallFixup b helper
  let b := emitMovqGprFromXmm b rcx 6
  let b := emitJccRelaxFixup (emitTest64rr b rax rax) .e fault
  let b := emitMov64rr b rdx rax
  let b := emitShift32imm b .shr rcx 22
  emitRet (emitAlu64rr b .sub x64Cu rcx)

def singletonFault (epilogue : UInt32) (write : Bool) (span : UInt32) (b : CodeBuf) : CodeBuf :=
  let b := emitAlu64ri32 b .add rsp 8
  let b := emitMov64rm b rax rsp frameOffCtx
  let b := emitMov64mr b rax ctxOffFaultVaddr rdx
  let b := emitMov32mi b rax ctxOffFaultLen span
  let b := emitMov32mi b rax ctxOffFaultKind (if write then 2 else 1)
  let b := emitAlu32ri32 b .and rcx 0x3fffff
  emitJmpFixup (emitMov32ri b rax ExitCode.accessViolation.toUInt32) epilogue

theorem emitSingleton_eq (write : Bool) (span : UInt32) (st : EmitState) (h : st.targets = rtT) :
    emitSingleton st write span rtT.epilogueCommon 0 =
      twoLabels (fun miss _ => singletonHit write span miss)
        (fun _ fault => singletonMiss write (if write then rtT.translateStore else rtT.translateLoad)
          span fault)
        (fun _ _ => singletonFault rtT.epilogueCommon write span) st := by
  unfold emitSingleton twoLabels singletonHit singletonMiss singletonFault
  dsimp only
  rw [allocTarget_targets, allocTarget_targets, h]
  simp only [show ((0 : UInt32) == 0) = true from rfl, ↓reduceIte]

theorem stageBody_emitSingleton (write : Bool) (span : UInt32) :
    StageBody (fun st => emitSingleton st write span rtT.epilogueCommon 0) :=
  (StageBody.two _ _ _).congr fun st hok => emitSingleton_eq write span st hok.targets

/-- The three pieces of a run probe: the table lookup, the external resolver, the retreat to
    single-step code. -/
def runProbeHit (access : UInt8) (miss external : UInt32) (b : CodeBuf) : CodeBuf :=
  let tbl := if access == 1 then frameOffRoWinTbl else frameOffWrWinTbl
  let b := emitPush64 b rcx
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

def runProbeExternal (access : UInt8) (miss : UInt32) (b : CodeBuf) : CodeBuf :=
  let ext := if access == 1 then rtT.coldOocStepShared else rtT.coldDeoptStepShared
  let b := emitAlu32rr b .sub rax rdx
  let b := emitMov32rr b rcx rax
  let b := emitCallFixup (emitMov64rr b rax rdx) ext
  let b := emitJccFixup (emitTest64rr b rax rax) .e miss
  emitRet (emitPop64 (emitMov64rr b rdx rax) rcx)

def runProbeMiss (b : CodeBuf) : CodeBuf :=
  let b := emitPop64 b rdx
  let b := emitAlu64ri32 b .add rsp 8
  let b := emitShift32imm (emitMov32rr b rcx rdx) .shr rcx 22
  let b := emitAlu64rr b .add x64Cu rcx
  emitJmpFixup (emitAlu32ri32 b .and rdx 0x3fffff) rtT.coldStepCore

theorem emitRunProbe_eq (access : UInt8) (st : EmitState) (h : st.targets = rtT) :
    emitRunProbe st access =
      twoLabelsSwap (fun miss external => runProbeHit access miss external)
        (fun miss _ => runProbeExternal access miss) (fun _ _ => runProbeMiss) st := by
  unfold emitRunProbe twoLabelsSwap
  dsimp only
  rw [allocTarget_targets, allocTarget_targets, h]
  rfl

theorem stageBody_emitRunProbe (access : UInt8) : StageBody (fun st => emitRunProbe st access) :=
  (StageBody.twoSwap _ _ _).congr fun st hok => emitRunProbe_eq access st hok.targets

/-- What the stages have in common: they bind only their own labels and only append code. -/
def StageOk (f : EmitState → EmitState) : Prop :=
  StageBody f ∧ ∀ st, Appends AnyId st.cb (f st).cb

theorem StageOk.code {f : CodeBuf → CodeBuf} (h : ∀ b, Appends AnyId b (f b)) :
    StageOk (fun st => st.withCb f) :=
  ⟨StageBody.code f, fun st => by rw [withCb_cb]; exact h _⟩

theorem rtSteps_ok (hp : PatchingHelpersAppend) :
    ∀ p ∈ rtSteps ir owner callback table, p.1.toNat < 32 ∧ StageOk p.2 := by
  simp only [rtSteps, List.forall_mem_cons]
  refine ⟨⟨by decide, stageBody_resolver _ _ _ _, fun st => appends_resolver _ _ _ _ _⟩,
    ⟨by decide, .code (by apc)⟩,
    ⟨by decide, stageBody_resolver _ _ _ _, fun st => appends_resolver _ _ _ _ _⟩,
    ⟨by decide, stageBody_callThunk _ _ _, fun st => appends_callThunk _ _ _ _⟩,
    ⟨by decide, stageBody_callThunk _ _ _, fun st => appends_callThunk _ _ _ _⟩,
    ⟨by decide, stageBody_callThunk _ _ _, fun st => appends_callThunk _ _ _ _⟩,
    ⟨by decide, .code (by apc)⟩, ⟨by decide, .code (by apc)⟩, ⟨by decide, .code (by apc)⟩,
    ⟨by decide, .code (by apc)⟩, ⟨by decide, .code (by apc)⟩,
    ⟨by decide, .code fun b => (hp.extFast _ b _).trans (hp.translate _ _ _ _ _)⟩,
    ⟨by decide, .code fun b => (hp.extFast _ b _).trans (hp.translate _ _ _ _ _)⟩,
    ⟨by decide, .code fun b => hp.syscallTramp b _⟩,
    ⟨by decide, stageBody_emitSingleton _ _, fun st => appends_emitSingleton _ _ _ _ _⟩,
    ⟨by decide, stageBody_emitSingleton _ _, fun st => appends_emitSingleton _ _ _ _ _⟩,
    ⟨by decide, stageBody_emitSingleton _ _, fun st => appends_emitSingleton _ _ _ _ _⟩,
    ⟨by decide, stageBody_emitSingleton _ _, fun st => appends_emitSingleton _ _ _ _ _⟩,
    ⟨by decide, stageBody_emitSingleton _ _, fun st => appends_emitSingleton _ _ _ _ _⟩,
    ⟨by decide, stageBody_emitSingleton _ _, fun st => appends_emitSingleton _ _ _ _ _⟩,
    ⟨by decide, stageBody_emitSingleton _ _, fun st => appends_emitSingleton _ _ _ _ _⟩,
    ⟨by decide, stageBody_emitSingleton _ _, fun st => appends_emitSingleton _ _ _ _ _⟩,
    ⟨by decide, .code fun b => (hp.extFast _ b _).trans (hp.resolveExt _ _)⟩,
    ⟨by decide, .code fun b => (hp.extFast _ b _).trans (hp.resolveExt _ _)⟩,
    ⟨by decide, stageBody_emitRunProbe _, fun st => appends_emitRunProbe _ _⟩,
    ⟨by decide, stageBody_emitRunProbe _, fun st => appends_emitRunProbe _ _⟩,
    ⟨by decide, stageBody_emitRunProbe _, fun st => appends_emitRunProbe _ _⟩,
    ⟨by decide, .code (by apc)⟩, ⟨by decide, .code (by apc)⟩, fun p hp => by cases hp⟩

theorem rtSteps_nodup : ((rtSteps ir owner callback table).map fun p => p.1.toNat).Nodup := by
  simp only [rtSteps, List.map_cons, List.map_nil]
  decide

/-! ### Offsets through a list of stages -/

/-- After running stages none of which has id `k`, entry `k` is as before; labels allocated before
    the first of them stay bound where they were. -/
theorem foldl_stage : ∀ (l : List (UInt32 × (EmitState → EmitState))) (st : EmitState),
    (∀ p ∈ l, p.1.toNat < 32 ∧ StageOk p.2) → RtOk st → st.targetOffs.size + 2 * l.length < 4096 →
    RtOk (l.foldl runStage st) ∧ Appends AnyId st.cb (l.foldl runStage st).cb ∧
    (l.foldl runStage st).targetOffs.size ≤ st.targetOffs.size + 2 * l.length ∧
    ∀ k, k < st.targetOffs.size → (∀ p ∈ l, p.1.toNat ≠ k) →
      (l.foldl runStage st).targetOffs[k]! = st.targetOffs[k]!
  | [], st, _, hok, _ => ⟨hok, .refl _ _, by simp, fun _ _ _ => rfl⟩
  | p :: l, st, hl, hok, hsz => by
    obtain ⟨⟨hid, hb, happ⟩, hl'⟩ := List.forall_mem_cons.mp hl
    simp only [List.length_cons] at hsz ⊢
    have hm : RtOk (st.markTargetHere p.1) := by
      refine ⟨by rw [markTargetHere_targets, hok.targets], ?_, ?_⟩ <;>
        rw [mark_offs hok.targets, array_set_bang_size]
      · exact hok.lo
      · exact hok.hi
    have hms : (st.markTargetHere p.1).targetOffs.size = st.targetOffs.size := by
      rw [mark_offs hok.targets, array_set_bang_size]
    have h1 := hb.size _ hm
    rw [hms] at h1
    have hs : RtOk (runStage st p) :=
      ⟨hb.targets _ hm, by unfold runStage; have := hok.lo; omega, by unfold runStage; omega⟩
    have hs1 : (runStage st p).targetOffs.size ≤ st.targetOffs.size + 2 := h1.2
    have hs0 : st.targetOffs.size ≤ (runStage st p).targetOffs.size := h1.1
    obtain ⟨g1, g2, g3, g4⟩ := foldl_stage l (runStage st p) hl' hs (by omega)
    rw [List.foldl_cons]
    refine ⟨g1, ?_, by omega, fun k hk hne => ?_⟩
    · refine Appends.trans ?_ g2
      have := happ (st.markTargetHere p.1)
      rwa [markTargetHere_cb] at this
    · obtain ⟨hne1, hne2⟩ := List.forall_mem_cons.mp hne
      rw [g4 k (by omega) hne2]
      unfold runStage
      rw [hb.keep _ hm k (by omega), mark_offs hok.targets, set_get_ne hne1]

theorem rtEntry_ok : RtOk (rtEntry ir) := by
  refine ⟨by unfold rtEntry; rw [withCb_targets], ?_, ?_⟩ <;>
    (unfold rtEntry; rw [withCb_targetOffs]; decide)

theorem rtEntry_offs_size : (rtEntry ir).targetOffs.size = 32 := by
  unfold rtEntry; rw [withCb_targetOffs]; decide

/-- The state in front of stage `i` is well formed, for every `i`. -/
theorem rtStage_ok (hp : PatchingHelpersAppend) (i : Nat) :
    RtOk (rtStage ir owner callback table i) := by
  have hlen : (rtSteps ir owner callback table).length = 29 := rfl
  refine (foldl_stage _ _ (fun p h => rtSteps_ok ir owner callback table hp p (List.mem_of_mem_take h))
    (rtEntry_ok ir) ?_).1
  rw [rtEntry_offs_size, List.length_take, hlen]; omega

/-- `runtime_stage_offsets` from the append-only property of the self-patching helpers. Stage `i` binds id `(rtSteps …)[i].1`; in the table
    `runtime` returns, that entry is the byte offset at which stage `i`'s code starts, the final
    buffer extends the buffer stage `i` leaves, and a label the stage allocated for itself is
    still bound where the stage bound it. -/
theorem runtime_stage_offsets_of (hp : PatchingHelpersAppend) (i : Nat)
    (hi : i < (rtSteps ir owner callback table).length) :
    (runtime ir owner callback table).2[((rtSteps ir owner callback table)[i].1).toNat]! =
      (rtStage ir owner callback table i).cb.bytes.size.toUInt32 ∧
    Appends AnyId (rtStage ir owner callback table (i + 1)).cb
      (runtimeState ir owner callback table).cb ∧
    ∀ k, 32 ≤ k → k < (rtStage ir owner callback table (i + 1)).targetOffs.size →
      (runtime ir owner callback table).2[k]! =
        (rtStage ir owner callback table (i + 1)).targetOffs[k]! := by
  have hlen : (rtSteps ir owner callback table).length = 29 := rfl
  have hall := rtSteps_ok ir owner callback table hp
  have hnd := rtSteps_nodup ir owner callback table
  rw [runtime_helpers, runtimeState_eq_fold]
  have hsplit : (rtSteps ir owner callback table).foldl runStage (rtEntry ir) =
      ((rtSteps ir owner callback table).drop (i + 1)).foldl runStage
        (rtStage ir owner callback table (i + 1)) := by
    unfold rtStage
    rw [← List.foldl_append, List.take_append_drop]
  have hsucc : rtStage ir owner callback table (i + 1) =
      runStage (rtStage ir owner callback table i) (rtSteps ir owner callback table)[i] := by
    unfold rtStage
    rw [← List.take_append_getElem hi, List.foldl_append]; rfl
  have hok := rtStage_ok ir owner callback table hp i
  have hok1 := rtStage_ok ir owner callback table hp (i + 1)
  have hsize1 : (rtStage ir owner callback table (i + 1)).targetOffs.size ≤ 32 + 2 * 29 := by
    have := (foldl_stage ((rtSteps ir owner callback table).take (i + 1)) (rtEntry ir)
      (fun p h => hall p (List.mem_of_mem_take h)) (rtEntry_ok ir)
      (by rw [rtEntry_offs_size, List.length_take, hlen]; omega)).2.2.1
    rw [rtEntry_offs_size, List.length_take, hlen] at this
    unfold rtStage; omega
  obtain ⟨-, happ, -, hkeep⟩ := foldl_stage ((rtSteps ir owner callback table).drop (i + 1))
    (rtStage ir owner callback table (i + 1)) (fun p h => hall p (List.mem_of_mem_drop h)) hok1
    (by rw [List.length_drop, hlen]; omega)
  obtain ⟨hid, hb, -⟩ := hall _ (List.getElem_mem hi)
  rw [hsplit]
  have hlo := hok.lo
  refine ⟨?_, happ, fun k hk1 hk2 => hkeep k hk2 fun p h => ?_⟩
  · have hm : RtOk ((rtStage ir owner callback table i).markTargetHere
        (rtSteps ir owner callback table)[i].1) := by
      refine ⟨by rw [markTargetHere_targets, hok.targets], ?_, ?_⟩ <;>
        rw [mark_offs hok.targets, array_set_bang_size]
      · exact hok.lo
      · exact hok.hi
    rw [hkeep _ (by have := hok1.lo; omega) ?_, hsucc]
    · unfold runStage
      rw [hb.keep _ hm _ (by rw [mark_offs hok.targets, array_set_bang_size]; omega),
        mark_offs hok.targets, set_get_self (by omega)]
    · intro p h heq
      obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem h
      rw [List.getElem_drop] at hpj
      rw [List.length_drop] at hj
      refine List.pairwise_iff_getElem.mp hnd i (i + 1 + j) (by rw [List.length_map]; exact hi)
        (by rw [List.length_map]; omega) (by omega) ?_
      simp only [List.getElem_map]
      rw [hpj]; exact heq.symm
  · have := (hall p (List.mem_of_mem_drop h)).1; omega

/-- **The runtime's offset table is right.** Stage `i` binds id `(rtSteps …)[i].1`; in the table
    `runtime` returns, that entry is the byte offset at which stage `i`'s code starts, the final
    buffer extends the buffer stage `i` leaves, and a label the stage allocated for itself is
    still bound where the stage bound it. -/
theorem runtime_stage_offsets (i : Nat) (hi : i < (rtSteps ir owner callback table).length) :
    (runtime ir owner callback table).2[((rtSteps ir owner callback table)[i].1).toNat]! =
      (rtStage ir owner callback table i).cb.bytes.size.toUInt32 ∧
    Appends AnyId (rtStage ir owner callback table (i + 1)).cb
      (runtimeState ir owner callback table).cb ∧
    ∀ k, 32 ≤ k → k < (rtStage ir owner callback table (i + 1)).targetOffs.size →
      (runtime ir owner callback table).2[k]! =
        (rtStage ir owner callback table (i + 1)).targetOffs[k]! :=
  runtime_stage_offsets_of ir owner callback table patchingHelpersAppend i hi

#trjitt_verify_axioms runtimeState_eq_fold
#trjitt_verify_axioms runtime_stage_offsets

end Runtime
end Trjitt.Backend.X64Lazy
