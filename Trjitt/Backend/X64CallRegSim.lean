import Trjitt.Backend.X64PlanDefs
import Trjitt.Ir.OkHalt
import Trjitt.Backend.X64CertFlow
import Trjitt.Backend.X64ColdMidTable
import Trjitt.Backend.PlanFlow
import Trjitt.Backend.X64FrontImage
import Trjitt.Backend.X64MeterSim

/-!
# Indirect calls of a compiled program

`callReg_run_beta` takes a `callx` at the end of its block from the state between slots into the callee (`Called`), for a guest with `β` units more than the meter: to the code of the block
that starts there, or, for any other slot, to the program's own text on the shared stepper (`AtMid`), or to the C caller. `mid_step_run`
is one guest step there, for every instruction `wordB` admits: arithmetic, memory, branches, calls, syscalls and `exit`.
`mid_return` resumes a caller that called out of the middle of a block.

`MidOk` is what this asks of the program, as a computation: the planner's call targets, and that the slot behind a call starts a block.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64ReturnSites
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.X64HostOracle (HostLayout HostCallContract HostSide)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimMem (MemInv FramePos)
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64BlockRun
open Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64ColdCompiled Trjitt.Backend.ColdOp Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64ColdSim (MidImage MidDisp MidTable AtSlot Left Interior Plain Blank Easy OutAt midEntryItems lid midEnd word_offset)

attribute [local irreducible] X64ColdSim.LAt

/-! ## 1. What the program has to satisfy -/

/-- **What indirect calls ask of a program and its plan.** -/
structure MidOk (ir : PackedIrProg) (plan : MachPlan) : Prop where
  targets : TargetsOk ir plan
  /-- The pc table holds a slot, a label or a door in 30 bits. -/
  small   : ir.numSlots + 2 * plan.blocks.size + 21 < 2 ^ 30
  /-- A callee returns to a slot that starts a block. -/
  calls   : ∀ pc, pc < ir.numSlots → ((∃ t, ir.getSlot pc = .callImm t) ∨ ∃ r, ir.getSlot pc = .callReg r) → backB ir (certsAt ir plan) (pc + 1) = true
  words   : ∀ pc, pc < ir.numSlots → ir.isLeader pc = false → (ir.getSlot pc == .empty) = false → ∀ i,
    decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls = .ok i → wordB ir plan (certsAt ir plan) pc i = true

theorem after_le {ir : PackedIrProg} {q : Nat} (h : afterB ir (q + 1) = true) (hq : q < ir.numSlots) :
    q + 1 ≤ ir.numSlots ∧ (q + 1 < ir.numSlots → ir.isLeader (q + 1) = true) := by
  refine ⟨hq, fun hlt => ?_⟩
  simp only [afterB, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.resolve_left (by omega)

theorem back_split {ir : PackedIrProg} {plan : MachPlan} {q : Nat} (h : backB ir (certsAt ir plan) q = true) :
    afterB ir q = true ∧ certsAt ir plan q = [] := by
  simpa [backB] using h

/-! ## 2. The stepper in the image -/

section Compiled
variable {ir : PackedIrProg} {plan : MachPlan} {arch : X64Arch} {a : X64Abi} {vmE : VmState} {sys : SyscallHandler} {st : PackedIrState}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}

/-- **At a word of the program's own text**, in the middle of a block. -/
abbrev AtMid (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (vmE : VmState) (st : PackedIrState) (s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  AtSlot arch a ir (compileX64 ir plan).code (land ir plan) (coreN ir plan) (ir.numSlots + 17).toUInt32 (midCfg ir plan) vmE
    (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase) st s

/-- Out of the middle of a block. -/
abbrev LeftMid (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (vmE : VmState) (st : PackedIrState) (s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  Left arch a ir (compileX64 ir plan).code (land ir plan) (midCfg ir plan) vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase)
    (ThunkAt ir plan a.codeBase) (fun pc => finalAt ir plan (tableValue ir plan pc).toNat) st s

/-- The stepper of a compiled program with everything a run through the text relies on. -/
abbrev Stepper (arch : X64Arch) {a : X64Abi} (ir : PackedIrProg) (plan : MachPlan) {sys : SyscallHandler}
    (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) : Prop :=
  MidImage arch ir H (compileX64 ir plan).code (land ir plan) (coreN ir plan) (ir.numSlots + 16).toUInt32 (ir.numSlots + 17).toUInt32
    (ir.numSlots + 1).toUInt32 (ir.numSlots + 2).toUInt32 (ir.numSlots + 20).toUInt32 (midCfg ir plan) (endPool ir plan).words.size
    (x64FrameBias ir plan.cfg) (lid (coreN ir plan) (midEnd (some (midCfg ir plan)) + 2)) (lid (coreN ir plan) (midEnd (some (midCfg ir plan)) + 2 + 1))
    (fun pc => finalAt ir plan (tableValue ir plan pc).toNat)

theorem stepper_of (h : DriverFits ir plan) (hcr : plan.hasCallReg = true) (M : MidOk ir plan) (hs : StartsWf ir (drvInp plan))
    (hS : X64StoreFault.ServesFaults H) (hcfg : plan.cfg = ir.cfg) (hir : TargetIrWf ir) (hwf : AbiWf a)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) : Stepper arch ir plan H :=
  have hn := M.small
  compiled_mid h hcr hcfg hir.noGaps hS hwf himg (by omega) (by have := hir.entryLt; omega) (compiled_midTable h hcr M.targets hs hn a.codeBase)

theorem disp_of_listed {img : ByteArray} {off : UInt32 → Nat} {n k : Nat} {pool tl ts epi : UInt32} {mid : Option X64ColdMidConfig}
    {mc : X64ColdMidConfig} {dict bias : Nat} (hm : mid = some mc) (h : Listed img off n k (X64ColdSim.coreL n pool tl ts epi mid dict bias))
    (hend : X64ColdSim.EndsIn img k (X64ColdSim.coreL n pool tl ts epi mid dict bias)) : ∃ c0 c1 c2, MidDisp img off n epi mc c0 c1 c2 := by
  subst hm
  exact ⟨_, _, _, X64ColdSim.midDisp_of h.lat hend⟩

theorem compiled_disp (h : DriverFits ir plan) (hcr : plan.hasCallReg = true) :
    ∃ c0 c1 c2, MidDisp (compileX64 ir plan).code (land ir plan) (coreN ir plan) (ir.numSlots + 20).toUInt32 (midCfg ir plan) c0 c1 c2 := by
  have hc : HasCore ir plan := by unfold HasCore; rw [show (drvInp plan).info.hasCallReg = true from hcr, Bool.or_true]
  obtain ⟨P, Q⟩ := core_placed h hc
  exact disp_of_listed (midConfig_eq hcr) P Q

/-- **In the callee** of an indirect call: at the block that starts at slot `tgt`, or at its word. -/
def Called (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (vmE vm : VmState) (tgt : Nat) (t : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  (ir.isLeader tgt = true ∧ LiveIn arch a ir plan vmE (finalAt ir plan (tableValue ir plan tgt).toNat) { vm := vm } 0 t) ∨
  (ir.isLeader tgt = false ∧ AtMid arch a ir plan vmE { vm := vm, coldMidBlock := true } t)

/-- **The landing of an indirect call**: the pc table's entry `e` says where the call goes, and the shared entry leads to the word. -/
theorem landing (h : DriverFits ir plan) (hcr : plan.hasCallReg = true) (X : Stepper arch ir plan H)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) {tgt : Nat} (hhi : tgt < ir.numSlots) :
    ∃ e, PcEntry (compileX64 ir plan).code (land ir plan (ir.numSlots + 7).toUInt32) tgt e ∧
      (e.msb = true → finalAt ir plan (tableValue ir plan tgt).toNat < (compileX64 ir plan).code.size ∧
        e.signExtend 64 + a.codeBase.add (land ir plan (ir.numSlots + 7).toUInt32) = a.codeBase.add (finalAt ir plan (tableValue ir plan tgt).toNat)) ∧
      ∀ {vm : VmState} {t : State}, vm.pc = tgt →
        ((e.msb = true ∧ LiveIn arch a ir plan vmE (finalAt ir plan (tableValue ir plan tgt).toNat) { vm := vm } 0 t) ∨
          (e.msb = false ∧ LiveIn arch a ir plan vmE (land ir plan (ir.numSlots + 19).toUInt32) { vm := vm } 0 t ∧
            load64 t.proc.mm.mem (Addr.add (t.cpu.gpr.get rsp) 16) = ((e &&& 0x3FFFFFFF#32).setWidth 64) <<< 3 ∧
            load64 t.proc.mm.mem (Addr.add (t.cpu.gpr.get rsp) 24) = BitVec.ofNat 64 tgt)) →
        ExecReach arch.profile t (fun s => Called arch a ir plan vmE vm tgt s) := by
  cases hl : ir.isLeader tgt with
  | true =>
    obtain ⟨e, h1, h2, h3, h4⟩ := X.table.hot tgt hhi hl
    refine ⟨e, h1, fun _ => ⟨h3, h4⟩, fun _ hd => ?_⟩
    rcases hd with ⟨-, hd⟩ | ⟨hd, -⟩
    · exact ExecReach.refl (.inl ⟨hl, hd⟩)
    · rw [h2] at hd; cases hd
  | false =>
    obtain ⟨e, h1, h2, h3, h3'⟩ := X.table.word tgt hhi hl
    refine ⟨e, h1, fun hm => (by rw [h2] at hm; cases hm), fun {vm t} hpc hd => ?_⟩
    rcases hd with ⟨hd, -⟩ | ⟨-, g1, g2, g3⟩
    · rw [h2] at hd; cases hd
    · subst hpc
      have e19 : land ir plan (ir.numSlots + 19).toUInt32 = finalAt ir plan (ir.numSlots + 19) := land_fixed h (by decide)
      obtain ⟨L19, C19⟩ := compiled_coldMid h hcr
      exact (X64ColdSim.mid_enter X himg (coldMid := (ir.numSlots + 19).toUInt32) (st := { vm := vm, coldMidBlock := true })
        (by rw [e19]; exact C19) ⟨hhi, hl⟩ h1 h3 h3' (X64ColdSim.Live.congr (st := { vm := vm }) (t := { vm := vm, coldMidBlock := true }) rfl g1) g2 g3).mono fun s hs => .inr ⟨hl, hs⟩

/-! ## 3. `callx` at the end of a block -/

/-- A stub of the slot, among the targets of the image. -/
theorem faultStub_id (h : DriverFits ir plan) {s : EmitState} {hp : UInt32} {refund : Int} {code : ExitCode} {len kind : UInt8}
    (htk : TasksLe (s.allocFaultStub hp refund code len kind).1 (sExit ir (drvInp plan))) :
    (s.allocFaultStub hp refund code len kind).2.toNat < (compileX64CodeBuf ir plan).2.size ∧
      (compileX64CodeBuf ir plan).2[(s.allocFaultStub hp refund code len kind).2.toNat]!.toNat ≤ (compileX64CodeBuf ir plan).1.bytes.size := by
  obtain ⟨f, d, e1, e2, e3, -⟩ := alloc_lists s hp refund code len kind
  have hle := htk.1
  rw [e1, Array.toList_push] at hle
  obtain ⟨_, _, L, _⟩ := compiled_faultStub h (f := f) (Array.mem_toList_iff.mp (hle.subset (by simp)))
  rw [← e3]; exact ⟨L.lt, L.valid.1⟩

/-- **From the exit site of a slot's stub to the C caller.** -/
theorem stub_haltRel (h : DriverFits ir plan) (hwf : AbiWf a) {id hp hi idx : UInt32} {lo : UInt16} {aux : UInt8}
    {refund : Int} {p : Nat} {code : ExitCode} {vm : VmState} {t : State} (T : TrapAt ir plan id hp refund code hi idx lo aux)
    (hcu0 : 0 ≤ vm.cu.toInt) (hcu1 : vm.cu.toInt < 2 ^ 62)
    (hec : code ≠ .syscallAbort) (hpc : vm.pc = hp.toNat) (hR : X86SpanPerm arch.profile.feat t a.codeSpan .read)
    (x : ExitSite arch.profile a (compileX64 ir plan).code vm refund p t) (hp1 : 16 ≤ p) (hp2 : p + 104 ≤ a.stackDepth)
    (hrip : t.cpu.rip = a.codeBase.add (land ir plan id)) : ExecReach arch.profile t (HaltRel a code vm) :=
  faultStub_haltRel (idx := idx) (aux := aux) hwf hR x hp1 hp2 hrip T.sum hcu0 hcu1 hec hpc T.stub (compiled_faultShared_items h) T.desc
    (by rw [land_fixed h (by decide)]; exact (compiled_faultShared h).inside) T.table (testedEpi_compiled h)

private theorem doors_sharedStubs (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState) :
    (doorsPhase ir inp st).1.sharedStubs = st.sharedStubs := by
  have k : ∀ i, (doorState ir inp st i).1.sharedStubs = st.sharedStubs := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [doorState, doorNext]
      split
      · exact ih
      · show ((EmitState.markTargetHere _ _).withCb _).sharedStubs = _
        rw [withCb_tasks]
        exact (mark_tasks _ _).2.2.2.1.trans ih
  unfold doorsPhase
  split
  · exact k _
  · rfl

private theorem sExit_sharedStubs (ir : PackedIrProg) (inp : X64Stream.Input) :
    (sExit ir inp).sharedStubs = (sMid ir inp).1.sharedStubs := by
  have he : (sExit ir inp).sharedStubs = (sShared ir inp).sharedStubs := by
    unfold sExit exitPhase
    rw [← Array.foldl_toList]
    exact ((exit_step ir inp).fold_facts (sShared ir inp).exitStubs.toList (sShared ir inp)).2.2.2.2.2
  have hs : (sShared ir inp).sharedStubs = (sStubs ir inp).sharedStubs := by
    rw [shared_eq, withCb_tasks]
    exact (mark_tasks (sStubs ir inp) (drvTargets ir inp).directDepthFault).2.2.2.1
  have hm : (sStubs ir inp).sharedStubs = (sMid ir inp).1.sharedStubs := by
    unfold sStubs
    refine ((shared_step ir inp).fold_facts (stubList (sDoors ir inp).1) (sDoors ir inp).1).2.2.2.2.2.trans ?_
    unfold sDoors
    exact doors_sharedStubs ir inp _
  exact (he.trans hs).trans hm

/-- **The shared stub of the indirect calls in the compiled image**, under the id a site calls. -/
theorem compiled_callx {s : EmitState} (h : DriverFits ir plan) (hcr : plan.hasCallReg = true) (hcfg : plan.cfg = ir.cfg)
    (hnum : plan.numSlots.toNat = ir.numSlots) (hn : ir.numSlots < 2 ^ 31)
    (htk : TasksLe (s.stubFor (callxKey ir (hotPlan (drvInp plan)))).1 (sExit ir (drvInp plan))) :
    let tid := (s.stubFor (callxKey ir (hotPlan (drvInp plan)))).2
    (tid.toNat < (compileX64CodeBuf ir plan).2.size ∧ (compileX64CodeBuf ir plan).2[tid.toNat]!.toNat ≤ (compileX64CodeBuf ir plan).1.bytes.size) ∧
    land ir plan tid < (compileX64 ir plan).code.size ∧
    ItemsAt (compileX64 ir plan).code (land ir plan) (land ir plan tid) (callxStub (x64CallFrameStep ir.version ir.cfg)
      (Int32.ofInt ((ir.cfg.maxCallDepth - 1 : Nat) : Int)) ir.cfg.textVaddr ir.numSlots.toUInt64 (ir.numSlots + 15).toUInt32
      (ir.numSlots + 7).toUInt32 (ir.numSlots + 19).toUInt32 (ir.numSlots + 20).toUInt32) := by
  intro tid
  have ek : callxKey ir (hotPlan (drvInp plan)) = .callx (x64CallFrameStep ir.version ir.cfg)
      (Int32.ofInt ((ir.cfg.maxCallDepth - 1 : Nat) : Int)) ir.cfg.textVaddr ir.numSlots.toUInt64 := by
    have ecfg : (hotPlan (drvInp plan)).cfg = ir.cfg := hcfg
    have enum : (hotPlan (drvInp plan)).numSlots.toUInt64 = ir.numSlots.toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [show ir.numSlots.toUInt64.toNat = ir.numSlots by show ir.numSlots % 2 ^ 64 = _; omega]
      exact (UInt32.toNat_toUInt64 _).trans hnum
    unfold callxKey
    rw [ecfg, enum]
  have hknown : (s.stubFor (callxKey ir (hotPlan (drvInp plan)))).1.sharedStubs[callxKey ir (hotPlan (drvInp plan))]? = some tid := by
    show (s.stubFor _).1.sharedStubs[_]? = some (s.stubFor _).2
    unfold EmitState.stubFor; split
    · assumption
    · exact Std.HashMap.getElem?_insert_self
  have hk := htk.shared _ _ hknown
  rw [sExit_sharedStubs] at hk
  obtain ⟨u, U⟩ := compiled_sharedAt h hk
  have L := U.label
  rw [ek] at L
  have ev : sharedNext ir (drvInp plan) (.callx (x64CallFrameStep ir.version ir.cfg) (Int32.ofInt ((ir.cfg.maxCallDepth - 1 : Nat) : Int)) ir.cfg.textVaddr
      ir.numSlots.toUInt64) tid u = (u.markTargetHere tid).withCb fun b => emitX64CallxStub b (x64CallFrameStep ir.version ir.cfg)
        (Int32.ofInt ((ir.cfg.maxCallDepth - 1 : Nat) : Int)) ir.cfg.textVaddr ir.numSlots.toUInt64 u.targets := by
    unfold sharedNext; dsimp only; rw [markTargetHere_targets]
  rw [ev, X64LayoutProofs.withCb_cb, markTargetHere_cb, U.targets] at L
  have E := callxStub_emits u.cb (x64CallFrameStep ir.version ir.cfg) (Int32.ofInt ((ir.cfg.maxCallDepth - 1 : Nat) : Int))
    ir.cfg.textVaddr ir.numSlots.toUInt64 (drvTargets ir (drvInp plan))
  obtain ⟨I, -⟩ := X64WinProbeLayout.seg (offs := (compileX64CodeBuf ir plan).2) (ptid := (mkFixedTargets ir.numSlots).pcTable)
    E L.wf (wf_compiled h) L.ext (fun opc x hx => by
      have : x = (ir.numSlots + 15).toUInt32 ∨ x = (ir.numSlots + 20).toUInt32 ∨ x = (ir.numSlots + 7).toUInt32 ∨
          x = (ir.numSlots + 19).toUInt32 := by
        unfold callxStub callxChecks at hx
        split at hx <;> simp only [compactChecks, wideChecks, targetCheck, thunkGuard, calleeItems, pushItems, proHead, lookupItems, dispatchItems, optIns,
          List.mem_append, List.mem_cons, reduceCtorEq, List.not_mem_nil, List.map_cons, List.map_nil, or_false, false_or,
          Item.rel.injEq] at hx <;> grind [drvTargets, mkFixedTargets]
      rcases this with rfl | rfl | rfl | rfl
      · exact fixed_target h (by decide)
      · exact fixed_target h (by decide)
      · exact fixed_target h (by decide)
      · have L := (compiled_coldMid h hcr).1
        rw [show (ir.numSlots + 19).toUInt32.toNat = ir.numSlots + 19 from toUInt32_toNat_of_lt (by omega)]
        exact ⟨L.lt, L.valid.1⟩)
  have at' : land ir plan tid = x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 u.cb.bytes.size := by
    unfold land X64DriverTotal.landing; rw [L.offset]
  rw [← at'] at I
  exact ⟨⟨L.lt, L.valid.1⟩, by unfold land X64DriverTotal.landing; exact L.inside, I⟩

/-! ## 4. One guest step in the program's text -/

/-- **Behind a call out of the middle of a block**: the dispatch goes on at the return slot, which starts a block or lies behind the
    last one. -/
theorem mid_return (h : DriverFits ir plan) (X : Stepper arch ir plan H) (hwf : AbiWf a) (hroom : StackRoom a ir.cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) (hcr : plan.hasCallReg = true) {t : State}
    (hL : LiveIn arch a ir plan vmE (midPop ir plan + (popTail .mid).flatten.length) st 0 t)
    (h16 : load64 t.proc.mm.mem (Addr.add (t.cpu.gpr.get rsp) 16) = BitVec.ofNat 64 st.vm.pc)
    (hle : st.vm.pc ≤ ir.numSlots) (hl : st.vm.pc < ir.numSlots → ir.isLeader st.vm.pc = true) :
    ExecReach arch.profile t (fun s => LeftMid arch a ir plan vmE st s) := by
  obtain ⟨c0, c1, c2, D⟩ := compiled_disp h hcr
  refine ExecReach.trans (X64ColdSim.back_in (pc := st.vm.pc) hwf hroom himg hL D.reload h16) fun u hu => ?_
  have hu1 := hu.1
  unfold midPop at hu1
  rw [← D.l21] at hu1
  refine (X64ColdSim.dispatch_run D rfl X.small X.table X.tabIn X.ovrIn (testedEpi_compiled h) hwf hroom himg hu1 hu.2 hle hl).mono ?_
  rintro v (⟨g1, g2⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩)
  · exact .inl ⟨g1, hl g1, g2⟩
  · exact .inr (.inl ⟨Nat.le_of_eq g1.symm, g2, g3⟩)
  · exact .inr (.inr ⟨Nat.le_of_eq g1.symm, g2, g3⟩)

/-- **The call out of a word**, into the callee. -/
theorem call_out_run (h : DriverFits ir plan) (hcr : CallxLive ir plan) (hcfg : plan.cfg = ir.cfg) (hir : TargetIrWf ir) (X : Stepper arch ir plan H)
    (hwf : AbiWf a) (hroom : StackRoom a ir.cfg) (himg : (compileX64 ir plan).code.size ≤ a.codeLen) {tgt : Nat} (hhi : tgt < ir.numSlots) {t : State}
    (hdepth : ¬ st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth)
    (ho : OutAt arch ir.version ir.cfg a (compileX64 ir plan).code (land ir plan) (coreN ir plan) vmE (x64FrameBias ir plan.cfg)
      (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase) st tgt t) :
    ExecReach arch.profile t (fun s => Called arch a ir plan vmE (calledVm ir st tgt) tgt s) := by
  obtain ⟨c0, c1, c2, D⟩ := compiled_disp h hcr.1
  obtain ⟨e, h1, h2, h3⟩ := landing (vmE := vmE) h hcr.1 X himg hhi
  have e19 : land ir plan (ir.numSlots + 19).toUInt32 = finalAt ir plan (ir.numSlots + 19) := land_fixed h (by decide)
  have hpopIn : midPop ir plan < (compileX64 ir plan).code.size := by
    have h1 := D.reload.1.1
    simp only [popTail, List.flatten_nil, List.length_nil, Nat.add_zero, List.length_map] at h1
    have h0 : 0 < (mov64rm rdx rsp frameOffWin0Spill).length := by decide
    unfold midPop; omega
  refine ExecReach.trans (X64ColdSim.call_out (ir := ir) D rfl hcfg hwf hroom himg rfl rfl (by rw [hir.noGaps]; exact hir.frameSize_lt) X.small ho.1 hdepth hhi
    ho.2.1 ho.2.2 h1 h2 X.tabIn (by show land ir plan (ir.numSlots + 19).toUInt32 < _; rw [e19]; exact (compiled_coldMid h hcr.1).1.inside)
    ⟨_, rfl, hpopIn, D.pop, fun _ => ⟨hcr, rfl⟩, nofun⟩) fun u hu => h3 rfl hu

/-- The return slot of a call record starts a block or lies behind the last slot. -/
def BackOk (ir : PackedIrProg) (plan : MachPlan) (f : CallFrame) : Prop :=
  f.returnPc ≤ ir.numSlots ∧ (f.returnPc < ir.numSlots → ir.isLeader f.returnPc = true) ∧ certsAt ir plan f.returnPc = []

/-- What a step in the program's text keeps of the guest. -/
structure TextStep (ir : PackedIrProg) (plan : MachPlan) (st st' : PackedIrState) : Prop where
  cold : st'.coldMidBlock = !ir.isLeader st'.vm.pc
  le   : st'.vm.pc ≤ ir.numSlots
  back : (∀ f ∈ st.vm.frames, BackOk ir plan f) → ∀ f ∈ st'.vm.frames, BackOk ir plan f

/-- A step in the text runs the instruction at the slot. -/
theorem text_step {i : Insn} (hcu : ¬ st.vm.cu ≤ 0) (hi : Interior ir st) (hc : st.coldMidBlock = true) (hne : (ir.getSlot st.vm.pc == .empty) = false)
    (hd : decodeAtWithMode ir.version ir.rawText st.vm.pc ir.version.staticSyscalls = .ok i) :
    stepPackedIr ir sys st = stepOpView ir sys (IrOpView.ofInsn i) st true := by
  unfold stepPackedIr
  simp only [hcu, Nat.not_le.mpr hi.1, hc, hi.2, hne, hd, Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]

/-- An instruction that is no transfer to or from a function. -/
def Stays (ir : PackedIrProg) : Insn → Prop
  | .callImm t => (decide (t.toUInt32.toNat ≥ ir.numSlots) || ir.getSlot t.toUInt32.toNat == .empty) = true
  | .callSyscall _ | .callReg _ | .exit => False
  | _ => True

theorem stays_step {i : Insn} (hs : Stays ir i) (hw : (IrOpView.ofInsn i).operandOk ir.version ir.numSlots st.vm.pc = true)
    (hpc : st.vm.pc < ir.numSlots) {st' : PackedIrState} (h : stepOpView ir sys (IrOpView.ofInsn i) st true = .cont st') :
    TextStep ir plan st st' ∧ HostSide.of st'.vm = .of st.vm := by
  have hside := (stepOpView_sideAt ir sys (IrOpView.ofInsn i) (st := st) (st' := st') (c := true) (by
    intro x hx; cases i <;> first | exact hs | cases hx)).1 h
  refine ⟨?_, hside⟩
  clear hside
  have keep : ∀ {t : PackedIrState}, t.coldMidBlock = (!ir.isLeader t.vm.pc) → t.vm.pc ≤ ir.numSlots → t.vm.frames = st.vm.frames → TextStep ir plan st t :=
    fun h1 h2 h3 => ⟨h1, h2, fun hb => by rw [h3]; exact hb⟩
  revert h hw hs
  cases i with
  | callImm t =>
    intro hs _
    simp only [Stays] at hs
    simp only [IrOpView.ofInsn, stepOpView, hs, ↓reduceIte]
    intro h; cases h
  | callSyscall _ | callReg _ | exit => intro hs; exact hs.elim
  | ja d =>
    intro _ hw
    simp only [IrOpView.ofInsn, IrOpView.operandOk, jumpOk, decide_eq_true_eq] at hw
    simp only [IrOpView.ofInsn, stepOpView]
    rintro ⟨⟩
    exact keep rfl (Nat.le_of_lt hw) rfl
  | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    intro _ hw
    simp only [IrOpView.ofInsn, IrOpView.operandOk, jumpOk, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [IrOpView.ofInsn, stepOpView]
    rintro ⟨⟩
    refine keep rfl ?_ rfl
    show (if _ then _ else _) ≤ _
    split
    · exact Nat.le_of_lt hw.2
    · exact hpc
  | lddw _ _ =>
    intro _ hw
    simp only [IrOpView.ofInsn, IrOpView.operandOk, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [IrOpView.ofInsn, stepOpView]
    rintro ⟨⟩
    exact keep rfl hw.2 rfl
  | _ =>
    intro _ _
    simp only [IrOpView.ofInsn, stepOpView]
    first
      | (rintro ⟨⟩; exact keep rfl hpc rfl)
      | (split <;> first
          | (intro h; cases h; done)
          | (rintro ⟨⟩; exact keep rfl hpc rfl))

/-- `wordB` for an instruction that stays: `mid_step` covers it. -/
theorem easy_of {i : Insn} {pc : Nat} (hw : wordB ir plan (certsAt ir plan) pc i = true) (hs : Stays ir i) : Easy ir pc i := by
  have lt11 : ∀ {r : Sbpf.Reg}, rregOk r = true → r.toNat < 11 := fun h => by simpa [rregOk] using h
  have lt10 : ∀ {r : Sbpf.Reg}, wregOk r = true → r.toNat < 11 := fun {r} h => by
    exact Nat.lt_succ_of_lt (by simpa [wregOk] using h)
  unfold wordB at hw
  rw [Bool.and_eq_true] at hw
  obtain ⟨h1, h2⟩ := hw
  cases i with
  | callSyscall _ | callReg _ | exit => exact hs.elim
  | callImm t =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    simp only [Stays] at hs
    have e : t.toUInt32.toNat = t := toUInt32_toNat_of_lt h2.1
    rw [e] at hs
    exact .inr (.inr (.inr ⟨t, rfl, h2.1, hs⟩))
  | ja d => exact .inr (.inl ⟨d, rfl, by simpa using h2⟩)
  | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    exact .inr (.inr (.inl ⟨h1, fun _ => ⟨_, _, _, _, _, rfl, by simpa using h2⟩⟩))
  | alu64Imm op d imm =>
    refine .inl ⟨?_, h2⟩
    simp only [IrOpView.ofInsn, IrOpView.operandOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with h1 | h1
    · exact lt10 h1
    · show d.toNat < 11
      rw [h1.1.1]; decide
  | alu32Imm _ _ _ | endian _ _ | lddw _ _ | stImm _ _ _ _ =>
    refine .inl ⟨?_, h2⟩
    simp only [IrOpView.ofInsn, IrOpView.operandOk, Bool.and_eq_true] at h1
    first | exact lt10 h1.1 | exact lt10 h1 | exact lt11 h1
  | alu64Reg _ _ _ | alu32Reg _ _ _ =>
    refine .inl ⟨?_, h2⟩
    simp only [IrOpView.ofInsn, IrOpView.operandOk, Bool.and_eq_true] at h1
    exact ⟨lt10 h1.1.1, lt11 h1.1.2⟩
  | ldx _ _ _ _ | stx _ _ _ _ =>
    refine .inl ⟨?_, h2⟩
    simp only [IrOpView.ofInsn, IrOpView.operandOk, Bool.and_eq_true] at h1
    first | exact ⟨lt10 h1.1, lt11 h1.2⟩ | exact ⟨lt11 h1.1, lt11 h1.2⟩

/-- **Where the host stands after a step in the text**: at the next word, out of the middle of a block, or behind the block of a
    caller in compiled code. -/
def Lands (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (vmE : VmState) (st : PackedIrState) (t : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  AtMid arch a ir plan vmE st t ∨ LeftMid arch a ir plan vmE st t ∨
  ∃ e, ReturnsTo ir plan st.vm.pc e ∧ (st.vm.pc < ir.numSlots → ir.isLeader st.vm.pc = true) ∧
    certsAt ir plan st.vm.pc = [] ∧ LiveIn arch a ir plan vmE (offAt ir plan e) st 0 t

theorem Called.lands {vm : VmState} {tgt : Nat} {t : State} (hhi : tgt < ir.numSlots) (hpc : vm.pc = tgt) (h : Called arch a ir plan vmE vm tgt t) :
    Lands arch a ir plan vmE (PackedIrState.clearWins vm (!ir.isLeader tgt)) t := by
  subst hpc
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inr (.inl (.inl ⟨hhi, h1, X64ColdSim.Live.congr (st := { vm := vm }) rfl h2⟩))
  · rw [h1]; exact .inl h2

/-- What the host has done for the guest's step `st → st'`. After a syscall guest memory may lie elsewhere. -/
def Followed (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler) (vmE : VmState)
    (st st' : PackedIrState) (t : State)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  Lands arch a ir plan vmE st' t ∨
  ∃ hash HL', sys hash (syscallVm st) = .cont st'.vm ∧ AbiWf (movedAbi a HL') ∧ Lands arch (movedAbi a HL') ir plan st'.vm st' t

theorem back_mem {fs : Array CallFrame} (h : fs.size > 0) : fs.back! ∈ fs := by
  have : fs.back! = fs[fs.size - 1] := by unfold Array.back!; exact getElem!_pos fs _ _
  rw [this]; exact Array.getElem_mem _

theorem pop_mem {fs : Array CallFrame} {f : CallFrame} (h : f ∈ fs.pop) : f ∈ fs := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp h
  rw [Array.getElem_pop]; exact Array.getElem_mem _

set_option maxHeartbeats 1000000 in
/-- **One guest step in the program's text.** -/
theorem mid_step_run (h : DriverFits ir plan) (hcr : CallxLive ir plan) (hcfg : plan.cfg = ir.cfg) (hir : TargetIrWf ir) (M : MidOk ir plan)
    (hs : StartsWf ir (drvInp plan)) (X : Stepper arch ir plan H) (hwf : AbiWf a) (hroom : StackRoom a ir.cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) (hkeeps : plan.hasSyscalls = true → SyscallKeeps sys)
    (hmem : a.answers = true → AnswersMem sys ir.cfg) (hback : ∀ f ∈ st.vm.frames, BackOk ir plan f)
    (hexit : st.vm.pc < ir.numSlots → FrameSaves.AtExit ir (FrameSaves.codeAt (FrameSaves.frameSaves ir)) st)
    (hc : st.coldMidBlock = true) {s : State}
    (hA : AtMid arch a ir plan vmE st s) :
    arch.OReachSide H s (.of st.vm) (fun t g => match stepPackedIr ir sys st with
      | .cont st' => g = .of st'.vm ∧ TextStep ir plan st st' ∧ Followed arch a ir plan sys vmE st st' t
      | .halt code vm => (HaltRel a code vm t ∨ (st.vm.cu ≤ 0 ∧ code = .outOfCompute ∧ X64ColdSim.Told a 0 .outOfCompute vm t)) ∧
          (code = .ok → X64ProgramMem.HostReads a vm.mem t ∧ g = .of vm)
      | _ => False) := by
  have hin : Interior ir st := hA.1
  -- the steps `mid_step` covers
  have easy : ¬ st.vm.cu ≤ 0 → Plain ir st.vm.pc → (∀ vm, stepPackedIr ir sys st ≠ .halt .ok vm) →
      (∀ c v, stepPackedIr ir sys st = .halt c v → 0 ≤ v.cu.toInt) →
      (∀ st', stepPackedIr ir sys st = .cont st' → TextStep ir plan st st' ∧ HostSide.of st'.vm = .of st.vm) →
      arch.OReachSide H s (.of st.vm) (fun t g => match stepPackedIr ir sys st with
        | .cont st' => g = .of st'.vm ∧ TextStep ir plan st st' ∧ Followed arch a ir plan sys vmE st st' t
        | .halt code vm => (HaltRel a code vm t ∨ (st.vm.cu ≤ 0 ∧ code = .outOfCompute ∧ X64ColdSim.Told a 0 .outOfCompute vm t)) ∧
            (code = .ok → X64ProgramMem.HostReads a vm.mem t ∧ g = .of vm)
        | _ => False) := fun _ hp hno hvcu hk => by
    refine (X64ColdSim.mid_step X hp hc hA (.of st.vm)).mono fun t g ⟨hd, hg⟩ => ?_
    revert hd hk hno hvcu
    cases stepPackedIr ir sys st with
    | cont st' =>
      intro _ _ hk hd
      obtain ⟨k1, k2⟩ := hk st' rfl
      exact ⟨hg.trans k2.symm, k1, .inl (hd.2.elim .inl fun hl => .inr (.inl hl))⟩
    | halt c v => exact fun hno hvcu _ hd => ⟨.inl (X64ColdSim.told_zero hd (hvcu c v rfl)), fun e => absurd (by rw [e]) (hno v)⟩
    | contSpan => exact fun _ _ _ hd => hd
    | haltSpan => exact fun _ _ _ hd => hd
  by_cases hcu : st.vm.cu ≤ 0
  · obtain ⟨_, e, -, htok, hblank, hw⟩ := hA
    have hstep := stepPackedIr_cu_le_zero ir sys st hcu
    rw [hstep]
    by_cases hb : Blank ir st.vm.pc
    · exact (oreach_of_execReach H (X64ColdSim.word_ooc X.image (hblank hb).word.opc rfl hcu hw) _).mono fun t g hd => ⟨.inr ⟨hcu, rfl, hd.1⟩, fun e => nomatch e⟩
    · simp only [Blank, not_or, Bool.not_eq_true, Classical.not_forall, Decidable.not_not] at hb
      obtain ⟨b1, i, b2⟩ := hb
      exact (oreach_of_execReach H (X64ColdSim.word_ooc X.image (htok i b1 (Classical.not_not.mp b2)).word.opc rfl hcu hw) _).mono fun t g hd => ⟨.inr ⟨hcu, rfl, hd.1⟩, fun e => nomatch e⟩
  by_cases hb : Blank ir st.vm.pc
  · suffices hb' : stepPackedIr ir sys st = .halt .invalidCallTarget { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN } by
      exact easy hcu (.inl hb) (fun vm => by rw [hb']; exact fun h => nomatch h) (fun c v h => by
        rw [hb'] at h; injection h with _ hv; subst hv
        have hpos : 0 < st.vm.cu.toInt := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hcu; omega
        have := Arm64SliceSim.cu_pred_toInt (by omega : 1 ≤ st.vm.cu.toInt); show 0 ≤ (st.vm.cu - 1).toInt; omega) fun st' hst => by rw [hb'] at hst; cases hst
    unfold stepPackedIr
    simp only [hcu, Nat.not_le.mpr hin.1, hc, hin.2, Bool.not_false, Bool.and_self, ↓reduceIte]
    split
    · rfl
    · rename_i hne
      split
      · rename_i i hi; exact absurd hi (hb.resolve_left hne i)
      · rfl
  simp only [Blank, not_or, Bool.not_eq_true, Classical.not_forall, Decidable.not_not] at hb
  obtain ⟨hne, i, hd⟩ := hb
  replace hd := Classical.not_not.mp hd
  have hword := M.words _ hin.1 hin.2 hne i hd
  have hstep := text_step (sys := sys) hcu hin hc hne hd
  have hops : (IrOpView.ofInsn i).operandOk ir.version ir.numSlots st.vm.pc = true := (Bool.and_eq_true_iff.mp hword).1
  by_cases hst : Stays ir i
  · exact easy hcu (.inr ⟨hne, i, hd, easy_of hword hst⟩) (fun vm he => by
      rw [hstep] at he
      have := (stepOpView_ok (.inl fun hash e => by cases i <;> first | exact hst | cases e) he).1
      cases i <;> first | exact hst | cases this) (fun c v he => by
      rw [hstep] at he
      have h1 : 0 < st.vm.cu.toInt := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hcu; omega
      have h2 := Arm64SliceSim.cu_pred_toInt (by omega : 1 ≤ st.vm.cu.toInt)
      cases i <;> first | exact False.elim hst | (simp only [IrOpView.ofInsn, stepOpView] at he; (repeat' split at he) <;> cases he <;> simp only [loadFaultVm, storeFaultVm] <;> omega)) fun st' he => stays_step (sys := sys) hst hops hin.1 (hstep ▸ he)
  obtain ⟨_, e, -, htok, -, hw⟩ := hA
  have hT := htok i hne hd
  have hN : ir.numSlots < 2 ^ 31 := X.small
  obtain ⟨c0, c1, c2, D⟩ := compiled_disp h hcr.1
  have hsites := retSites h hs a
  have hbig := hir.callDepth_lt
  have lift : ∀ {P : State → Prop}, ExecReach arch.profile s P → arch.OReachSide H s (.of st.vm) (fun t g => P t ∧ g = .of st.vm) :=
    fun hx => oreach_of_execReach H hx _
  have pushed : ∀ {tgt : Nat}, tgt < ir.numSlots → backB ir (certsAt ir plan) (st.vm.pc + 1) = true →
      TextStep ir plan st (PackedIrState.clearWins (calledVm ir st tgt) (!ir.isLeader tgt)) := fun {tgt} h1 h2 => by
    refine ⟨rfl, Nat.le_of_lt h1, fun hb f hf => ?_⟩
    rcases Array.mem_push.mp (show f ∈ st.vm.frames.push (guestFrame st) from hf) with hf | rfl
    · exact hb f hf
    · obtain ⟨h3, h4⟩ := back_split h2
      exact ⟨(after_le h3 hin.1).1, (after_le h3 hin.1).2, h4⟩
  rw [hstep]
  have hafter := (Bool.and_eq_true_iff.mp hword).2
  cases i with
  | exit =>
    have hW := hT.word
    rw [show encodeColdMidInsn ir.version ir.numSlots (fun q => q < ir.numSlots && ir.getSlot q == .empty) .exit = (packColdWord coldOpcExit 0 0 0 0, none) from rfl,
      Trjitt.Backend.ColdOp.unpack_packColdWord _ _ _ _ _ X64ColdSim.zero16 X64ColdSim.zero16] at hW
    refine (lift (X64ColdSim.exit_mid X.image X.halts X.cases hroom himg hsites (leftAlone_mid (hexit hin.1) hc) rfl hcu hW hw)).trans fun t g ⟨ht, hg⟩ => ?_
    subst hg
    rcases ht with ⟨h0, ht⟩ | ⟨h0, kR, hB, hL⟩
    · have e1 : stepOpView ir sys (IrOpView.ofInsn .exit) st true = .halt .ok { st.vm with cu := st.vm.cu - 1 } := by
        simp only [IrOpView.ofInsn, stepOpView, h0, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte]
      rw [e1]
      exact X64Arch.OReachSide.refl ⟨.inl ht.1, fun _ => ⟨ht.2, rfl⟩⟩
    · have e1 : stepOpView ir sys (IrOpView.ofInsn .exit) st true = .cont (PackedIrState.clearWins (returnedVm st st.vm.frames.back!)
          (!ir.isLeader st.vm.frames.back!.returnPc)) := by
        simp only [IrOpView.ofInsn, stepOpView, h0, ↓reduceIte, Bool.true_and]; rfl
      rw [e1]
      have hbk := hback _ (back_mem h0)
      have hts : TextStep ir plan st (PackedIrState.clearWins (returnedVm st st.vm.frames.back!) (!ir.isLeader st.vm.frames.back!.returnPc)) :=
        ⟨rfl, hbk.1, fun hb f hf => hb f (pop_mem (show f ∈ st.vm.frames.pop from hf))⟩
      rcases cameBack_of (st := { vm := returnedVm st st.vm.frames.back! }) hB hL with ⟨e, R, r2⟩ | ⟨-, r1, r2⟩
      · exact X64Arch.OReachSide.refl ⟨rfl, hts, .inl (.inr (.inr ⟨e, R, hbk.2.1, hbk.2.2, X64ColdSim.Live.congr (st := { vm := returnedVm st st.vm.frames.back! }) rfl r2⟩))⟩
      · refine (oreach_of_execReach H (mid_return (st := PackedIrState.clearWins (returnedVm st st.vm.frames.back!) (!ir.isLeader st.vm.frames.back!.returnPc))
          h X hwf hroom himg hcr.1 (X64ColdSim.Live.congr (st := { vm := returnedVm st st.vm.frames.back! }) rfl r1) r2 hbk.1 hbk.2.1) _).mono fun u g ⟨hu, hg⟩ => ?_
        exact ⟨hg, hts, .inl (.inr (.inl hu))⟩
  | callImm t =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hafter
    have e32 : t.toUInt32.toNat = t := toUInt32_toNat_of_lt hafter.1
    have hv : (decide (t ≥ ir.numSlots) || ir.getSlot t == .empty) = false := by
      simp only [Stays, e32, Bool.not_eq_true] at hst; exact hst
    have htn : t < ir.numSlots := by simpa using (Bool.or_eq_false_iff.mp hv).1
    have hW := hT.word
    have en : encodeColdMidInsn ir.version ir.numSlots (fun q => q < ir.numSlots && ir.getSlot q == .empty) (.callImm t) = (packColdWord coldOpcCallImm 0 0 0 t.toUInt32, none) := by
      show (if (decide (t ≥ ir.numSlots) || (decide (t < ir.numSlots) && ir.getSlot t == .empty)) = true then _ else _) = _
      rw [decide_eq_true htn, Bool.true_and, hv]; rfl
    rw [en, Trjitt.Backend.ColdOp.unpack_packColdWord _ _ _ _ _ X64ColdSim.zero16 X64ColdSim.zero16] at hW
    refine (lift (X64ColdSim.word_callImm X.image X.halts X.cases D.in20 hroom himg hcfg hbig hN rfl hcu (by rw [e32]; exact htn) hW hw)).trans fun u g ⟨hu, hg⟩ => ?_
    subst hg
    have hv' : (decide (t.toUInt32.toNat ≥ ir.numSlots) || ir.getSlot t.toUInt32.toNat == .empty) = false := by rw [e32]; exact hv
    rcases hu with ⟨h0, hu⟩ | ⟨h0, hu⟩
    · have e1 : stepOpView ir sys (IrOpView.ofInsn (.callImm t)) st true = .halt .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } := by
        simp only [IrOpView.ofInsn, stepOpView, hv', h0, Bool.false_eq_true, ↓reduceIte]
      rw [e1]; exact X64Arch.OReachSide.refl ⟨.inl hu, fun e => nomatch e⟩
    · have e1 : stepOpView ir sys (IrOpView.ofInsn (.callImm t)) st true = .cont (PackedIrState.clearWins (calledVm ir st t) (!ir.isLeader t)) := by
        simp only [IrOpView.ofInsn, stepOpView, e32, hv, h0, Bool.false_eq_true, ↓reduceIte, Bool.true_and]; rfl
      rw [e1]
      rw [e32] at hu
      exact (oreach_of_execReach H (call_out_run h hcr hcfg hir X hwf hroom himg htn h0 hu) _).mono fun v g ⟨hv, hg⟩ =>
        ⟨hg, pushed htn hafter.2, .inl (hv.lands htn rfl)⟩
  | callReg r =>
    have hr : r.toNat < 11 := by simpa [IrOpView.ofInsn, IrOpView.operandOk, rregOk] using hops
    have hW := hT.word
    rw [show encodeColdMidInsn ir.version ir.numSlots (fun q => q < ir.numSlots && ir.getSlot q == .empty) (.callReg r) = (packColdWord coldOpcCallReg r 0 0 0, none) from rfl,
      Trjitt.Backend.ColdOp.unpack_packColdWord _ _ _ _ _ (by omega) X64ColdSim.zero16] at hW
    refine (lift (X64ColdSim.word_callReg X.image X.halts X.cases D.in20 hroom himg hcfg hbig hN rfl hcu hr hW hw)).trans fun u g ⟨hu, hg⟩ => ?_
    subst hg
    have hg0 : ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg r = st.vm.getReg r := rfl
    rcases hu with ⟨h0, hu⟩ | ⟨h0, h1, hu⟩ | ⟨h0, h1, h2, hu⟩
    · have e1 : stepOpView ir sys (IrOpView.ofInsn (.callReg r)) st true = .halt .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } := by
        simp only [IrOpView.ofInsn, stepOpView, h0, ↓reduceIte]
      rw [e1]; exact X64Arch.OReachSide.refl ⟨.inl hu, fun e => nomatch e⟩
    · have e1 : stepOpView ir sys (IrOpView.ofInsn (.callReg r)) st true = .halt .invalidCallTarget { st.vm with cu := st.vm.cu - 1 } := by
        simp only [IrOpView.ofInsn, stepOpView, h0, ↓reduceIte, hg0]
        by_cases hlo : st.vm.getReg r < ir.cfg.textVaddr
        · simp only [hlo, ↓reduceIte]
        · have hh : ir.numSlots ≤ _ := h1.resolve_left hlo
          simp only [hlo, ↓reduceIte, ge_iff_le, hh]
      rw [e1]; exact X64Arch.OReachSide.refl ⟨.inl hu, fun e => nomatch e⟩
    · have h2' : ¬ ir.numSlots ≤ (st.vm.getReg r - ir.cfg.textVaddr).toNat / 8 := Nat.not_le.mpr h2
      have e1 : stepOpView ir sys (IrOpView.ofInsn (.callReg r)) st true =
          .cont (PackedIrState.clearWins (calledVm ir st ((st.vm.getReg r - ir.cfg.textVaddr).toNat / 8)) (!ir.isLeader ((st.vm.getReg r - ir.cfg.textVaddr).toNat / 8))) := by
        simp only [IrOpView.ofInsn, stepOpView, h0, ↓reduceIte, hg0, h1, ge_iff_le, h2']; rfl
      rw [e1]
      exact (oreach_of_execReach H (call_out_run h hcr hcfg hir X hwf hroom himg h2 h0 hu) _).mono fun v g ⟨hv, hg⟩ =>
        ⟨hg, pushed h2 hafter, .inl (hv.lands h2 rfl)⟩
  | callSyscall hash =>
    simp only [Bool.and_eq_true] at hafter
    obtain ⟨hsc, haf⟩ := hafter
    have haf := after_le haf hin.1
    have hW := hT.word
    rw [show encodeColdMidInsn ir.version ir.numSlots (fun q => q < ir.numSlots && ir.getSlot q == .empty) (.callSyscall hash) = (packColdWord coldOpcCallSys 0 0 0 hash, none) from rfl,
      Trjitt.Backend.ColdOp.unpack_packColdWord _ _ _ _ _ X64ColdSim.zero16 X64ColdSim.zero16] at hW
    refine (lift (X64ColdSim.sys_word X.image X.cases hsc rfl hcu (by have := hin.1; omega) hW hw)).trans fun u g ⟨⟨k, hu⟩, hg⟩ => ?_
    subst hg
    have hR := X64CompiledHelpers.compiled_refresh_emitted h
    rw [← land_fixed h (by decide), hcfg] at hR
    refine X64Arch.OReachSide.trans (X64ColdSim.sys_out hwf hroom himg (Nat.lt_of_le_of_lt (x64FrameBias_bound ir plan.cfg) (by decide)) (by have := hin.1; omega)
      (hkeeps hsc) hir.noGaps hmem hcu hu D.in21 (compiled_look h hsc) (compiled_frontAt h hsc hcfg hir.noGaps arch himg)
      (show land ir plan _ < _ by rw [land_fixed h (by decide)]; exact (compiled_refresh h).inside) (epi_inside h) hR (epilogueAt_compiled h)) fun v g hv => ?_
    have es : stepOpView ir sys (IrOpView.ofInsn (.callSyscall hash)) st true = (match sys hash (syscallVm st) with
        | .cont vm' => .cont (PackedIrState.clearWins vm' (!ir.isLeader vm'.pc))
        | .halt c vm' => .halt c { vm' with pc := st.vm.pc }) := by
      simp only [IrOpView.ofInsn, stepOpView, Bool.true_and]; rfl
    rw [es]
    have hregs : RegsWf (syscallVm st) := hu.live.1.1.2.1
    cases hans : sys hash (syscallVm st) with
    | halt ec vm' => rw [hans] at hv; exact X64Arch.OReachSide.refl ⟨.inl hv.2, fun e => absurd e hv.1⟩
    | cont vm' =>
      rw [hans] at hv
      obtain ⟨q1, HL', q2, q3, q4⟩ := hv
      obtain ⟨-, k2, k3, -⟩ := (hkeeps hsc).cont hregs hans
      have epc : vm'.pc = st.vm.pc + 1 := k2
      have run := X64ColdSim.dispatch_run (a := movedAbi a HL') (prog := ir) (st := { vm := vm' }) D rfl X.small X.table X.tabIn X.ovrIn (testedEpi_compiled h) q2 hroom himg q3
        (by rw [q4, ← epc]) (by show vm'.pc ≤ _; rw [epc]; exact haf.1) (by show vm'.pc < _ → _; rw [epc]; exact haf.2)
      refine (oreach_of_execReach H run g).mono fun w g' ⟨hw', hg'⟩ => ⟨hg'.trans q1, ⟨rfl, ?_, fun hb f hf => ?_⟩, .inr ⟨hash, HL', hans, q2, .inr (.inl ?_)⟩⟩
      · show vm'.pc ≤ _; rw [epc]; exact haf.1
      · exact hb f (by have : f ∈ vm'.frames := hf; rw [k3] at this; exact this)
      · rcases hw' with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
        · exact .inl ⟨g1, by show ir.isLeader vm'.pc = true; rw [epc]; exact haf.2 (by rw [← epc]; exact g1), X64ColdSim.Live.congr (st := { vm := vm' }) rfl g2⟩
        · exact .inr (.inl ⟨Nat.le_of_eq g1.symm, g2, X64ColdSim.Live.congr (st := { vm := vm' }) rfl g3⟩)
        · exact .inr (.inr ⟨Nat.le_of_eq g1.symm, g2, g3⟩)
  | _ => exact absurd trivial hst


/-! ## 5. Cold indirect-call door (`add r15, phi; jmp label`) and shifted `callReg` -/

/-- Entering through a zero-potential table entry takes zero machine steps
    and leaves the state unchanged. Otherwise the add and jump take two steps. -/
theorem door_enter_exact (h : DriverFits ir plan) (hcr : plan.hasCallReg = true) (T : TargetsOk ir plan)
    (hs : StartsWf ir (drvInp plan)) {id tgt : Nat} (hid : id < (drvInp plan).headers.size)
    (htlt : tgt < ir.numSlots)
    (htgt : (drvInp plan).targets[tgt]! = id + 1) (hb : id + 1 < X64Stream.midBase)
    (hpc : ((drvInp plan).block id).startPc.toNat = tgt) (hhd : (drvInp plan).headers[id]!.startPc.toNat = tgt)
    (hphi : -(2 ^ 31 : Int) ≤ (meterAt ir plan id).phi ∧ (meterAt ir plan id).phi < 2 ^ 31)
    {d : Int} {ms : X64Arch.MachineState}
    (hL : LiveIn arch a ir plan vmE (finalAt ir plan (tableValue ir plan tgt).toNat) st d ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState),
      (((meterAt ir plan id).phi = 0 ∧ k = 0 ∧ mt = ms) ∨
       ((meterAt ir plan id).phi ≠ 0 ∧ k = 2)) ∧
      StepN arch.machine k ms mt ∧ LiveIn arch a ir plan vmE (finalAt ir plan tgt) st (d - (meterAt ir plan id).phi) mt.1 := by
  have ev : tableValue ir plan tgt = (sDoors ir (drvInp plan)).2[id]! := by
    unfold tableValue pcValue
    have e0 : ((id + 1 == 0) = false) := beq_eq_false_iff_ne.mpr (by omega)
    have en : (if tgt < (drvInp plan).targets.size then (drvInp plan).targets[tgt]! else 0) = id + 1 := by
      rw [ite_eq_left (by rw [T.size]; exact htlt), htgt]
    dsimp only
    rw [en, e0, ite_eq_right (by decide), ite_eq_left hb, Nat.add_sub_cancel, ite_eq_left hid]
  rw [ev] at hL
  cases hphi0 : ((drvMeter ir (drvInp plan))[id]!.phi == 0) with
  | true =>
    have hphi0' : (meterAt ir plan id).phi = 0 := beq_iff_eq.mp hphi0
    have S := stub_stages h
    have hd_eq : sDoors ir (drvInp plan) = doorState ir (drvInp plan) (sMid ir (drvInp plan)).1 (drvInp plan).headers.size := by
      unfold sDoors doorsPhase; exact ite_eq_left hcr
    obtain ⟨-, -, hAt⟩ := doorState_at (ir := ir) (drvInp plan) (sMid ir (drvInp plan)).1 S.mid.skip (doorBound_le_sMid ir (drvInp plan))
      (drvInp plan).headers.size (Nat.le_refl _) (by rw [← hd_eq]; exact S.sDoors)
    have hAt := hAt id hid
    rw [← hd_eq] at hAt
    rcases hAt with ⟨-, hv⟩ | ⟨h1, -⟩
    · rw [hv, hhd] at hL
      rw [hphi0', Int.sub_zero]
      exact ⟨0, ms, .inl ⟨rfl, rfl, rfl⟩, .zero _, hL⟩
    · rw [hphi0] at h1; cases h1
  | false =>
    let sj := (doorState ir (drvInp plan) (sMid ir (drvInp plan)).1 id).1
    obtain ⟨hv, -, -, LD, wSj, -, hgrew⟩ := door_label h hcr hid hphi0
    have hExt : X64Ext (emitJmpRelaxFixup (emitAlu64ri32 sj.cb .add x64Cu (Int32.ofInt (meterAt ir plan id).phi))
        (drvInp plan).headers[id]!.startPc) (compileX64CodeBuf ir plan).1 := by
      have hg1 : Grew sj.cb (emitJmpRelaxFixup (emitAlu64ri32 sj.cb .add x64Cu (Int32.ofInt (meterAt ir plan id).phi))
          (drvInp plan).headers[id]!.startPc) :=
        (inferInstance : Grew sj.cb (emitAlu64ri32 sj.cb .add x64Cu (Int32.ofInt (meterAt ir plan id).phi))).trans inferInstance
      exact ext_compiled h (hg1.ext (Nat.lt_of_le_of_lt (hgrew.trans (grew_fault h)).le h.small.2) wSj).2 (hgrew.trans (grew_fault h))
    have hLB := compiled_block h hs hid
    rw [hpc] at hLB
    have hHat : X64At arch.profile.feat a.codeBase (finalizeX64CodeBuf (compileX64CodeBuf ir plan).1
        (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable).1
        (x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 sj.cb.bytes.size) ms.1 := by
      rw [hv] at hL
      have h1 := hL.2.1
      unfold finalAt at h1
      rw [LD.offset, compileX64_code ir plan] at h1
      exact h1
    obtain ⟨mt, hstep, hrel, hat, hfr, hregs⟩ := X64MeterSim.sim_meter_door arch a.codeBase (ms := ms)
      hphi.1 hphi.2 wSj (wf_compiled h) hExt h.bytes
      (by rw [hhd]; exact hLB.lt) (by rw [hhd]; exact hLB.valid)
      (by rw [hhd, ← compileX64_code ir plan]; exact hLB.inside)
      (by rw [← compileX64_code ir plan]; exact h.image) hL.1 hHat
    rw [hhd, ← compileX64_code ir plan] at hat
    obtain ⟨HL, hI⟩ := hL.2.2
    have hq : Quiet arch.profile.feat st ms.1 st mt.1 := ⟨hfr, rfl, rfl, rfl⟩
    have hI' : MemInv ir.version ir.cfg arch.profile.feat (oracleEnv a) HL
        (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase)) (entryTop a) st mt.1 :=
      memInv_quiet hq hI
    have hn : (meterAt ir plan id).phi ≠ 0 := beq_eq_false_iff_ne.mp hphi0
    exact ⟨2, mt, .inr ⟨hn, rfl⟩, hstep, hrel, hat, HL, hI'⟩

/-- Reach the block label with the adjusted debit, forgetting the step count
    given by `door_enter_exact`. -/
theorem door_enter (h : DriverFits ir plan) (hcr : plan.hasCallReg = true) (T : TargetsOk ir plan)
    (hs : StartsWf ir (drvInp plan)) {id tgt : Nat} (hid : id < (drvInp plan).headers.size)
    (htlt : tgt < ir.numSlots)
    (htgt : (drvInp plan).targets[tgt]! = id + 1) (hb : id + 1 < X64Stream.midBase)
    (hpc : ((drvInp plan).block id).startPc.toNat = tgt) (hhd : (drvInp plan).headers[id]!.startPc.toNat = tgt)
    (hphi : -(2 ^ 31 : Int) ≤ (meterAt ir plan id).phi ∧ (meterAt ir plan id).phi < 2 ^ 31)
    {d : Int} {ms : X64Arch.MachineState}
    (hL : LiveIn arch a ir plan vmE (finalAt ir plan (tableValue ir plan tgt).toNat) st d ms.1) :
    ∃ k mt, StepN arch.machine k ms mt ∧ LiveIn arch a ir plan vmE (finalAt ir plan tgt) st (d - (meterAt ir plan id).phi) mt.1 := by
  obtain ⟨k, mt, -, steps, live⟩ :=
    door_enter_exact h hcr T hs hid htlt htgt hb hpc hhd hphi hL
  exact ⟨k, mt, steps, live⟩

/-- **An indirect call at the end of its block**, at every call depth and for every target, for a guest with `β` units more than the meter. -/
theorem callReg_run_beta {s : EmitState} {ms : X64Arch.MachineState} (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan))
    (hcr : plan.hasCallReg = true) (hcfg : plan.cfg = ir.cfg)
    (hnum : plan.numSlots.toNat = ir.numSlots) (hir : TargetIrWf ir) (X : Stepper arch ir plan H) (hwf : AbiWf a) (hroom : StackRoom a ir.cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) {r : Sbpf.Reg} {cu : Nat} {paid β : Int} (hlast : paid = cu + 1)
    (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62)
    (hop : ir.getSlot st.vm.pc = .callReg r)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hw : CodeBufFixupsWf s.cb)
    (ext : X64Ext (slotOut ir (hotPlan (drvInp plan)) paid false false st.vm.pc cu s).cb (compileX64CodeBuf ir plan).1)
    (htk : TasksLe (slotOut ir (hotPlan (drvInp plan)) paid false false st.vm.pc cu s) (sExit ir (drvInp plan)))
    (hret : RetAt ir plan a.codeBase (st.vm.pc + 1)
      (a.codeBase.add (offAt ir plan (slotOut ir (hotPlan (drvInp plan)) paid false false st.vm.pc cu s))))
    (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st (β + 1) ms.1) :
    (∃ code vm, stepPackedIr ir sys st = .halt code vm ∧
      ExecReach arch.profile ms.1 (if 0 ≤ st.vm.cu.toInt - 1 - β
        then HaltRel a code { vm with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) }
        else HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 })) ∨
    (∃ tgt, tgt < ir.numSlots ∧ stepPackedIr ir sys st = .cont (PackedIrState.clearWins (calledVm ir st tgt) (!ir.isLeader tgt)) ∧
      ExecReach arch.profile ms.1 fun t =>
        (ir.isLeader tgt = true ∧ LiveIn arch a ir plan vmE (finalAt ir plan (tableValue ir plan tgt).toNat) { vm := calledVm ir st tgt } β t) ∨
        (ir.isLeader tgt = false ∧ AtMid arch a ir plan vmE
          { vm := { calledVm ir st tgt with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) }, coldMidBlock := true } t)) := by
  have hn : ir.numSlots < 2 ^ 31 := X.small
  have hr : r.toNat < 11 := by
    have := hir.operands st.vm.pc hpc
    rw [hop] at this
    simpa [IrOpView.operandOk, rregOk] using this
  have hrf : refundOf paid cu = 0 := by unfold refundOf; omega
  have hpc32 : st.vm.pc = st.vm.pc.toUInt32.toNat := (toUInt32_toNat_of_lt (by omega)).symm
  have E := callReg_emits (ir := ir) (plan := hotPlan (drvInp plan)) (st := s) (pc := st.vm.pc) (paid := paid) (cuB := cu)
    (w0 := false) (w1 := false) (slow := false) (redirect := none) (r := r)
  rw [hrf, ← hop] at E
  obtain ⟨tidOk, hst, hstub⟩ := compiled_callx (s := s) h hcr hcfg hnum hn (by
    refine TasksLe.trans ?_ htk
    unfold slotOut
    rw [hop, callReg_eq]
    exact Walk.tasks 0)
  generalize (s.stubFor (callxKey ir (hotPlan (drvInp plan)))).2 = tid at E tidOk hst hstub
  replace E : Emits s.cb (slotOut ir (hotPlan (drvInp plan)) paid false false st.vm.pc cu s).cb (callxSite r st.vm.pc.toUInt32 0 tid) := by
    simp only [callBackItems, reloadItems, optIns, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.append_nil] at E
    exact E
  obtain ⟨I1, eO⟩ := X64WinProbeLayout.seg (offs := (compileX64CodeBuf ir plan).2) (ptid := (mkFixedTargets ir.numSlots).pcTable)
    E hw (wf_compiled h) ext (fun opc x hx => by
      have : x = tid := by
        simp only [callxSite, optIns, beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_cons, reduceCtorEq, List.not_mem_nil,
          or_false, false_or, Item.rel.injEq] at hx
        exact hx.2
      rw [this]; exact tidOk)
  rw [offAt, eO] at hret
  obtain ⟨D1, D2⟩ := compiled_depthPad h
  have hTE := testedEpi_compiled h
  have hL' : LiveIn arch a ir plan vmE (offAt ir plan s) st (0 + β + 1) ms.1 := by rw [Int.zero_add]; exact hL
  have e19 : land ir plan (ir.numSlots + 19).toUInt32 = finalAt ir plan (ir.numSlots + 19) := land_fixed h (by decide)
  have hB := hL'.between hwf
  have hpos : 0 < st.vm.cu.toInt := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hcu; omega
  have hcu1 : (st.vm.cu - 1).toInt = st.vm.cu.toInt - 1 := Arm64SliceSim.cu_pred_toInt (by omega)
  by_cases hbad : st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth ∨ st.vm.getReg r < ir.cfg.textVaddr ∨
      ir.numSlots.toUInt64.toNat ≤ (st.vm.getReg r - ir.cfg.textVaddr).toNat / 8
  · left
    have F := callx_fault (refund := 0) (β := β) hwf hroom himg hir.callDepth_lt (by decide) hr hv hpc32 hB I1 hstub D1 hst D2 hTE hbad
    by_cases hx : st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth
    · rw [ite_eq_left hx] at F
      exact ⟨_, _, guest_callReg_depth hcu hpc hcold hop hx, F⟩
    · rw [ite_eq_right hx] at F
      have en : ir.numSlots.toUInt64.toNat = ir.numSlots := by show ir.numSlots % 2 ^ 64 = _; omega
      rw [en] at hbad
      exact ⟨_, _, guest_callReg_target hcu hpc hcold hop hx (hbad.resolve_left hx), F⟩
  · right
    simp only [not_or] at hbad
    obtain ⟨b1, b2, b3⟩ := hbad
    have en : ir.numSlots.toUInt64.toNat = ir.numSlots := by show ir.numSlots % 2 ^ 64 = _; omega
    rw [en] at b3
    have hhi : (st.vm.getReg r - ir.cfg.textVaddr).toNat / 8 < ir.numSlots := by omega
    let tgt := (st.vm.getReg r - ir.cfg.textVaddr).toNat / 8
    refine ⟨tgt, hhi, guest_callReg hcu hpc hcold hop b1 b2 b3, ?_⟩
    obtain ⟨eR, RR, hre⟩ := hret
    cases hl : ir.isLeader tgt with
    | true =>
      obtain ⟨e, he1, he2, he3, he4⟩ := X.table.hot tgt hhi hl
      refine ExecReach.trans (callReg_live (refund := 0) (β := β) hwf hroom himg rfl rfl hir.callDepth_lt (by rw [hir.noGaps]; exact hir.frameSize_lt) (by decide) hn hr hL' b1 b2 rfl hhi I1 hstub
        he1 (fun _ => ⟨he3, he4⟩) hst D2 hTE.testedIn X.tabIn (by show land ir plan (ir.numSlots + 19).toUInt32 < _; rw [e19]; exact (compiled_coldMid h hcr).1.inside) ⟨eR, RR, hre⟩
        ⟨offAt ir plan eR, hre, RR.inside h hs, trivial, fun hx => (by cases hx), nofun⟩) fun t ht => ?_
      rcases ht with ⟨-, ht⟩ | ⟨hm, -⟩
      · exact ExecReach.refl (.inl ⟨rfl, ht⟩)
      · rw [he2] at hm; cases hm
    | false =>
      obtain ⟨e, he1, he2, he3, he3'⟩ := X.table.word tgt hhi hl
      refine ExecReach.trans (callReg_live (refund := 0) (β := β) (K := finalAt ir plan (tableValue ir plan tgt).toNat) hwf hroom himg rfl rfl hir.callDepth_lt (by rw [hir.noGaps]; exact hir.frameSize_lt) (by decide) hn hr hL' b1 b2 rfl hhi I1 hstub
        he1 (fun hm => by rw [he2] at hm; cases hm) hst D2 hTE.testedIn X.tabIn (by show land ir plan (ir.numSlots + 19).toUInt32 < _; rw [e19]; exact (compiled_coldMid h hcr).1.inside) ⟨eR, RR, hre⟩
        ⟨offAt ir plan eR, hre, RR.inside h hs, trivial, fun hx => (by cases hx), nofun⟩) fun t ht => ?_
      rcases ht with ⟨hm, -⟩ | ⟨-, g1, g2, g3⟩
      · rw [he2] at hm; cases hm
      · have g1' : LiveIn arch a ir plan vmE (land ir plan (ir.numSlots + 19).toUInt32)
            { vm := { calledVm ir st tgt with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) } } 0 t := by
          refine g1.recu ?_
          show (Int64.ofInt (st.vm.cu.toInt - 1 - β)).toBitVec - BitVec.ofInt 64 0 = (st.vm.cu - 1).toBitVec - BitVec.ofInt 64 β
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.sub_zero, show (Int64.ofInt (st.vm.cu.toInt - 1 - β)).toBitVec = BitVec.ofInt 64 (st.vm.cu.toInt - 1 - β) from rfl,
              ← BitVec.ofInt_toInt (x := (st.vm.cu - 1).toBitVec), show (st.vm.cu - 1).toBitVec.toInt = st.vm.cu.toInt - 1 from hcu1, X64MeterSim.bitvec_ofInt_sub]
        obtain ⟨L19, C19⟩ := compiled_coldMid h hcr
        exact (X64ColdSim.mid_enter X himg (coldMid := (ir.numSlots + 19).toUInt32)
          (st := { vm := { calledVm ir st tgt with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) }, coldMidBlock := true })
          (by rw [e19]; exact C19) ⟨hhi, hl⟩ he1 he3 he3'
          (X64ColdSim.Live.congr (st := { vm := { calledVm ir st tgt with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) } })
            (t := { vm := { calledVm ir st tgt with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) }, coldMidBlock := true }) rfl g1')
          g2 g3).mono fun u hu => .inr ⟨rfl, hu⟩

end Compiled

#trjitt_verify_axioms mid_step_run
#trjitt_verify_axioms door_enter_exact
#trjitt_verify_axioms door_enter
#trjitt_verify_axioms callReg_run_beta
#trjitt_verify_axioms mid_return
#trjitt_verify_axioms call_out_run

end Trjitt.Backend.X64ReturnSites
