import Trjitt.Backend.CallxLive
import Trjitt.Backend.X64StepSide
import Trjitt.Backend.X64SingletonExit
import Trjitt.Backend.X64BlockFunded
import Trjitt.Backend.X64NativeSteps
import Trjitt.Backend.X64EntryLive
import Trjitt.Backend.X64OpEmitArms
import Trjitt.Backend.X64ColdMidCalls
import Trjitt.Backend.X64FrontImage
import Trjitt.Backend.X64ColdMidCompiled
import Trjitt.Backend.X64MemCallSim
import Trjitt.Backend.X64FundedWideStub
import Trjitt.Backend.X64WinStubs

/-!
# The calls, returns and syscalls of a compiled program

A call, a syscall and `exit` end their block, so no debit is outstanding behind them, and a callee returns
to the code behind the last slot of the caller's block. `RetAt` names those addresses, `ThunkAt` the one
behind the call the shared stepper makes. `call_run`, `exit_run` and `syscall_run` take such a slot of a compiled program from
the state between slots to the state between slots, or to the C caller.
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

/-! ## 1. Return addresses -/

/-- `e` is the emitter behind the last slot of block `i`, which can hand on to the block's end. -/
structure Behind (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (e : EmitState) : Prop where
  lt   : i < (drvInp plan).headers.size
  walk : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) e
  tail : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e
  ends : blockEndsUnconditional ir ((drvInp plan).block i) = false

/-- The final offset of the emitter's cursor. -/
abbrev offAt (ir : PackedIrProg) (plan : MachPlan) (e : EmitState) : Nat :=
  x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 e.cb.bytes.size

/-- **The code behind `e` goes on at the door of slot `pc`**, where some block ends, and the block that starts there wants the meter as a callee
    leaves it. -/
inductive ReturnsTo (ir : PackedIrProg) (plan : MachPlan) (pc : Nat) (e : EmitState) : Prop
  | hot (i : Nat) (B : Behind ir plan i e) (hpc : pc = ((drvInp plan).block i).endPc.toNat)
      (exact' : ∀ j, j < (drvInp plan).headers.size → ((drvInp plan).block j).startPc.toNat = pc → (meterAt ir plan j).phi = 0)

/-- **Where a callee with return pc `pc` may return to.** -/
def RetAt (ir : PackedIrProg) (plan : MachPlan) (base : Addr) (pc : Nat) (x : Addr) : Prop :=
  ∃ e, ReturnsTo ir plan pc e ∧ x = base.add (offAt ir plan e)

/-- The stepper's own pop tail, behind the call it makes for a word in the middle of a block. -/
def midPop (ir : PackedIrProg) (plan : MachPlan) : Nat :=
  X64ColdSim.popAt (land ir plan) (X64ColdCompiled.coreN ir plan) (X64ColdCompiled.midCfg ir plan)

/-- **Where a call of kind `kd` returns to.** The callee's `exit` has taken the frame off. -/
def ThunkAt (ir : PackedIrProg) (plan : MachPlan) (base : Addr) (kd : CallKind) (x : Addr) : Prop :=
  ∃ kT, x = base.add kT ∧ kT < (compileX64 ir plan).code.size ∧
    ItemsAt (compileX64 ir plan).code (land ir plan) kT (popItems kd) ∧ (kd = .mid → CallxLive ir plan ∧ kT = midPop ir plan) ∧
    ∀ n q, kd = .direct n q → n = FrameSaves.site ir (FrameSaves.codeAt (FrameSaves.frameSaves ir)) q

/-- The frame of a direct call holds what its callee takes. -/
theorem direct_site {ir : PackedIrProg} {pc : Nat} {t : UInt32} (hop : ir.getSlot pc = .callImm t) :
    ∀ n q, CallKind.direct (FrameSaves.count (FrameSaves.codeAt (FrameSaves.frameSaves ir) t.toNat)) (pc + 1) = .direct n q →
      n = FrameSaves.site ir (FrameSaves.codeAt (FrameSaves.frameSaves ir)) q := by
  intro n q e
  injection e with e1 e2
  subst e1 e2
  unfold FrameSaves.site
  rw [Nat.add_sub_cancel, hop]

/-- **What a run leaves in its frames is what the compiled `exit` counts on**, in compiled code and in the shared stepper. -/
theorem leftAlone {ir : PackedIrProg} {plan : MachPlan} {base : Addr} {st : PackedIrState}
    (E : FrameSaves.AtExit ir (FrameSaves.codeAt (FrameSaves.frameSaves ir)) st) (h0 : st.vm.frames.size > 0) :
    LeftAlone (ThunkAt ir plan base) (callFrameBump ir.version ir.cfg) st.vm
      (FrameSaves.count (FrameSaves.codeAt (FrameSaves.frameSaves ir) st.vm.pc)) :=
  ⟨fun m _ ⟨_, _, _, _, _, hs⟩ => by rw [hs m _ rfl]; exact E.holds h0, E.kept h0⟩

theorem leftAlone_mid {ir : PackedIrProg} {plan : MachPlan} {base : Addr} {st : PackedIrState}
    (E : FrameSaves.AtExit ir (FrameSaves.codeAt (FrameSaves.frameSaves ir)) st) (hc : st.coldMidBlock = true) (h0 : st.vm.frames.size > 0) :
    LeftAlone (ThunkAt ir plan base) (callFrameBump ir.version ir.cfg) st.vm 5 :=
  ⟨fun m _ ⟨_, _, _, _, _, hs⟩ => by rw [hs m _ rfl, E.whole hc h0]; exact Nat.le_refl _, fun k h1 h2 => absurd h1 (by omega)⟩

section Compiled

variable {ir : PackedIrProg} {plan : MachPlan}

theorem Behind.inside (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) {i : Nat} {e : EmitState}
    (B : Behind ir plan i e) : offAt ir plan e < (compileX64 ir plan).code.size :=
  haveI wt : Walk (fixedIds ir (drvInp plan)) e (hot ir (drvInp plan) (i + 1)).1 := by
    rw [B.tail]; unfold blockTail; infer_instance
  (placed_block h hs B.lt).inside _ B.walk wt

theorem ReturnsTo.inside (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) {pc : Nat} {e : EmitState}
    (R : ReturnsTo ir plan pc e) : offAt ir plan e < (compileX64 ir plan).code.size := by
  cases R with
  | hot i B => exact B.inside h hs

theorem retSites (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) (a : X64Abi) :
    RetSites a (compileX64 ir plan).code (land ir plan) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase) where
  tail := fun _ _ ⟨kT, h1, h2, h3, _⟩ => ⟨kT, h1, h2, h3⟩
  site := fun _ _ ⟨e, R, hx⟩ => ⟨offAt ir plan e, hx, R.inside h hs⟩

theorem hot_tasks_hot (ir : PackedIrProg) (p : MachPlan) {i : Nat} (hi : i < (drvInp p).headers.size) :
    TasksLe (hot ir (drvInp p) (i + 1)).1 (sHot ir (drvInp p)) := by
  have h1 := (hotW ir (drvInp p) (i + 1) ((drvInp p).headers.size - (i + 1))).tasks
  rw [Nat.add_sub_cancel' hi] at h1
  exact h1

theorem hot_end_tasks_mid (ir : PackedIrProg) (p : MachPlan) :
    TasksLe (sHot ir (drvInp p)) (sMid ir (drvInp p)).1 := by
  exact (deoptW ir (drvInp p)).tasks.trans (walk_midPhase 0 ir (drvInp p) _).tasks

theorem hot_tasks_mid (ir : PackedIrProg) (p : MachPlan) {i : Nat} (hi : i < (drvInp p).headers.size) :
    TasksLe (hot ir (drvInp p) (i + 1)).1 (sMid ir (drvInp p)).1 :=
  (hot_tasks_hot ir p hi).trans (hot_end_tasks_mid ir p)

theorem mid_tasks_shared (ir : PackedIrProg) (inp : X64Stream.Input) :
    TasksLe (sMid ir inp).1 (sShared ir inp) := by
  have h1 := (walk_doorsPhase (fixedIds ir inp) ir inp (sMid ir inp).1 (by unfold proBound; omega) (doorBound_le_sMid ir inp)).tasks
  have h2 := (walk_sharedStubs (fixedIds ir inp) ir inp (sDoors ir inp).1).tasks
  have h3 := (walkM_label (B := fixedIds ir inp) (((stubList (sDoors ir inp).1).foldl (fun s kt => sharedNext ir inp kt.1 kt.2 s)
    (sDoors ir inp).1)) (drvTargets ir inp).directDepthFault).tasks
  have h4 : Walk (fixedIds ir inp)
      (((stubList (sDoors ir inp).1).foldl (fun s kt => sharedNext ir inp kt.1 kt.2 s)
        (sDoors ir inp).1).markTargetHere (drvTargets ir inp).directDepthFault) (sShared ir inp) := by
    unfold sShared sharedPhase; dsimp only; infer_instance
  exact ((h1.trans h2).trans h3).trans h4.tasks

/-! ## 2. Calls, exits and syscalls -/

variable {arch : X64Arch} {a : X64Abi} {vmE : VmState} {sys : SyscallHandler} {st : PackedIrState}
  {ms : X64Arch.MachineState} {s : EmitState} {b0 b1 : Bool}

/-- The joint state of a compiled program with its own return addresses. -/
abbrev LiveIn (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (vmE : VmState) (off : Nat)
    (st : PackedIrState) (n : Int) (s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  Live arch.profile a (compileX64 ir plan).code ir.version ir.cfg vmE
    (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase) off st n s

/-- **Behind a return**: behind the caller's block or its copy, or, for a call out of the middle of a block, behind the stepper's pop tail with
    the return slot in the frame. -/
def CameBack (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (vmE : VmState) (β : Int) (st : PackedIrState) (t : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  (∃ e, ReturnsTo ir plan st.vm.pc e ∧ LiveIn arch a ir plan vmE (offAt ir plan e) st β t) ∨
  (CallxLive ir plan ∧ LiveIn arch a ir plan vmE (midPop ir plan + (popTail .mid).flatten.length) st β t ∧
    load64 t.proc.mm.mem (Addr.add (t.cpu.gpr.get rsp) 16) = BitVec.ofNat 64 st.vm.pc)

theorem cameBack_of {kR : Nat} {β : Int} {t : State} (h : Back a (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase) st.vm.pc kR t)
    (hL : LiveIn arch a ir plan vmE kR st β t) : CameBack arch a ir plan vmE β st t := by
  obtain ⟨l1, ⟨g1, g2⟩, l3⟩ := hL
  rcases h with h | ⟨kT, h4, h5, h6⟩
  · obtain ⟨e, R, r2⟩ := h
    exact .inl ⟨e, R, l1, ⟨by rw [g1]; exact r2, g2⟩, l3⟩
  · obtain ⟨kT', h1, h4⟩ := h4
    obtain ⟨hcr, hk⟩ := h4.2.2.1 rfl
    refine .inr ⟨hcr, ⟨l1, ⟨?_, g2⟩, l3⟩, h6⟩
    rw [g1, h5, ← addr_add_add, h1, hk, addr_add_add]

/-- **Every direct callee has a prologue**: it starts a block of the plan, and the prologue of that block is what a call of it goes to. -/
theorem directProFor_valid (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) {pc : Nat} {t : UInt32} (hpc : pc < ir.numSlots)
    (hop : ir.getSlot pc = .callImm t) (htn : t.toNat < ir.numSlots) (hne : (ir.getSlot t.toNat == .empty) = false)
    (hb : ∃ i, i < plan.blocks.size ∧ plan.blocks[i]!.startPc.toNat = t.toNat) :
    ((drvTargets ir (drvInp plan)).directProFor t.toNat == 0xFFFFFFFF) = false ∧
      ∃ i, i < (drvInp plan).headers.size ∧ ((drvInp plan).block i).startPc.toNat = t.toNat ∧
        proIdAt ir (drvInp plan) i = some ((drvTargets ir (drvInp plan)).directProFor t.toNat) := by
  obtain ⟨i, hi, hst⟩ := hb
  have hi' : i < (drvInp plan).headers.size := by rw [ofPlan_headers_size]; exact hi
  have hsp : (drvInp plan).headers[i]!.startPc.toNat = t.toNat := by rw [ofPlan_header plan i hi]; exact hst
  have hfit : fixedIds ir (drvInp plan) + (drvPro ir (drvInp plan)).2 < 2 ^ 32 := by
    have h1 := (hotStart_ok ir (drvInp plan)).proBase
    have h2 := (frontW ir (drvInp plan)).size
    have h3 := (small_of_reach (tail_all h).reach h.small).1
    unfold proBound at h1
    omega
  have hok := X64DirectPro.buildDirectProMap_ok ir (drvInp plan).headers (fixedIds ir (drvInp plan)) hfit
  obtain ⟨p, h1, h2, -, h3⟩ := hok.2.2.2.2 pc i t hpc hop htn hne hi' hsp
  have hsz : (drvPro ir (drvInp plan)).1.size = ir.numSlots := hok.1
  have hdp : (drvTargets ir (drvInp plan)).directProFor t.toNat = p := by
    unfold FixedTargets.directProFor drvTargets
    dsimp only
    rw [dite_eq_left (by rw [hsz]; exact htn), ← getElem!_pos _ _ (by rw [hsz]; exact htn)]
    exact h2
  have hpne : p ≠ 0xFFFFFFFF := (proIdAt_some ir (drvInp plan) h1).2.1
  refine ⟨by rw [hdp]; exact beq_eq_false_iff_ne.mpr hpne, i, hi', by rw [ofPlan_block plan i hi]; exact hst, ?_⟩
  rw [hdp]; exact h1

/-- **A direct call at the end of its block.** `hret` says that the code behind it is a return address. -/
theorem call_run {t : UInt32} (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan))
    (hpro0 : ∀ i, i < (drvInp plan).headers.size → proIdAt ir (drvInp plan) i ≠ none → clearAt ir (drvInp plan) i = 0)
    (hblk : ∃ i, i < plan.blocks.size ∧ plan.blocks[i]!.startPc.toNat = t.toNat)
    (hcfg : plan.cfg = ir.cfg) (hir : TargetIrWf ir)
    (hwf : AbiWf a) (hroom : StackRoom a ir.cfg) (himg : (compileX64 ir plan).code.size ≤ a.codeLen)
    {cu : Nat} {paid β : Int} (hlast : paid = cu + 1)
    (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62) (hcu2 : st.vm.cu.toInt < 2 ^ 62)
    (hop : ir.getSlot st.vm.pc = .callImm t)
    (hok : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = false)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hT : s.targets = drvTargets ir (drvInp plan)) (hw : CodeBufFixupsWf s.cb)
    (ext : X64Ext (slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s).cb (compileX64CodeBuf ir plan).1)
    (hret : RetAt ir plan a.codeBase (st.vm.pc + 1)
      (a.codeBase.add (offAt ir plan (slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s))))
    (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st (β + 1) ms.1) :
    (stepPackedIr ir sys st = .halt .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } ∧
      ExecReach arch.profile ms.1 (if 0 ≤ st.vm.cu.toInt - 1 - β
        then HaltRel a .callDepthExceeded { st.vm with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) }
        else HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 })) ∨
    (stepPackedIr ir sys st = .cont (PackedIrState.clearWins (calledVm ir st t.toNat)) ∧
      ExecReach arch.profile ms.1
        (LiveIn arch a ir plan vmE (finalAt ir plan t.toNat) { vm := calledVm ir st t.toNat } β)) := by
  have hn : ir.numSlots < 2 ^ 32 := hir.numSlots_lt
  have htn : t.toNat < ir.numSlots := by
    have := (Bool.or_eq_false_iff.mp hok).1; simpa using this
  have hrf : paid - ((cu : Int) + 1) = 0 := by omega
  have hne : (ir.getSlot t.toNat == .empty) = false := (Bool.or_eq_false_iff.mp hok).2
  obtain ⟨D1, D2⟩ := compiled_depthPad h
  obtain ⟨hpr, idx, hidx, hsp, hpid⟩ := directProFor_valid h hs hpc hop htn hne hblk
  rw [← hT] at hpr hpid
  have eS : slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s =
      s.withCb fun b => emitCallFixup (emitMov32ri b rcx st.vm.pc.toUInt32) (s.targets.directProFor t.toNat) := by
    unfold slotOut; rw [hop]; unfold emitX64Op
    simp only [hok, hrf, hpr, Bool.or_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.bind_none]
    rfl
  rw [eS] at ext hret
  rw [offAt, X64LayoutProofs.withCb_cb] at hret
  rw [X64LayoutProofs.withCb_cb] at ext
  obtain ⟨hproI, hpidIn, hfall, hpidLt, hpidVal⟩ := compiled_directPro h hs hidx hpid (hpro0 idx hidx (by rw [hpid]; simp))
  rw [hcfg] at hproI hfall
  rw [hsp] at hfall hproI
  generalize s.targets.directProFor t.toNat = pid at ext hret hproI hpidIn hfall hpidLt hpidVal
  have E := callSite_emits s.cb st.vm.pc.toUInt32 pid 0
  simp only [beq_self_eq_true, ↓reduceIte] at E
  obtain ⟨I, eO⟩ := X64WinProbeLayout.seg (offs := (compileX64CodeBuf ir plan).2)
    (ptid := (mkFixedTargets ir.numSlots).pcTable) E hw (wf_compiled h) ext (fun opc x hx => by
      have : x = pid := by
        simp only [callSiteItems, optIns, beq_self_eq_true, ↓reduceIte, List.nil_append, List.mem_cons,
          reduceCtorEq, List.not_mem_nil, or_false, false_or, Item.rel.injEq] at hx
        exact hx.2
      rw [this]; exact ⟨hpidLt, hpidVal⟩)
  rw [eO] at hret
  obtain ⟨eR, RR, hre⟩ := hret
  rw [← hfall]
  exact callImm_live (sys := sys) (refund := 0) hwf hroom himg rfl rfl hir.callDepth_lt
    (by rw [hir.noGaps]; exact hir.frameSize_lt) (by decide) hv hcu2 hcu hpc hcold hop
    (toUInt32_toNat_of_lt (by omega)).symm hok (by rwa [show (0 : Int) + β + 1 = β + 1 by omega]) I hproI D1 hpidIn D2
    ⟨eR, RR, hre⟩ ⟨offAt ir plan eR, hre, RR.inside h hs, trivial, fun hx => (by cases hx), direct_site hop⟩ (testedEpi_compiled h)

private theorem callAt_callee {ir : PackedIrProg} {start pc : Nat} {t : UInt32} {k : X64MemCall.Key}
    (hop : ir.getSlot pc = .callImm t) (hca : X64MemCall.callAt ir start pc = some k) :
    k.callee = t ∧ 1 ≤ ir.cfg.maxCallDepth ∧ ir.cfg.maxCallDepth ≤ 128 := by
  unfold X64MemCall.callAt at hca
  cases hka : X64MemCall.kindAt ir pc with
  | none => rw [hka] at hca; cases hca
  | some p =>
    rw [hka] at hca
    rcases p with ⟨kd, cal⟩
    unfold X64MemCall.kindAt at hka
    rw [hop] at hka; dsimp only at hka
    split at hka
    · cases hka
    · rename_i hcfg
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, _root_.not_or, Bool.not_eq_true] at hcfg
      have hcal : cal = t := by
        cases hs : X64MemCall.shapeAt ir t.toNat <;> rw [hs] at hka
        · cases hka
        · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hka; exact hka.2.symm
      subst cal
      simp only at hca
      have hk : k.callee = t := by
        cases hv3 : (X64MemCall.valuesAt ir start pc)[3]! with
        | none | frame _ => rw [hv3] at hca; cases hca; rfl
        | const n =>
          rw [hv3] at hca; dsimp only at hca
          split at hca
          · cases hca; rfl
          · cases kd <;> (try dsimp only at hca)
            · cases hca; rfl
            · cases hca; rfl
            · cases hv2 : (X64MemCall.valuesAt ir start pc)[2]! with
              | none | frame _ => rw [hv2] at hca; cases hca; rfl
              | const c => rw [hv2] at hca; dsimp only at hca; split at hca <;> (cases hca; rfl)
            · cases hca; rfl
      exact ⟨hk, by omega, by omega⟩

/-- Appending a fixed prefix leaves the MOV/CALL in the image at the
    next byte. Neither part has a relaxable edge. -/
private theorem prefix_layout (h : DriverFits ir plan) (bs : List Byte) (pc pid : UInt32)
    (hw : CodeBufFixupsWf s.cb)
    (ext : X64Ext (emitCallFixup (emitMov32ri (emitX64List s.cb bs) rcx pc) pid)
      (compileX64CodeBuf ir plan).1) :
    let mid := s.withCb (fun b => emitX64List b bs)
    let last := mid.withCb (fun b => emitCallFixup (emitMov32ri b rcx pc) pid)
    CodeBufFixupsWf mid.cb ∧
    CodeBuf.SliceAt (compileX64 ir plan).code (offAt ir plan s) (bs.map byteToU8) ∧
    offAt ir plan s + bs.length = offAt ir plan mid ∧
    offAt ir plan last = offAt ir plan mid + 10 := by
  intro mid last
  let b := emitX64List s.cb bs
  let c := emitCallFixup (emitMov32ri b rcx pc) pid
  have hp : CodeBuf.IsPrefix s.cb.bytes b.bytes := by
    unfold b; rw [emitX64List_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
  have hw' : CodeBufFixupsWf b := hw.of_appendBytes rfl hp.1
  have gr : Grew b c := by unfold c; infer_instance
  have hc : c.bytes.size < 2^32 := by
    have e : c.bytes.size ≤ (compileX64CodeBuf ir plan).1.bytes.size := ext.bytes.1
    have := h.bytes; omega
  have ext' := (gr.ext hc hw').1.trans ext
  have E : Emits s.cb b [.ins bs] :=
    (Emits.refl _).ins (emitX64List_bytes s.cb bs) rfl
  obtain ⟨I, eO⟩ := X64WinProbeLayout.seg (offs := (compileX64CodeBuf ir plan).2)
    (ptid := (mkFixedTargets ir.numSlots).pcTable) E hw (wf_compiled h) ext'
    (fun _ _ h => by simp at h)
  have F : Emits b c (callSiteItems pc 0 pid) := callSite_emits b pc pid 0
  have ef := X64OpSimTrap.fixedSpan_rigid (compileX64CodeBuf ir plan).2 hw' (F.fixedSpan hc)
    ext (wf_compiled h) gr.le (Nat.le_refl _)
  have len : c.bytes.size = b.bytes.size + 10 := F.size
  rw [show c.bytes.size - b.bytes.size = 10 by omega] at ef
  refine ⟨hw',I.1,?_,ef⟩
  simp only [itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len,
    Nat.add_zero] at eO
  exact eO.symm

set_option maxHeartbeats 2200000 in
/-- **A direct call at the end of its block**, with optional memory-wrapper specialization
    (`memStart = some start` in hot blocks, `none` in cold OOC copies). -/
theorem call_mem_run {t : UInt32} {vm0 : VmState} {memStart : Option Nat}
    (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan))
    (hpro0 : ∀ i, i < (drvInp plan).headers.size → proIdAt ir (drvInp plan) i ≠ none → clearAt ir (drvInp plan) i = 0)
    (hblk : ∃ i, i < plan.blocks.size ∧ plan.blocks[i]!.startPc.toNat = t.toNat)
    (hcfg : plan.cfg = ir.cfg) (hir : TargetIrWf ir)
    (hwf : AbiWf a) (hroom : StackRoom a ir.cfg) (himg : (compileX64 ir plan).code.size ≤ a.codeLen)
    (hmem : a.answers = true → AnswersMem sys ir.cfg)
    (hcov : ir.version.manualStackFrameBump = false →
      StackCovers ir.version ir.cfg FrameGuest.stackBase.toNat vm0.mem.stack.data.size (vm0.getReg 10) ∧
      vm0.mem.stack.writable = true ∧ vm0.mem.stack.data.size < 2 ^ 32)
    (hFInv : ir.version.manualStackFrameBump = false → FrameInv ir.version ir.cfg (vm0.getReg 10) st.vm)
    (hstk : st.vm.mem.stack.data.size = vm0.mem.stack.data.size ∧
            st.vm.mem.stack.writable = vm0.mem.stack.writable)
    (hFpos : ir.version.manualStackFrameBump = false → FramePos ir.cfg.stackFrameSize st)
    (hvals : ∀ start, memStart = some start → X64MemCall.ValsHold ir start st.vm.pc st.vm)
    {cu : Nat} {paid β : Int} (hlast : paid = cu + 1)
    (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62) (hcu2 : st.vm.cu.toInt < 2 ^ 62)
    (hfund : β = 0 ∨ 1024 ≤ st.vm.cu.toInt)
    (hop : ir.getSlot st.vm.pc = .callImm t)
    (hok : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = false)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hT : s.targets = drvTargets ir (drvInp plan)) (hw : CodeBufFixupsWf s.cb)
    (ext : X64Ext (slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s memStart).cb (compileX64CodeBuf ir plan).1)
    (htkHot : ∀ start, memStart = some start →
      TasksLe (slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s memStart) (sHot ir (drvInp plan)))
    (hret : RetAt ir plan a.codeBase (st.vm.pc + 1)
      (a.codeBase.add (offAt ir plan (slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s memStart))))
    (hin : offAt ir plan (slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s memStart) <
      (compileX64 ir plan).code.size)
    (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st (β + 1) ms.1) :
    ExecReach arch.profile ms.1 fun s' =>
      (stepPackedIr ir sys st = .halt .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } ∧
        if 0 ≤ st.vm.cu.toInt - 1 - β then HaltRel a .callDepthExceeded { st.vm with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) } s'
        else HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 } s') ∨
      (stepPackedIr ir sys st = .cont (PackedIrState.clearWins (calledVm ir st t.toNat)) ∧
        LiveIn arch a ir plan vmE (finalAt ir plan t.toNat) { vm := calledVm ir st t.toNat } β s') ∨
      (∃ steps vm', 1 ≤ steps ∧ GPath ir sys steps st (PackedIrState.clearWins vm') ∧
        vm'.pc = st.vm.pc + 1 ∧ vm'.frames = st.vm.frames ∧ HostSide.of vm' = HostSide.of st.vm ∧
        vm'.mem.stack.data.size = st.vm.mem.stack.data.size ∧
        vm'.mem.stack.writable = st.vm.mem.stack.writable ∧ (∃ u : Nat, 1 ≤ u ∧ u ≤ 1024 ∧ vm'.cu = st.vm.cu - Int64.ofInt (u : Int)) ∧
        LiveIn arch a ir plan vmE
          (offAt ir plan (slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s memStart))
          { vm := vm' } β s') := by
  have hn : ir.numSlots < 2 ^ 32 := hir.numSlots_lt
  have htn : t.toNat < ir.numSlots := by
    have := (Bool.or_eq_false_iff.mp hok).1; simpa using this
  have hrf : paid - ((cu : Int) + 1) = 0 := by omega
  have hne : (ir.getSlot t.toNat == .empty) = false := (Bool.or_eq_false_iff.mp hok).2
  obtain ⟨hpr, idx, hidx, hsp, hpid⟩ := directProFor_valid h hs hpc hop htn hne hblk
  cases memStart with
  | none =>
    rcases call_run h hs hpro0 hblk hcfg hir hwf hroom himg hlast hv hcu2 hop hok hcu hpc hcold hT hw ext hret hL with
      ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact g2.mono fun _ h => .inl ⟨g1, by split at h <;> rename_i h0 <;> simp only [h0, ↓reduceIte] <;> exact h⟩
    · exact g2.mono fun _ h => .inr (.inl ⟨g1, h⟩)
  | some start =>
    cases hca : X64MemCall.callAt ir start st.vm.pc with
    | none =>
      by_cases divides : X64FundedMulti3.Native.site ir (X64FundedMulti3.Native.targets ir)
          (x64FrameBias ir plan.cfg) (some start) st.vm.pc t.toNat = none ∧
          ∃ q d, X64FundedWide.site ir (X64FundedWide.targets ir) (x64FrameBias ir plan.cfg) (some start) st.vm.pc t.toNat = some (q,d)
      · obtain ⟨other,q,d,pick⟩ := divides
        let key := SharedStub.div64 t d
        have other' : X64FundedMulti3.Native.site ir (drvTargets ir (drvInp plan)).multi3
            (drvTargets ir (drvInp plan)).frameBias (some start) st.vm.pc t.toNat = none := other
        have pick' : X64FundedWide.site ir (drvTargets ir (drvInp plan)).div64
            (drvTargets ir (drvInp plan)).frameBias (some start) st.vm.pc t.toNat = some (q,d) := pick
        obtain ⟨valid, room⟩ := X64FundedWide.site_ok pick
        have eS : slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s (some start) =
            (s.stubFor key).1.withCb fun b =>
              emitCallFixup (emitMov32ri b rcx st.vm.pc.toUInt32) (s.stubFor key).2 := by
          unfold slotOut; rw [hop]; unfold emitX64Op
          rw [hT]
          simp only [hok, hrf, hpr, Bool.or_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
            Option.bind_some, hca, other', pick']
          <;> rfl
        have hstubKnown : (s.stubFor key).1.sharedStubs[key]? =
            some (s.stubFor key).2 := by
          unfold EmitState.stubFor; split
          · assumption
          · exact Std.HashMap.getElem?_insert_self
        have htkHot' : TasksLe (s.stubFor key).1 (sHot ir (drvInp plan)) := by
          have h1 := htkHot start rfl
          rw [eS] at h1
          exact (Walk.tasks (B := 0) (s := (s.stubFor key).1)
            (t := (s.stubFor key).1.withCb _)).trans h1
        have hkHot : (sHot ir (drvInp plan)).sharedStubs[key]? =
            some (s.stubFor key).2 :=
          htkHot'.shared _ _ hstubKnown
        have hkMid : (sMid ir (drvInp plan)).1.sharedStubs[key]? =
            some (s.stubFor key).2 :=
          (hot_end_tasks_mid ir plan).shared _ _ hkHot
        let tid := (s.stubFor key).2
        obtain ⟨u, U⟩ := compiled_sharedAt h hkMid
        have hL_u := U.label
        have ev : sharedNext ir (drvInp plan) key tid u = (u.markTargetHere tid).withCb fun b =>
            emitJmpFixup (emitX64List b (X64FundedWide.shared u.targets.div64 u.targets.frameBias t.toNat d))
              (u.targets.directProFor t.toNat) := by
          unfold sharedNext key; dsimp only; rw [markTargetHere_targets]
        have eB : X64FundedWide.shared (drvTargets ir (drvInp plan)).div64 (drvTargets ir (drvInp plan)).frameBias t.toNat d =
            X64FundedWide.stubBytes q (Int32.ofInt (x64FrameBias ir plan.cfg)) d := X64FundedWide.shared_site pick
        rw [ev, X64LayoutProofs.withCb_cb, markTargetHere_cb, U.targets, eB] at hL_u
        obtain ⟨D1, D2⟩ := compiled_depthPad h
        obtain ⟨hproI, hpidIn, hfall, hpidLt, hpidVal⟩ := compiled_directPro h hs hidx hpid (hpro0 idx hidx (by rw [hpid]; simp))
        rw [hcfg] at hproI hfall
        rw [hsp] at hfall hproI
        let pro := (drvTargets ir (drvInp plan)).directProFor t.toNat
        have E := X64FundedSharedStub.emits u.cb
          (X64FundedWide.stubBytes q (Int32.ofInt (x64FrameBias ir plan.cfg)) d) pro
        obtain ⟨hmemI,-⟩ := X64WinProbeLayout.seg (offs := (compileX64CodeBuf ir plan).2)
          (ptid := (mkFixedTargets ir.numSlots).pcTable) E hL_u.wf (wf_compiled h) hL_u.ext
          (fun opc x hx => by
            have he : x = pro := by
              simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, false_or,
                Item.rel.injEq] at hx
              exact hx.2
            rw [he]; exact ⟨hpidLt,hpidVal⟩)
        have hstubAt : land ir plan tid = x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 u.cb.bytes.size := by
          unfold land landing; rw [hL_u.offset]
        rw [← hstubAt] at hmemI
        have hstubIn : land ir plan tid < (compileX64 ir plan).code.size := by
          unfold land landing; exact hL_u.inside
        -- Call-site emission
        have hExtSite : X64Ext (emitCallFixup (emitMov32ri s.cb rcx st.vm.pc.toUInt32) tid) (compileX64CodeBuf ir plan).1 := by
          rw [eS, X64LayoutProofs.withCb_cb, X64DriverWalk.stubFor_cb] at ext; exact ext
        have hSiteE := callSite_emits s.cb st.vm.pc.toUInt32 tid 0
        simp only [beq_self_eq_true, ↓reduceIte] at hSiteE
        obtain ⟨hSiteI, eO⟩ := X64WinProbeLayout.seg (offs := (compileX64CodeBuf ir plan).2)
          (ptid := (mkFixedTargets ir.numSlots).pcTable) hSiteE hw (wf_compiled h) hExtSite (fun opc x hx => by
            have : x = tid := by
              simp only [callSiteItems, optIns, beq_self_eq_true, ↓reduceIte, List.nil_append, List.mem_cons,
                reduceCtorEq, List.not_mem_nil, or_false, false_or, Item.rel.injEq] at hx
              exact hx.2
            rw [this]; exact ⟨hL_u.lt, hL_u.valid.1⟩)
        have eOff : offAt ir plan (slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s (some start)) =
            offAt ir plan s + itemsLen (callSiteItems st.vm.pc.toUInt32 0 tid) := by
          rw [eS, offAt, X64LayoutProofs.withCb_cb, X64DriverWalk.stubFor_cb]; exact eO
        obtain ⟨eR, RR, hre⟩ := hret
        rw [eOff] at hre
        have hkR : offAt ir plan s + itemsLen (callSiteItems st.vm.pc.toUInt32 0 tid) < (compileX64 ir plan).code.size := by
          rw [← eOff]; exact hin
        have hret' : RetAt ir plan a.codeBase (st.vm.pc + 1)
            (a.codeBase.add (offAt ir plan s + itemsLen (callSiteItems st.vm.pc.toUInt32 0 tid))) := ⟨eR, RR, hre⟩
        have hth' : ThunkAt ir plan a.codeBase (.direct (FrameSaves.count (FrameSaves.codeAt (FrameSaves.frameSaves ir) t.toNat)) (st.vm.pc + 1))
            (a.codeBase.add (offAt ir plan s + itemsLen (callSiteItems st.vm.pc.toUInt32 0 tid))) :=
          ⟨offAt ir plan eR, hre, RR.inside h hs, trivial, fun hx => (by cases hx), direct_site hop⟩
        have ⟨hgap, hfs⟩ : ir.cfg.enableStackFrameGaps = false ∧ ir.cfg.stackFrameSize = 4096 := by
          simp only [X64FundedDiv64.eligible, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at room
          exact ⟨room.1.1.1.1.2, room.1.1.1.2⟩
        have hmax : ir.cfg.maxCallDepth = 64 := by
          simp only [X64FundedDiv64.eligible, Bool.and_eq_true, beq_iff_eq] at room
          exact room.1.1.2
        have hLive := X64FundedSharedStub.call_run_of (arch := arch) (a := a) (ir := ir) (sys := sys)
          (vmE := vmE) (bias := x64FrameBias ir plan.cfg) (ret := RetAt ir plan a.codeBase)
          (thunk := ThunkAt ir plan a.codeBase) (img := (compileX64 ir plan).code) (off := land ir plan)
          (st := st) (kS := offAt ir plan s) (s0 := ms.1)
          (pc32 := st.vm.pc.toUInt32) (stub := tid) (pro := pro) (β := β)
          hwf hroom himg hop hok hgap hfs hmax hv hcu hpc hcold (toUInt32_toNat_of_lt (by omega)).symm hL hSiteI hstubIn
          (fun h1 h2 h3 h4 => X64FundedWide.stub_run (sys := sys) (vm0 := vm0) hwf hroom hop hok hcu hpc hcold hfund himg
            (fun hb => (hcov hb).1) hFInv hstk.1 hFpos valid room h.image hkR hpidIn hmemI h1 h2 h3 h4)
          hproI D1 D2 hret' hth' (testedEpi_compiled h)
        unfold pro at hLive
        rw [hfall,← eOff] at hLive
        exact hLive
      by_cases use : ∃ q d, X64FundedMulti3.Native.site ir (X64FundedMulti3.Native.targets ir)
          (x64FrameBias ir plan.cfg) (some start) st.vm.pc t.toNat = some (q,d) ∧ shareMulti3 = true
      · obtain ⟨q,d,pick,share⟩ := use
        let key := SharedStub.multi3 t q d
        have pick' : X64FundedMulti3.Native.site ir (drvTargets ir (drvInp plan)).multi3
            (drvTargets ir (drvInp plan)).frameBias (some start) st.vm.pc t.toNat = some (q,d) := pick
        have eS : slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s (some start) =
            (s.stubFor key).1.withCb fun b =>
              emitCallFixup (emitMov32ri b rcx st.vm.pc.toUInt32) (s.stubFor key).2 := by
          unfold slotOut; rw [hop]; unfold emitX64Op
          rw [hT]
          simp only [hok, hrf, hpr, Bool.or_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
            Option.bind_some, hca, pick', share]
          <;> rfl
        have hstubKnown : (s.stubFor key).1.sharedStubs[key]? =
            some (s.stubFor key).2 := by
          unfold EmitState.stubFor; split
          · assumption
          · exact Std.HashMap.getElem?_insert_self
        have htkHot' : TasksLe (s.stubFor key).1 (sHot ir (drvInp plan)) := by
          have h1 := htkHot start rfl
          rw [eS] at h1
          exact (Walk.tasks (B := 0) (s := (s.stubFor key).1)
            (t := (s.stubFor key).1.withCb _)).trans h1
        have hkHot : (sHot ir (drvInp plan)).sharedStubs[key]? =
            some (s.stubFor key).2 :=
          htkHot'.shared _ _ hstubKnown
        have hkMid : (sMid ir (drvInp plan)).1.sharedStubs[key]? =
            some (s.stubFor key).2 :=
          (hot_end_tasks_mid ir plan).shared _ _ hkHot
        let tid := (s.stubFor key).2
        obtain ⟨u, U⟩ := compiled_sharedAt h hkMid
        have hL_u := U.label
        have ev : sharedNext ir (drvInp plan) key tid u = (u.markTargetHere tid).withCb fun b =>
            emitJmpFixup (emitX64List b (X64FundedMulti3.Native.stubBytes q
              (Int32.ofInt u.targets.frameBias) d)) (u.targets.directProFor t.toNat) := by
          unfold sharedNext key; dsimp only; rw [markTargetHere_targets]
        rw [ev, X64LayoutProofs.withCb_cb, markTargetHere_cb, U.targets] at hL_u
        obtain ⟨D1, D2⟩ := compiled_depthPad h
        obtain ⟨hproI, hpidIn, hfall, hpidLt, hpidVal⟩ := compiled_directPro h hs hidx hpid (hpro0 idx hidx (by rw [hpid]; simp))
        rw [hcfg] at hproI hfall
        rw [hsp] at hfall hproI
        let pro := (drvTargets ir (drvInp plan)).directProFor t.toNat
        have E := X64FundedSharedStub.emits u.cb
          (X64FundedMulti3.Native.stubBytes q (Int32.ofInt (x64FrameBias ir plan.cfg)) d) pro
        obtain ⟨hmemI,-⟩ := X64WinProbeLayout.seg (offs := (compileX64CodeBuf ir plan).2)
          (ptid := (mkFixedTargets ir.numSlots).pcTable) E hL_u.wf (wf_compiled h) hL_u.ext
          (fun opc x hx => by
            have he : x = pro := by
              simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, false_or,
                Item.rel.injEq] at hx
              exact hx.2
            rw [he]; exact ⟨hpidLt,hpidVal⟩)
        have hstubAt : land ir plan tid = x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 u.cb.bytes.size := by
          unfold land landing; rw [hL_u.offset]
        rw [← hstubAt] at hmemI
        have hstubIn : land ir plan tid < (compileX64 ir plan).code.size := by
          unfold land landing; exact hL_u.inside
        -- Call-site emission
        have hExtSite : X64Ext (emitCallFixup (emitMov32ri s.cb rcx st.vm.pc.toUInt32) tid) (compileX64CodeBuf ir plan).1 := by
          rw [eS, X64LayoutProofs.withCb_cb, X64DriverWalk.stubFor_cb] at ext; exact ext
        have hSiteE := callSite_emits s.cb st.vm.pc.toUInt32 tid 0
        simp only [beq_self_eq_true, ↓reduceIte] at hSiteE
        obtain ⟨hSiteI, eO⟩ := X64WinProbeLayout.seg (offs := (compileX64CodeBuf ir plan).2)
          (ptid := (mkFixedTargets ir.numSlots).pcTable) hSiteE hw (wf_compiled h) hExtSite (fun opc x hx => by
            have : x = tid := by
              simp only [callSiteItems, optIns, beq_self_eq_true, ↓reduceIte, List.nil_append, List.mem_cons,
                reduceCtorEq, List.not_mem_nil, or_false, false_or, Item.rel.injEq] at hx
              exact hx.2
            rw [this]; exact ⟨hL_u.lt, hL_u.valid.1⟩)
        have eOff : offAt ir plan (slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s (some start)) =
            offAt ir plan s + itemsLen (callSiteItems st.vm.pc.toUInt32 0 tid) := by
          rw [eS, offAt, X64LayoutProofs.withCb_cb, X64DriverWalk.stubFor_cb]; exact eO
        obtain ⟨eR, RR, hre⟩ := hret
        rw [eOff] at hre
        have hkR : offAt ir plan s + itemsLen (callSiteItems st.vm.pc.toUInt32 0 tid) < (compileX64 ir plan).code.size := by
          rw [← eOff]; exact hin
        have hret' : RetAt ir plan a.codeBase (st.vm.pc + 1)
            (a.codeBase.add (offAt ir plan s + itemsLen (callSiteItems st.vm.pc.toUInt32 0 tid))) := ⟨eR, RR, hre⟩
        have hth' : ThunkAt ir plan a.codeBase (.direct (FrameSaves.count (FrameSaves.codeAt (FrameSaves.frameSaves ir) t.toNat)) (st.vm.pc + 1))
            (a.codeBase.add (offAt ir plan s + itemsLen (callSiteItems st.vm.pc.toUInt32 0 tid))) :=
          ⟨offAt ir plan eR, hre, RR.inside h hs, trivial, fun hx => (by cases hx), direct_site hop⟩
        have hLive := X64FundedSharedStub.call_run (arch := arch) (a := a) (ir := ir) (sys := sys)
          (vmE := vmE) (bias := x64FrameBias ir plan.cfg) (ret := RetAt ir plan a.codeBase)
          (thunk := ThunkAt ir plan a.codeBase) (img := (compileX64 ir plan).code) (off := land ir plan)
          (st := st) (vm0 := vm0) (kS := offAt ir plan s) (first := start) (s0 := ms.1)
          (pc32 := st.vm.pc.toUInt32) (stub := tid) (pro := pro) (β := β)
          hwf hroom himg h.image hir.operands (fun hb => (hcov hb).1) hFInv hstk.1 hFpos
          hop hok pick hv hfund hcu hpc hcold (toUInt32_toNat_of_lt (by omega)).symm hL
          hSiteI hstubIn hmemI hproI D1 hpidIn D2 hkR hret' hth' (testedEpi_compiled h)
        unfold pro at hLive
        rw [hfall,← eOff] at hLive
        exact hLive
      let bs := X64FundedMulti3.Native.siteBytes ir (X64FundedMulti3.Native.targets ir)
        (x64FrameBias ir plan.cfg) (some start) st.vm.pc t.toNat
      let mid := s.withCb (fun b => emitX64List b bs)
      let pid := s.targets.directProFor t.toNat
      let last := mid.withCb (fun b => emitCallFixup (emitMov32ri b rcx st.vm.pc.toUInt32) pid)
      have hT' : mid.targets = drvTargets ir (drvInp plan) := hT
      have eEq : slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s (some start) = last := by
        unfold slotOut; rw [hop]; unfold emitX64Op
        rw [hT]
        simp only [hok, hrf, hpr, Bool.or_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          Option.bind_some, hca]
        unfold last pid mid bs X64FundedMulti3.Native.siteBytes
        rw [hT]
        have e₁ : (drvTargets ir (drvInp plan)).multi3 = X64FundedMulti3.Native.targets ir := rfl
        have e₂ : (drvTargets ir (drvInp plan)).frameBias = x64FrameBias ir plan.cfg := rfl
        have e₃ : (drvTargets ir (drvInp plan)).div64 = X64FundedWide.targets ir := rfl
        rw [e₁, e₂, e₃]
        cases pick : X64FundedMulti3.Native.site ir (X64FundedMulti3.Native.targets ir)
            (x64FrameBias ir plan.cfg) (some start) st.vm.pc t.toNat with
        | none =>
          cases pick2 : X64FundedWide.site ir (X64FundedWide.targets ir) (x64FrameBias ir plan.cfg) (some start) st.vm.pc t.toNat with
          | none => rfl
          | some z => exact absurd ⟨pick, z.1, z.2, pick2⟩ divides
        | some z =>
          obtain ⟨q,d⟩ := z
          have no : ¬ shareMulti3 = true := fun he => use ⟨q,d,pick,he⟩
          dsimp only
          rw [ite_eq_right no]
          rfl
      have eCall : slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu mid = last := by
        unfold slotOut; rw [hop]; unfold emitX64Op
        rw [hT']
        simp only [hok, hrf, hpr, Bool.or_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          Option.bind_none]
        unfold last pid; rw [hT]; rfl
      rw [eEq] at ext hret hin ⊢
      obtain ⟨hw',hc,he,hlen⟩ := prefix_layout h bs st.vm.pc.toUInt32 pid hw ext
      change offAt ir plan last = offAt ir plan mid + 10 at hlen
      rw [hlen] at hin ⊢
      have run := X64FundedMulti3.Native.site_run (sys := sys) (first := start) hwf hroom hop hok hcu hpc hcold
        hfund hir.operands himg (fun hb => (hcov hb).1) hFInv hstk.1 hFpos h.image hc he hin hL
      refine run.trans ?_
      intro v hv'
      rcases hv' with hmid | done
      · rw [← eCall] at ext hret
        rcases call_run (ms := (v,ms.2)) h hs hpro0 hblk hcfg hir hwf hroom himg hlast hv hcu2
            hop hok hcu hpc hcold hT' hw' ext hret hmid with ⟨g1, g2⟩ | ⟨g1, g2⟩
        · exact g2.mono fun _ h => .inl ⟨g1, by split at h <;> rename_i h0 <;> simp only [h0, ↓reduceIte] <;> exact h⟩
        · exact g2.mono fun _ h => .inr (.inl ⟨g1, h⟩)
      · exact .refl (.inr (.inr done))
    | some k =>
      obtain ⟨hcallee, hmd1, hmd2⟩ := callAt_callee hop hca
      have hcfgHot : (hotPlan (drvInp plan)).cfg = ir.cfg := hcfg
      let deepest : UInt8 := (if (hotPlan (drvInp plan)).cfg.maxCallDepth > 0 then
        (hotPlan (drvInp plan)).cfg.maxCallDepth - 1 else 0).toUInt8
      have hdeep : deepest.toNat = ir.cfg.maxCallDepth - 1 := by
        show (if (hotPlan (drvInp plan)).cfg.maxCallDepth > 0 then
          (hotPlan (drvInp plan)).cfg.maxCallDepth - 1 else 0).toUInt8.toNat = ir.cfg.maxCallDepth - 1
        rw [hcfgHot, ite_eq_left (show ir.cfg.maxCallDepth > 0 by omega)]
        show (BitVec.ofNat 8 (ir.cfg.maxCallDepth - 1)).toNat = ir.cfg.maxCallDepth - 1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have eS : slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s (some start) =
          (s.stubFor (SharedStub.mem k deepest)).1.withCb fun b =>
            emitCallFixup (emitMov32ri b rcx st.vm.pc.toUInt32) (s.stubFor (SharedStub.mem k deepest)).2 := by
        unfold slotOut; rw [hop]; unfold emitX64Op
        rw [hT]
        simp only [hok, hrf, hpr, Bool.or_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          Option.bind_some, hca]
        rfl
      have hstubKnown : (s.stubFor (SharedStub.mem k deepest)).1.sharedStubs[SharedStub.mem k deepest]? =
          some (s.stubFor (SharedStub.mem k deepest)).2 := by
        unfold EmitState.stubFor; split
        · assumption
        · exact Std.HashMap.getElem?_insert_self
      have htkHot' : TasksLe (s.stubFor (SharedStub.mem k deepest)).1 (sHot ir (drvInp plan)) := by
        have h1 := htkHot start rfl
        rw [eS] at h1
        exact (Walk.tasks (B := 0) (s := (s.stubFor (SharedStub.mem k deepest)).1)
          (t := (s.stubFor (SharedStub.mem k deepest)).1.withCb _)).trans h1
      have hkHot : (sHot ir (drvInp plan)).sharedStubs[SharedStub.mem k deepest]? =
          some (s.stubFor (SharedStub.mem k deepest)).2 :=
        htkHot'.shared _ _ hstubKnown
      have hkMid : (sMid ir (drvInp plan)).1.sharedStubs[SharedStub.mem k deepest]? =
          some (s.stubFor (SharedStub.mem k deepest)).2 :=
        (hot_end_tasks_mid ir plan).shared _ _ hkHot
      let tid := (s.stubFor (SharedStub.mem k deepest)).2
      obtain ⟨u, U⟩ := compiled_sharedAt h hkMid
      have hL_u := U.label
      have ev : sharedNext ir (drvInp plan) (.mem k deepest) tid u = (u.markTargetHere tid).withCb fun b =>
          X64MemCall.emit b k deepest u.targets.frameBias u.targets.winExtLoad u.targets.winExtStore
            (u.targets.directProFor k.callee.toNat) := by
        unfold sharedNext; dsimp only; rw [markTargetHere_targets]
      rw [ev, X64LayoutProofs.withCb_cb, markTargetHere_cb, U.targets] at hL_u
      obtain ⟨D1, D2⟩ := compiled_depthPad h
      obtain ⟨hproI, hpidIn, hfall, hpidLt, hpidVal⟩ := compiled_directPro h hs hidx hpid (hpro0 idx hidx (by rw [hpid]; simp))
      rw [hcfg] at hproI hfall
      rw [hsp] at hfall hproI
      have hload_id : (drvTargets ir (drvInp plan)).winExtLoad = (ir.numSlots + 10).toUInt32 := rfl
      have hstore_id : (drvTargets ir (drvInp plan)).winExtStore = (ir.numSlots + 11).toUInt32 := rfl
      have hbias_id : (drvTargets ir (drvInp plan)).frameBias = x64FrameBias ir plan.cfg := rfl
      have hpro_id : (drvTargets ir (drvInp plan)).directProFor k.callee.toNat =
          (drvTargets ir (drvInp plan)).directProFor t.toNat := by rw [hcallee]
      have hmemE := X64MemCall.memCall_emits u.cb k deepest (x64FrameBias ir plan.cfg)
        (ir.numSlots + 10).toUInt32 (ir.numSlots + 11).toUInt32 ((drvTargets ir (drvInp plan)).directProFor t.toNat)
      rw [hbias_id, hload_id, hstore_id, hpro_id] at hL_u
      obtain ⟨hmemI, -⟩ := X64WinProbeLayout.seg (offs := (compileX64CodeBuf ir plan).2)
        (ptid := (mkFixedTargets ir.numSlots).pcTable) hmemE hL_u.wf (wf_compiled h) hL_u.ext (fun opc x hx => by
          rcases X64MemCall.memCall_callees k deepest (x64FrameBias ir plan.cfg)
              (ir.numSlots + 10).toUInt32 (ir.numSlots + 11).toUInt32 ((drvTargets ir (drvInp plan)).directProFor t.toNat)
              opc x hx with rfl | rfl | rfl
          · exact ⟨(fixedId_lt h (by decide)).2, (compiled_valid h _ (fixedId_lt h (by decide)).2).1⟩
          · exact ⟨(fixedId_lt h (by decide)).2, (compiled_valid h _ (fixedId_lt h (by decide)).2).1⟩
          · exact ⟨hpidLt, hpidVal⟩)
      have hstubAt : land ir plan tid = x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 u.cb.bytes.size := by
        unfold land landing; rw [hL_u.offset]
      rw [← hstubAt] at hmemI
      have hstubIn : land ir plan tid < (compileX64 ir plan).code.size := by
        unfold land landing; exact hL_u.inside
      -- Call-site emission
      have hExtSite : X64Ext (emitCallFixup (emitMov32ri s.cb rcx st.vm.pc.toUInt32) tid) (compileX64CodeBuf ir plan).1 := by
        rw [eS, X64LayoutProofs.withCb_cb, X64DriverWalk.stubFor_cb] at ext; exact ext
      have hSiteE := callSite_emits s.cb st.vm.pc.toUInt32 tid 0
      simp only [beq_self_eq_true, ↓reduceIte] at hSiteE
      obtain ⟨hSiteI, eO⟩ := X64WinProbeLayout.seg (offs := (compileX64CodeBuf ir plan).2)
        (ptid := (mkFixedTargets ir.numSlots).pcTable) hSiteE hw (wf_compiled h) hExtSite (fun opc x hx => by
          have : x = tid := by
            simp only [callSiteItems, optIns, beq_self_eq_true, ↓reduceIte, List.nil_append, List.mem_cons,
              reduceCtorEq, List.not_mem_nil, or_false, false_or, Item.rel.injEq] at hx
            exact hx.2
          rw [this]; exact ⟨hL_u.lt, hL_u.valid.1⟩)
      have eOff : offAt ir plan (slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s (some start)) =
          offAt ir plan s + itemsLen (callSiteItems st.vm.pc.toUInt32 0 tid) := by
        rw [eS, offAt, X64LayoutProofs.withCb_cb, X64DriverWalk.stubFor_cb]; exact eO
      obtain ⟨eR, RR, hre⟩ := hret
      rw [eOff] at hre
      -- Resolvers for `k.len = 0`
      have hresL : k.len.toNat = 0 → k.kind ≠ .set →
          land ir plan (ir.numSlots + 10).toUInt32 < (compileX64 ir plan).code.size ∧
          X64StoreFault.ResolvesAt arch.profile ir.version (oracleEnv a) (compileX64 ir plan).code
            (land ir plan (ir.numSlots + 10).toUInt32) false := fun hl0 hns => by
        have ha : asks false (.mem k deepest) = true := by
          simp only [asks, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
          exact ⟨UInt32.toNat_inj.mp hl0, hns⟩
        have hfl := resolver_flag ir (drvInp plan) (Nat.le_refl _) hkHot ha
        have R := X64WinProbeSite.resolver_ok (policy := policy) h arch.profile (env := oracleEnv a) himg hfl
        exact ⟨R.ins, R.code⟩
      have hresS : k.len.toNat = 0 → k.kind ≠ .cmp →
          land ir plan (ir.numSlots + 11).toUInt32 < (compileX64 ir plan).code.size ∧
          X64StoreFault.ResolvesAt arch.profile ir.version (oracleEnv a) (compileX64 ir plan).code
            (land ir plan (ir.numSlots + 11).toUInt32) true := fun hl0 hnc => by
        have ha : asks true (.mem k deepest) = true := by
          simp only [asks, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
          exact ⟨UInt32.toNat_inj.mp hl0, hnc⟩
        have hfl := resolver_flag ir (drvInp plan) (Nat.le_refl _) hkHot ha
        have R := X64WinProbeSite.resolver_ok (policy := policy) h arch.profile (env := oracleEnv a) himg hfl
        exact ⟨R.ins, R.code⟩
      -- Invoke `X64MemCall.memCall_live`
      have hkR : offAt ir plan s + itemsLen (callSiteItems st.vm.pc.toUInt32 0 tid) < (compileX64 ir plan).code.size := by
        rw [← eOff]; exact hin
      have hret' : RetAt ir plan a.codeBase (st.vm.pc + 1)
          (a.codeBase.add (offAt ir plan s + itemsLen (callSiteItems st.vm.pc.toUInt32 0 tid))) := ⟨eR, RR, hre⟩
      have hth' : ThunkAt ir plan a.codeBase (.direct (FrameSaves.count (FrameSaves.codeAt (FrameSaves.frameSaves ir) t.toNat)) (st.vm.pc + 1))
          (a.codeBase.add (offAt ir plan s + itemsLen (callSiteItems st.vm.pc.toUInt32 0 tid))) :=
        ⟨offAt ir plan eR, hre, RR.inside h hs, trivial, fun hx => (by cases hx), direct_site hop⟩
      have hLive := X64MemCall.memCall_live (arch := arch) (a := a) (ir := ir) (ver := ir.version) (cfg := ir.cfg)
        (vmE := vmE) (bias := x64FrameBias ir plan.cfg) (ret := RetAt ir plan a.codeBase) (thunk := ThunkAt ir plan a.codeBase)
        (img := (compileX64 ir plan).code) (off := land ir plan) (sys := sys) (st := st) (vm0 := vm0)
        (kS := offAt ir plan s) (start := start) (s0 := ms.1)
        (k := k) (deepest := deepest) (pc32 := st.vm.pc.toUInt32) (stub := tid)
        (load := (ir.numSlots + 10).toUInt32) (store := (ir.numSlots + 11).toUInt32)
        (pro := (drvTargets ir (drvInp plan)).directProFor t.toNat)
        (fault := (ir.numSlots + 15).toUInt32) (tested := (ir.numSlots + 20).toUInt32)
        (ooc := (ir.numSlots + 5).toUInt32) (epi := (ir.numSlots + 0).toUInt32) (β := β)
        hwf hroom himg rfl rfl (Nat.le_trans (x64FrameBias_bound ir plan.cfg) (by decide))
        hmem hcov hFInv hstk hFpos (hvals start rfl) hca hdeep
        hv hcu2 hfund hcu hpc hcold (toUInt32_toNat_of_lt (by omega)).symm hL
        hSiteI hstubIn hmemI hresL hresS hproI D1 hpidIn D2 hkR hret' hth'
        (testedEpi_compiled h)
      refine hLive.mono fun s' hs' => ?_
      rcases hs' with h1 | ⟨h1, h2⟩ | ⟨steps, vm', h1, h2, h3, h4, h5, h6, h7, ⟨u, hlo, hhi, he⟩, h8⟩
      · exact .inl h1
      · rw [hcallee] at h1 h2; rw [hfall] at h2
        exact .inr (.inl ⟨h1, h2⟩)
      · rw [← eOff] at h8
        exact .inr (.inr ⟨steps, vm', h1, h2, h3, h4, h5, h6, h7, ⟨u, hlo, by omega, he⟩, h8⟩)

theorem epi_inside (h : DriverFits ir plan) :
    land ir plan (ir.numSlots + 0).toUInt32 < (compileX64 ir plan).code.size := by
  rw [land_fixed h (by decide)]; exact (compiled_epilogue h).inside

/-- The ids a chain of items aims at, checked one by one. -/
theorem fixed_target (h : DriverFits ir plan) {k : Nat} (hk : k ≤ 20) :
    (ir.numSlots + k).toUInt32.toNat < (compileX64CodeBuf ir plan).2.size ∧
      (compileX64CodeBuf ir plan).2[(ir.numSlots + k).toUInt32.toNat]!.toNat ≤ (compileX64CodeBuf ir plan).1.bytes.size :=
  ⟨(fixedId_lt h hk).2, (compiled_valid h _ (fixedId_lt h hk).2).1⟩

/-- **`exit`**, at any depth: back to the C caller from the outermost frame, behind the call
    otherwise. A program without internal calls has no frames. -/
theorem exit_run (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) (hcfg : plan.cfg = ir.cfg) (hir : TargetIrWf ir)
    (hwf : AbiWf a) (hroom : StackRoom a ir.cfg) (himg : (compileX64 ir plan).code.size ≤ a.codeLen)
    {cu : Nat} {paid β : Int} (hlast : paid = cu + 1)
    (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62) (hcu2 : st.vm.cu.toInt < 2 ^ 62)
    (hop : ir.getSlot st.vm.pc = .exit)
    (hleaf : plan.hasInternalCalls = false → st.vm.frames = #[])
    (hexit : FrameSaves.AtExit ir (FrameSaves.codeAt (FrameSaves.frameSaves ir)) st)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hT : s.targets = drvTargets ir (drvInp plan)) (hw : CodeBufFixupsWf s.cb)
    (ext : X64Ext (slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s).cb (compileX64CodeBuf ir plan).1)
    (htk : TasksLe (slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s) (sMid ir (drvInp plan)).1)
    (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st (β + 1) ms.1) :
    (stepPackedIr ir sys st = .halt .ok { st.vm with cu := st.vm.cu - 1 } ∧
      ExecReach arch.profile ms.1 (if 0 ≤ st.vm.cu.toInt - 1 - β
        then (fun t => HaltRel a .ok { st.vm with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) } t ∧ X64ProgramMem.HostReads a st.vm.mem t)
        else HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 })) ∨
    (st.vm.frames.size > 0 ∧
      stepPackedIr ir sys st = .cont (PackedIrState.clearWins (returnedVm st st.vm.frames.back!)) ∧
      ExecReach arch.profile ms.1 (fun s' => CameBack arch a ir plan vmE β { vm := returnedVm st st.vm.frames.back! } s')) := by
  have hn : ir.numSlots < 2 ^ 32 := hir.numSlots_lt
  have hpc32 : st.vm.pc = st.vm.pc.toUInt32.toNat := (toUInt32_toNat_of_lt (by omega)).symm
  have hrf : refundOf paid cu = 0 := by unfold refundOf; omega
  rw [show β + 1 = refundOf paid cu + β + 1 by omega] at hL
  cases hcalls : plan.hasInternalCalls with
  | false =>
    have hf := hleaf hcalls
    refine .inl ⟨by rw [Arm64SliceSim.stepPackedIr_hot hcu hpc hcold hop]; simp only [stepOpView, hf]; rfl, ?_⟩
    have E : Emits s.cb (slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s).cb
        (exitTopItems st.vm.pc.toUInt32 (refundOf paid cu) (ir.numSlots + 20).toUInt32) := by
      have e1 : (hotPlan (drvInp plan)).hasInternalCalls = false := hcalls
      unfold slotOut
      rw [hop]
      unfold emitX64Op
      dsimp only
      rw [e1]
      simp only [Bool.not_false, ↓reduceIte]
      rw [X64LayoutProofs.withCb_cb, hT]
      apply Emits.via
      unfold exitTopItems
      eitems
    have I := E.link (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable hw ext
      (wf_compiled h) (fun opc t ht => by
        have e' : t = (ir.numSlots + 20).toUInt32 := by
          unfold exitTopItems optIns at ht
          split at ht <;>
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
              false_or, Item.rel.injEq] at ht <;> exact ht.2
        rw [e']; exact fixed_target h (by decide))
    obtain ⟨p, p1, p2, x⟩ := Between.exitSite hroom himg (hL.between hwf)
    have z : RunIn arch.profile a (compileX64 ir plan).code 0 ms.1 := ⟨hwf, x.env, by omega⟩
    have e : (st.vm.cu - 1).toInt = st.vm.cu.toInt - 1 := Arm64SliceSim.cu_pred_toInt (by
      rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hcu; omega)
    have key := exitTail_tested_haltRel (F := []) (β := β) (vm := { st.vm with cu := st.vm.cu - 1 }) hwf z x (Nat.zero_le _) (by omega)
      (by show _ < (st.vm.cu - 1).toInt - β ∧ (st.vm.cu - 1).toInt - β < _; rw [e]; exact hv) hpc32
      (CS.start (lo := 0) (c := false) z hL.2.1.1 (fun _ h => nomatch h)) (fun _ => rfl) rfl rfl I (testedEpi_compiled h)
    rw [show ({ st.vm with cu := st.vm.cu - 1 } : VmState).cu.toInt - β = st.vm.cu.toInt - 1 - β by rw [← e]] at key
    refine ExecReach.mono key fun t ht => ?_
    split at ht <;> rename_i h0 <;> simp only [h0, ↓reduceIte]
    · exact ⟨ht.1, hL.reads hwf ht.2⟩
    · exact ht
  | true =>
    have E := exit_emits (ir := ir) (plan := hotPlan (drvInp plan)) (st := s) (pc := st.vm.pc) (paid := paid)
      (cuB := cu) (w0 := b0) (w1 := b1) (slow := false) (redirect := none) hcalls
    have hsize : (if ir.cfg.enableStackFrameGaps then 2 * ir.cfg.stackFrameSize else ir.cfg.stackFrameSize) < 2 ^ 31 := by
      rw [hir.noGaps]; exact hir.frameSize_lt
    have eC : s.targets.frameCodes = FrameSaves.frameSaves ir := by rw [hT]; rfl
    have eK : (hotPlan (drvInp plan)).cfg = ir.cfg := hcfg
    rw [← hop, eC, eK] at E
    have eS : FrameSaves.outer (FrameSaves.codeAt (FrameSaves.frameSaves ir) st.vm.pc) = true →
        TasksLe (s.allocExitStub st.vm.pc.toUInt32 (refundOf paid cu)).1
          (slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s) := fun hout => by
      have e1 : (hotPlan (drvInp plan)).hasInternalCalls = true := hcalls
      unfold slotOut
      rw [hop]
      unfold emitX64Op
      dsimp only
      rw [e1, eC, hout]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact (inferInstance : Walk 0 _ (EmitState.withCb _ _)).tasks
    have hX := fun hout => exitAt_of_alloc h s st.vm.pc.toUInt32 (refundOf paid cu) (by omega)
      (((eS hout).trans htk).trans (mid_tasks_shared ir (drvInp plan)))
    have hid : FrameSaves.outer (FrameSaves.codeAt (FrameSaves.frameSaves ir) st.vm.pc) = true →
        (s.allocExitStub st.vm.pc.toUInt32 (refundOf paid cu)).2.toNat < (compileX64CodeBuf ir plan).2.size ∧
        (compileX64CodeBuf ir plan).2[(s.allocExitStub st.vm.pc.toUInt32 (refundOf paid cu)).2.toNat]!.toNat ≤
          (compileX64CodeBuf ir plan).1.bytes.size := fun hout => by
      have key : ∃ e, e ∈ (s.allocExitStub st.vm.pc.toUInt32 (refundOf paid cu)).1.exitStubs ∧
          e.targetId = (s.allocExitStub st.vm.pc.toUInt32 (refundOf paid cu)).2 ∧ e.cuRefund = (Int32.ofInt (refundOf paid cu)).toUInt32 := by
        rcases s with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
        exact ⟨_, Array.mem_push_self, rfl, rfl⟩
      obtain ⟨e, h1, h2, h3⟩ := key
      obtain ⟨_, _, L, _⟩ := compiled_exitStub h (by omega) h3 (Array.mem_toList_iff.mp
        ((((eS hout).trans htk).trans (mid_tasks_shared ir (drvInp plan))).exits.subset (Array.mem_toList_iff.mpr h1)))
      rw [← h2]; exact ⟨L.lt, L.valid.1⟩
    generalize (s.allocExitStub st.vm.pc.toUInt32 (refundOf paid cu)).2 = tid at E hX hid
    have I := E.link (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable hw ext
      (wf_compiled h) (fun opc t ht => by
        obtain ⟨hout, e'⟩ := exitItems_rel ht
        rw [e']; exact hid hout)
    rcases exit_live (sys := sys) hwf hroom himg (by omega) hsize hv hcu2 (retSites h hs a)
      (fun hout => Nat.pos_of_ne_zero fun h0 => by rw [hexit.last h0] at hout; cases hout) (leftAlone hexit)
      hcu hpc hcold hop hpc32 hL I (fun hout => (hX hout).1) (fun hout => (hX hout).2)
      (testedEpi_compiled h) with ⟨-, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact .inl ⟨h1, h2⟩
    · refine .inr ⟨h0, h1, h2.mono ?_⟩
      rintro t ⟨kR, r1, hL'⟩
      exact cameBack_of r1 hL'

/-- **A syscall at the end of its block.** The host is behind the block, in the placement the callback left
    guest memory in, or back in the C caller. -/
theorem syscall_run (h : DriverFits ir plan) (hcfg : plan.cfg = ir.cfg) (hir : TargetIrWf ir)
    (hsc : plan.hasSyscalls = true) {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}
    (hwf : AbiWf a) (hroom : StackRoom a ir.cfg) (himg : (compileX64 ir plan).code.size ≤ a.codeLen)
    {hash : UInt32} {cu : Nat} {paid : Int} (hlast : paid = cu + 1) (hop : ir.getSlot st.vm.pc = .callSyscall hash)
    (hkeeps : SyscallKeeps sys) (hmem : a.answers = true → AnswersMem sys ir.cfg)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hT : s.targets = drvTargets ir (drvInp plan)) (hw : CodeBufFixupsWf s.cb)
    (ext : X64Ext (slotOut ir (hotPlan (drvInp plan)) paid false false st.vm.pc cu s).cb (compileX64CodeBuf ir plan).1)
    (hin : offAt ir plan (slotOut ir (hotPlan (drvInp plan)) paid false false st.vm.pc cu s) <
      (compileX64 ir plan).code.size)
    (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st 1 ms.1) :
    stepPackedIr ir sys st = (match sys hash (syscallVm st) with
      | .cont vm' => .cont (PackedIrState.clearWins vm')
      | .halt ec vm' => .halt ec { vm' with pc := st.vm.pc }) ∧
    arch.OReachSide H ms.1 (.of st.vm) (fun t g => match sys hash (syscallVm st) with
      | .cont vm' => g = .of vm' ∧ ∃ HL', AbiWf (movedAbi a HL') ∧
          LiveIn arch (movedAbi a HL') ir plan vm'
            (offAt ir plan (slotOut ir (hotPlan (drvInp plan)) paid false false st.vm.pc cu s)) { vm := vm' } 0 t
      | .halt ec vm' => ec ≠ .ok ∧ HaltRel a ec { vm' with pc := st.vm.pc } t) := by
  have hn : ir.numSlots < 2 ^ 32 := hir.numSlots_lt
  have hrf : refundOf paid cu = 0 := by unfold refundOf; omega
  have E := callSyscall_emits (ir := ir) (plan := hotPlan (drvInp plan)) (st := s) (pc := st.vm.pc) (paid := paid)
    (cuB := cu) (w0 := false) (w1 := false) (slow := false) (redirect := none) (hash := hash)
  rw [← hop, hrf, hT] at E
  replace E : Emits s.cb (slotOut ir (hotPlan (drvInp plan)) paid false false st.vm.pc cu s).cb
      (sysSiteItems hash st.vm.pc.toUInt32 0 (ir.numSlots + 8).toUInt32) := by
    simp only [callBackItems, reloadItems, optIns, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      List.append_nil] at E
    exact E
  obtain ⟨I, eO⟩ := X64WinProbeLayout.seg (offs := (compileX64CodeBuf ir plan).2) (ptid := (mkFixedTargets ir.numSlots).pcTable)
    E hw (wf_compiled h) ext (fun opc x hx => by
      have : x = (ir.numSlots + 8).toUInt32 := by
        simp only [sysSiteItems, optIns, beq_self_eq_true, ↓reduceIte, List.nil_append, List.mem_cons, reduceCtorEq,
          List.not_mem_nil, or_false, false_or, Item.rel.injEq] at hx
        exact hx.2
      rw [this]; exact fixed_target h (by decide))
  have hR := X64CompiledHelpers.compiled_refresh_emitted h
  rw [← land_fixed h (by decide), hcfg] at hR
  have key := callSyscall_live (sys := sys) (H := H) (refund := 0) hwf hroom himg (by decide)
    (Nat.lt_of_le_of_lt (x64FrameBias_bound ir plan.cfg) (by decide)) hcu hpc hcold hop
    (toUInt32_toNat_of_lt (by omega)).symm hkeeps hir.noGaps hmem hL I (compiled_look h hsc)
    (compiled_frontAt h hsc hcfg hir.noGaps arch himg) (by rw [← eO]; exact hin)
    (show land ir plan _ < _ by rw [land_fixed h (by decide)]; exact (compiled_refresh h).inside) (epi_inside h) hR (epilogueAt_compiled h)
  refine ⟨key.1, key.2.mono fun t g hd => ?_⟩
  revert hd
  cases sys hash (syscallVm st) with
  | halt ec vm' => exact fun hd => hd
  | cont vm' =>
    rintro ⟨d1, HL', -, d3, d4⟩
    exact ⟨d1, HL', d3, by rw [offAt, eO]; exact d4⟩

/-- **A syscall without units for it**: the host is not called and the C caller is told out of units. -/
theorem syscall_lost_run (h : DriverFits ir plan) (hir : TargetIrWf ir)
    (hsc : plan.hasSyscalls = true) (hwf : AbiWf a) (hroom : StackRoom a ir.cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen)
    {hash : UInt32} {cu : Nat} {paid β : Int} (hlast : paid = cu + 1) (hop : ir.getSlot st.vm.pc = .callSyscall hash)
    (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 0)
    (hT : s.targets = drvTargets ir (drvInp plan)) (hw : CodeBufFixupsWf s.cb)
    (ext : X64Ext (slotOut ir (hotPlan (drvInp plan)) paid false false st.vm.pc cu s).cb (compileX64CodeBuf ir plan).1)
    (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st (β + 1) ms.1) :
    ExecReach arch.profile ms.1 (HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 }) := by
  have hrf : refundOf paid cu = 0 := by unfold refundOf; omega
  have E := callSyscall_emits (ir := ir) (plan := hotPlan (drvInp plan)) (st := s) (pc := st.vm.pc) (paid := paid)
    (cuB := cu) (w0 := false) (w1 := false) (slow := false) (redirect := none) (hash := hash)
  rw [← hop, hrf, hT] at E
  replace E : Emits s.cb (slotOut ir (hotPlan (drvInp plan)) paid false false st.vm.pc cu s).cb
      (sysSiteItems hash st.vm.pc.toUInt32 0 (ir.numSlots + 8).toUInt32) := by
    simp only [callBackItems, reloadItems, optIns, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      List.append_nil] at E
    exact E
  obtain ⟨I, -⟩ := X64WinProbeLayout.seg (offs := (compileX64CodeBuf ir plan).2) (ptid := (mkFixedTargets ir.numSlots).pcTable)
    E hw (wf_compiled h) ext (fun opc x hx => by
      have : x = (ir.numSlots + 8).toUInt32 := by
        simp only [sysSiteItems, optIns, beq_self_eq_true, ↓reduceIte, List.nil_append, List.mem_cons, reduceCtorEq,
          List.not_mem_nil, or_false, false_or, Item.rel.injEq] at hx
        exact hx.2
      rw [this]; exact fixed_target h (by decide))
  exact callSyscall_live_lost (refund := 0) hwf hroom himg (by decide) hv (by rw [Int.zero_add]; exact hL) I
    (compiled_look h hsc) (testedEpi_compiled h)

/-- **A slot that is one jump to its trap stub**: an empty slot, or a direct call to no slot. -/
theorem trap_run (h : DriverFits ir plan) (hwf : AbiWf a) (hroom : StackRoom a ir.cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) {vm' : VmState} {cu : Nat} {paid β : Int} (hr : (refundOf paid cu).natAbs < 2 ^ 30)
    (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62) (hcu : 1 ≤ st.vm.cu.toInt)
    (hout : slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s =
      (s.allocFaultStub st.vm.pc.toUInt32 (refundOf paid cu) .invalidCallTarget 0 faultKindUnsupported).1.withCb fun b =>
        emitJmpFixup b (s.allocFaultStub st.vm.pc.toUInt32 (refundOf paid cu) .invalidCallTarget 0 faultKindUnsupported).2)
    (hvm : vm'.regs = st.vm.regs ∧ vm'.pc = st.vm.pc ∧ vm'.cu = st.vm.cu - 1) (hpc : st.vm.pc < ir.numSlots)
    (hw : CodeBufFixupsWf s.cb)
    (ext : X64Ext (slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s).cb (compileX64CodeBuf ir plan).1)
    (htk : TasksLe (slotOut ir (hotPlan (drvInp plan)) paid b0 b1 st.vm.pc cu s) (sExit ir (drvInp plan)))
    (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st (paid - cu + β) ms.1) :
    ∃ (mt : X64Arch.MachineState) (k : Nat), StepN arch.machine k ms mt ∧
      (if 0 ≤ st.vm.cu.toInt - 1 - β then HaltRel a .invalidCallTarget { vm' with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) } mt.1
        else HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 } mt.1) := by
  rw [show paid - (cu : Int) + β = refundOf paid cu + 1 + β by unfold refundOf; omega] at hL
  rw [hout] at ext htk
  replace htk : TasksLe (s.allocFaultStub st.vm.pc.toUInt32 (refundOf paid cu) .invalidCallTarget 0 faultKindUnsupported).1
      (sExit ir (drvInp plan)) := by
    refine TasksLe.trans ?_ htk
    exact Walk.tasks 0
  have T : TrapOf (sExit ir (drvInp plan)) (s.allocFaultStub st.vm.pc.toUInt32 (refundOf paid cu) .invalidCallTarget 0 faultKindUnsupported).2
      st.vm.pc.toUInt32 (refundOf paid cu) .invalidCallTarget := ⟨s, 0, faultKindUnsupported, rfl, htk⟩
  rw [X64LayoutProofs.withCb_cb, X64DriverWalk.allocFaultStub_cb] at ext
  obtain ⟨f, d, e1, e2, e3, -⟩ := alloc_lists s st.vm.pc.toUInt32 (refundOf paid cu) .invalidCallTarget 0 faultKindUnsupported
  have hle := htk.1
  rw [e1, Array.toList_push] at hle
  obtain ⟨_, _, L, _⟩ := compiled_faultStub h (f := f) (Array.mem_toList_iff.mp (hle.subset (by simp)))
  rw [e3] at L
  generalize (s.allocFaultStub st.vm.pc.toUInt32 (refundOf paid cu) .invalidCallTarget 0 faultKindUnsupported).2 = tid at ext T L
  obtain ⟨hb, hat, HL, hI⟩ := hL
  obtain ⟨mu, r1, r2⟩ := X64Native.jump_host (a := arch) (fast := false) (F := 0) (offs := (compileX64CodeBuf ir plan).2)
    (tid := (mkFixedTargets ir.numSlots).pcTable) (wf_compiled h) h.bytes hw ⟨L.lt, L.valid.1, L.inside⟩ ext
    ⟨hb, hat, ⟨HL, hI⟩, fun hq => (by cases hq)⟩
  obtain ⟨HL', hI'⟩ := r2.inv.mem
  have e : vm'.cu.toInt = st.vm.cu.toInt - 1 := by
    rw [hvm.2.2]
    exact Arm64SliceSim.cu_pred_toInt hcu
  obtain ⟨mt, k, q1, q2⟩ := X64MemBetween.trap_haltRel h hwf hroom himg ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, fun _ _ h => h, .refl _⟩ T hr (by decide) (Nat.le_of_lt hpc) hvm.1 hvm.2.1 hvm.2.2
    (by rw [e]; exact hv) r2.rel r2.at_ hI'
  rw [e] at q2
  exact ⟨mt, _, r1.trans q1, q2⟩

end Compiled

#trjitt_verify_axioms stepOpView_side
#trjitt_verify_axioms call_run
#trjitt_verify_axioms call_mem_run
#trjitt_verify_axioms exit_run
#trjitt_verify_axioms syscall_run
#trjitt_verify_axioms trap_run

end Trjitt.Backend.X64ReturnSites
