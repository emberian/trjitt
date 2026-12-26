import Trjitt.Backend.CallxLive
import Trjitt.Backend.X64SingletonExit
import Trjitt.Backend.X64BlockEntry
import Trjitt.Backend.X64OocPlace
import Trjitt.Backend.X64EntryLive
import Trjitt.Backend.X64OpEmitArms
import Trjitt.Backend.X64ColdMidCalls
import Trjitt.Backend.X64FrontImage
import Trjitt.Backend.X64ColdMidCompiled
import Trjitt.Backend.X64MemCallSim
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

/-! ## 1. Only a syscall touches the return data -/

/-- What a syscall may change beside registers and memory. -/
abbrev sideOf (st : PackedIrState) : HostSide := .of st.vm

/-- In compiled code and in the program's text (`c`) alike. -/
theorem stepOpView_sideAt (p : PackedIrProg) (sys : SyscallHandler) (op : IrOpView) {st st' : PackedIrState} {c : Bool}
    (hns : ∀ h, op ≠ .callSyscall h) :
    (stepOpView p sys op st c = .cont st' → sideOf st' = sideOf st) ∧
    (∀ e sv, stepOpView p sys op st c = .contSpan e st' sv → sideOf st' = sideOf st) := by
  have hmc : ∀ {cost : Nat} {oocPc : Nat → Nat} {nextSt : PackedIrState}, sideOf nextSt = sideOf st →
      (stepMacroCond st cost oocPc nextSt = .cont st' → sideOf st' = sideOf st) ∧
      (∀ e sv, stepMacroCond st cost oocPc nextSt = .contSpan e st' sv → sideOf st' = sideOf st) := by
    intro cost oocPc nextSt hn
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; exact hn
      cases h
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h; exact hn
  have hmf : ∀ {slotIdx : Nat} {code : ExitCode} {faultVm : VmState} {memAt : Nat → GuestMem},
      (stepMacroFaultAt st slotIdx code faultVm memAt = .cont st' → sideOf st' = sideOf st) ∧
      (∀ e sv, stepMacroFaultAt st slotIdx code faultVm memAt = .contSpan e st' sv → sideOf st' = sideOf st) := by
    intro _ _ _ _
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
    · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
  have hh : ∀ {c : ExitCode} {vm : VmState}, ((PackedStepOutcome.halt c vm) = .cont st' → sideOf st' = sideOf st) ∧
      (∀ e sv, (PackedStepOutcome.halt c vm) = .contSpan e st' sv → sideOf st' = sideOf st) :=
    fun {_ _} => ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  have hc : ∀ {s : PackedIrState}, sideOf s = sideOf st →
      ((PackedStepOutcome.cont s) = .cont st' → sideOf st' = sideOf st) ∧
      (∀ e sv, (PackedStepOutcome.cont s) = .contSpan e st' sv → sideOf st' = sideOf st) :=
    fun {_} hs => ⟨fun h => (by injection h with h; subst h; exact hs), fun _ _ h => (by cases h)⟩
  cases op with
  | empty => exact hh
  | callSyscall h => exact absurd rfl (hns h)
  | callImm _ | callReg _ | exit =>
    simp only [stepOpView]
    repeat' split
    all_goals first | exact hh | exact hc rfl
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
  | ldx _ _ _ _ | fastFrameLoad _ _ _ | fastWinLoad _ _ _ _ _ _
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView]; split
    · exact hh
    · exact hc rfl
  | endian _ _ | lddw _ _ | frameBump _
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView]; exact hc rfl
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView]
    exact hc (by unfold PackedIrState.setWin; split <;> rfl)
  | nop _ => simp only [stepOpView, stepMacroFixed]; exact hmc rfl
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    simp only [stepOpView]
    split; · exact hh
    split; · exact hh
    exact ⟨fun h => (by cases h), fun _ _ h => (by injection h with _ h _; subst h; rfl)⟩
  | macroOp kind _ _ _ _ _ _ _ arg0 _ =>
    simp only [stepOpView]
    cases kind with
    | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 =>
      simp only [stepMacroOp, stepMacroFixed]; exact hmc rfl
    | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 | u128Add | u128Sub =>
      simp only [stepMacroOp]; exact hmc rfl
    | constUdiv64 =>
      simp only [stepMacroOp, stepMacroFixed]
      by_cases hz : ((arg0 >>> 1 &&& 1) == 1) = true
      · simp only [hz, ↓reduceIte]; split
        · exact hh
        · exact hmc rfl
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]; split
        · exact hh
        · exact hmc rfl
    | constUdiv32 =>
      simp only [stepMacroOp, stepMacroFixed]; split
      · exact hh
      · exact hmc rfl
    | pubkeyEqBranch =>
      simp only [stepMacroOp]; split
      · split
        · exact hmc rfl
        · exact hh
      · split
        · split
          · exact hmc rfl
          all_goals exact hmf
        · exact hh
    | winLoadPair64 =>
      simp only [stepMacroOp]
      split; · exact hh
      split; · exact hh
      split; · exact hmf
      exact ⟨fun h => (by cases h), fun _ _ h => (by injection h with _ h _; subst h; rfl)⟩
    | winStorePair64 =>
      have hcw : ∀ (ra rb : UInt8) (npc : Nat) (st' : PackedIrState) (e : Nat) (sv : Nat → VmState),
          (stepWinStorePairCold p st ra rb npc = .cont st' → sideOf st' = sideOf st) ∧
          (stepWinStorePairCold p st ra rb npc = .contSpan e st' sv → sideOf st' = sideOf st) := by
        intro ra rb npc _ _ _; unfold stepWinStorePairCold
        cases p.getSlot (st.vm.pc + 1) with
        | fastWinStoreReg _ w _ _ _ _ =>
          cases w with
          | b8 =>
            dsimp only
            split; · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
            split; · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
            split; · exact ⟨fun h => (by dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)),
                             fun h => (by dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h))⟩
            exact ⟨fun h => (by cases h), fun h => (by injection h with _ h _; subst h; rfl)⟩
          | _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
        | _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      simp only [stepMacroOp]; split
      · split
        · split; · exact hh
          exact ⟨fun h => (by cases h), fun _ _ h => (by injection h with _ h _; subst h; rfl)⟩
        · exact ⟨(hcw _ _ _ _ 0 fun _ => st.vm).1, fun e sv => (hcw _ _ _ _ e sv).2⟩
      · exact ⟨(hcw _ _ _ _ 0 fun _ => st.vm).1, fun e sv => (hcw _ _ _ _ e sv).2⟩

theorem stepOpView_side (p : PackedIrProg) (sys : SyscallHandler) (op : IrOpView) {st st' : PackedIrState}
    (hns : ∀ h, op ≠ .callSyscall h) :
    (stepOpView p sys op st false = .cont st' → sideOf st' = sideOf st) ∧
    (∀ e sv, stepOpView p sys op st false = .contSpan e st' sv → sideOf st' = sideOf st) := stepOpView_sideAt p sys op hns

/-! ## 2. Return addresses -/

/-- `e` is the emitter behind the last slot of block `i`, which can hand on to the block's end. -/
structure Behind (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (e : EmitState) : Prop where
  lt   : i < (drvInp plan).headers.size
  walk : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) e
  tail : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i e
  ends : blockEndsUnconditional ir ((drvInp plan).block i) = false

/-- The final offset of the emitter's cursor. -/
abbrev offAt (ir : PackedIrProg) (plan : MachPlan) (e : EmitState) : Nat :=
  x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 e.cb.bytes.size

/-- **The code behind `e` goes on at the door of slot `pc`**, where some block ends: `e` is behind a block, or behind the last slot of the copy
    an underfunded guest runs. -/
inductive ReturnsTo (ir : PackedIrProg) (plan : MachPlan) (pc : Nat) (e : EmitState) : Prop
  | hot (i : Nat) (B : Behind ir plan i e) (hpc : pc = ((drvInp plan).block i).endPc.toNat)
  | copy (i j : Nat) (hi : i < plan.blocks.size) (hj : j < plan.coldOocDescs.size)
      (walk : Walk (fixedIds ir (drvInp plan)) (X64Native.copyS0 ir plan j) e)
      (tail : X64Native.copyS1 ir plan j = e.withCb fun b => emitJmpFixup b (resolveJumpTarget e.targets pc))
      (hpc : pc = plan.blocks[i]!.endPc.toNat)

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
  | copy i j hi hj w t => exact (X64Native.placed_ooc h hs hj).inside _ w (by rw [t]; infer_instance)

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
  have h3 := (oocW ir (drvInp p) 0 (drvInp p).info.coldOocDescs.size).tasks
  rw [Nat.zero_add] at h3
  exact ((deoptW ir (drvInp p)).tasks.trans h3).trans (walk_midPhase 0 ir (drvInp p) _).tasks

theorem hot_tasks_mid (ir : PackedIrProg) (p : MachPlan) {i : Nat} (hi : i < (drvInp p).headers.size) :
    TasksLe (hot ir (drvInp p) (i + 1)).1 (sMid ir (drvInp p)).1 :=
  (hot_tasks_hot ir p hi).trans (hot_end_tasks_mid ir p)

theorem mid_tasks_shared (ir : PackedIrProg) (inp : X64Stream.Input) :
    TasksLe (sMid ir inp).1 (sShared ir inp) := by
  have h1 := (walk_sharedStubs 0 (sMid ir inp).1).tasks
  have h2 := (walkM_label (B := fixedIds ir inp) (sStubs ir inp) (drvTargets ir inp).directDepthFault).tasks
  have h3 : Walk 0 ((sStubs ir inp).markTargetHere (drvTargets ir inp).directDepthFault) (sShared ir inp) := by
    rw [shared_eq]; infer_instance
  exact (h1.trans h2).trans h3.tasks

/-! ## 3. Calls, exits and syscalls -/

variable {arch : X64Arch} {a : X64Abi} {vmE : VmState} {sys : SyscallHandler} {st : PackedIrState}
  {ms : X64Arch.MachineState} {s : EmitState} {b0 b1 : Bool}

/-- The joint state of a compiled program with its own return addresses. -/
abbrev LiveIn (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (vmE : VmState) (off : Nat)
    (st : PackedIrState) (n : Nat) (s : State) : Prop :=
  Live arch.profile a (compileX64 ir plan).code ir.version ir.cfg vmE
    (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase) off st n s

/-- **Behind a return**: behind the caller's block or its copy, or, for a call out of the middle of a block, behind the stepper's pop tail with
    the return slot in the frame. -/
def CameBack (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (vmE : VmState) (st : PackedIrState) (t : State) : Prop :=
  (∃ e, ReturnsTo ir plan st.vm.pc e ∧ LiveIn arch a ir plan vmE (offAt ir plan e) st 0 t) ∨
  (CallxLive ir plan ∧ LiveIn arch a ir plan vmE (midPop ir plan + (popTail .mid).flatten.length) st 0 t ∧
    load64 t.proc.mm.mem (Addr.add (t.cpu.gpr.get rsp) 16) = BitVec.ofNat 64 st.vm.pc)

theorem cameBack_of {kR : Nat} {t : State} (h : Back a (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase) st.vm.pc kR t)
    (hL : LiveIn arch a ir plan vmE kR st 0 t) : CameBack arch a ir plan vmE st t := by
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
    rw [dif_pos (by rw [hsz]; exact htn), ← getElem!_pos _ _ (by rw [hsz]; exact htn)]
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
    {cu bmax : Nat} (hlast : cu + 1 = bmax)
    (hop : ir.getSlot st.vm.pc = .callImm t)
    (hok : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = false)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hT : s.targets = drvTargets ir (drvInp plan)) (hw : CodeBufFixupsWf s.cb)
    (ext : X64Ext (slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s).cb (compileX64CodeBuf ir plan).1)
    (htk : TasksLe (slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s) (sMid ir (drvInp plan)).1)
    (hret : RetAt ir plan a.codeBase (st.vm.pc + 1)
      (a.codeBase.add (offAt ir plan (slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s))))
    (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st 1 ms.1) :
    (stepPackedIr ir sys st = .halt .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } ∧
      ExecReach arch.profile ms.1 (HaltRel a .callDepthExceeded { st.vm with cu := st.vm.cu - 1 })) ∨
    (stepPackedIr ir sys st = .cont (PackedIrState.clearWins (calledVm ir st t.toNat)) ∧
      ExecReach arch.profile ms.1
        (LiveIn arch a ir plan vmE (finalAt ir plan t.toNat) { vm := calledVm ir st t.toNat } 0)) := by
  have hn : ir.numSlots < 2 ^ 32 := hir.numSlots_lt
  have htn : t.toNat < ir.numSlots := by
    have := (Bool.or_eq_false_iff.mp hok).1; simpa using this
  have hrf : bmax - min bmax (cu + 1) = 0 := by omega
  have hne : (ir.getSlot t.toNat == .empty) = false := (Bool.or_eq_false_iff.mp hok).2
  obtain ⟨D1, D2⟩ := compiled_depthPad h
  have hepi : land ir plan (ir.numSlots + 0).toUInt32 < (compileX64 ir plan).code.size := by
    rw [land_fixed h (by decide)]; exact (compiled_epilogue h).inside
  obtain ⟨hpr, idx, hidx, hsp, hpid⟩ := directProFor_valid h hs hpc hop htn hne hblk
  rw [← hT] at hpr hpid
  have eS : slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s =
      s.withCb fun b => emitCallFixup (emitMov32ri b rcx st.vm.pc.toUInt32) (s.targets.directProFor t.toNat) := by
    unfold slotOut; rw [hop]; unfold emitX64Op
    simp only [hok, hrf, hpr, Bool.or_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.bind_none]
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
    (by rw [hir.noGaps]; exact hir.frameSize_lt) (by decide) hcu hpc hcold hop
    (toUInt32_toNat_of_lt (by omega)).symm hok hL I hproI D1 hpidIn D2 hepi
    ⟨eR, RR, hre⟩ ⟨offAt ir plan eR, hre, RR.inside h hs, trivial, fun hx => (by cases hx), direct_site hop⟩ (epilogueAt_compiled h)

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

/-- **A direct call at the end of its block**, with optional memory-wrapper specialization
    (`memStart = some start` in hot blocks, `none` in cold OOC copies). -/
theorem call_mem_run {t : UInt32} {vm0 : VmState} {memStart : Option Nat}
    (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan))
    (hpro0 : ∀ i, i < (drvInp plan).headers.size → proIdAt ir (drvInp plan) i ≠ none → clearAt ir (drvInp plan) i = 0)
    (hblk : ∃ i, i < plan.blocks.size ∧ plan.blocks[i]!.startPc.toNat = t.toNat)
    (hcfg : plan.cfg = ir.cfg) (hir : TargetIrWf ir)
    (hwf : AbiWf a) (hroom : StackRoom a ir.cfg) (himg : (compileX64 ir plan).code.size ≤ a.codeLen)
    (hFS : ir.version.manualStackFrameBump = false → FrameSafe ir)
    (hsysWf : TargetSyscallWf sys)
    (hmem : a.answers = true → AnswersMem sys ir.cfg)
    (hregs0 : RegsWf vm0) (hfr0 : vm0.frames = #[])
    (hcov : ir.version.manualStackFrameBump = false →
      StackCovers ir.version ir.cfg FrameGuest.stackBase.toNat vm0.mem.stack.data.size (vm0.getReg 10) ∧
      vm0.mem.stack.writable = true ∧ vm0.mem.stack.data.size < 2 ^ 32)
    (hreach : PackedReach ir sys { vm := vm0 } st)
    (hstk : st.vm.mem.stack.data.size = vm0.mem.stack.data.size ∧
            st.vm.mem.stack.writable = vm0.mem.stack.writable)
    (hFpos : ir.version.manualStackFrameBump = false → FramePos ir.cfg.stackFrameSize st)
    (hvals : ∀ start, memStart = some start → X64MemCall.ValsHold ir start st.vm.pc st.vm)
    {cu bmax : Nat} (hlast : cu + 1 = bmax)
    (hop : ir.getSlot st.vm.pc = .callImm t)
    (hok : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = false)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hT : s.targets = drvTargets ir (drvInp plan)) (hw : CodeBufFixupsWf s.cb)
    (ext : X64Ext (slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s memStart).cb (compileX64CodeBuf ir plan).1)
    (htk : TasksLe (slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s memStart) (sMid ir (drvInp plan)).1)
    (htkHot : ∀ start, memStart = some start →
      TasksLe (slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s memStart) (sHot ir (drvInp plan)))
    (hret : RetAt ir plan a.codeBase (st.vm.pc + 1)
      (a.codeBase.add (offAt ir plan (slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s memStart))))
    (hin : offAt ir plan (slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s memStart) <
      (compileX64 ir plan).code.size)
    (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st 1 ms.1) :
    ExecReach arch.profile ms.1 fun s' =>
      (stepPackedIr ir sys st = .halt .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } ∧
        HaltRel a .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } s') ∨
      (stepPackedIr ir sys st = .cont (PackedIrState.clearWins (calledVm ir st t.toNat)) ∧
        LiveIn arch a ir plan vmE (finalAt ir plan t.toNat) { vm := calledVm ir st t.toNat } 0 s') ∨
      (∃ steps vm', 1 ≤ steps ∧ GPath ir sys steps st (PackedIrState.clearWins vm') ∧
        vm'.pc = st.vm.pc + 1 ∧ vm'.frames = st.vm.frames ∧ HostSide.of vm' = HostSide.of st.vm ∧
        vm'.mem.stack.data.size = st.vm.mem.stack.data.size ∧
        vm'.mem.stack.writable = st.vm.mem.stack.writable ∧
        LiveIn arch a ir plan vmE
          (offAt ir plan (slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s memStart))
          { vm := vm' } 0 s') := by
  have hn : ir.numSlots < 2 ^ 32 := hir.numSlots_lt
  have htn : t.toNat < ir.numSlots := by
    have := (Bool.or_eq_false_iff.mp hok).1; simpa using this
  have hrf : bmax - min bmax (cu + 1) = 0 := by omega
  have hne : (ir.getSlot t.toNat == .empty) = false := (Bool.or_eq_false_iff.mp hok).2
  obtain ⟨hpr, idx, hidx, hsp, hpid⟩ := directProFor_valid h hs hpc hop htn hne hblk
  cases memStart with
  | none =>
    rcases call_run h hs hpro0 hblk hcfg hir hwf hroom himg hlast hop hok hcu hpc hcold hT hw ext htk hret hL with
      ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact g2.mono fun _ h => .inl ⟨g1, h⟩
    · exact g2.mono fun _ h => .inr (.inl ⟨g1, h⟩)
  | some start =>
    cases hca : X64MemCall.callAt ir start st.vm.pc with
    | none =>
      have eEq : slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s (some start) =
          slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s none := by
        unfold slotOut; rw [hop]; unfold emitX64Op
        rw [hT]
        simp only [hok, hrf, hpr, Bool.or_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          Option.bind_some, Option.bind_none, hca]
      rw [eEq] at ext htk hret
      rcases call_run h hs hpro0 hblk hcfg hir hwf hroom himg hlast hop hok hcu hpc hcold hT hw ext htk hret hL with
        ⟨g1, g2⟩ | ⟨g1, g2⟩
      · exact g2.mono fun _ h => .inl ⟨g1, h⟩
      · exact g2.mono fun _ h => .inr (.inl ⟨g1, h⟩)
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
      have eS : slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s (some start) =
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
      have ev : sharedNext (.mem k deepest) tid u = (u.markTargetHere tid).withCb fun b =>
          X64MemCall.emit b k deepest u.targets.frameBias u.targets.winExtLoad u.targets.winExtStore
            (u.targets.directProFor k.callee.toNat) := by
        unfold sharedNext; dsimp only; rw [markTargetHere_targets]
      rw [ev, X64LayoutProofs.withCb_cb, markTargetHere_cb, U.targets] at hL_u
      obtain ⟨D1, D2⟩ := compiled_depthPad h
      have hepi : land ir plan (ir.numSlots + 0).toUInt32 < (compileX64 ir plan).code.size := by
        rw [land_fixed h (by decide)]; exact (compiled_epilogue h).inside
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
      have eOff : offAt ir plan (slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s (some start)) =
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
        have R := X64WinProbeSite.resolver_ok h arch.profile (env := oracleEnv a) himg hfl
        exact ⟨R.ins, R.code⟩
      have hresS : k.len.toNat = 0 → k.kind ≠ .cmp →
          land ir plan (ir.numSlots + 11).toUInt32 < (compileX64 ir plan).code.size ∧
          X64StoreFault.ResolvesAt arch.profile ir.version (oracleEnv a) (compileX64 ir plan).code
            (land ir plan (ir.numSlots + 11).toUInt32) true := fun hl0 hnc => by
        have ha : asks true (.mem k deepest) = true := by
          simp only [asks, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
          exact ⟨UInt32.toNat_inj.mp hl0, hnc⟩
        have hfl := resolver_flag ir (drvInp plan) (Nat.le_refl _) hkHot ha
        have R := X64WinProbeSite.resolver_ok h arch.profile (env := oracleEnv a) himg hfl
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
        (fault := (ir.numSlots + 15).toUInt32) (epi := (ir.numSlots + 0).toUInt32)
        hwf hroom himg rfl rfl (Nat.le_trans (x64FrameBias_bound ir plan.cfg) (by decide))
        hFS hsysWf hmem hregs0 hfr0 hcov hreach hstk hFpos (hvals start rfl) hca hdeep
        hcu hpc hcold (toUInt32_toNat_of_lt (by omega)).symm hL
        hSiteI hstubIn hmemI hresL hresS hproI D1 hpidIn D2 hepi hkR hret' hth'
        (epilogueAt_compiled h)
      refine hLive.mono fun s' hs' => ?_
      rcases hs' with h1 | ⟨h1, h2⟩ | ⟨steps, vm', h1, h2, h3, h4, h5, h6, h7, h8⟩
      · exact .inl h1
      · rw [hcallee] at h1 h2; rw [hfall] at h2
        exact .inr (.inl ⟨h1, h2⟩)
      · rw [← eOff] at h8
        exact .inr (.inr ⟨steps, vm', h1, h2, h3, h4, h5, h6, h7, h8⟩)

theorem epi_inside (h : DriverFits ir plan) :
    land ir plan (ir.numSlots + 0).toUInt32 < (compileX64 ir plan).code.size := by
  rw [land_fixed h (by decide)]; exact (compiled_epilogue h).inside

/-- The ids a chain of items aims at, checked one by one. -/
theorem fixed_target (h : DriverFits ir plan) {k : Nat} (hk : k ≤ 18) :
    (ir.numSlots + k).toUInt32.toNat < (compileX64CodeBuf ir plan).2.size ∧
      (compileX64CodeBuf ir plan).2[(ir.numSlots + k).toUInt32.toNat]!.toNat ≤ (compileX64CodeBuf ir plan).1.bytes.size :=
  ⟨(fixedId_lt h hk).2, (compiled_valid h _ (fixedId_lt h hk).2).1⟩

/-- **`exit`**, at any depth: back to the C caller from the outermost frame, behind the call
    otherwise. A program without internal calls has no frames. -/
theorem exit_run (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) (hcfg : plan.cfg = ir.cfg) (hir : TargetIrWf ir)
    (hwf : AbiWf a) (hroom : StackRoom a ir.cfg) (himg : (compileX64 ir plan).code.size ≤ a.codeLen)
    {cu bmax : Nat} (hlt : cu + 1 ≤ bmax) (hb : bmax < 2 ^ 31) (hop : ir.getSlot st.vm.pc = .exit)
    (hleaf : plan.hasInternalCalls = false → st.vm.frames = #[])
    (hexit : FrameSaves.AtExit ir (FrameSaves.codeAt (FrameSaves.frameSaves ir)) st)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hT : s.targets = drvTargets ir (drvInp plan)) (hw : CodeBufFixupsWf s.cb)
    (ext : X64Ext (slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s).cb (compileX64CodeBuf ir plan).1)
    (htk : TasksLe (slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s) (sMid ir (drvInp plan)).1)
    (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st (bmax - cu) ms.1) :
    (stepPackedIr ir sys st = .halt .ok { st.vm with cu := st.vm.cu - 1 } ∧
      ExecReach arch.profile ms.1 (fun t => HaltRel a .ok { st.vm with cu := st.vm.cu - 1 } t ∧ X64ProgramMem.HostReads a st.vm.mem t)) ∨
    (st.vm.frames.size > 0 ∧
      stepPackedIr ir sys st = .cont (PackedIrState.clearWins (returnedVm st st.vm.frames.back!)) ∧
      ExecReach arch.profile ms.1 (CameBack arch a ir plan vmE { vm := returnedVm st st.vm.frames.back! })) := by
  have hn : ir.numSlots < 2 ^ 32 := hir.numSlots_lt
  have hpc32 : st.vm.pc = st.vm.pc.toUInt32.toNat := (toUInt32_toNat_of_lt (by omega)).symm
  have hrf : refundOf bmax cu = bmax - (cu + 1) := by unfold refundOf; omega
  rw [show bmax - cu = refundOf bmax cu + 1 by omega] at hL
  cases hcalls : plan.hasInternalCalls with
  | false =>
    have hf := hleaf hcalls
    refine .inl ⟨by rw [Arm64SliceSim.stepPackedIr_hot hcu hpc hcold hop]; simp only [stepOpView, hf]; rfl, ?_⟩
    have E : Emits s.cb (slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s).cb
        (exitTopItems st.vm.pc.toUInt32 (refundOf bmax cu) (ir.numSlots + 0).toUInt32) := by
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
        have e' : t = (ir.numSlots + 0).toUInt32 := by
          unfold exitTopItems optIns at ht
          split at ht <;>
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
              false_or, Item.rel.injEq] at ht <;> exact ht.2
        rw [e']; exact fixed_target h (by decide))
    obtain ⟨p, p1, p2, x⟩ := Between.exitSite hwf hroom himg (hL.between hwf)
    have z : RunIn arch.profile a (compileX64 ir plan).code 0 ms.1 := ⟨hwf, x.env, by omega⟩
    refine ExecReach.mono (exitTail_haltRel (F := []) hwf z x (Nat.zero_le _) (by omega) hpc32
      (CS.start (lo := 0) (c := false) z hL.2.1.1 (fun _ h => nomatch h)) (fun _ => rfl) rfl rfl I (epi_inside h)
      (epilogueAt_compiled h)) fun t ht => ⟨ht.1, hL.reads hwf ht.2⟩
  | true =>
    have E := exit_emits (ir := ir) (plan := hotPlan (drvInp plan)) (st := s) (pc := st.vm.pc) (bmax := bmax)
      (cuB := cu) (w0 := b0) (w1 := b1) (slow := false) (redirect := none) hcalls
    have hsize : (if ir.cfg.enableStackFrameGaps then 2 * ir.cfg.stackFrameSize else ir.cfg.stackFrameSize) < 2 ^ 31 := by
      rw [hir.noGaps]; exact hir.frameSize_lt
    have eC : s.targets.frameCodes = FrameSaves.frameSaves ir := by rw [hT]; rfl
    have eK : (hotPlan (drvInp plan)).cfg = ir.cfg := hcfg
    rw [← hop, eC, eK] at E
    have eS : FrameSaves.outer (FrameSaves.codeAt (FrameSaves.frameSaves ir) st.vm.pc) = true →
        TasksLe (s.allocExitStub st.vm.pc.toUInt32 (refundOf bmax cu)).1
          (slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s) := fun hout => by
      have e1 : (hotPlan (drvInp plan)).hasInternalCalls = true := hcalls
      unfold slotOut
      rw [hop]
      unfold emitX64Op
      dsimp only
      rw [e1, eC, hout]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact (inferInstance : Walk 0 _ (EmitState.withCb _ _)).tasks
    have hX := fun hout => exitAt_of_alloc h s st.vm.pc.toUInt32 (refundOf bmax cu) (by omega)
      (((eS hout).trans htk).trans (mid_tasks_shared ir (drvInp plan)))
    have hid : FrameSaves.outer (FrameSaves.codeAt (FrameSaves.frameSaves ir) st.vm.pc) = true →
        (s.allocExitStub st.vm.pc.toUInt32 (refundOf bmax cu)).2.toNat < (compileX64CodeBuf ir plan).2.size ∧
        (compileX64CodeBuf ir plan).2[(s.allocExitStub st.vm.pc.toUInt32 (refundOf bmax cu)).2.toNat]!.toNat ≤
          (compileX64CodeBuf ir plan).1.bytes.size := fun hout => by
      have key : ∃ e, e ∈ (s.allocExitStub st.vm.pc.toUInt32 (refundOf bmax cu)).1.exitStubs ∧
          e.targetId = (s.allocExitStub st.vm.pc.toUInt32 (refundOf bmax cu)).2 := by
        rcases s with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
        exact ⟨_, Array.mem_push_self, rfl⟩
      obtain ⟨e, h1, h2⟩ := key
      obtain ⟨_, _, L, _⟩ := compiled_exitStub h (Array.mem_toList_iff.mp
        ((((eS hout).trans htk).trans (mid_tasks_shared ir (drvInp plan))).exits.subset (Array.mem_toList_iff.mpr h1)))
      rw [← h2]; exact ⟨L.lt, L.valid.1⟩
    generalize (s.allocExitStub st.vm.pc.toUInt32 (refundOf bmax cu)).2 = tid at E hX hid
    have I := E.link (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable hw ext
      (wf_compiled h) (fun opc t ht => by
        obtain ⟨hout, e'⟩ := exitItems_rel ht
        rw [e']; exact hid hout)
    rcases exit_live (sys := sys) hwf hroom himg (by omega) hsize (retSites h hs a)
      (fun hout => Nat.pos_of_ne_zero fun h0 => by rw [hexit.last h0] at hout; cases hout) (leftAlone hexit)
      hcu hpc hcold hop hpc32 hL I (fun hout => (hX hout).1) (fun hout => (hX hout).2)
      (epi_inside h) (epilogueAt_compiled h) with ⟨-, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact .inl ⟨h1, h2⟩
    · refine .inr ⟨h0, h1, h2.mono ?_⟩
      rintro t ⟨kR, r1, hL'⟩
      exact cameBack_of r1 hL'

/-- **A syscall at the end of its block.** The host is behind the block, in the placement the callback left
    guest memory in, or back in the C caller. -/
theorem syscall_run (h : DriverFits ir plan) (hcfg : plan.cfg = ir.cfg) (hir : TargetIrWf ir)
    (hsc : plan.hasSyscalls = true) {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}
    (hwf : AbiWf a) (hroom : StackRoom a ir.cfg) (himg : (compileX64 ir plan).code.size ≤ a.codeLen)
    {hash : UInt32} {cu bmax : Nat} (hlast : cu + 1 = bmax) (hop : ir.getSlot st.vm.pc = .callSyscall hash)
    (hkeeps : SyscallKeeps sys) (hmem : a.answers = true → AnswersMem sys ir.cfg)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hT : s.targets = drvTargets ir (drvInp plan)) (hw : CodeBufFixupsWf s.cb)
    (ext : X64Ext (slotOut ir (hotPlan (drvInp plan)) bmax false false st.vm.pc cu s).cb (compileX64CodeBuf ir plan).1)
    (hin : offAt ir plan (slotOut ir (hotPlan (drvInp plan)) bmax false false st.vm.pc cu s) <
      (compileX64 ir plan).code.size)
    (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st 1 ms.1) :
    stepPackedIr ir sys st = (match sys hash (syscallVm st) with
      | .cont vm' => .cont (PackedIrState.clearWins vm')
      | .halt ec vm' => .halt ec { vm' with pc := st.vm.pc }) ∧
    arch.OReachSide H ms.1 (.of st.vm) (fun t g => match sys hash (syscallVm st) with
      | .cont vm' => g = .of vm' ∧ ∃ HL', AbiWf (movedAbi a HL') ∧
          LiveIn arch (movedAbi a HL') ir plan vm'
            (offAt ir plan (slotOut ir (hotPlan (drvInp plan)) bmax false false st.vm.pc cu s)) { vm := vm' } 0 t
      | .halt ec vm' => ec ≠ .ok ∧ HaltRel a ec { vm' with pc := st.vm.pc } t) := by
  have hn : ir.numSlots < 2 ^ 32 := hir.numSlots_lt
  have hrf : refundOf bmax cu = 0 := by unfold refundOf; omega
  have E := callSyscall_emits (ir := ir) (plan := hotPlan (drvInp plan)) (st := s) (pc := st.vm.pc) (bmax := bmax)
    (cuB := cu) (w0 := false) (w1 := false) (slow := false) (redirect := none) (hash := hash)
  rw [← hop, hrf, hT] at E
  replace E : Emits s.cb (slotOut ir (hotPlan (drvInp plan)) bmax false false st.vm.pc cu s).cb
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
    (toUInt32_toNat_of_lt (by omega)).symm hkeeps hir.noGaps hmem hL I
    (compiled_frontAt h hsc hcfg hir.noGaps arch himg) (by rw [← eO]; exact hin)
    (show land ir plan _ < _ by rw [land_fixed h (by decide)]; exact (compiled_refresh h).inside) (epi_inside h) hR (epilogueAt_compiled h)
  refine ⟨key.1, key.2.mono fun t g hd => ?_⟩
  revert hd
  cases sys hash (syscallVm st) with
  | halt ec vm' => exact fun hd => hd
  | cont vm' =>
    rintro ⟨d1, HL', -, d3, d4⟩
    exact ⟨d1, HL', d3, by rw [offAt, eO]; exact d4⟩

/-- **A slot that is one jump to its trap stub**: an empty slot, or a direct call to no slot. -/
theorem trap_run (h : DriverFits ir plan) (hn : ir.numSlots < 2 ^ 32) (hwf : AbiWf a) (hroom : StackRoom a ir.cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) {vm' : VmState} {cu bmax : Nat} (hlt : cu + 1 ≤ bmax)
    (hb : bmax < 2 ^ 31)
    (hout : slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s =
      (s.allocFaultStub st.vm.pc.toUInt32 (refundOf bmax cu) .invalidCallTarget 0 faultKindUnsupported).1.withCb fun b =>
        emitJmpFixup b (s.allocFaultStub st.vm.pc.toUInt32 (refundOf bmax cu) .invalidCallTarget 0 faultKindUnsupported).2)
    (hvm : vm'.regs = st.vm.regs ∧ vm'.pc = st.vm.pc ∧ vm'.cu = st.vm.cu - 1) (hpc : st.vm.pc < ir.numSlots)
    (hw : CodeBufFixupsWf s.cb)
    (ext : X64Ext (slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s).cb (compileX64CodeBuf ir plan).1)
    (htk : TasksLe (slotOut ir (hotPlan (drvInp plan)) bmax b0 b1 st.vm.pc cu s) (sExit ir (drvInp plan)))
    (hL : LiveIn arch a ir plan vmE (offAt ir plan s) st (bmax - cu) ms.1) :
    ExecReach arch.profile ms.1 (HaltRel a .invalidCallTarget vm') := by
  have hrf : refundOf bmax cu = bmax - (cu + 1) := by unfold refundOf; omega
  rw [show bmax - cu = refundOf bmax cu + 1 by omega] at hL
  rw [hout] at ext htk
  replace htk : TasksLe (s.allocFaultStub st.vm.pc.toUInt32 (refundOf bmax cu) .invalidCallTarget 0 faultKindUnsupported).1
      (sExit ir (drvInp plan)) := by
    refine TasksLe.trans ?_ htk
    exact Walk.tasks 0
  obtain ⟨hi, idx, lo, aux, T⟩ := trapAt_of_alloc h s st.vm.pc.toUInt32 (refundOf bmax cu) .invalidCallTarget 0
    faultKindUnsupported (by omega) htk
  rw [X64LayoutProofs.withCb_cb, X64DriverWalk.allocFaultStub_cb] at ext
  have hid : (s.allocFaultStub st.vm.pc.toUInt32 (refundOf bmax cu) .invalidCallTarget 0 faultKindUnsupported).2.toNat <
      (compileX64CodeBuf ir plan).2.size ∧ (compileX64CodeBuf ir plan).2[(s.allocFaultStub st.vm.pc.toUInt32
        (refundOf bmax cu) .invalidCallTarget 0 faultKindUnsupported).2.toNat]!.toNat ≤
          (compileX64CodeBuf ir plan).1.bytes.size := by
    obtain ⟨f, d, e1, e2, e3, -⟩ := alloc_lists s st.vm.pc.toUInt32 (refundOf bmax cu) .invalidCallTarget 0 faultKindUnsupported
    have hle := htk.1
    rw [e1, Array.toList_push] at hle
    obtain ⟨_, _, L, _⟩ := compiled_faultStub h (f := f) (Array.mem_toList_iff.mp (hle.subset (by simp)))
    rw [← e3]; exact ⟨L.lt, L.valid.1⟩
  generalize (s.allocFaultStub st.vm.pc.toUInt32 (refundOf bmax cu) .invalidCallTarget 0 faultKindUnsupported).2 = tid
    at ext T hid
  have E : Emits s.cb (emitJmpFixup s.cb tid) [.rel [0xE9#8] tid] := by apply Emits.via; eitems
  have I := E.link (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable hw ext
    (wf_compiled h) (fun opc t ht => by
      have e' : t = tid := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Item.rel.injEq] at ht; exact ht.2
      rw [e']; exact hid)
  have hB := hL.between hwf
  obtain ⟨p, hp1, hp2, x⟩ := hB.exitSite hwf hroom himg
  have z : RunIn arch.profile a (compileX64 ir plan).code 0 ms.1 := ⟨hwf, x.env, by omega⟩
  have h0 := CS.start (lo := 0) (c := false) (F := []) z hB.rip (fun _ hf => nomatch hf)
  have h3 := (compiled_faultShared h).inside
  refine ExecReach.step (h0.jmp z _ T.inside I.1) fun s1 h1 => ?_
  exact faultStub_haltRel (idx := idx) (aux := aux) hwf (h1.wrote.perm hB.codeR)
    (exitSite_congr (exitSite_of_run hwf x (Nat.zero_le _) h1 (fun _ => rfl) rfl rfl) hvm.1 hvm.2.2)
    (by omega) (by omega) h1.rip (by omega) T.sum (by decide)
    (by rw [hvm.2.1]; exact (toUInt32_toNat_of_lt (by omega)).symm) T.stub (compiled_faultShared_items h) T.desc
    (by rw [land_fixed h (by decide)]; exact h3) T.table (epi_inside h) (epilogueAt_compiled h)

end Compiled

#trjitt_verify_axioms stepOpView_side
#trjitt_verify_axioms call_run
#trjitt_verify_axioms call_mem_run
#trjitt_verify_axioms exit_run
#trjitt_verify_axioms syscall_run
#trjitt_verify_axioms trap_run

end Trjitt.Backend.X64ReturnSites
