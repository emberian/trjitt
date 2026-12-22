import Trjitt.Backend.X64ColdSliceReplay
import Trjitt.Backend.X64WinProbeSite

/-!
# A replayed slice against the program's own steps

`slice_steps`: for a slice whose slots are one instruction each, the replay of `slice_replay` in the steps of the optimized
program: the guest takes the slice's slots and the host stands at the rejoin label, or the guest halts in one of them and the
host has reported that halt. `external_replay` starts one step earlier, at the label a first window branches to when its inline
check fails: the ext-region stub finds the window, or the slice is replayed.
-/

namespace Trjitt.Backend.X64ColdSlice

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64HostOracle (HostCallContract HostLayout)
open Trjitt.Backend.X64OpSimCall (oracleEnv)
open Trjitt.Backend.X64StoreFault (ServesFaults)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64MemBetween
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimTrap
open Trjitt.Backend.X64ColdSim hiding sOoc
open Trjitt.Backend.X64ColdOoc (land land_fixed as_list l_mov32ri emitItems_append)
open Trjitt.Backend.X64ProgramSim
open Trjitt.Backend.X64BlockRun
open Trjitt.Backend.X64OpSimMem (FramePos)
open Trjitt.Backend.X64CondBranch (TargetOk)
open Trjitt.Backend.X64OpSimLatch (jcc_emitX64Op)
open Trjitt.Backend.FrameGuest (frameFits)
open Trjitt.Backend.X64ColdCompiled Trjitt.Backend.X64ColdBroke Trjitt.Backend.X64ColdRepair

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## The guest -/

/-- What the words did, in the program's own steps. -/
def Over (ir : PackedIrProg) (sys : SyscallHandler) (last n : Nat) (t : PackedIrState) : PackedStepOutcome → Prop
  | .cont s1 => ∃ t1, GPath ir sys n t t1 ∧ s1.vm = t1.vm ∧ t1.coldMidBlock = false ∧ t1.vm.pc = last ∧
      (PackedIrStateValid t → PackedIrStateValid t1)
  | .halt code vm => Fated ir sys code vm t
  | _ => False

/-- **The words of a slice are the slice.** A slot that reads the window cache needs a cache that is right. -/
theorem over_of_run {ir : PackedIrProg} (sys : SyscallHandler) (hw : PackedIrWf ir) (hop : OperandWf ir)
    (hgap : ir.cfg.enableStackFrameGaps = false) {last pc : Nat} {toks : List Token} (hr : RunOver ir last pc toks)
    (hu : ∀ q, pc ≤ q → q < last → unitSlot (ir.getSlot q) = true) : ∀ {s t : PackedIrState}, SameVm s t → s.vm.pc = pc →
    ((∀ q, readsWin (ir.getSlot q) = false) ∨ PackedIrStateValid t) →
    Over ir sys last toks.length t (runToks ir sys toks s) := by
  induction hr with
  | stop =>
    intro s t h hpc _
    exact ⟨t, .refl t, h.1, h.2.2, by rw [← h.1]; exact hpc, id⟩
  | @next pc stride tok rest lt hlt dec tail ih =>
    intro s t hsm hpc hv
    have hun := hu pc (Nat.le_refl _) hlt
    have hsame := slot_same sys hop hgap lt hun dec hsm (by rw [← hsm.1]; exact hpc) fun hq =>
      hv.resolve_left fun hn => by rw [hn pc] at hq; cases hq
    have hm := slot_moved sys hop lt hun dec hpc hsm.2.1
    have hval := fun (t' : PackedIrState) (hx : PackedIrStateValid t) => (stepPackedIr_preserves_valid ir sys (st' := t') hx).1
    rw [runToks]
    revert hsame hm
    cases stepToken ir sys tok s false with
    | cont s1 =>
      cases ht : stepPackedIr ir sys t with
      | cont t1 =>
        intro hs1 hm
        have r := ih (fun q h1 h2 => hu q (by omega) h2) hs1 hm.2.1 (hv.imp id fun hx => hval t1 hx ht)
        dsimp only
        revert r
        cases runToks ir sys rest s1 with
        | cont s2 =>
          rintro ⟨t2, g1, g2, g3, g4, g5⟩
          exact ⟨t2, .step (.inl ⟨ht, rfl⟩) g1, g2, g3, g4, fun hx => g5 (hval t1 hx ht)⟩
        | halt code vm => exact fun r => .later (.inl ⟨ht, rfl⟩) r
        | contSpan => exact id
        | haltSpan => exact id
      | halt => intro hs1; exact hs1.elim
      | contSpan => intro hs1; exact hs1.elim
      | haltSpan => intro hs1; exact hs1.elim
    | halt c v =>
      cases ht : stepPackedIr ir sys t with
      | halt c' v' =>
        intro hs1 _
        obtain ⟨rfl, rfl⟩ : c = c' ∧ v = v' := hs1
        exact .now ht
      | cont => intro hs1; exact hs1.elim
      | contSpan => intro hs1; exact hs1.elim
      | haltSpan => intro hs1; exact hs1.elim
    | contSpan => intro _ hm; exact hm.elim
    | haltSpan => intro _ hm; exact hm.elim

section Runs
variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} {l1 l2 : List ColdDeoptTask} {d : ColdDeoptTask} {vmE : VmState}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}

/-- The host's state is about the guest's registers and memory, not about its window cache. -/
theorem live_congr {k n : Nat} {st t : PackedIrState} {s : State} (e : st.vm = t.vm)
    (h : LiveC arch a ir plan vmE ret thunk k st n s) : LiveC arch a ir plan vmE ret thunk k t n s := by
  obtain ⟨h1, h2, HL, hI⟩ := h
  have hp := hI.inv.proc
  exact ⟨by unfold X64Boundary at h1 ⊢; rw [← e]; exact h1, h2, HL,
    hI.sameMem rfl rfl rfl rfl hp.ac hI.df hp.shstk (by rw [e]) (by rw [e]) (by rw [e])⟩

theorem rejoined_congr {n : Nat} {st t : PackedIrState} {s : State} (e : st.vm = t.vm)
    (h : Rejoined arch a ir plan vmE ret thunk d st n s) : Rejoined arch a ir plan vmE ret thunk d t n s := by
  obtain ⟨h1, v, h2⟩ := h
  refine ⟨live_congr e h1, v, fun y => ?_⟩
  rw [h2]
  have es : ∀ off, slotVal ir.cfg st off = slotVal ir.cfg t off := fun off => by unfold slotVal; rw [e]
  unfold repaired
  simp only [es]

/-- How a replay ends, for a guest that was at the slice's first slot in `t`. -/
def SliceEnd (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler) (vmE : VmState)
    (ret : Nat → Addr → Prop) (thunk : CallKind → Addr → Prop) (d : ColdDeoptTask) (t : PackedIrState) (s : State) : Prop :=
  (∃ t1, GPath ir sys (blockCuSum ir d.startPc.toNat d.endPc.toNat) t t1 ∧ t1.vm.pc = d.endPc.toNat ∧ t1.coldMidBlock = false ∧
    (PackedIrStateValid t → PackedIrStateValid t1) ∧ Rejoined arch a ir plan vmE ret thunk d t1
      (d.blockMaxCu.toNat - d.cuConsumedBefore.toNat - blockCuSum ir d.startPc.toNat d.endPc.toNat) s) ∨
  ∃ code vm, Fated ir sys code vm t ∧ HaltRel a code vm s

/-- **The cold replay of a slice, in the program's own steps.** -/
theorem slice_steps (h : DriverFits ir plan) (hS : ServesFaults H) (hcfg : plan.cfg = ir.cfg) (hgap : ir.cfg.enableStackFrameGaps = false)
    (hir : PackedIrWf ir) (hop : OperandWf ir) (hsw : StartsWf ir (drvInp plan)) (hwf : AbiWf a) (himg : (compileX64 ir plan).code.size ≤ a.codeLen)
    (hl : (sHot ir (drvInp plan)).coldDeopts.toList = l1 ++ d :: l2) {F : Nat} (R : Replays ir plan F d) (he : stopOf ir d = d.endPc.toNat)
    (hu : ∀ q, d.startPc.toNat ≤ q → q < d.endPc.toNat → unitSlot (ir.getSlot q) = true) {t : PackedIrState} {s : State}
    (hpc : t.vm.pc = d.startPc.toNat) (hcold : t.coldMidBlock = false) (hv : (∀ q, readsWin (ir.getSlot q) = false) ∨ PackedIrStateValid t)
    (hfund : ((d.blockMaxCu.toNat - d.cuConsumedBefore.toNat : Nat) : Int) ≤ t.vm.cu.toInt)
    (hF : (hintOf ir plan d).repair ≠ [] → ∀ n t1, GPath ir sys n t t1 → t1.vm.pc = d.endPc.toNat → FramePos F t1)
    (hL : LiveC arch a ir plan vmE ret thunk (finalAt ir plan d.targetId.toNat) t (d.blockMaxCu.toNat - d.cuConsumedBefore.toNat) s) :
    X64Arch.OReach arch H s (SliceEnd arch a ir plan sys vmE ret thunk d t) := by
  have hov := fun toks (hr : RunOver ir (stopOf ir d) d.startPc.toNat toks) =>
    over_of_run sys hir hop hgap hr (by rw [he]; exact hu) (s := t) ⟨rfl, hcold, hcold⟩ hpc hv
  obtain ⟨toks, hrun, htoks, hr⟩ := slice_replay h hS hcfg hgap hir hop hsw hwf himg hl R hpc hcold hfund (fun hf toks st1 h1 h2 => by
    have o := hov toks h1
    rw [h2] at o
    obtain ⟨t1, g1, g2, -, g4, -⟩ := o
    have P := hF hf _ t1 g1 (by rw [g4, he])
    exact ⟨by rw [g2]; exact P.writable, by rw [g2]; exact P.lo, by rw [g2]; exact P.hi⟩) hL
  have o := hov toks hrun
  have hlen := run_sum hrun (by rw [he]; exact hu)
  rw [he] at hlen
  refine hr.mono fun s1 h1 => ?_
  revert h1 o
  cases runToks ir sys toks t with
  | cont st1 =>
    rintro ⟨t1, g1, g2, g3, g4, g5⟩ h1
    replace h1 : Rejoined arch a ir plan vmE ret thunk d st1 (d.blockMaxCu.toNat - d.cuConsumedBefore.toNat - toks.length) s1 := by
      have hb : Back arch a ir plan sys vmE ret thunk d st1 (d.blockMaxCu.toNat - d.cuConsumedBefore.toNat - toks.length) s1 := h1
      unfold Back at hb
      rwa [ite_eq_right (by rw [he]; exact Nat.lt_irrefl _)] at hb
    rw [hlen] at g1 h1
    exact .inl ⟨t1, g1, by rw [g4, he], g3, g5, rejoined_congr g2 h1⟩
  | halt code vm => exact fun o h1 => .inr ⟨code, vm, o, h1⟩
  | contSpan => exact fun _ h1 => h1.elim
  | haltSpan => exact fun _ h1 => h1.elim

/-- **A first window that missed its inline check.** The host stands at the miss label with the window's guest address in the window
    register. The ext-region stub finds the window and the host is back in the slice with its host pointer, or the slice is replayed.
    `hP` is what the stub `helper` has to be; `after` is the label in the slice behind the inline check. -/
theorem external_replay (h : DriverFits ir plan) (hS : ServesFaults H) (hcfg : plan.cfg = ir.cfg) (hgap : ir.cfg.enableStackFrameGaps = false)
    (hir : PackedIrWf ir) (hop : OperandWf ir) (hsw : StartsWf ir (drvInp plan)) (hwf : AbiWf a) (himg : (compileX64 ir plan).code.size ≤ a.codeLen)
    (hl : (sHot ir (drvInp plan)).coldDeopts.toList = l1 ++ d :: l2) {F : Nat} (R : Replays ir plan F d) (he : stopOf ir d = d.endPc.toNat)
    (hu : ∀ q, d.startPc.toNat ≤ q → q < d.endPc.toNat → unitSlot (ir.getSlot q) = true)
    {miss after helper res : UInt32} (hx : d.external = some (miss, after, helper)) {g : WindowGuardPlan} {bs : CodeBuf}
    (hP : X64WinProbeSite.ExternalBound arch.profile ir.version (oracleEnv a) (compileX64CodeBuf ir plan).1 bs (compileX64CodeBuf ir plan).2
      (mkFixedTargets ir.numSlots).pcTable helper res g)
    (hslot : g.winSlot = 0 ∨ g.winSlot = 1) (h0 : 0 < g.span.toNat)
    (hafter : after.toNat < (compileX64CodeBuf ir plan).2.size ∧ land ir plan after < (compileX64 ir plan).code.size)
    {t : PackedIrState} {s : State}
    (hpc : t.vm.pc = d.startPc.toNat) (hcold : t.coldMidBlock = false) (hv : (∀ q, readsWin (ir.getSlot q) = false) ∨ PackedIrStateValid t)
    (hfund : ((d.blockMaxCu.toNat - d.cuConsumedBefore.toNat : Nat) : Int) ≤ t.vm.cu.toInt)
    (hF : (hintOf ir plan d).repair ≠ [] → ∀ n t1, GPath ir sys n t t1 → t1.vm.pc = d.endPc.toNat → FramePos F t1)
    (hva : s.cpu.gpr.get (winHostReg g.winSlot) = (t.vm.getReg g.baseReg + sextInt64 g.minOff.toInt).toBitVec)
    (hL : LiveC arch a ir plan vmE ret thunk (finalAt ir plan miss.toNat) t (d.blockMaxCu.toNat - d.cuConsumedBefore.toNat) s) :
    X64Arch.OReach arch H s (fun s' =>
      (LiveC arch a ir plan vmE ret thunk (land ir plan after) t (d.blockMaxCu.toNat - d.cuConsumedBefore.toNat) s' ∧
        ∃ HL, X64OpSimMem.WinAt HL t s' (winHostReg g.winSlot) g.baseReg g.minOff.toInt g.span.toNat g.writable) ∨
      SliceEnd arch a ir plan sys vmE ret thunk d t s') := by
  have X := task_laid h hsw hl R.ordinary R.takes
  obtain ⟨-, L, -, -, -, B, gU, hSd⟩ := compiled_deopt h hl R.ordinary
  have L := L _ hx
  have eH : (entrySt ir plan l1 d).cb = X64WinProbeSite.externalSite (deoptAt ir plan l1).cb helper after := by
    unfold entrySt deoptHead
    rw [markTargetHere_cb, hx]
    dsimp only
    rw [withCb_cb, markTargetHere_cb]
    rfl
  have eimg : (finalizeX64CodeBuf (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable).1 =
      (compileX64 ir plan).code := (compileX64_code ir plan).symm
  have em : finalAt ir plan miss.toNat = x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (deoptAt ir plan l1).cb.bytes.size := by unfold finalAt; rw [L.offset]
  obtain ⟨h1, h2, HL, hI⟩ := hL
  have first : X64Arch.OReach arch H s (fun s' => X64OpSimMem.MemInv ir.version ir.cfg arch.profile.feat (oracleEnv a) HL
      (a.site vmE (x64FrameBias ir plan.cfg) ret thunk) (entryTop a) t s' ∧ X64Boundary s' t (d.blockMaxCu.toNat - d.cuConsumedBefore.toNat) ∧
      ((X64At arch.profile.feat a.codeBase (compileX64 ir plan).code (land ir plan after) s' ∧
          X64OpSimMem.WinAt HL t s' (winHostReg g.winSlot) g.baseReg g.minOff.toInt g.span.toNat g.writable) ∨
        X64At arch.profile.feat a.codeBase (compileX64 ir plan).code (finalAt ir plan d.targetId.toNat) s')) := by
    refine oreach_step fun ms hms => ?_
    subst hms
    obtain ⟨k, mt, r1, r2, r3, -, -, r6⟩ := X64WinProbeSite.sim_externalMiss (a := arch) (cfg := ir.cfg) (after := after) hslot h0 hI h1
      gU.wf (wf_compiled h) h.bytes (by rw [eimg]; exact himg) (by rw [← eH]; exact X.entry.ext) hP hafter.1 (compiled_valid h _ hafter.1)
      (by rw [eimg]; exact hafter.2) (by rw [eimg, ← em]; exact h2) hva
    rw [eimg, ← eH, ← X.label] at r6
    exact ⟨k, mt, r1, r2, r3, r6⟩
  refine X64Arch.OReach.trans first fun s1 h => ?_
  obtain ⟨g1, g2, ⟨g3, g4⟩ | g3⟩ := h
  · exact X64Arch.OReach.refl (.inl ⟨⟨g2, g3, HL, g1⟩, HL, g4⟩)
  · exact (slice_steps h hS hcfg hgap hir hop hsw hwf himg hl R he hu hpc hcold hv hfund hF ⟨g2, g3, HL, g1⟩).mono fun _ h => .inr h

#trjitt_verify_axioms over_of_run
#trjitt_verify_axioms slice_steps
#trjitt_verify_axioms external_replay

end Runs

end Trjitt.Backend.X64ColdSlice
