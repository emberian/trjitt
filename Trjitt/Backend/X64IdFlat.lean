import Trjitt.Backend.X64IdCore
import Trjitt.Backend.X64DriverPlan

/-!
# The shared runtime code allocates no id outside the stepper

`flat_front`: the phases between the trap stubs and the stepper add code and no id. `core_pay`: the stepper
adds at most 400 ids it does not pay for.
-/

namespace Trjitt.Backend.X64DriverTotal
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

attribute [local irreducible] sHot sDeopt sMid sDoors sShared sExit sFault sOverrun sTested sOocPure sEpilogue sFaultShared
  sRefresh sLoad sStore sSyscall sExtLoad sExtStore sRunEntry sMidEntry sCore sFaultTable sPool sEnd hotStart hot

section Phases
variable (ir : PackedIrProg) (inp : X64Stream.Input)

theorem label_size (st : EmitState) (tid : UInt32) (f : CodeBuf → CodeBuf) :
    ((st.markTargetHere tid).withCb f).targetOffs.size = st.targetOffs.size := by
  rw [withCb_tasks, mark_size]

/-- A phase that adds code and no id. -/
structure Flat (s t : EmitState) : Prop where
  size    : t.targetOffs.size = s.targetOffs.size
  bytes   : s.cb.bytes.size ≤ t.cb.bytes.size
  targets : t.targets = s.targets

theorem Flat.trans {s t u : EmitState} (h1 : Flat s t) (h2 : Flat t u) : Flat s u :=
  ⟨h2.size.trans h1.size, Nat.le_trans h1.bytes h2.bytes, h2.targets.trans h1.targets⟩

theorem Flat.of {M : Nat → Prop} {s t : EmitState} (r : Reach M s t) (h : t.targetOffs.size = s.targetOffs.size) :
    Flat s t := ⟨h, r.tab.cb.le, r.targets⟩

theorem ite_size {c : Prop} [Decidable c] {s t : EmitState} (h : t.targetOffs.size = s.targetOffs.size) :
    (if c then t else s).targetOffs.size = s.targetOffs.size := by split <;> first | exact h | rfl

theorem size_overrun (st : EmitState) : (overrunPhase ir inp st).targetOffs.size = st.targetOffs.size := by
  unfold overrunPhase; exact label_size _ _ _

theorem size_epilogue (st : EmitState) : (epiloguePhase ir inp st).targetOffs.size = st.targetOffs.size := by
  unfold epiloguePhase; exact label_size _ _ _

theorem size_faultShared (st : EmitState) : (faultSharedPhase ir inp st).targetOffs.size = st.targetOffs.size := by
  unfold faultSharedPhase; exact label_size _ _ _

theorem size_oocPure (st : EmitState) : (oocPurePhase ir inp st).targetOffs.size = st.targetOffs.size := by
  unfold oocPurePhase; exact label_size _ _ _

theorem size_tested (st : EmitState) : (testedPhase ir inp st).targetOffs.size = st.targetOffs.size := by
  unfold testedPhase; exact label_size _ _ _

theorem size_refresh (st : EmitState) : (refreshPhase ir inp st).targetOffs.size = st.targetOffs.size := by
  unfold refreshPhase; exact label_size _ _ _

theorem size_load (st : EmitState) : (loadPhase ir inp st).targetOffs.size = st.targetOffs.size := by
  unfold loadPhase; exact label_size _ _ _

theorem size_store (st : EmitState) : (storePhase ir inp st).targetOffs.size = st.targetOffs.size := by
  unfold storePhase; exact label_size _ _ _

theorem size_syscall (st : EmitState) : (syscallPhase ir inp st).targetOffs.size = st.targetOffs.size := by
  unfold syscallPhase; exact ite_size (by rw [label_size, withCb_tasks])

theorem size_extLoad (st : EmitState) : (extLoadPhase ir inp st).targetOffs.size = st.targetOffs.size := by
  unfold extLoadPhase; exact ite_size (label_size _ _ _)

theorem size_extStore (st : EmitState) : (extStorePhase ir inp st).targetOffs.size = st.targetOffs.size := by
  unfold extStorePhase; exact ite_size (label_size _ _ _)

theorem size_runEntry (st : EmitState) : (runEntryPhase ir inp st).targetOffs.size = st.targetOffs.size := by
  unfold runEntryPhase; exact ite_size (label_size _ _ _)

theorem size_midEntry (st : EmitState) : (midEntryPhase ir inp st).targetOffs.size = st.targetOffs.size := by
  unfold midEntryPhase; exact ite_size (label_size _ _ _)

/-- From the trap stubs to the stepper. -/
theorem flat_front : Flat (sFault ir inp) (sMidEntry ir inp) := by
  have k0 := skip_fault ir inp
  have a1 : Flat (sFault ir inp) (sOverrun ir inp) := by
    unfold sOverrun; exact .of (reach_overrun _ k0) (size_overrun ir inp _)
  have k1 : (sOverrun ir inp).targets.skip = 0 := by rw [a1.targets]; exact k0
  have a2 : Flat (sOverrun ir inp) (sTested ir inp) := by
    unfold sTested; exact .of (reach_tested _ k1) (size_tested ir inp _)
  have k2 : (sTested ir inp).targets.skip = 0 := by rw [a2.targets]; exact k1
  have a3 : Flat (sTested ir inp) (sOocPure ir inp) := by
    unfold sOocPure; exact .of (reach_oocPure _ k2) (size_oocPure ir inp _)
  have k3 : (sOocPure ir inp).targets.skip = 0 := by rw [a3.targets]; exact k2
  have a4 : Flat (sOocPure ir inp) (sEpilogue ir inp) := by
    unfold sEpilogue; exact .of (reach_epilogue _ k3) (size_epilogue ir inp _)
  have k4 : (sEpilogue ir inp).targets.skip = 0 := by rw [a4.targets]; exact k3
  have a5 : Flat (sEpilogue ir inp) (sFaultShared ir inp) := by
    unfold sFaultShared; exact .of (reach_faultShared _ k4) (size_faultShared ir inp _)
  have k5 : (sFaultShared ir inp).targets.skip = 0 := by rw [a5.targets]; exact k4
  have a6 : Flat (sFaultShared ir inp) (sRefresh ir inp) := by
    unfold sRefresh; exact .of (reach_refresh _ k5) (size_refresh ir inp _)
  have k6 : (sRefresh ir inp).targets.skip = 0 := by rw [a6.targets]; exact k5
  have a7 : Flat (sRefresh ir inp) (sLoad ir inp) := by
    unfold sLoad; exact .of (reach_load _ k6) (size_load ir inp _)
  have k7 : (sLoad ir inp).targets.skip = 0 := by rw [a7.targets]; exact k6
  have a8 : Flat (sLoad ir inp) (sStore ir inp) := by
    unfold sStore; exact .of (reach_store _ k7) (size_store ir inp _)
  have k8 : (sStore ir inp).targets.skip = 0 := by rw [a8.targets]; exact k7
  have a9 : Flat (sStore ir inp) (sSyscall ir inp) := by
    unfold sSyscall; exact .of (reach_syscall _ k8) (size_syscall ir inp _)
  have k9 : (sSyscall ir inp).targets.skip = 0 := by rw [a9.targets]; exact k8
  have a10 : Flat (sSyscall ir inp) (sExtLoad ir inp) := by
    unfold sExtLoad; exact .of (reach_extLoad _ k9) (size_extLoad ir inp _)
  have k10 : (sExtLoad ir inp).targets.skip = 0 := by rw [a10.targets]; exact k9
  have a11 : Flat (sExtLoad ir inp) (sExtStore ir inp) := by
    unfold sExtStore; exact .of (reach_extStore _ k10) (size_extStore ir inp _)
  have k11 : (sExtStore ir inp).targets.skip = 0 := by rw [a11.targets]; exact k10
  have a12 : Flat (sExtStore ir inp) (sRunEntry ir inp) := by
    unfold sRunEntry; exact .of (reach_runEntry _ k11) (size_runEntry ir inp _)
  have k12 : (sRunEntry ir inp).targets.skip = 0 := by rw [a12.targets]; exact k11
  have a13 : Flat (sRunEntry ir inp) (sMidEntry ir inp) := by
    unfold sMidEntry; exact .of (reach_midEntry _ k12) (size_midEntry ir inp _)
  exact (((((((((((a1.trans a2).trans a3).trans a4).trans a5).trans a6).trans a7).trans a8).trans a9).trans a10).trans a11).trans
    a12).trans a13

theorem core_pay (runs : Bool) (st : EmitState) : (corePhase ir inp runs st).targetOffs.size + st.cb.bytes.size ≤
    st.targetOffs.size + (corePhase ir inp runs st).cb.bytes.size + 400 := by
  unfold corePhase
  split
  · have h1 := mark_size st (drvTargets ir inp).coldStepCore
    have h2 := markTargetHere_cb st (drvTargets ir inp).coldStepCore
    generalize st.markTargetHere (drvTargets ir inp).coldStepCore = u at h1 h2 ⊢
    rcases u with ⟨⟨_, o, _, _, _, _, _, crp, _, _⟩, b⟩
    have h := (owesP_core b o (drvTargets ir inp).coldRawPool (drvTargets ir inp).translateLoad
      (drvTargets ir inp).translateStore (drvTargets ir inp).epilogueTested (midConfig ir inp) crp.words.size
      (drvTargets ir inp).frameBias).le
    dsimp only at h1 h2 h ⊢
    rw [← h1, ← h2]
    exact h
  · omega

end Phases

#trjitt_verify_axioms flat_front
#trjitt_verify_axioms core_pay

end Trjitt.Backend.X64DriverTotal
