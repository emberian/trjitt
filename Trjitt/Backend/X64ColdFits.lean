import Trjitt.Backend.X64ColdPhases
import Trjitt.Backend.X64ColdCompiled

/-!
# `DriverFits` for programs with cold runs

`fits_of_cold`: a program without indirect calls and window stubs fits, given the evaluated size of its hot code and
deopt slices, or of its hot code and one check per queued replay (`taskOk`, `front_of_hot`). The kernel evaluates neither the pool nor
the stepper: what pool, stepper and helpers add is bounded in `X64ColdPhases`.
-/

namespace Trjitt.Backend.X64ColdFits

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal Trjitt.Backend.ColdOp
open Trjitt.Backend.X64ColdCompiled (bytes_size)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-! ## The entry of the runtime's callback -/

local instance costs_pinFrame {b₀ b : CodeBuf} {n : Nat} (r : X64Reg) (k : Nat) [h : Costs b₀ b n] : Costs b₀ (emitX64PinFrame b r k) (n + 64) := by
  unfold emitX64PinFrame; exact Costs.mono inferInstance (by omega)

attribute [local instance] sameSize_patchI32

local instance costs_withPush {b₀ b : CodeBuf} {n k : Nat} (f : ByteArray → ByteArray) [h : Costs b₀ b n] [hp : ByteCost b.bytes (f b.bytes) k] : Costs b₀ (b.withBytes f) (n + k) :=
  ⟨by have := h.le; have := hp.le; show (f b.bytes).size ≤ _; omega⟩

/-- The code in front of a syscall. -/
theorem costs_syscallTramp (b : CodeBuf) (T : FixedTargets) : Costs b (emitX64SyscallTramp b T) 2048 := by
  unfold emitX64SyscallTramp; dsimp only; exact Costs.mono inferInstance (by decide)

theorem aimed_len (l s : UInt32) : ∀ is : List X64CallKit.Item, X64CallKit.itemsLen (is.map (X64MemRoutine.aimItem l s)) = X64CallKit.itemsLen is := by
  intro is
  induction is with
  | nil => rfl
  | cons i is ih =>
    have e : (X64MemRoutine.aimItem l s i).len = i.len := by cases i <;> rfl
    unfold X64CallKit.itemsLen at ih ⊢
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e, ih]

theorem aimed3_len (l s tl : UInt32) :
    ∀ is : List X64CallKit.Item, X64CallKit.itemsLen (is.map (X64MemRoutine.aimItem3 l s tl)) = X64CallKit.itemsLen is := by
  intro is
  induction is with
  | nil => rfl
  | cons i is ih =>
    have e : (X64MemRoutine.aimItem3 l s tl i).len = i.len := by cases i <;> rfl
    unfold X64CallKit.itemsLen at ih ⊢
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e, ih]

/-- The memory routine in front of it. -/
theorem costs_syscallFront (cfg : AgaveConfig) (b : CodeBuf) (T : FixedTargets) : Costs b (emitSyscallFront cfg b T) 4096 := by
  unfold emitSyscallFront
  have h0 : Costs b (emitJccRel8 (emitTest64rr b x64Cu x64Cu) .s (-14)) 256 := Costs.mono inferInstance (by decide)
  have h0 := h0.le
  dsimp only
  generalize emitJccRel8 (emitTest64rr b x64Cu x64Cu) .s (-14) = b1 at h0 ⊢
  split
  · exact ⟨by omega⟩
  · have h := (X64MemRoutine.front_emits b1 T.winExtLoad T.winExtStore T.translateLoad).size
    have h1 : X64CallKit.itemsLen (X64MemRoutine.frontItems T.winExtLoad T.winExtStore T.translateLoad) ≤ 3840 := by
      rw [← X64MemRoutine.frontCode_aim, aimed3_len]; decide +kernel
    exact ⟨by omega⟩

theorem costs_syscallOoc (b : CodeBuf) (T : FixedTargets) : Costs b (emitSyscallOoc b T) 64 := by
  unfold emitSyscallOoc; exact Costs.mono inferInstance (by decide)

theorem grown_syscall (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState) : Grown 6208 st (syscallPhase ir inp st) := by
  unfold syscallPhase
  split
  · have g0 := grown_code st (fun b => emitSyscallOoc b (drvTargets ir inp)) (costs_syscallOoc _ _)
    generalize st.withCb (fun b => emitSyscallOoc b (drvTargets ir inp)) = s1 at g0 ⊢
    refine (g0.trans (grown_label s1 _ (fun b => emitX64SyscallTramp (emitSyscallFront inp.info.cfg b (drvTargets ir inp)) (drvTargets ir inp))
      (c := 6144) ⟨?_⟩).1).mono (by decide)
    have h1 := (costs_syscallFront inp.info.cfg s1.cb (drvTargets ir inp)).le
    have h2 := (costs_syscallTramp (emitSyscallFront inp.info.cfg s1.cb (drvTargets ir inp)) (drvTargets ir inp)).le
    omega
  · exact (Grown.refl _).mono (by decide)

/-! ## The program -/

/-- **What has to be evaluated for a program with cold runs**: the state behind its hot code and deopt slices. -/
structure ColdFront (ir : PackedIrProg) (plan : MachPlan) : Prop where
  noCallReg : plan.hasCallReg = false
  code   : (sDeopt ir (drvInp plan)).cb.bytes.size ≤ 2 ^ 20
  shared : (sDeopt ir (drvInp plan)).sharedStubs.size ≤ 2 ^ 8
  exits  : (sDeopt ir (drvInp plan)).exitStubs.size ≤ 2 ^ 16
  faults : (sDeopt ir (drvInp plan)).faultStubs.size ≤ 2 ^ 16
  descs  : (sDeopt ir (drvInp plan)).faultDescs.size ≤ 2 ^ 16
  words  : (sDeopt ir (drvInp plan)).coldRawPool.words.size ≤ 2 ^ 20
  refs   : (sDeopt ir (drvInp plan)).coldRawPool.refs.size ≤ 2 ^ 20
  slots  : ir.numSlots + 2 * plan.blocks.size < 2 ^ 30

attribute [local irreducible] sHot sDeopt sMid sDoors sShared sExit sFault sOverrun sTested sOocPure sEpilogue sFaultShared
  sRefresh sLoad sStore sSyscall sExtLoad sExtStore sRunEntry sMidEntry sCore sFaultTable sPool sEnd

section
variable {ir : PackedIrProg} {plan : MachPlan} (F : ColdFront ir plan)
include F

/-- The code in front of the shared helpers, and the pool. -/
theorem front_grown : Grown (2 ^ 24) (sDeopt ir (drvInp plan)) (sFault ir (drvInp plan)) ∧
    (sFault ir (drvInp plan)).coldRawPool = (sDeopt ir (drvInp plan)).coldRawPool := by
  have eM : (sDoors ir (drvInp plan)).1 = sDeopt ir (drvInp plan) := by
    unfold sDoors doorsPhase sMid midPhase
    rw [show (drvInp plan).info.hasCallReg = false from F.noCallReg]
    rfl
  have hshared : (stubList (sDeopt ir (drvInp plan))).length ≤ 2 ^ 8 := by rw [stubList_length]; exact F.shared
  obtain ⟨s1, s2⟩ : Grown (2 ^ 19) (sDeopt ir (drvInp plan)) (sShared ir (drvInp plan)) ∧
      (sShared ir (drvInp plan)).coldRawPool = (sDeopt ir (drvInp plan)).coldRawPool := by
    have h1 := grown_foldl (fun s (kt : SharedStub × UInt32) => sharedNext ir (drvInp plan) kt.1 kt.2 s) (fun s kt => grown_stub ir (drvInp plan) s kt.1 kt.2)
      (stubList (sDeopt ir (drvInp plan))) (sDeopt ir (drvInp plan))
    rw [shared_eq, sStubs, eM]
    exact (pooled h1 (grown_pad _ _ _)).imp (fun h => h.mono (by omega)) id
  obtain ⟨e1, e2⟩ := grown_foldl (fun s e => exitNext ir (drvInp plan) e s) (fun s e => grown_exit ir (drvInp plan) s e)
    (sShared ir (drvInp plan)).exitStubs.toList (sShared ir (drvInp plan))
  rw [← exit_fold] at e1 e2
  obtain ⟨f1, f2⟩ := grown_foldl (fun s f => faultNext ir (drvInp plan) f s) (fun s f => grown_fault ir (drvInp plan) s f)
    (sExit ir (drvInp plan)).faultStubs.toList (sExit ir (drvInp plan))
  have eF : sFault ir (drvInp plan) = (sExit ir (drvInp plan)).faultStubs.toList.foldl (fun s f => faultNext ir (drvInp plan) f s)
      (sExit ir (drvInp plan)) := by unfold sFault faultPhase; rw [Array.foldl_toList]
  rw [← eF] at f1 f2
  have x1 : (sShared ir (drvInp plan)).exitStubs.size ≤ 2 ^ 16 := by rw [s1.exits]; exact F.exits
  have x2 : (sExit ir (drvInp plan)).faultStubs.size ≤ 2 ^ 16 := by rw [e1.faults, s1.faults]; exact F.faults
  rw [Array.length_toList] at e1 f1
  exact ⟨((s1.trans e1).trans f1).mono (by omega), by rw [f2, e2, s2]⟩

/-- **The size of a program with cold runs**, before relaxation. -/
theorem size_of_cold : (compileX64CodeBuf ir plan).1.bytes.size < 2 ^ 27 := by
  obtain ⟨F0, h0⟩ := front_grown F
  have hw := F.words
  have hr := F.refs
  rw [← h0] at hw hr
  have a1 : Grown 256 (sFault ir (drvInp plan)) (sOverrun ir (drvInp plan)) := by unfold sOverrun; exact grown_overrun ..
  have b1 : Grown 64 (sOverrun ir (drvInp plan)) (sTested ir (drvInp plan)) := by unfold sTested; exact grown_tested ..
  have b2 : Grown 256 (sTested ir (drvInp plan)) (sOocPure ir (drvInp plan)) := by unfold sOocPure; exact grown_oocPure ..
  have c1 : Grown 1024 (sOocPure ir (drvInp plan)) (sEpilogue ir (drvInp plan)) := by unfold sEpilogue; exact grown_epilogue ..
  have d1 : Grown 1024 (sEpilogue ir (drvInp plan)) (sFaultShared ir (drvInp plan)) := by unfold sFaultShared; exact grown_faultShared ..
  have e1 : Grown 4096 (sFaultShared ir (drvInp plan)) (sRefresh ir (drvInp plan)) := by unfold sRefresh; exact grown_refresh ..
  have f1 : Grown 20480 (sRefresh ir (drvInp plan)) (sLoad ir (drvInp plan)) := by unfold sLoad; exact grown_load ..
  have g1 : Grown 20480 (sLoad ir (drvInp plan)) (sStore ir (drvInp plan)) := by unfold sStore; exact grown_store ..
  have k1 := (((((((F0.trans a1).trans b1).trans b2).trans c1).trans d1).trans e1).trans f1).trans g1
  have h1 : Grown 6208 (sStore ir (drvInp plan)) (sSyscall ir (drvInp plan)) := by unfold sSyscall; exact grown_syscall ..
  have h2 : Grown 24576 (sSyscall ir (drvInp plan)) (sExtLoad ir (drvInp plan)) := by unfold sExtLoad; exact grown_extLoad ..
  have h3 : Grown 24576 (sExtLoad ir (drvInp plan)) (sExtStore ir (drvInp plan)) := by unfold sExtStore; exact grown_extStore ..
  have r1 : Grown 256 (sExtStore ir (drvInp plan)) (sRunEntry ir (drvInp plan)) := by unfold sRunEntry; exact grown_runEntry ..
  have r2 : sMidEntry ir (drvInp plan) = sRunEntry ir (drvInp plan) := by
    unfold sMidEntry midEntryPhase; rw [show (drvInp plan).info.hasCallReg = false from F.noCallReg]; rfl
  have r3 : (sCore ir (drvInp plan)).cb.bytes.size ≤ (sMidEntry ir (drvInp plan)).cb.bytes.size + 65536 ∧
      (sCore ir (drvInp plan)).faultDescs = (sMidEntry ir (drvInp plan)).faultDescs := by
    unfold sCore
    exact core_grown _ _ _ _ (by unfold midConfig; rw [show (drvInp plan).info.hasCallReg = false from F.noCallReg]; rfl)
  have t1 : (sFaultTable ir (drvInp plan)).cb.bytes.size = (sCore ir (drvInp plan)).cb.bytes.size + 8 * (sCore ir (drvInp plan)).faultDescs.size := by
    have e := (label_facts_of (t := sFaultTable ir (drvInp plan)) (s := sCore ir (drvInp plan)) (tid := (drvTargets ir (drvInp plan)).faultTable)
      (f := fun b => (sCore ir (drvInp plan)).faultDescs.foldl (fun acc fd => ((acc.emitU32LE fd.haltPc).emitU16LE fd.cuRefund).emitU8
        fd.exitCode |>.emitU8 fd.auxInfo) b) (by unfold sFaultTable faultTablePhase; dsimp only; rw [(mark_tasks _ _).2.2.2.2.1])).1
    rw [e, faultTable_size]
  have hp : (sFaultTable ir (drvInp plan)).coldRawPool = (sFault ir (drvInp plan)).coldRawPool := (X64ColdCompiled.pool_tail ir (drvInp plan)).1
  have t2 : (sPool ir (drvInp plan)).cb.bytes.size = (sFaultTable ir (drvInp plan)).cb.bytes.size +
      (sFault ir (drvInp plan)).coldRawPool.words.size + (sFault ir (drvInp plan)).coldRawPool.refs.size := by
    rw [X64ColdCompiled.pool_cb, bytes_size, bytes_size]
    show _ + (sFaultTable ir (drvInp plan)).coldRawPool.words.size + (sFaultTable ir (drvInp plan)).coldRawPool.refs.size = _
    rw [hp]
  have t3 : sEnd ir (drvInp plan) = (sPool ir (drvInp plan)).markTargetHere (drvTargets ir (drvInp plan)).pcTable := by
    unfold sEnd pcTablePhase; dsimp only; rw [show (drvInp plan).info.hasCallReg = false from F.noCallReg]; rfl
  have k2 := (((k1.trans h1).trans h2).trans h3).trans r1
  have hd := k2.descs
  have hb := k2.cb
  have hc := F.code
  have hx := F.descs
  rw [(compiled_cb ir plan).1, t3, markTargetHere_cb, t2, t1]
  have r4 := r3.1
  rw [r3.2, r2, hd]
  rw [r2] at r4
  omega

/-- **A program with cold runs fits.** -/
theorem fits_of_cold : DriverFits ir plan := .of_bytes (Nat.lt_trans (size_of_cold F) (by decide)) F.slots

end

/-- **The same from the state behind the hot code**: the queued replays are checked one by one. -/
theorem front_of_hot {ir : PackedIrProg} {plan : MachPlan} (noCallReg : plan.hasCallReg = false)
    (code : (sHot ir (drvInp plan)).cb.bytes.size ≤ 2 ^ 19) (shared : (sHot ir (drvInp plan)).sharedStubs.size ≤ 2 ^ 8)
    (stubs : (sHot ir (drvInp plan)).exitStubs.size ≤ 2 ^ 16 ∧ (sHot ir (drvInp plan)).faultStubs.size ≤ 2 ^ 16 ∧
      (sHot ir (drvInp plan)).faultDescs.size ≤ 2 ^ 16)
    (pool : (sHot ir (drvInp plan)).coldRawPool.words.size ≤ 2 ^ 19 ∧ (sHot ir (drvInp plan)).coldRawPool.refs.size ≤ 2 ^ 19)
    (tasks : ((sHot ir (drvInp plan)).coldDeopts.toList.all fun t => taskOk ir (drvInp plan) t) = true)
    (count : (sHot ir (drvInp plan)).coldDeopts.toList.length ≤ 2 ^ 10 ∧ taskSpan (sHot ir (drvInp plan)).coldDeopts.toList ≤ 2 ^ 14)
    (slots : ir.numSlots + 2 * plan.blocks.size < 2 ^ 30) : ColdFront ir plan := by
  obtain ⟨g1, g2, g3⟩ := deopts_grown ir (drvInp plan) _ (sHot ir (drvInp plan)) tasks
  have e : (sHot ir (drvInp plan)).coldDeopts.toList.foldl (fun s t => deoptNext ir (drvInp plan) t s) (sHot ir (drvInp plan)) =
      sDeopt ir (drvInp plan) := by unfold sDeopt deoptPhase; rw [Array.foldl_toList]
  rw [e] at g1 g2 g3
  have hc := g1.cb
  exact ⟨noCallReg, by omega, by rw [g1.shared]; exact shared, by rw [g1.exits]; exact stubs.1, by rw [g1.faults]; exact stubs.2.1,
    by rw [g1.descs]; exact stubs.2.2, by omega, by omega, slots⟩

#trjitt_verify_axioms costs_syscallTramp
#trjitt_verify_axioms front_of_hot
#trjitt_verify_axioms size_of_cold
#trjitt_verify_axioms fits_of_cold

end Trjitt.Backend.X64ColdFits
