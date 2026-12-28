import Trjitt.Backend.X64IdBlock
import Trjitt.Backend.X64StubBind

/-!
# The ids up to the trap stubs

`ids_fault`: when the last trap stub is out, the target table holds at most the reserved ids, one for each
block and one for each byte.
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

section Front
variable (ir : PackedIrProg) (inp : X64Stream.Input)

/-- Up to the pending stubs, a block may owe one id. -/
theorem owes_front : Owes inp.headers.size (hotStart ir inp) (sShared ir inp) :=
by
  have h1 : Owes inp.headers.size (hotStart ir inp) (sHot ir inp) := by unfold sHot; exact owes_hot ir inp _
  have h2 : Owes 0 (sHot ir inp) (sDeopt ir inp) := by unfold sDeopt; exact owes_deopt ir inp _
  have h3 : Owes 0 (sDeopt ir inp) (sMid ir inp).1 := by unfold sMid; exact owes_mid ir inp _
  have h4 : Owes 0 (sMid ir inp).1 (sDoors ir inp).1 := by unfold sDoors; exact owes_doors ir inp _
  have h5 : Owes 0 (sDoors ir inp).1 (sShared ir inp) := by unfold sShared; exact owes_shared ir inp _
  exact (((h1.after h2).after h3).after h4).after h5

/-- A loop of stubs adds a byte or more for each and no id. -/
theorem stub_bytes {α : Type} (step : EmitState → α → EmitState)
    (h : ∀ s a, (step s a).targetOffs.size = s.targetOffs.size ∧ s.cb.bytes.size + 1 ≤ (step s a).cb.bytes.size)
    (l : List α) : ∀ s, (l.foldl step s).targetOffs.size = s.targetOffs.size ∧
      s.cb.bytes.size + l.length ≤ (l.foldl step s).cb.bytes.size := by
  induction l with
  | nil => exact fun s => ⟨rfl, Nat.le_refl _⟩
  | cons a l ih =>
    intro s
    obtain ⟨h1, h2⟩ := h s a
    obtain ⟨h3, h4⟩ := ih (step s a)
    rw [List.foldl_cons, List.length_cons]
    exact ⟨h3.trans h1, by omega⟩

theorem exitNext_pay (s : EmitState) (e : ExitStubTask) :
    (exitNext ir inp e s).targetOffs.size = s.targetOffs.size ∧
      s.cb.bytes.size + 1 ≤ (exitNext ir inp e s).cb.bytes.size := by
  unfold exitNext
  refine ⟨by rw [withCb_tasks, mark_size], ?_⟩
  rw [withCb_cb, markTargetHere_cb]
  have : Big s.cb (emitJmpFixup (emitAlu32rr (emitMov32ri (if e.cuRefund == 0 then s.cb
    else emitAlu64ri32 s.cb .add x64Cu (Int32.ofUInt32 e.cuRefund)) rcx e.haltPc) .xor rax rax)
    (drvTargets ir inp).epilogueTested) := inferInstance
  exact Nat.le_trans (by omega) this.le

theorem faultNext_pay (s : EmitState) (f : FaultStubTask) :
    (faultNext ir inp f s).targetOffs.size = s.targetOffs.size ∧
      s.cb.bytes.size + 1 ≤ (faultNext ir inp f s).cb.bytes.size := by
  unfold faultNext
  refine ⟨by rw [withCb_tasks, mark_size], ?_⟩
  rw [withCb_cb, markTargetHere_cb]
  have : Big s.cb (emitJmpFixup (emitMov32ri (if f.refundHigh == 0 then s.cb
    else emitAlu64ri32 s.cb .add x64Cu (Int32.ofUInt32 f.refundHigh)) rax f.faultIdx)
    (drvTargets ir inp).faultShared) := inferInstance
  exact Nat.le_trans (by omega) this.le

/-- The pending stubs pay with their code. -/
theorem ids_fault (hfit : fixedIds ir inp + inp.headers.size < 0xFFFFFFFF) :
    (sFault ir inp).targetOffs.size ≤
      fixedIds ir inp + 2 * inp.headers.size + (sFault ir inp).cb.bytes.size := by
  have h1 := owes_hot_pro ir inp inp.headers.size
  have h2 : Owes 0 (sHot ir inp) (sShared ir inp) := by
    have a : Owes 0 (sHot ir inp) (sDeopt ir inp) := by unfold sDeopt; exact owes_deopt ir inp _
    have b : Owes 0 (sDeopt ir inp) (sMid ir inp).1 := by unfold sMid; exact owes_mid ir inp _
    have c : Owes 0 (sMid ir inp).1 (sDoors ir inp).1 := by unfold sDoors; exact owes_doors ir inp _
    have d : Owes 0 (sDoors ir inp).1 (sShared ir inp) := by unfold sShared; exact owes_shared ir inp _
    exact ((a.after b).after c).after d
  have h2l := h2.le
  have hcnt : (drvPro ir inp).2 ≤ X64DirectPro.countProIds (drvPro ir inp).1 inp.headers inp.headers.size := X64DirectPro.buildDirectProMap_count_le ir inp.headers (fixedIds ir inp) hfit
  have h0 : (hotStart ir inp).targetOffs.size = fixedIds ir inp + (drvPro ir inp).2 + inp.headers.size := by
    unfold hotStart doorBound proBound
    change (Array.replicate (fixedIds ir inp + (drvPro ir inp).2 + inp.headers.size) (0 : UInt32)).size = _
    exact Array.size_replicate
  have eX : sExit ir inp = (sShared ir inp).exitStubs.toList.foldl (fun s e => exitNext ir inp e s) (sShared ir inp) := by
    unfold sExit exitPhase; rw [Array.foldl_toList]
  have eF : sFault ir inp = (sExit ir inp).faultStubs.toList.foldl (fun s f => faultNext ir inp f s) (sExit ir inp) := by
    unfold sFault faultPhase; rw [Array.foldl_toList]
  obtain ⟨x1, x2⟩ := stub_bytes _ (exitNext_pay ir inp) (sShared ir inp).exitStubs.toList (sShared ir inp)
  obtain ⟨f1, f2⟩ := stub_bytes _ (faultNext_pay ir inp) (sExit ir inp).faultStubs.toList (sExit ir inp)
  have hf : (sExit ir inp).faultStubs = (sShared ir inp).faultStubs := by
    rw [eX]; exact ((exit_step ir inp).fold_facts _ _).2.2.2.2.1
  rw [← eX] at x1 x2
  rw [← eF] at f1 f2
  rw [hf] at f2
  rw [Array.length_toList] at x2 f2
  have hp : pend (hotStart ir inp) = 0 := by unfold hotStart; rfl
  unfold sHot at h2l
  unfold pend at h1 h2l hp
  omega

end Front

#trjitt_verify_axioms ids_fault

end Trjitt.Backend.X64DriverTotal
