import Trjitt.Backend.Arm64ColdMidList
import Trjitt.Backend.X64ColdPool

/-!
# The emitter writes the listed block ends
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas

open_private Trjitt.Backend.Arm64ColdStepper.emitArm64ColdCase Trjitt.Backend.Arm64ColdStepper.emitArm64ReloadGuestRegs
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdAlu64Cases Trjitt.Backend.Arm64ColdStepper.emitArm64ColdAlu32Cases
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdMemAndEndianCases Trjitt.Backend.Arm64ColdStepper.emitArm64RefreshFrameTop
  Trjitt.Backend.Arm64ColdStepper.emitArm64MidCallPush Trjitt.Backend.Arm64ColdStepper.emitArm64ColdJccDispatch
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdMidCases from Trjitt.Backend.Arm64ColdStepper

set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

theorem mid_run (q : Out) (mc : Arm64ColdMidConfig) (l : Nat → UInt32) :
    emitArm64ColdMidCases q mc (l 16) (l 17) (l 18) (l 19) (l 20) (l 21) (l 22) (l 23) (l 24) =
      exitS (l 20) mc.helperCalleeRet (runCases (jccS true coldOpcJcc32 (l 16) (l 17) (jccS false coldOpcJcc64 (l 16) (l 17) (runCases q (midA (l 22) (l 16))))) (midB mc l)) := by
  have e1 := funext (callImm_code mc (l 22) (l 23))
  have e2 := funext (callReg_code mc (l 23) (l 24))
  have h1 : codeOf (callSysL mc.helperSyscall (l 21)) = fun b => codeOf (callSysL mc.helperSyscall (l 21)) b := rfl
  obtain ⟨ver, cfg, numSlots, hs, hR, hC, hS, t0, t1, t2, t3, t4⟩ := mc
  cases hs <;> unfold midB runCases <;>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Bool.false_eq_true, ↓reduceIte] <;> rw [← e1, ← e2] <;> clear e1 e2 h1 <;> kernel_rfl

theorem midB_plain (mc : Arm64ColdMidConfig) (l : Nat → UInt32) : ∀ x ∈ midB mc l, plain x.body = true := by
  intro x hx
  unfold midB at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | hx | rfl
  · exact callImm_plain _ _ _
  · split at hx
    · rw [List.mem_singleton.mp hx]; rfl
    · cases hx
  · exact callReg_plain _ _ _

/-- The labels the cases use up. -/
def midCount (mc : Arm64ColdMidConfig) (l : Nat → UInt32) : Nat := 26 + (midB mc l).length + 1

/-- **The emitter writes the listed cases.** -/
theorem mid_eq {n c : Nat} {q : Out} (h : q.2.size = n + c) (mc : Arm64ColdMidConfig) (l : Nat → UInt32) :
    emitArm64ColdMidCases q mc (l 16) (l 17) (l 18) (l 19) (l 20) (l 21) (l 22) (l 23) (l 24) = emitL n (midL n c mc l) q ∧
    (emitL n (midL n c mc l) q).2.size = n + (c + midCount mc l) := by
  rw [mid_run]
  obtain ⟨a1, b1⟩ := cases_eq (n := n) (midA (l 22) (l 16)) h (List.all_eq_true.mp (show (midA (l 22) (l 16)).all (fun x => plain x.body) = true from rfl))
  rw [a1] at b1 ⊢
  obtain ⟨a2, b2⟩ := jccCase_eq false coldOpcJcc64 (l 16) (l 17) b1
  unfold jccS
  rw [a2]
  obtain ⟨a3, b3⟩ := jccCase_eq true coldOpcJcc32 (l 16) (l 17) b2
  rw [a3]
  obtain ⟨a4, b4⟩ := cases_eq (n := n) (midB mc l) b3 (midB_plain mc l)
  rw [a4] at b4 ⊢
  obtain ⟨a5, b5⟩ := exit_eq (l 20) mc.helperCalleeRet b4
  rw [a5]
  unfold midL midCount
  rw [emitL_append, emitL_append, emitL_append, emitL_append]
  exact ⟨rfl, b5.trans (by show n + (c + 2 + 12 + 12 + _ + 1) = _; omega)⟩

#trjitt_verify_axioms mid_eq

end Trjitt.Backend.Arm64Cold
