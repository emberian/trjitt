-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64ColdTextStep
import Trjitt.Backend.Arm64SliceHead
import Trjitt.Backend.Arm64ColdBlock
import Trjitt.Backend.X64PlannedCover

/-!
# What the cold paths serve

`cold_served`: a covered program gets all it asks of the cold paths. A guest that cannot pay for a block (`failed_block`), a slice whose window check failed (`headed`), and the program's text behind an
indirect call (`Covered.text`). No part of it is a check.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.ColdOp Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64CoverCheck
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.X64DriverTotal

set_option autoImplicit false

variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}
  {O : ExitCode → VmState → ArmState × X64HostOracle.HostSide → Prop}

/-! ## Indirect calls -/

/-- What x86-64 asks of the text behind an indirect call is what ARM64 asks. -/
theorem textOk_of_mid {plan : MachPlan} (M : MidOk ir plan) : TextOk ir plan := by
  have hsz := (X64PlannerCover.targets_size plan).symm.trans M.targets.size
  refine ⟨⟨hsz, by have := M.small; omega, fun pc hpc hl he => ?_, fun pc hpc hl he => ?_⟩, fun pc hpc hc => (back_split (M.calls pc hpc hc)).1, fun pc hpc hl he i hi => ?_⟩
  · have h := M.targets.empty pc hpc hl he
    rw [X64PlannerCover.targets_at _ (by omega)] at h
    revert h
    cases plan.callxTable[pc]! with
    | invalidTarget => exact fun _ => rfl
    | directLeader id => intro h; exact absurd (show id.toNat + 1 = 0 from h) (by omega)
    | coldMidBlock q c => intro h; exact absurd (show X64Stream.midBase + q.toNat = 0 from h) (by unfold X64Stream.midBase; omega)
  · have h := M.targets.interior pc hpc hl he
    rw [X64PlannerCover.targets_at _ (by omega)] at h
    revert h
    cases plan.callxTable[pc]! with
    | invalidTarget => intro h; exact absurd (show 0 = X64Stream.midBase + pc from h) (by unfold X64Stream.midBase; omega)
    | directLeader id =>
      intro h
      have := id.toNat_lt
      exact absurd (show id.toNat + 1 = X64Stream.midBase + pc from h) (by unfold X64Stream.midBase; omega)
    | coldMidBlock q c => intro h; exact ⟨q, c, rfl, by have : X64Stream.midBase + q.toNat = X64Stream.midBase + pc := h; omega⟩
  · have h := M.words pc hpc hl he i hi
    unfold X64ReturnSites.wordB at h
    unfold textB
    rw [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h := h.2
    cases i with
    | callImm t =>
      have h : (decide (t < 2 ^ 32) && _) = true := h
      rw [Bool.and_eq_true] at h
      show (decide (t < 2 ^ 32) && afterB ir (pc + 1)) = true
      rw [h.1, (back_split h.2).1]; rfl
    | callReg r => exact (back_split h).1
    | _ => exact h

/-- **The text behind an indirect call** is what the stepper asks for, in every covered program. -/
theorem _root_.Trjitt.Backend.Arm64ProgramSim.Covered.text (C : Covered ir plan) (hc : CallxLive ir plan) : TextOk ir plan := by
  obtain ⟨cfgS, flags, e⟩ := C.plan_eq
  subst e
  exact textOk_of_mid (X64PlannedCover.mid_of_planned C.wf flags C.start hc)

theorem _root_.Trjitt.Backend.Arm64ProgramSim.Headed.mono {O' : ExitCode → VmState → ArmState × X64HostOracle.HostSide → Prop} {isl : Arm64Island} {i : Nat} {t : Arm64Driver.HotSt} {k : Nat} {st : PackedIrState} {m : ArmState × X64HostOracle.HostSide}
    (h : Headed O' ir plan H base sp ra fb isl i t k st m) (hO : ∀ {code vm t}, O' code vm t → O code vm t) : Headed O ir plan H base sp ra fb isl i t k st m := by
  obtain ⟨n, u, run, h | h | h | ⟨code, vm, hd, n', v, h1, h2, h3⟩⟩ := h
  · exact ⟨n, u, run, .inl h⟩
  · exact ⟨n, u, run, .inr (.inl h)⟩
  · exact ⟨n, u, run, .inr (.inr (.inl h))⟩
  · exact ⟨n, u, run, .inr (.inr (.inr ⟨code, vm, hd, n', v, h1, h2, hO h3⟩))⟩

/-- **A covered program gets all it asks of the cold paths.** -/
theorem cold_served (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) : ColdTo O ir plan H base sp ra fb (fun st s => InText ir plan env base sp ra fb st s) :=
  cold_of X hO (fun i hi => (failed_block X hi).mono fun h => hO.failed h.1 h.2) (fun G A hc => (headed X G A hc).mono fun h => hO.failed h.1 h.2) X.cov.text

#trjitt_verify_axioms Trjitt.Backend.Arm64ProgramSim.Covered.text
#trjitt_verify_axioms cold_served

end Trjitt.Backend.Arm64Cold
