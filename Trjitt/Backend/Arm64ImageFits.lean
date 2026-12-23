import Trjitt.Backend.Arm64RelocIds
import Trjitt.Backend.Arm64CoverCheck

/-!
# Every ARM64 image below 1 MiB passes the check of the compiler's output

`outputB_of_small`: the branches reach (`relocOk_of_planned`), the tables are small (`fits_of_code`), and the planner's entry block starts
at the program's entry (`planned_entry`).
-/

namespace Trjitt.Backend.Arm64CoverCheck

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Relocation Trjitt.Backend.PlanFlow
open Trjitt.Backend.Arm64ProgramSim
open_private Trjitt.Backend.findEntryBlockLoop from Trjitt.Backend.MachPlan

set_option autoImplicit false

theorem find_entry (bs : Array MachBlock) (e : Nat) : ∀ (n i : Nat), (∃ j, i ≤ j ∧ j < i + n ∧ bs[j]!.startPc.toNat = e) →
    ∃ j, j < i + n ∧ bs[j]!.startPc.toNat = e ∧ findEntryBlockLoop bs e n i = j.toUInt32
  | 0, i, ⟨j, h1, h2, _⟩ => by omega
  | n + 1, i, ⟨j, h1, h2, h3⟩ => by
    unfold findEntryBlockLoop
    by_cases h : bs[i]!.startPc.toNat = e
    · exact ⟨i, by omega, h, ite_eq_left (beq_iff_eq.mpr h)⟩
    · rw [ite_eq_right (fun h' => h (beq_iff_eq.mp h'))]
      obtain ⟨k, k1, k2, k3⟩ := find_entry bs e n (i + 1) ⟨j, by
        rcases Nat.lt_or_ge i j with h' | h'
        · omega
        · exact absurd (by rwa [show j = i by omega] at h3) h, by omega, h3⟩
      exact ⟨k, by omega, k2, k3⟩

variable {ir : PackedIrProg} {plan : MachPlan}

/-- **The entry block starts at the entry.** -/
theorem planned_entry (wf : TargetIrWf ir) (canon : CanonicalPlanWf packedSemantics ir plan) (hb : plan.blocks.size < 2 ^ 32) :
    plan.entryBlockId.toNat < plan.blocks.size ∧ plan.blocks[plan.entryBlockId.toNat]!.startPc.toNat = ir.entryPc := by
  let vm : VmState := { (default : VmState) with regs := Array.replicate 11 0, pc := ir.entryPc, frames := #[] }
  have S : EntryState ir vm := ⟨by show 11 ≤ (Array.replicate 11 (0 : UInt64)).size; simp, rfl, rfl⟩
  obtain ⟨i, hi, hs⟩ := reached_block canon.laid defaultSyscallHandler_pcWf (.entry S) wf.toPackedIrWf.entryLt (Reach.directView_keeps ir _ wf.toPackedIrWf.entryLead)
  obtain ⟨cfgS, -, rfl⟩ := canon.canonical_eq
  obtain ⟨j, j1, j2, j3⟩ := find_entry (buildMachPlan ir cfgS).blocks ir.entryPc (buildMachPlan ir cfgS).blocks.size 0 ⟨i, Nat.zero_le _, by omega, hs⟩
  have e : (buildMachPlan ir cfgS).entryBlockId = j.toUInt32 := j3
  rw [e, small_id (by omega)]
  exact ⟨by omega, j2⟩

theorem code_size (N : NoShare ir plan) : (compileArm64 ir plan).code.size = (fin ir plan).1.bytes.size := by
  show (applyArm64Fixups (compileArm64Full ir plan).1 (compileArm64Full ir plan).2).size = _
  unfold compileArm64Full
  rw [body_phases N]
  exact applyArm64Fixups_size _ _

/-- **An image below 1 MiB passes.** -/
theorem outputB_of_small (wf : TargetIrWf ir) (canon : CanonicalPlanWf packedSemantics ir plan) (N : NoShare ir plan) (h : (compileArm64 ir plan).code.size < 2 ^ 20) :
    outputB ir plan = true := by
  rw [code_size N] at h
  obtain ⟨cfgS, C, hp⟩ := canon.canonical_eq
  have F := fits_of_code C.rpoOrder_empty wf hp (Nat.lt_trans h (by decide))
  obtain ⟨e1, e2⟩ := planned_entry wf canon (by have := F.blocks; omega)
  unfold outputB
  rw [body_phases N]
  simp only [outputOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨Nat.lt_trans h (by decide), F.ids⟩, relocOk_of_planned C.rpoOrder_empty wf hp h⟩, e1⟩, e2⟩

#trjitt_verify_axioms planned_entry
#trjitt_verify_axioms outputB_of_small

end Trjitt.Backend.Arm64CoverCheck
