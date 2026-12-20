import Trjitt.Backend.ReachProofs
import Trjitt.Backend.TargetCfgSim

/-!
# Coverage of native entry points

`MachPlanWf.blocks_cov` constrains the blocks present in the plan. It does
not require the plan to contain any blocks. The converse for reachable
leaders is needed when entering the first block and after control transfers.
-/

namespace Trjitt.Backend

open Trjitt.Sbpf Trjitt.Ir TargetCfgSim

structure LeadersWf (ir : PackedIrProg) (plan : MachPlan) : Prop extends MachPlanWf ir plan where
  emitted : ∀ {sys : SyscallHandler} {s : PackedIrState}, SyscallPcWf sys →
    Reach.Runs ir sys s → s.vm.pc < ir.numSlots → ir.isLeader s.vm.pc = true →
    ∃ b ∈ plan.blocks.toList, b.startPc.toNat = s.vm.pc

theorem buildMachPlan_leadersWf (p : PackedIrProg) (hp : PackedIrWf p)
    (small : p.numSlots < 2^32) :
    LeadersWf p (buildMachPlan p (FastFrontend.buildBlockBoundsCfg p)) where
  toMachPlanWf := FastFrontend.buildMachPlan_blockBounds_wf p hp small
  emitted hsys run lt lead := Reach.runs_emitted small hsys run lt lead

theorem LeadersWf.find {p plan} (h : LeadersWf p plan)
    {sys : SyscallHandler} {s : PackedIrState} (hsys : SyscallPcWf sys)
    (run : Reach.Runs p sys s) (lt : s.vm.pc < p.numSlots) (lead : p.isLeader s.vm.pc = true) :
    ∃ b, findMachBlock plan s.vm.pc = some b ∧ b.startPc.toNat = s.vm.pc ∧
      s.vm.pc < b.endPc.toNat ∧ b.endPc.toNat ≤ p.numSlots := by
  cases hf : findMachBlock plan s.vm.pc with
  | none =>
    obtain ⟨b,hm,hs⟩ := h.emitted hsys run lt lead
    exact False.elim (List.find?_eq_none.mp hf b hm (beq_iff_eq.mpr hs))
  | some b =>
    obtain ⟨hs,hl,hu,_⟩ := findMachBlock_some_wf h.toMachPlanWf hf
    exact ⟨b,rfl,hs,hs ▸ hl,hu⟩

theorem LeadersWf.entry {p plan} (h : LeadersWf p plan) (hp : PackedIrWf p)
    {vm : VmState} (he : EntryState p vm) :
    ∃ b, findMachBlock plan vm.pc = some b ∧ b.startPc.toNat = vm.pc ∧
      vm.pc < b.endPc.toNat ∧ b.endPc.toNat ≤ p.numSlots :=
  h.find (s := {vm}) defaultSyscallHandler_pcWf (.entry he)
    (he.pc.symm ▸ hp.entryLt) (he.pc.symm ▸ hp.entryLead)

namespace TargetAdequacy

/-- A change in block cost leaves both directions of leader coverage
    unchanged. This is used to test the independent metering obligation. -/
def setCost (plan : MachPlan) (cost : UInt32) : MachPlan :=
  { plan with blocks := plan.blocks.map fun b => { b with blockMaxCu := cost } }

theorem setCost_leadersWf {ir plan} (h : LeadersWf ir plan) (cost : UInt32) :
    LeadersWf ir (setCost plan cost) where
  version_eq := h.version_eq
  cfg_eq := h.cfg_eq
  entryPc_eq := h.entryPc_eq
  numSlots_eq := h.numSlots_eq
  blocks_cov := by
    intro b hb
    simp only [setCost, Array.toList_map, List.mem_map] at hb
    obtain ⟨old,hm,rfl⟩ := hb
    exact h.blocks_cov old hm
  emitted := by
    intro sys st hs run lt lead
    obtain ⟨old,hm,hpc⟩ := h.emitted hs run lt lead
    refine ⟨{old with blockMaxCu := cost},?_,hpc⟩
    simp only [setCost, Array.toList_map]
    exact List.mem_map_of_mem hm

end TargetAdequacy

#trjitt_verify_axioms buildMachPlan_leadersWf
#trjitt_verify_axioms LeadersWf.find
#trjitt_verify_axioms LeadersWf.entry
#trjitt_verify_axioms TargetAdequacy.setCost_leadersWf

end Trjitt.Backend
