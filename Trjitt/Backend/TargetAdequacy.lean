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

/-- Equivalence between `Reach.Runs` and generic `PackedRuns packedSemantics`. -/
theorem reachRuns_iff_packedRuns {p : PackedIrProg} {sys : SyscallHandler} {s : PackedIrState} :
    Reach.Runs p sys s ↔ PackedRuns packedSemantics p sys s := by
  constructor
  · intro h
    induction h with
    | entry he => exact .entry he
    | next _ hst ih => exact .next ih hst
    | span _ hst ih => exact .span ih hst
  · intro h
    induction h with
    | entry he => exact .entry he
    | next _ hst ih => exact .next ih hst
    | span _ hst ih => exact .span ih hst

/-- Every `CanonicalPlanWf` plan satisfies `LeadersWf`. -/
theorem CanonicalPlanWf.toLeadersWf {p : PackedIrProg} {plan : MachPlan}
    (h : CanonicalPlanWf packedSemantics p plan) : LeadersWf p plan where
  toMachPlanWf := h.toMachPlanWf
  emitted hsys run lt lead := h.emitted hsys (reachRuns_iff_packedRuns.mp run) lt lead

/-- `FastFrontend.buildBlockBoundsCfg` satisfies `CallFlagsWf` universally. -/
theorem buildBlockBoundsCfg_callFlagsWf (p : PackedIrProg) :
    CallFlagsWf p (FastFrontend.buildBlockBoundsCfg p) := by
  have h := FastFrontend.buildBlockBoundsCfg_callFlags_iff p
  exact ⟨h.1, h.2.1, h.2.2, rfl, rfl, rfl, rfl⟩

/-- Every `CanonicalPlanWf` plan equals `buildMachPlan p (FastFrontend.buildBlockBoundsCfg p)`. -/
theorem CanonicalPlanWf.eq_buildBlockBounds {S : PackedSemantics} {p : PackedIrProg} {plan : MachPlan}
    (h : CanonicalPlanWf S p plan) :
    plan = buildMachPlan p (FastFrontend.buildBlockBoundsCfg p) := by
  obtain ⟨cfg, hcfg, rfl⟩ := h.canonical_eq
  exact buildMachPlan_unique_of_callFlagsWf hcfg (buildBlockBoundsCfg_callFlagsWf p)

/-- **Canonical Plan Well-Formedness of `buildMachPlan p (buildBlockBoundsCfg p)`:**
    Proves that the production lowering plan simultaneously satisfies `MachPlanWf`,
    `p.numSlots < 2^32`, reachable leader coverage (`emitted`), and `CallFlagsWf`
    canonical provenance (uniquely fixing exact `blockMaxCu` metering on every block!). -/
theorem buildMachPlan_canonicalWf (p : PackedIrProg) (hp : PackedIrWf p)
    (small : p.numSlots < 2^32) :
    CanonicalPlanWf packedSemantics p (buildMachPlan p (FastFrontend.buildBlockBoundsCfg p)) where
  toMachPlanWf := FastFrontend.buildMachPlan_blockBounds_wf p hp small
  numSlots_lt  := small
  emitted hsys run lt lead :=
    (buildMachPlan_leadersWf p hp small).emitted hsys (reachRuns_iff_packedRuns.mpr run) lt lead
  canonical_eq := ⟨FastFrontend.buildBlockBoundsCfg p, buildBlockBoundsCfg_callFlagsWf p, rfl⟩

/-- The planner's summary of `p` with a layout hint: the start slots of the blocks that shall come first. -/
def laidCfg (p : PackedIrProg) (order : Array UInt32) : CfgSummary :=
  { FastFrontend.buildBlockBoundsCfg p with rpoOrder := order }

/-- **The plan in the order of any hint is well-formed.** -/
theorem buildMachPlan_laidWf (p : PackedIrProg) (hp : PackedIrWf p) (small : p.numSlots < 2 ^ 32) (order : Array UInt32) :
    LaidPlanWf packedSemantics p (buildMachPlan p (laidCfg p order)) where
  toMachPlanWf := buildMachPlan_wf p _ hp small
  numSlots_lt := small
  laid_eq := ⟨laidCfg p order, buildBlockBoundsCfg_callFlagsWf p, rfl⟩

#trjitt_verify_axioms buildMachPlan_laidWf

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
#trjitt_verify_axioms reachRuns_iff_packedRuns
#trjitt_verify_axioms CanonicalPlanWf.toLeadersWf
#trjitt_verify_axioms buildBlockBoundsCfg_callFlagsWf
#trjitt_verify_axioms CanonicalPlanWf.eq_buildBlockBounds
#trjitt_verify_axioms buildMachPlan_canonicalWf
#trjitt_verify_axioms TargetAdequacy.setCost_leadersWf

end Trjitt.Backend
