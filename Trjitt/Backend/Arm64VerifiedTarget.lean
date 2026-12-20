import Trjitt.Backend.Arm64MemCallProofs
import Trjitt.Backend.TargetAdequacy

/-!
# ARM64 entry, execution and metering

A reachable block with the wrong debit distinguishes the structural plan
contract from the native execution contract. Both tests below use the same
verified source, stack, context, return address, and production compiler.
-/

namespace Trjitt.Backend

/-- The ARM64 code, context, stack and return addresses at the ABI boundary. -/
structure Arm64Arch where
  base : BitVec 64
  ctx : BitVec 64
  sp : BitVec 64
  ret : BitVec 64

namespace Arm64Target

open Trjitt.Sbpf Trjitt.Ir Trjitt.EndToEnd Trjitt.CAbiExports
open Arm64MemCallProofs Arm64MemCallProofs.MovExit Arm64ProofBase Arm64ExtStepper Arm64Emit
open Trjitt.Emit.Arm64Stepper Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim

theorem ir_wf : PackedIrWf ir :=
  cabiOptPass.wf _ (verifyProgramWithConfig_liftWithRaw_wf _ _ _ _ _ accepted)

theorem leaders : LeadersWf ir plan := by
  apply buildMachPlan_leadersWf _ ir_wf
  unfold ir
  rw [cabiOptPass_numSlots_eq]
  change program.numSlots < 2^32
  decide +kernel

theorem valid_entry : EntryState ir nonVacSbpfVm0 := by
  refine ⟨by simp [RegsWf, nonVacSbpfVm0], ?_, rfl⟩
  unfold ir
  rw [cabiOptPass.entryPc_eq]
  change nonVacSbpfVm0.pc = program.entryPc
  decide +kernel

/-- Only the debit changes. The block, slices, PC map inputs, and all
    source instructions remain the same. -/
def undercharged := TargetAdequacy.setCost plan 1

theorem undercharged_leaders : LeadersWf ir undercharged :=
  TargetAdequacy.setCost_leadersWf leaders 1

def artifact := compileArm64 ir undercharged
def initial := entry artifact.code
def steps := artifact.pcOffsets[0]!.toNat / 4 + 20
def finalState := runSteps stepi_arm64_ext steps initial

/-- Check the return boundary only, stopping before the instruction at
    the caller's return address. -/
def beforeReturn : Nat → ArmState → Bool
  | 0, _ => true
  | k+1, s => r .PC s != 0x80000#64 && beforeReturn k (stepi_arm64_ext s)

theorem beforeReturn_sound {n : Nat} {s : ArmState} (h : beforeReturn n s = true)
    {k : Nat} (hk : k < n) : r .PC (runSteps stepi_arm64_ext k s) ≠ 0x80000#64 := by
  induction n generalizing k s with
  | zero => omega
  | succ n ih =>
    simp only [beforeReturn, Bool.and_eq_true, bne_iff_ne] at h
    cases k with
    | zero => exact h.1
    | succ k => exact ih h.2 (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem metering_trace :
    artifact.code.size < 65536 ∧ beforeReturn steps initial = true ∧
    stopped .ok { result with cu := 99 } finalState ∧
    r .ERR (stepi_arm64_ext finalState) ≠ .None := by
  unfold stopped haltRel contextRegs
  decide +kernel

theorem loaded : CodeBuf.LoadedArm64 initial 0x10000#64 artifact.code ∧
    contextRegs 0x20000#64 initial nonVacSbpfVm0 :=
  ⟨entry_loaded _ (Nat.lt_trans metering_trace.1 (by decide)), entry_context _⟩

theorem error_persists {s : ArmState} (h : r .ERR s ≠ .None) :
    stepi_arm64_ext s = s := by
  change read_err s ≠ .None at h
  unfold stepi_arm64_ext
  cases he : read_err s <;> first | rfl | exact False.elim (h he)

/-- The return address is reached exactly once with ERR clear.
    Taking additional steps cannot repair the CU discrepancy. -/
theorem no_metered_return (k : Nat) (t : ArmState)
    (run : StepN arm64HostMachine k initial t)
    (ok : r .ERR t = .None) (ret : r .PC t = 0x80000#64)
    (cu : read_mem_bytes 8 (0x20000#64 + 88#64) t = result.cu.toBitVec) : False := by
  have eq := stepN_arm64HostMachine_iff_runSteps.mp run
  subst t
  obtain ⟨_,early,stop,fault⟩ := metering_trace
  by_cases lt : k < steps
  · exact beforeReturn_sound early lt ret
  by_cases same : k = steps
  · subst k
    have wrong : read_mem_bytes 8 (0x20000#64 + 88#64) finalState = (99 : Int64).toBitVec :=
      stop.2.2.2.1.2
    exact (show (99 : Int64).toBitVec ≠ result.cu.toBitVec by decide +kernel) (wrong.symm.trans cu)
  have later (n : Nat) : runSteps stepi_arm64_ext (steps + 1 + n) initial =
      stepi_arm64_ext finalState := by
    induction n with
    | zero => exact runSteps_add_one _ _ _
    | succ n ih =>
      rw [← Nat.add_assoc, runSteps_add_one, ih, error_persists fault]
  rw [show k = steps + 1 + (k - (steps + 1)) by omega, later] at ok
  exact fault ok

/-- Any packed simulation for this well-formed plan must exclude the
    actual initialized image or fail to observe a successful ABI return. -/
theorem undercharged_no_simulation
    (sim : PackedSegmentSimSpec arm64HostMachine packedSemantics ir defaultSyscallHandler)
    (enter : sim.entryRel start initial)
    (observe : ∀ t, sim.haltRel .ok result t →
      r .ERR t = .None ∧ r .PC t = 0x80000#64 ∧
      read_mem_bytes 8 (0x20000#64 + 88#64) t = result.cu.toBitVec) : False := by
  obtain ⟨k,t,_,run,halt⟩ := TargetCfgSim.packedSegmentSim_whole_run_exact sim 8
    nonVacSbpfVm0 initial enter packed_run (Or.inl (by decide))
  obtain ⟨ok,ret,cu⟩ := observe t halt
  exact no_metered_return k t run ok ret cu

def arch : Arm64Arch := ⟨0x10000#64, 0x20000#64, 0x40000#64, 0x80000#64⟩

/-- Naive unmetered simulation contract quantifying over arbitrary `LeadersWf` / `MachPlanWf`
    plans without `CanonicalPlanWf` block-cost metering. Even requiring entry only for one
    legal initial VM and observing only successful return, error flag, and remaining CU is
    mathematically impossible without the metering obligation in `CanonicalPlanWf`. -/
structure UnmeteredVerifiedTarget where
  hostMachine : Arm64Arch → HostMachine ArmState
  compile     : Arm64Arch → PackedIrProg → MachPlan → CompiledArtifact
  compile_sim :
    ∀ (a : Arm64Arch) (p : PackedIrProg) (q : MachPlan) (sys : SyscallHandler),
      PackedIrWf p →
      MachPlanWf p q →
      SyscallPcWf sys →
      PackedSegmentSimSpec (hostMachine a) packedSemantics p sys

def Adequate (vt : UnmeteredVerifiedTarget) : Prop :=
  vt.hostMachine arch = arm64HostMachine ∧
  vt.compile arch = compileArm64 ∧
  ∀ p q (hp : PackedIrWf p) (hq : LeadersWf p q),
    EntryState p nonVacSbpfVm0 →
    let code := (vt.compile arch p q).code
    CodeBuf.LoadedArm64 (entry code) arch.base code →
    contextRegs arch.ctx (entry code) nonVacSbpfVm0 →
    let sim := vt.compile_sim arch p q defaultSyscallHandler hp hq.toMachPlanWf
      defaultSyscallHandler_pcWf
    sim.entryRel {vm := nonVacSbpfVm0} (entry code) ∧
    ∀ vm t, sim.haltRel .ok vm t →
      r .ERR t = .None ∧ r .PC t = arch.ret ∧
      read_mem_bytes 8 (arch.ctx + 88#64) t = vm.cu.toBitVec

theorem no_universal_adequacy (vt : UnmeteredVerifiedTarget) :
    ¬ Adequate vt := by
  rintro ⟨hm,hc,all⟩
  have h := all ir undercharged ir_wf undercharged_leaders valid_entry
  rw [hc] at h
  obtain ⟨enter,observe⟩ := h loaded.1 loaded.2
  let sim := vt.compile_sim arch ir undercharged defaultSyscallHandler ir_wf
    undercharged_leaders.toMachPlanWf defaultSyscallHandler_pcWf
  obtain ⟨k,t,_,run,halt⟩ := TargetCfgSim.packedSegmentSim_whole_run_exact sim 8
    nonVacSbpfVm0 initial enter packed_run (Or.inl (by decide))
  rw [hm] at run
  obtain ⟨ok,ret,cu⟩ := observe result t halt
  exact no_metered_return k t run ok ret cu

/-- The canonical production plan `buildMachPlan ir (buildBlockBoundsCfg ir)` satisfies
    `CanonicalPlanWf`, whereas the undercharged `setCost plan 1` counterexample is rejected! -/
theorem canonical_plan_wf : CanonicalPlanWf packedSemantics ir plan := by
  apply buildMachPlan_canonicalWf _ ir_wf
  unfold ir
  rw [cabiOptPass_numSlots_eq]
  change program.numSlots < 2^32
  decide +kernel

theorem undercharged_not_canonical : ¬ CanonicalPlanWf packedSemantics ir undercharged := by
  intro hcanon
  have heq : undercharged = plan := hcanon.eq_buildBlockBounds
  have hcu : undercharged.blocks[0]!.blockMaxCu = plan.blocks[0]!.blockMaxCu :=
    congrArg (fun p : MachPlan => p.blocks[0]!.blockMaxCu) heq
  exact (show undercharged.blocks[0]!.blockMaxCu ≠ plan.blocks[0]!.blockMaxCu by decide +kernel) hcu

#trjitt_verify_axioms no_universal_adequacy
#trjitt_verify_axioms canonical_plan_wf
#trjitt_verify_axioms undercharged_not_canonical
#trjitt_verify_axioms loaded
#trjitt_verify_axioms error_persists
#trjitt_verify_axioms no_metered_return
#trjitt_verify_axioms undercharged_no_simulation
#trjitt_verify_axioms ir_wf
#trjitt_verify_axioms leaders
#trjitt_verify_axioms valid_entry
#trjitt_verify_axioms undercharged_leaders
#trjitt_verify_axioms beforeReturn_sound
#trjitt_verify_axioms metering_trace

end Arm64Target

end Trjitt.Backend
