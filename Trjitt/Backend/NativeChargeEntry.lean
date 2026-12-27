-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.NativeChargeHeads

/-!
# Entering the charged image

Start with a call from the ABI. Neither an instruction address nor a
relation between a native register and the VM is supplied by the caller.
The prologue establishes them before the first debit.
-/
set_option autoImplicit false

namespace Trjitt.Backend.NativeCharge

open Trjitt.Sbpf Trjitt.Ir Trjitt.Ir.SkewMeter Trjitt.SkewSpan
open Trjitt.Tactics.FrameSpec TargetCfgSim
variable {ir : PackedIrProg} {sys : SyscallHandler} {p : MachPlan} {vm : VmState}

namespace X86

open MachPlanSliceProofs
open X64Emit X64IsaLemmas X64SliceSim X64BlockRun X64DriverWalk X64DriverTotal
open X64ProgramSim X64Adequacy X64Rel X64MemBetween X64ReturnSites X64OpSimCall
open X64WholeSim X64EntryLive X64LayoutProofs X64CallKit X64BranchSites X64CodeBuf
open X64HostOracle (HostSide HostCallContract)
open X64AdequacyBundle (Site Host Entered HostedState)
open PlanFlow

/-- The actual default target from the ABI to the first checked debit,
including the taken exhaustion branch. Empty entry slots trap before a
block can be entered. -/
theorem entry (q : Site) (wf : TargetIrWf ir) (canon : CanonicalPlanWf packedSemantics ir p)
    (realOp : (ir.getSlot ir.entryPc == .empty) = false)
    (fit : X64Safe.target.codeFits q (X64Safe.target.compile q ir p))
    (hw : TargetSyscallWf sys)
    (host : Host q (X64Safe.target.compile q ir p) ir.version ir.cfg sys)
    (he : EntryState ir vm) {m : HostedState} (entered : Entered host vm m) :
    ∃ i n d k t, i < p.blocks.size ∧ p.blocks[i]!.startPc.toNat = ir.entryPc ∧
      StepN host.machine n m d ∧ StepN host.machine k d t ∧
      balance d.1.1 = vm.cu.toInt ∧
      balance t.1.1 = vm.cu.toInt - (meterAt ir p i).charge ∧
      Accounts ir p.blocks (checkedMeter ir p.blocks (drvHasPro ir (drvInp p))) sys vm 0
        (.running { vm := vm }) (balance t.1.1) (-(meterAt ir p i).paid) ∧
      (Fails ir p i vm.cu.toInt → ∃ j u, StepN host.machine j t u ∧
        HaltRel q.abi .outOfCompute { vm with cu := 0, pc := 0 } u.1.1) := by
  have size : 3 * (compileX64 ir p).code.size < 2^31 := by rw [← image q]; exact fit
  have cov : X64ProgramSim.Covered ir p (X64Safe.fastOf ir) := by
    obtain rfl := canon.eq_buildBlockBounds
    exact X64PlannedCover.covered_of_planned wf (buildBlockBoundsCfg_callFlagsWf ir)
      canon.laid realOp (.of_planned_code _ _ wf.toPackedIrWf (by have := wf.slots_lt; omega) size)
  have X : Setting q.arch q.abi ir p (X64Safe.fastOf ir) host.call :=
    ⟨cov, host.serves, hw, host.wf, host.room, by rw [← image q]; exact host.fits, host.mem, hw.units⟩
  have C := entered.call
  rw [image] at C
  have h := X.cov.fits
  have hl : hotLeader ir ir.entryPc := Reach.directView_keeps ir _ wf.entryLead
  obtain ⟨i, hi, hs⟩ := reached_block cov.canon hw.pcWf (.entry he)
    (by show vm.pc < _; rw [he.pc]; exact wf.entryLt)
    (by show hotLeader ir vm.pc; rw [he.pc]; exact hl)
  replace hs : p.blocks[i]!.startPc.toNat = ir.entryPc := hs.trans he.pc
  have hs' : ((drvInp p).block i).startPc.toNat = ir.entryPc := by rw [← (X.start_eq hi).1]; exact hs
  have hent : p.entryPc.toNat = ir.entryPc := cov.canon.toMachPlanWf.entryPc_eq
  have hsz : 0 < (drvInp p).headers.size := by rw [ofPlan_headers_size]; omega
  have eA : entryAt ir p = finalAt ir p p.blocks[i]!.startPc.toNat := by
    rw [entryAt_block h X.starts hsz cov.front (by rw [hent]; exact wf.entryLt), hent, hs]
  have hin : entryAt ir p < (compileX64 ir p).code.size := by
    rw [eA, (X.start_eq hi).1]
    exact (compiled_block h X.starts (by rw [ofPlan_headers_size]; exact hi)).inside
  obtain ⟨n, t, run, live⟩ := of_execReach q.arch (compiled_entry_live
    (ret := RetAt ir p q.abi.codeBase) (thunk := ThunkAt ir p q.abi.codeBase)
    h realOp X.cfg_eq C (fun _ => hin) he.regsWf he.frames) m.1.2
  have G : Guest ir p (X64Safe.fastOf ir) sys vm vm { vm := vm } m.2 :=
    ⟨he, fun _ => entered.stack, .refl, entered.side, fun _ => he.frames, ⟨rfl, rfl⟩,
      fun _ f hf => by change f ∈ vm.frames at hf; rw [he.frames] at hf; exact absurd hf (Array.not_mem_empty f),
      fun f hf => by change f ∈ vm.frames at hf; rw [he.frames] at hf; exact absurd hf (Array.not_mem_empty f)⟩
  obtain ⟨n', d, go, door, -⟩ := X.to_door (ms := t) hi (he.pc.trans hs.symm) (by rw [← eA]; exact live)
  have zero : (meterAt ir p i).phi = 0 :=
    (X.meter.block i (by rw [ofPlan_headers_size]; exact hi)).entry_phi (.inr (by rw [start_header hi]; exact hs'))
  obtain ⟨k, u, step, _, _, sub, _, acc, _, low⟩ :=
    header X hi (k := 0) (m := (d, m.2)) (st := {vm := vm}) rfl entered.units G
      (by rw [zero, Int.neg_zero]; exact door)
  have before : balance d.1 = vm.cu.toInt :=
    X64MeterSim.boundary_toInt_exact door.1 (Int.sub_zero _).symm
      vm.cu.toBitVec.le_toInt vm.cu.toBitVec.toInt_lt
  refine ⟨i, n+n', (d, m.2), k, u, hi, hs,
    (X64Arch.stepN_oracle_of_machine q.arch host.call m.2 run).trans
      (X64Arch.stepN_oracle_of_machine q.arch host.call m.2 go), step, before, ?_, acc, low⟩
  change balance d.1 - balance u.1.1 = _ at sub
  omega

#trjitt_verify_axioms entry
end X86

namespace A64

open BitVec Trjitt.Tactics.LnsymSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Arm64ProgramSim Arm64Driver Arm64Emit Arm64MemCallProofs Arm64ProofBase Arm64Call
open Arm64HostOracle Arm64Relocation Arm64CoverCheck Arm64PlannedCover
open Arm64AdequacyBundle (Arm64Site Arm64Host Entered ArmHostedState)

/-- The ARM64 prologue reaches the block charged by the production
emitter. Recover both the physical debit and the checked potential. -/
theorem entry (q : Arm64Site) (wf : TargetIrWf ir) (canon : CanonicalPlanWf packedSemantics ir p)
    (realOp : (ir.getSlot ir.entryPc == .empty) = false)
    (fit : Arm64Safe.target.codeFits q (Arm64Safe.target.compile q ir p))
    (hw : TargetSyscallWf sys)
    (host : Arm64Host q (Arm64Safe.target.compile q ir p) ir.version ir.cfg sys)
    (he : EntryState ir vm) (units : 0 ≤ vm.cu.toInt)
    {m : ArmHostedState} (entered : Entered host vm m) :
    ∃ i n d k t, i < p.blocks.size ∧ p.blocks[i]!.startPc.toNat = ir.entryPc ∧
      StepN host.machine n m d ∧ StepN host.machine k d t ∧
      balance d.1 = vm.cu.toInt ∧
      balance t.1 = vm.cu.toInt - p.blocks[i]!.blockMaxCu.toNat ∧
      Accounts ir p.blocks (checkedMeter ir p.blocks (Arm64Meter.callee ir)) sys vm 0
        (.running { vm := vm }) (balance t.1) (-(p.blocks[i]!.blockMaxCu.toNat : Int)) ∧
      (observes (X64Emit.Meter.scanOf ir (Arm64Meter.headers p)[i]!).1 →
        balance t.1 = vm.cu.toInt - (Arm64Meter.plan ir p)[i]!.paid) := by
  have fits : outputB ir p = true :=
    fit.2.elim (outputB_of_small wf canon.laid) fun k => k _ _ rfl
  have X : Setting ir p host.call q.base q.fb :=
    { cov := covered_of_laid wf canon.laid realOp fits
      serves := host.serves, img := by rw [← image q]; exact host.img
      wf := host.wf, room := host.room, deep := fun _ => host.deep
      place := fun _ => host.place, sysWf := hw }
  have hat := entered.at'
  rw [image] at hat
  obtain ⟨i, hi, hs, hE⟩ := X.cov.entry
  obtain ⟨w, z, ext⟩ := X.cov.fits.prologue
  have hv := vers X
  rw [hv.1, hv.2] at ext
  obtain ⟨n, d, L, run, rel, ha, I, C⟩ := prologue_entry_linked (i := 0) X.cov.reloc
    (stk ir p q.base fun _ => false) p.hasInternalCalls wf.noGaps entered.call he.frames w z ext hat
  have A : AtBlock ir p host.env q.base (r (.GPR 31#5) m.1) q.ra q.fb i {vm := vm} d := by
    refine ⟨hi, he.pc.trans hs.symm, rel, ?_, ?_, C, he.regsWf, rfl⟩
    · show AtWord q.base (Arm64Driver.image ir p) (wordOf (fin ir p).2 i.toUInt32) d
      rw [← hE]; exact ha
    · rw [hv.1, hv.2]; exact ⟨_, _, I, by rw [he.frames]; exact .nil⟩
  obtain ⟨k, u, step, _, _, diff, _, acc, exactAt⟩ :=
    header q X (canonicalPlan_blockMaxCu_pos wf canon) A (vm := vm) (k := 0) rfl units
  have before : balance d = vm.cu.toInt := (read rel units (by decide)).trans (Int.sub_zero _)
  exact ⟨i, n, (d, m.2), k, (u, m.2), hi, hs, stepN_oracle host.call m.2 run,
    stepN_oracle host.call m.2 step, before, show balance u = _ by omega, acc, exactAt⟩

#trjitt_verify_axioms entry
end A64
end Trjitt.Backend.NativeCharge
