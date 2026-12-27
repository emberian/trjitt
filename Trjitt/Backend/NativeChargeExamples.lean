-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.NativeChargeEntry
import Trjitt.Backend.NativeChargeRun

/-! # ABI witnesses for meter observations on compiled programs -/

set_option autoImplicit false
namespace Trjitt.Backend.NativeCharge

open Trjitt.Sbpf Trjitt.Ir Trjitt.Ir.SkewMeter TargetCfgSim
open X64ProgramWitness (charge charge_register charge_wf)

private def input (ir : PackedIrProg) : VmState :=
  { witnessVm 0 0 200 with
    pc := ir.entryPc
    mem := canonicalStackGuestMem ir.version (ir.cfg.maxCallDepth * ir.cfg.stackFrameSize) }

namespace X86

open X64DriverTotal
open X64DriverTotal.Covered (ir plan shape front fits)
open X64EntryLive X64Adequacy X64HostOracle X64BlockRun X64LayoutProofs X64Emit X64CodeBuf
open X64OpSimCall (oracleEnv)
open X64AdequacyBundle (Site Entered Host HostedState stackOk_canonical)
open Trjitt.Tactics.FrameSpec

private def site : Site := ⟨X64Target.arch, callAbi ir.cfg.maxCallDepth⟩

private theorem size : (X64Safe.target.compile site ir plan).code.size < 2^24 := by
  obtain ⟨_, _, _, _, _, h1, h2, _⟩ := shape
  obtain ⟨a, b, c, d, e, f, g⟩ := front
  have h := (size_of_small ir plan h1 h2 a b c d e f g).1
  rw [X86.image site, X64LayoutProofs.compileX64_code]
  exact Nat.lt_of_le_of_lt (finalize_size_le (wf_compiled fits) (compileX64CodeBuf ir plan).2
    (mkFixedTargets ir.numSlots).pcTable) h

set_option maxRecDepth 8192 in
/-- The compiled optimized branch example, from a real ABI entry through
its first checked header, with enough units to rule out the low branch. -/
theorem first_debit :
    ∃ (host : Host site (X64Safe.target.compile site ir plan) ir.version ir.cfg charge)
      (m : HostedState) (i n : Nat) (d : HostedState) (k : Nat) (t : HostedState), Entered host (input ir) m ∧
      i < plan.blocks.size ∧ plan.blocks[i]!.startPc.toNat = ir.entryPc ∧
      StepN host.machine n m d ∧ StepN host.machine k d t ∧
      ¬ X64ProgramSim.Fails ir plan i 200 ∧ balance d.1.1 = 200 ∧
      balance t.1.1 = 200 - (meterAt ir plan i).charge := by
  have wf := X64ProgramWitness.Small.wf
  have sz := size
  have fit : X64Safe.target.codeFits site (X64Safe.target.compile site ir plan) := by
    change 3 * _ < 2 ^ 31
    omega
  have stack : ir.cfg.maxCallDepth * ir.cfg.stackFrameSize ≤ 2^20 := by decide +kernel
  have call := callAbi_call (prof := site.arch.profile) (cfg := ir.cfg) (vm := input ir)
    (ver := ir.version) (img := (X64Safe.target.compile site ir plan).code)
    wf.callDepth_lt (Nat.le_trans stack (by decide)) rfl (by omega)
  let host : Host site (X64Safe.target.compile site ir plan) ir.version ir.cfg charge :=
    ⟨registerHost ir.version site.arch.profile (oracleEnv site.abi) charge_register,
      registerHost_serves _ _ _ charge_register, call.wf, call.room, call.pre.env.imgFits,
      fun h => nomatch h⟩
  let m : HostedState := ((abiEntry site.abi (X64Safe.target.compile site ir plan).code 0 (input ir), 0),
    .of (input ir))
  have start : Entered host (input ir) m := ⟨call, rfl,
    stackOk_canonical wf.noGaps wf.callDepth_pos wf.frameSize_lt stack rfl (by decide +kernel),
    by decide +kernel⟩
  have he : EntryState ir (input ir) := ⟨Nat.le_refl 11, rfl, rfl⟩
  obtain ⟨i, n, d, k, t, hi, e, a, b, x, y, -⟩ := entry site wf X64ProgramWitness.Small.canon
    X64ProgramWitness.Small.covered.entry fit charge_wf host he start
  refine ⟨host, m, i, n, d, k, t, start, hi, e, a, b, ?_, x, y⟩
  rw [shape.1] at hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    unfold X64ProgramSim.Fails <;> decide +kernel

#trjitt_verify_axioms first_debit

end X86

namespace A64

open Arm64ProgramWitness.Calls (ir plan targetWf output_size)
open Arm64AdequacyBundle (Arm64Site Arm64Host ArmHostedState Entered)
open Arm64Driver
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64BranchFrames

private theorem canon : CanonicalPlanWf packedSemantics ir plan :=
  buildMachPlan_canonicalWf ir targetWf.toPackedIrWf targetWf.numSlots_lt

private theorem small (q : Arm64Site) : (Arm64Safe.target.compile q ir plan).code.size < 2^20 := by
  rw [image]
  unfold Arm64Driver.image
  rw [Arm64Emit.applyArm64Fixups_size]
  exact output_size

set_option maxRecDepth 8192 in
/-- The nested-call program begins with a direct call. The first block
debits its single instruction before passing control to the callee. -/
theorem first_call :
    ∃ (q : Arm64Site) (host : Arm64Host q (Arm64Safe.target.compile q ir plan) ir.version ir.cfg charge)
      (m : ArmHostedState) (n : Nat) (d : ArmHostedState) (k : Nat) (t : ArmHostedState), Entered host (input ir) m ∧
      ir.getSlot (input ir).pc = .callImm 3 ∧
      StepN host.machine n m d ∧ StepN host.machine k d t ∧
      balance d.1 = 200 ∧ balance t.1 = 199 ∧
      Accounts ir plan.blocks (checkedMeter ir plan.blocks (Arm64Meter.callee ir)) charge
        (input ir) 0 (.running {vm := input ir}) (balance t.1) (-1) := by
  obtain ⟨q, hq⟩ := Arm64Safe.target.adequacy.archWf_inhabited
  have wf := targetWf
  have fit := Arm64Safe.target.adequacy.codeFits_of_small q _ hq (small q)
  have he : EntryState ir (input ir) := ⟨Nat.le_refl 11, rfl, rfl⟩
  obtain ⟨host, m, e⟩ := Arm64Safe.target.adequacy.abi_entry_nonvacuous q ir plan charge
    (input ir) hq wf canon charge_register he (by decide +kernel) rfl (by decide +kernel)
    (by decide +kernel) (small q)
  obtain ⟨i, n, d, k, t, hi, pc, a, b, x, y, acc, -⟩ :=
    entry q wf canon (by decide +kernel) fit charge_wf host he (by decide +kernel) e
  have cost : plan.blocks[i]!.blockMaxCu.toNat = 1 := by
    have h : plan.blocks.size = 8 := by decide +kernel
    have f : ∀ j : Fin 8, plan.blocks[j.val]!.startPc.toNat = ir.entryPc →
        plan.blocks[j.val]!.blockMaxCu.toNat = 1 := by decide +kernel
    exact f ⟨i, by omega⟩ pc
  rw [cost] at y acc
  exact ⟨q, host, m, n, d, k, t, e, by decide +kernel, a, b, x, y, acc⟩

#trjitt_verify_axioms first_call
end A64
end Trjitt.Backend.NativeCharge
