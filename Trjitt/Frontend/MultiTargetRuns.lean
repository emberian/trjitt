-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Frontend.MultiTargetStages
import Trjitt.Backend.X64LoopWitness

/-!
# From a successful source evaluation to three native executions

All three runs have the same input, result and remaining budget. The two
production hosts expose memory via HostReads. RV64 has an explicit guest
context. Only source runs and image bounds require kernel computation.
-/

set_option autoImplicit false

namespace Trjitt
open Sbpf Ir Backend
open X64DriverTotal (sHot drvInp)
open X64EntryLive (callAbi callAbi_call)
open X64HostOracle (registerHost registerHost_serves)
open X64OpSimCall (oracleEnv)
open X64AdequacyBundle (Site HostedState Host)
open Arm64AdequacyBundle (Arm64Site ArmHostedState Arm64Host)
open ExportsProved (Reads)

namespace VerifiedFrontend

def X64Run (p : PackedIrProg) (art : CompiledArtifact) (vm : VmState) (out : Nat → VmState) : Prop :=
  ∃ (s : Site) (host : Host s art p.version p.cfg defaultSyscallHandler)
    (m : HostedState) (loc k : Nat) (t : HostedState),
    s.arch = X64Target.arch ∧ X64AdequacyBundle.Entered host vm m ∧
    X64AdequacyBundle.codeLoaded s m art ∧ 1 ≤ k ∧ StepN host.machine k m t ∧
    X64Adequacy.atCleanReturn s.abi t.1.1 ∧
    Reads (X64Adequacy.readExitCode s.abi t.1.1) (X64Adequacy.readRemCu s.abi t.1.1)
      (X64Adequacy.readHaltPc s.abi t.1.1) (X64Adequacy.readRetR0 s.abi t.1.1) .ok (out loc) ∧
    X64ProgramMem.HostReads s.abi (out loc).mem t.1.1 ∧ t.2 = .of (out loc)

def Arm64Run (p : PackedIrProg) (art : CompiledArtifact) (vm : VmState) (out : Nat → VmState) : Prop :=
  ∃ (s : Arm64Site) (host : Arm64Host s art p.version p.cfg defaultSyscallHandler)
    (m : ArmHostedState) (loc k : Nat) (t : ArmHostedState),
    Arm64AdequacyBundle.Entered host vm m ∧ Arm64AdequacyBundle.codeLoaded s m art ∧
    1 ≤ k ∧ StepN host.machine k m t ∧ Arm64AdequacyBundle.atCleanReturn s t ∧
    Reads (Arm64AdequacyBundle.readExitCode s t) (Arm64AdequacyBundle.readRemCu s t)
      (Arm64AdequacyBundle.readHaltPc s t) (Arm64AdequacyBundle.readRetR0 s t) .ok (out loc) ∧
    Arm64ProgramSim.HostReads host.env (out loc).mem t.1 ∧ t.2 = .of (out loc)

def Rv64Run (p : PackedIrProg) (art : CompiledArtifact) (vm : VmState) (out : Nat → VmState) : Prop :=
  ∃ loc k t, (Rv64.start art vm).mem = Rv64.load (Rv64.emit p) ∧ 1 ≤ k ∧
    StepN (Rv64.machine (Rv64.runtime p defaultSyscallHandler)) k (Rv64.start art vm) t ∧
    Rv64.atCleanReturn t ∧
    Reads (Rv64.readExitCode t) (Rv64.readRemCu t) (Rv64.readHaltPc t) (Rv64.readRetR0 t)
      .ok (out loc) ∧ t.host.vm.mem = (out loc).mem ∧ X64HostOracle.HostSide.of t.host.vm = .of (out loc)

private theorem x64_fit_of {ir : PackedIrProg} (o : Pipeline)
    (h : X64ColdFits.ColdFront (o.pass.run ir) (ExportsProved.planFor (o.pass.run ir))) :
    3 * (image 2 o 1 #[] ir).code.size < 2 ^ 31 := by
  let i := o.pass.run ir
  change 3 * (X64Safe.compileIn #[] i (plan 1 i)).code.size < 2 ^ 31
  rw [plan_eq]
  change 3 * (X64Safe.compileIn #[] i (X64PlannerCover.planOf i)).code.size < 2 ^ 31
  rw [X64Safe.compileIn_eq, X64PlannerCover.planIn_empty]
  exact X64ProgramWitness.Spin.small_of h

def ArmBounds (i : PackedIrProg) : Prop :=
  let n := (Arm64Driver.fin i (ExportsProved.planFor i)).1.bytes.size
  0 < n ∧ n < 2 ^ 20

private theorem arm64_fit_of {ir : PackedIrProg} (o : Pipeline)
    (w : TargetIrWf (o.pass.run ir)) (h : ArmBounds (o.pass.run ir)) :
    0 < (image 1 o 1 #[] ir).code.size ∧ (image 1 o 1 #[] ir).code.size < 2 ^ 20 := by
  unfold ArmBounds at h
  dsimp only at h
  rw [← Arm64CoverCheck.code_size] at h
  have hp := buildMachPlan_canonicalWf _ w.toPackedIrWf w.numSlots_lt
  have fit := Arm64CoverCheck.outputB_of_small w hp.laid h.2
  have laid (i : PackedIrProg) (m : MachPlan) : X64Safe.laid #[] i m = m := rfl
  simp only [image, ExportsProved.compileFor_arm64,
    Arm64TargetCompile.compileArm64Target, laid, plan_eq, ExportsProved.planFor,
    Arm64TargetCompile.compile_fast fit]
  exact h

structure Bounds (i : PackedIrProg) (vm : VmState) : Prop where
  stack : vm.mem = canonicalStackGuestMem i.version (i.cfg.maxCallDepth * i.cfg.stackFrameSize)
  fp : vm.getReg 10 = 0x200000000 + i.cfg.stackFrameSize.toUInt64
  stack_size : i.cfg.maxCallDepth * i.cfg.stackFrameSize ≤ 2 ^ 20
  units : UnitsOk vm
  x64 : X64ColdFits.ColdFront i (ExportsProved.planFor i)
  arm : ArmBounds i
  rv : (Rv64.emit i).size ≠ 0

private theorem metered : SyscallsMetered defaultSyscallHandler := fun _ _ _ h => nomatch h

/-- No architecture or entry-state witnesses are required from the caller. -/
theorem successful {P S Fuel Err : Type} (F : VerifiedFrontend P S Fuel Err)
    (o : Pipeline) {p : P} {ir : PackedIrProg} {x y : S} {fuel : Fuel}
    (h : F.lower p = .ok ir) (size : Bounds (o.pass.run ir) (F.initial x))
    (ha : F.Allows defaultSyscallHandler) (hx : F.Starts p x)
    (hy : F.Halts p defaultSyscallHandler fuel x .ok y) :
    X64Run (o.pass.run ir) (nativeImage .x64 o 1 #[] ir) (F.initial x) (F.result y) ∧
    Arm64Run (o.pass.run ir) (nativeImage .arm64 o 1 #[] ir) (F.initial x) (F.result y) ∧
    Rv64Run (o.pass.run ir) (nativeImage .rv64 o 1 #[] ir) (F.initial x) (F.result y) := by
  have wf := F.optimized o h
  have hs := defaultSyscallHandler_targetWf
  have regs := defaultSyscallHandler_registerSyscalls
  refine ⟨?_, ?_, ?_⟩
  · have fit := x64_fit_of (ir := ir) o size.x64
    let art := image 2 o 1 #[] ir
    let cfg := (o.pass.run ir).cfg
    let abi := callAbi cfg.maxCallDepth
    let s : Site := ⟨X64Target.arch, abi⟩
    have call := callAbi_call (prof := s.arch.profile) (cfg := cfg) (img := art.code)
      wf.callDepth_lt (Nat.le_trans size.stack_size (by decide)) size.stack (by unfold art; omega)
    let host : Host s art (o.pass.run ir).version cfg defaultSyscallHandler :=
      ⟨registerHost _ _ (oracleEnv abi) regs, registerHost_serves _ _ _ regs,
        call.wf, call.room, call.pre.env.imgFits, fun u => nomatch u⟩
    let m : HostedState := ((X64Adequacy.abiEntry abi art.code 0 (F.initial x), 0), .of (F.initial x))
    have hm : X64AdequacyBundle.Entered host (F.initial x) m :=
      ⟨call, rfl, X64AdequacyBundle.stackOk_canonical wf.noGaps wf.callDepth_pos wf.frameSize_lt
        size.stack_size size.stack size.fp, size.units⟩
    obtain ⟨loc, run⟩ := F.compileToX64_ends o 1 #[] h fit hs ha host hx hm hy
    rcases run with ⟨k, t, hk, steps, clean, reads, final, _⟩ | ⟨bad, _⟩
    · exact ⟨s, host, m, loc, k, t, rfl, hm, hm.loaded, hk, steps, clean, reads, final rfl metered⟩
    · cases bad
  · have fit := arm64_fit_of (ir := ir) o wf size.arm
    obtain ⟨host, m, hm⟩ := Arm64AdequacyBundle.host_entered
      (Arm64AdequacyBundle.siteWf_inhabited 0) fit.2 regs size.stack size.fp wf.noGaps
      wf.callDepth_pos wf.callDepth_lt wf.frameSize_lt size.stack_size
    obtain ⟨loc, run⟩ := F.compileToArm64_ends o 1 #[] h (Nat.ne_of_gt fit.1) hs ha host hx hm hy
    rcases run with ⟨k, t, hk, steps, clean, reads, final⟩ | ⟨bad, _⟩
    · exact ⟨_, host, m, loc, k, t, hm, hm.at'.1, hk, steps, clean, reads, final rfl metered⟩
    · cases bad
  · obtain ⟨loc, run⟩ := F.compileToRv64_ends o h size.rv hs ha hx hy
    rcases run with ⟨k, t, hk, steps, clean, reads, final⟩ | ⟨bad, _⟩
    · exact ⟨loc, k, t, Rv64.start_loads size.rv _, hk, steps, clean, reads,
        (final rfl).1, (final rfl).2 metered⟩
    · cases bad

#trjitt_verify_axioms successful
end VerifiedFrontend

namespace StructuredImp.Nested
open VerifiedFrontend (X64Run Arm64Run Rv64Run Bounds ArmBounds)
open X64ColdFits (taskOk taskSpan)

private abbrev plan := ExportsProved.planFor finalIR
private def hot := sHot finalIR (drvInp plan)

set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

private theorem header : finalIR.version = .v0 ∧ finalIR.cfg = layout := by decide +kernel

private theorem hot_facts : plan.hasCallReg = false ∧ hot.cb.bytes.size ≤ 2 ^ 19 ∧
    hot.sharedStubs.size ≤ 2 ^ 8 ∧
    (hot.exitStubs.size ≤ 2 ^ 16 ∧ hot.faultStubs.size ≤ 2 ^ 16 ∧ hot.faultDescs.size ≤ 2 ^ 16) ∧
    (hot.coldRawPool.words.size ≤ 2 ^ 19 ∧ hot.coldRawPool.refs.size ≤ 2 ^ 19) ∧
    (hot.coldDeopts.toList.all (taskOk finalIR (drvInp plan))) = true ∧
    (hot.coldDeopts.toList.length ≤ 2 ^ 10 ∧ taskSpan hot.coldDeopts.toList ≤ 2 ^ 14) ∧
    finalIR.numSlots + 2 * plan.blocks.size < 2 ^ 30 := by decide +kernel

private theorem arm_size : ArmBounds finalIR := by unfold ArmBounds; dsimp only; decide +kernel

private theorem rv_fit : (Rv64.emit finalIR).size ≠ 0 := by
  rw [Rv64.emit_ne_iff]
  change ((Rv64.assemble finalIR).flatMap Rv64.bytesLE).toArray.size < 2^32
  rw [List.size_toArray, Rv64.bytes_len]
  decide +kernel

theorem bounds : Bounds optimized (input.vm 0) := by
  rw [final_eq]
  obtain ⟨a, b, c, d, e, f, g, h⟩ := hot_facts
  refine ⟨?_, ?_, ?_, ?_, X64ColdFits.front_of_hot a b c d e f g h, arm_size, rv_fit⟩
  · rw [header.1, header.2]; rfl
  · rw [header.2]; decide +kernel
  · rw [header.2]; decide +kernel
  · unfold UnitsOk; decide +kernel

/-- One source result for all three executions, including the two stack cells. -/
theorem all_run : ∃ t, eval source (handler defaultSyscallHandler) 64 input = .stop .ok t ∧
    t.read 0 = 38 ∧ t.cu = 18 ∧
    X64Run optimized (image .x64) (input.vm 0) t.vm ∧
    Arm64Run optimized (image .arm64) (input.vm 0) t.vm ∧
    Rv64Run optimized (image .rv64) (input.vm 0) t.vm := by
  obtain ⟨t, run, ret, cu⟩ := source_run
  exact ⟨t, run, ret, cu, compiler.successful (p := source) (x := input) (y := t) (fuel := 64)
    .general lowered bounds default_independent (by show 11 ≤ input.regs.size; decide +kernel) run⟩

#trjitt_verify_axioms bounds
#trjitt_verify_axioms all_run
end StructuredImp.Nested
end Trjitt
