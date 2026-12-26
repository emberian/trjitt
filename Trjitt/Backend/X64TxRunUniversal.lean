import Trjitt.Backend.X64LiftedRun
import Trjitt.SolanaMemorySyscalls

/-!
# Transaction observations for x86-64 images

The unoptimized, Quick and full pipelines are compared with the reference interpreter for verified
programs under the stated configuration, text and image size bounds. The layout hint is arbitrary.
The host supplies a well-formed placement and a memory-only handler satisfying the target contract.
Enabling in-image memory answers also requires agreement with the built-in handler on those answers.
The default placement disables them.

On return the meter agrees. Status agrees except that `syscallAbort` requires only
a nonzero status. The halt PC agrees except on `outOfCompute`. Only `ok` guarantees r0 and
final guest memory. For `outOfCompute` with positive units, the step bound may have expired
and no machine return is required.
-/

namespace Trjitt.Backend.X64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.SvmSyscalls
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64EntryLive
open Trjitt.Backend.X64PlannerCover (planOf planIn image_tx_run_mem_at room_of)

section
variable {ver : Version} {text : ByteArray} {entry : Nat} {cfg : AgaveConfig} {prog : VerifiedProgram}

/-- A verified pass preserving the target contract and program header.
    On return the meter agrees. Status agrees except that `syscallAbort` requires only
    a nonzero status. The halt PC agrees except on `outOfCompute`. Only `ok` guarantees r0 and
    final guest memory. For `outOfCompute` with positive units, the step bound may have expired
    and no machine return is required. -/
theorem pass_tx_run_mem_at (opt : VerifiedPackedPass packedSemantics.runFuel) (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (wf : TargetIrWf (opt.run (liftVerifiedProgramWithRaw prog text))) (hh : SameHeader (opt.run (liftVerifiedProgramWithRaw prog text)) (liftVerifiedProgramWithRaw prog text))
    (order : Array UInt32) (hcode : 3 * (compileX64 (opt.run (liftVerifiedProgramWithRaw prog text)) (planIn order (opt.run (liftVerifiedProgramWithRaw prog text)))).code.size < 2 ^ 31)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys)
    {P : TxPlacement} (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (hP : P.Wf cfg vm.mem)
    (hmem : P.answers = true → X64OpSimCall.AnswersMem sys cfg) (hsize : (compileX64 (opt.run (liftVerifiedProgramWithRaw prog text)) (planIn order (opt.run (liftVerifiedProgramWithRaw prog text)))).code.size < P.codeLen)
    (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat) (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmF) :
    TxRunsMemAt arch P ver (compileX64 (opt.run (liftVerifiedProgramWithRaw prog text)) (planIn order (opt.run (liftVerifiedProgramWithRaw prog text)))).code
      hsys vm code vmF pos := by
  obtain ⟨h1, h2, -⟩ := verifyProgramWithConfig_raw_operandOk verified
  have e1 : (opt.run (liftVerifiedProgramWithRaw prog text)).version = ver := hh.1.trans h1
  have e2 : (opt.run (liftVerifiedProgramWithRaw prog text)).cfg = cfg := hh.2.1.trans h2
  have S' : TxStarts (opt.run (liftVerifiedProgramWithRaw prog text)) vm :=
    ⟨⟨S.entry.regsWf, S.entry.pc.trans (opt.entryPc_eq _).symm, S.entry.frames⟩, by rw [hh.1]; exact S.mem, S.units, by rw [hh.1, hh.2.1]; exact S.stack⟩
  have hs := opt.sound (liftVerifiedProgramWithRaw prog text) sys hwf.pcWf fuel vm S.entry
  rw [verifyProgramWithConfig_liftWithRaw_eq_sbpf ver text entry cfg prog verified (by omega) sys fuel vm, hrun] at hs
  revert hs
  cases ho : packedSemantics.runFuel (opt.run (liftVerifiedProgramWithRaw prog text)) sys fuel vm with
  | cont => intro hs; exact hs.elim
  | halt code' vmF' =>
    intro hs
    obtain ⟨rfl, q1, q2, q3, q4, q5⟩ := hs
    have h := image_tx_run_mem_at wf order hcode arch hsys hwf fuel (P := P) (by rw [e2]; exact hP) (by rw [e2]; exact hmem) hsize S' pos ho
    rw [e1] at h
    exact h.congr q1.symm q2.symm q4.symm fun e => (q5 e).symm

/-- Unoptimized image with the built-in Solana handler.
    On return the meter agrees. Status agrees except that `syscallAbort` requires only
    a nonzero status. The halt PC agrees except on `outOfCompute`. Only `ok` guarantees r0 and
    final guest memory. For `outOfCompute` with positive units, the step bound may have expired
    and no machine return is required. -/
theorem solana_tx_run_mem_at (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23)
    (order : Array UInt32) (hcode : 3 * (compileX64 (liftVerifiedProgramWithRaw prog text) (planIn order (liftVerifiedProgramWithRaw prog text))).code.size < 2 ^ 31)
    (arch : X64Arch) (c : SyscallCfg) {P : TxPlacement} (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (hP : P.Wf cfg vm.mem)
    (hmem : P.answers = true → c.vm = cfg) (hsize : (compileX64 (liftVerifiedProgramWithRaw prog text) (planIn order (liftVerifiedProgramWithRaw prog text))).code.size < P.codeLen)
    (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat) (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRunsMemAt arch P ver (compileX64 (liftVerifiedProgramWithRaw prog text) (planIn order (liftVerifiedProgramWithRaw prog text))).code
      (solanaBuiltin_memorySyscalls c) vm code vmF pos := by
  obtain ⟨h1, h2, -⟩ := verifyProgramWithConfig_raw_operandOk verified
  have e1 : (liftVerifiedProgramWithRaw prog text).version = ver := h1
  have e2 : (liftVerifiedProgramWithRaw prog text).cfg = cfg := h2
  have h := image_tx_run_mem_at (verifyProgramWithConfig_targetIrWf _ _ _ _ hcfg _ verified hsz) order hcode arch (solanaBuiltin_memorySyscalls c) (solanaBuiltin_targetWf c) fuel
    (P := P) (by rw [e2]; exact hP) (fun h => ⟨c, (hmem h).trans e2.symm, fun _ _ _ _ h => h⟩) hsize S pos ((verifyProgramWithConfig_liftWithRaw_eq_sbpf ver text entry cfg prog verified (by omega) _ fuel vm).trans hrun)
  rw [e1] at h; exact h

/-- Quick image with a memory-only handler.
    On return the meter agrees. Status agrees except that `syscallAbort` requires only
    a nonzero status. The halt PC agrees except on `outOfCompute`. Only `ok` guarantees r0 and
    final guest memory. For `outOfCompute` with positive units, the step bound may have expired
    and no machine return is required. -/
theorem quick_tx_run_mem_at (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23) {ir : PackedIrProg}
    (hir : ir = OptPreset.quick.pass.run (liftVerifiedProgramWithRaw prog text)) (order : Array UInt32) (hcode : 3 * (compileX64 ir (planIn order ir)).code.size < 2 ^ 31)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys)
    {P : TxPlacement} (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (hP : P.Wf cfg vm.mem)
    (hmem : P.answers = true → X64OpSimCall.AnswersMem sys cfg) (hsize : (compileX64 ir (planIn order ir)).code.size < P.codeLen)
    (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat) (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmF) :
    TxRunsMemAt arch P ver (compileX64 ir (planIn order ir)).code hsys vm code vmF pos := by
  have h1 := optPreset_targetIrWf .quick _ (verifyProgramWithConfig_targetIrWf _ _ _ _ hcfg _ verified hsz) (fresh_lifted prog text)
  have h2 := (OptPreset.quick.header (liftVerifiedProgramWithRaw prog text)).1
  generalize OptPreset.quick.pass = opt at *
  subst hir
  exact pass_tx_run_mem_at opt verified hsz h1 h2 order hcode arch hsys hwf fuel hP hmem hsize S pos hrun

/-- Full image with a memory-only handler.
    On return the meter agrees. Status agrees except that `syscallAbort` requires only
    a nonzero status. The halt PC agrees except on `outOfCompute`. Only `ok` guarantees r0 and
    final guest memory. For `outOfCompute` with positive units, the step bound may have expired
    and no machine return is required. -/
theorem full_tx_run_mem_at (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23) {ir : PackedIrProg}
    (hir : ir = FusedPipeline.optimizePackedFusedFull.run (liftVerifiedProgramWithRaw prog text)) (order : Array UInt32) (hcode : 3 * (compileX64 ir (planIn order ir)).code.size < 2 ^ 31)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys)
    {P : TxPlacement} (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (hP : P.Wf cfg vm.mem)
    (hmem : P.answers = true → X64OpSimCall.AnswersMem sys cfg) (hsize : (compileX64 ir (planIn order ir)).code.size < P.codeLen)
    (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat) (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmF) :
    TxRunsMemAt arch P ver (compileX64 ir (planIn order ir)).code hsys vm code vmF pos := by
  have h1 := optimizePackedFusedFull_targetIrWf _ (verifyProgramWithConfig_targetIrWf _ _ _ _ hcfg _ verified hsz) (fresh_lifted prog text)
  have h2 := optimizePackedFusedFull_header (liftVerifiedProgramWithRaw prog text)
  generalize FusedPipeline.optimizePackedFusedFull = opt at *
  subst hir
  exact pass_tx_run_mem_at opt verified hsz h1 h2 order hcode arch hsys hwf fuel hP hmem hsize S pos hrun

/-- Quick image with the built-in Solana handler.
    On return the meter agrees. Status agrees except that `syscallAbort` requires only
    a nonzero status. The halt PC agrees except on `outOfCompute`. Only `ok` guarantees r0 and
    final guest memory. For `outOfCompute` with positive units, the step bound may have expired
    and no machine return is required. -/
theorem quick_solana_run_mem_at (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23) {ir : PackedIrProg}
    (hir : ir = OptPreset.quick.pass.run (liftVerifiedProgramWithRaw prog text)) (order : Array UInt32) (hcode : 3 * (compileX64 ir (planIn order ir)).code.size < 2 ^ 31)
    (arch : X64Arch) (c : SyscallCfg) {P : TxPlacement} (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (hP : P.Wf cfg vm.mem)
    (hmem : P.answers = true → c.vm = cfg) (hsize : (compileX64 ir (planIn order ir)).code.size < P.codeLen) (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRunsMemAt arch P ver (compileX64 ir (planIn order ir)).code (solanaBuiltin_memorySyscalls c) vm code vmF pos :=
  quick_tx_run_mem_at verified hcfg hsz hir order hcode arch _ (solanaBuiltin_targetWf c) fuel hP (fun h => ⟨c, hmem h, fun _ _ _ _ h => h⟩) hsize S pos hrun

/-- Full image with the built-in Solana handler.
    On return the meter agrees. Status agrees except that `syscallAbort` requires only
    a nonzero status. The halt PC agrees except on `outOfCompute`. Only `ok` guarantees r0 and
    final guest memory. For `outOfCompute` with positive units, the step bound may have expired
    and no machine return is required. -/
theorem full_solana_run_mem_at (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23) {ir : PackedIrProg}
    (hir : ir = FusedPipeline.optimizePackedFusedFull.run (liftVerifiedProgramWithRaw prog text)) (order : Array UInt32) (hcode : 3 * (compileX64 ir (planIn order ir)).code.size < 2 ^ 31)
    (arch : X64Arch) (c : SyscallCfg) {P : TxPlacement} (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (hP : P.Wf cfg vm.mem)
    (hmem : P.answers = true → c.vm = cfg) (hsize : (compileX64 ir (planIn order ir)).code.size < P.codeLen) (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRunsMemAt arch P ver (compileX64 ir (planIn order ir)).code (solanaBuiltin_memorySyscalls c) vm code vmF pos :=
  full_tx_run_mem_at verified hcfg hsz hir order hcode arch _ (solanaBuiltin_targetWf c) fuel hP (fun h => ⟨c, hmem h, fun _ _ _ _ h => h⟩) hsize S pos hrun

/-! ## In the placement that serves every transaction -/

/-- Unoptimized Solana image in the default placement.
    On return the meter agrees. Status agrees except that `syscallAbort` requires only
    a nonzero status. The halt PC agrees except on `outOfCompute`. Only `ok` guarantees r0 and
    final guest memory. For `outOfCompute` with positive units, the step bound may have expired
    and no machine return is required. -/
theorem solana_tx_run_mem (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23) {ir : PackedIrProg}
    (hir : ir = liftVerifiedProgramWithRaw prog text) (hcode : 3 * (compileX64 ir (planOf ir)).code.size < 2 ^ 31)
    (arch : X64Arch) (c : SyscallCfg) (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRunsMem arch ir (planOf ir) (solanaBuiltin_memorySyscalls c) cow vm code vmF pos := by
  subst hir
  obtain ⟨h1, h2, -⟩ := verifyProgramWithConfig_raw_operandOk verified
  have e1 : (liftVerifiedProgramWithRaw prog text).version = ver := h1
  have e2 : (liftVerifiedProgramWithRaw prog text).cfg = cfg := h2
  unfold TxRunsMem
  rw [e1, e2]
  exact solana_tx_run_mem_at verified hcfg hsz #[] hcode arch c fuel (txPlacement_wf hcfg.callDepth_lt S.mem cow) (by simp [txPlacement_answers_eq_false]) (room_of hcode) S pos hrun

/-- Quick Solana image in the default placement.
    On return the meter agrees. Status agrees except that `syscallAbort` requires only
    a nonzero status. The halt PC agrees except on `outOfCompute`. Only `ok` guarantees r0 and
    final guest memory. For `outOfCompute` with positive units, the step bound may have expired
    and no machine return is required. -/
theorem quick_solana_run_mem (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23) {ir : PackedIrProg}
    (hir : ir = OptPreset.quick.pass.run (liftVerifiedProgramWithRaw prog text)) (hcode : 3 * (compileX64 ir (planOf ir)).code.size < 2 ^ 31)
    (arch : X64Arch) (c : SyscallCfg) (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRunsMem arch ir (planOf ir) (solanaBuiltin_memorySyscalls c) cow vm code vmF pos := by
  obtain ⟨h1, h2, -⟩ := verifyProgramWithConfig_raw_operandOk verified
  have hh := (OptPreset.quick.header (liftVerifiedProgramWithRaw prog text)).1
  rw [← hir] at hh
  have e1 : ir.version = ver := hh.1.trans h1
  have e2 : ir.cfg = cfg := hh.2.1.trans h2
  unfold TxRunsMem
  rw [e1, e2]
  exact quick_solana_run_mem_at verified hcfg hsz hir #[] hcode arch c fuel (txPlacement_wf hcfg.callDepth_lt S.mem cow) (by simp [txPlacement_answers_eq_false]) (room_of hcode) S pos hrun

/-- Full Solana image in the default placement.
    On return the meter agrees. Status agrees except that `syscallAbort` requires only
    a nonzero status. The halt PC agrees except on `outOfCompute`. Only `ok` guarantees r0 and
    final guest memory. For `outOfCompute` with positive units, the step bound may have expired
    and no machine return is required. -/
theorem full_solana_run_mem (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23) {ir : PackedIrProg}
    (hir : ir = FusedPipeline.optimizePackedFusedFull.run (liftVerifiedProgramWithRaw prog text)) (hcode : 3 * (compileX64 ir (planOf ir)).code.size < 2 ^ 31)
    (arch : X64Arch) (c : SyscallCfg) (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRunsMem arch ir (planOf ir) (solanaBuiltin_memorySyscalls c) cow vm code vmF pos := by
  obtain ⟨h1, h2, -⟩ := verifyProgramWithConfig_raw_operandOk verified
  have hh := optimizePackedFusedFull_header (liftVerifiedProgramWithRaw prog text)
  rw [← hir] at hh
  have e1 : ir.version = ver := hh.1.trans h1
  have e2 : ir.cfg = cfg := hh.2.1.trans h2
  unfold TxRunsMem
  rw [e1, e2]
  exact full_solana_run_mem_at verified hcfg hsz hir #[] hcode arch c fuel (txPlacement_wf hcfg.callDepth_lt S.mem cow) (by simp [txPlacement_answers_eq_false]) (room_of hcode) S pos hrun

end

#trjitt_verify_axioms pass_tx_run_mem_at
#trjitt_verify_axioms solana_tx_run_mem_at
#trjitt_verify_axioms quick_tx_run_mem_at
#trjitt_verify_axioms full_tx_run_mem_at
#trjitt_verify_axioms quick_solana_run_mem_at
#trjitt_verify_axioms full_solana_run_mem_at
#trjitt_verify_axioms solana_tx_run_mem
#trjitt_verify_axioms quick_solana_run_mem
#trjitt_verify_axioms full_solana_run_mem

end Trjitt.Backend.X64ProgramWitness
