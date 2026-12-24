import Trjitt.Backend.X64LiftedRun
import Trjitt.SolanaMemorySyscalls

/-!
# Every verified program on a transaction, against the reference interpreter

What the reference sBPF interpreter computes, a C call of the x86-64 image computes: exit code, meter, halt pc, result and the final bytes
of every region and account. The program is any the verifier accepts, of version 0 to 3, with any entry, for any configuration without
gaps between stack frames. The image is the one for the program as it is (`solana_tx_run_mem_at`), through the Quick pipeline
(`quick_solana_run_mem_at`) or through the full one (`full_solana_run_mem_at`), with its blocks in any order. The host may keep everything
where it likes (`TxPlacement.Wf`). `solanaBuiltinSyscallHandler` is every built-in Solana syscall; `*_tx_run_mem_at` takes any handler
that writes the guest's memory only (`MemorySyscalls`). The image may answer the memory system calls itself (`P.answers`, `ctx.halt_pc` on entry); then the
handler has to answer them as the built-in one does for this configuration (`hmem`).

The only thing asked of the image is its size: 2 GiB / 3, so that branches reach, and the room the host reserved.
The names without `_at` are the same for `txPlacement`, which serves every transaction.
-/

namespace Trjitt.Backend.X64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.SvmSyscalls
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64EntryLive
open Trjitt.Backend.X64PlannerCover (planOf planIn image_tx_run_mem_at room_of)

section
variable {ver : Version} {text : ByteArray} {entry : Nat} {cfg : AgaveConfig} {prog : VerifiedProgram}

/-- **A verified program through an optimizer pass** that keeps the target contract and the program's header. -/
theorem pass_tx_run_mem_at (opt : VerifiedPackedPass packedSemantics.runFuel) (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (wf : TargetIrWf (opt.run (liftVerifiedProgramWithRaw prog text))) (hh : SameHeader (opt.run (liftVerifiedProgramWithRaw prog text)) (liftVerifiedProgramWithRaw prog text))
    (order : Array UInt32) (hcode : 3 * (compileX64 (opt.run (liftVerifiedProgramWithRaw prog text)) (planIn order (opt.run (liftVerifiedProgramWithRaw prog text)))).code.size < 2 ^ 31)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys)
    {P : TxPlacement} {cow : Nat → Bool} (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (hP : P.Wf cfg vm.mem cow)
    (hmem : P.answers = true → X64OpSimCall.AnswersMem sys cfg) (hsize : (compileX64 (opt.run (liftVerifiedProgramWithRaw prog text)) (planIn order (opt.run (liftVerifiedProgramWithRaw prog text)))).code.size < P.codeLen)
    (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat) (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmF) :
    TxRunsMemAt arch P ver (compileX64 (opt.run (liftVerifiedProgramWithRaw prog text)) (planIn order (opt.run (liftVerifiedProgramWithRaw prog text)))).code
      hsys cow vm code vmF pos := by
  obtain ⟨h1, h2, -⟩ := verifyProgramWithConfig_raw_operandOk verified
  have e1 : (opt.run (liftVerifiedProgramWithRaw prog text)).version = ver := hh.1.trans h1
  have e2 : (opt.run (liftVerifiedProgramWithRaw prog text)).cfg = cfg := hh.2.1.trans h2
  have S' : TxStarts (opt.run (liftVerifiedProgramWithRaw prog text)) vm :=
    ⟨⟨S.entry.regsWf, S.entry.pc.trans (opt.entryPc_eq _).symm, S.entry.frames⟩, by rw [hh.1]; exact S.mem, by rw [hh.1, hh.2.1]; exact S.stack⟩
  have hs := opt.sound (liftVerifiedProgramWithRaw prog text) sys hwf.pcWf fuel vm S.entry
  rw [verifyProgramWithConfig_liftWithRaw_eq_sbpf ver text entry cfg prog verified (by omega) sys fuel vm, hrun] at hs
  revert hs
  cases ho : packedSemantics.runFuel (opt.run (liftVerifiedProgramWithRaw prog text)) sys fuel vm with
  | cont => intro hs; exact hs.elim
  | halt code' vmF' =>
    intro hs
    obtain ⟨rfl, q1, q2, q3, q4, q5⟩ := hs
    have h := image_tx_run_mem_at wf order hcode arch hsys hwf fuel (P := P) (cow := cow) (by rw [e2]; exact hP) (by rw [e2]; exact hmem) hsize S' pos ho
    rw [e1] at h
    exact h.congr q1.symm q2.symm q4.symm fun e => (q5 e).symm

/-- **Every verified program, compiled as it is.** -/
theorem solana_tx_run_mem_at (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23)
    (order : Array UInt32) (hcode : 3 * (compileX64 (liftVerifiedProgramWithRaw prog text) (planIn order (liftVerifiedProgramWithRaw prog text))).code.size < 2 ^ 31)
    (arch : X64Arch) (c : SyscallCfg) {P : TxPlacement} {cow : Nat → Bool} (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (hP : P.Wf cfg vm.mem cow)
    (hmem : P.answers = true → c.vm = cfg) (hsize : (compileX64 (liftVerifiedProgramWithRaw prog text) (planIn order (liftVerifiedProgramWithRaw prog text))).code.size < P.codeLen)
    (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat) (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRunsMemAt arch P ver (compileX64 (liftVerifiedProgramWithRaw prog text) (planIn order (liftVerifiedProgramWithRaw prog text))).code
      (solanaBuiltin_memorySyscalls c) cow vm code vmF pos := by
  obtain ⟨h1, h2, -⟩ := verifyProgramWithConfig_raw_operandOk verified
  have e1 : (liftVerifiedProgramWithRaw prog text).version = ver := h1
  have e2 : (liftVerifiedProgramWithRaw prog text).cfg = cfg := h2
  have h := image_tx_run_mem_at (verifyProgramWithConfig_targetIrWf _ _ _ _ hcfg _ verified hsz) order hcode arch (solanaBuiltin_memorySyscalls c) (solanaBuiltin_targetWf c) fuel
    (P := P) (cow := cow) (by rw [e2]; exact hP) (fun h => ⟨c, (hmem h).trans e2.symm, fun _ _ _ => rfl⟩) hsize S pos ((verifyProgramWithConfig_liftWithRaw_eq_sbpf ver text entry cfg prog verified (by omega) _ fuel vm).trans hrun)
  rw [e1] at h; exact h

/-- **Every verified program through the Quick pipeline**, for any syscalls that write guest memory only. -/
theorem quick_tx_run_mem_at (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23) {ir : PackedIrProg}
    (hir : ir = FusedPipeline.optimizePackedQuick.run (liftVerifiedProgramWithRaw prog text)) (order : Array UInt32) (hcode : 3 * (compileX64 ir (planIn order ir)).code.size < 2 ^ 31)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys)
    {P : TxPlacement} {cow : Nat → Bool} (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (hP : P.Wf cfg vm.mem cow)
    (hmem : P.answers = true → X64OpSimCall.AnswersMem sys cfg) (hsize : (compileX64 ir (planIn order ir)).code.size < P.codeLen)
    (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat) (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmF) :
    TxRunsMemAt arch P ver (compileX64 ir (planIn order ir)).code hsys cow vm code vmF pos := by
  have h1 := optimizePackedQuick_targetIrWf _ (verifyProgramWithConfig_targetIrWf _ _ _ _ hcfg _ verified hsz) (fresh_lifted prog text)
  have h2 := SameHeader.of_hdr (FusedPipeline.optimizePackedQuick_hdr (liftVerifiedProgramWithRaw prog text))
  generalize FusedPipeline.optimizePackedQuick = opt at *
  subst hir
  exact pass_tx_run_mem_at opt verified hsz h1 h2 order hcode arch hsys hwf fuel hP hmem hsize S pos hrun

/-- **Every verified program through the full pipeline**, for any syscalls that write guest memory only. -/
theorem full_tx_run_mem_at (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23) {ir : PackedIrProg}
    (hir : ir = FusedPipeline.optimizePackedFusedFull.run (liftVerifiedProgramWithRaw prog text)) (order : Array UInt32) (hcode : 3 * (compileX64 ir (planIn order ir)).code.size < 2 ^ 31)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys)
    {P : TxPlacement} {cow : Nat → Bool} (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (hP : P.Wf cfg vm.mem cow)
    (hmem : P.answers = true → X64OpSimCall.AnswersMem sys cfg) (hsize : (compileX64 ir (planIn order ir)).code.size < P.codeLen)
    (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat) (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmF) :
    TxRunsMemAt arch P ver (compileX64 ir (planIn order ir)).code hsys cow vm code vmF pos := by
  have h1 := optimizePackedFusedFull_targetIrWf _ (verifyProgramWithConfig_targetIrWf _ _ _ _ hcfg _ verified hsz) (fresh_lifted prog text)
  have h2 := optimizePackedFusedFull_header (liftVerifiedProgramWithRaw prog text)
  generalize FusedPipeline.optimizePackedFusedFull = opt at *
  subst hir
  exact pass_tx_run_mem_at opt verified hsz h1 h2 order hcode arch hsys hwf fuel hP hmem hsize S pos hrun

/-- **A Solana program through the Quick pipeline**, with the built-in syscalls. -/
theorem quick_solana_run_mem_at (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23) {ir : PackedIrProg}
    (hir : ir = FusedPipeline.optimizePackedQuick.run (liftVerifiedProgramWithRaw prog text)) (order : Array UInt32) (hcode : 3 * (compileX64 ir (planIn order ir)).code.size < 2 ^ 31)
    (arch : X64Arch) (c : SyscallCfg) {P : TxPlacement} {cow : Nat → Bool} (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (hP : P.Wf cfg vm.mem cow)
    (hmem : P.answers = true → c.vm = cfg) (hsize : (compileX64 ir (planIn order ir)).code.size < P.codeLen) (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRunsMemAt arch P ver (compileX64 ir (planIn order ir)).code (solanaBuiltin_memorySyscalls c) cow vm code vmF pos :=
  quick_tx_run_mem_at verified hcfg hsz hir order hcode arch _ (solanaBuiltin_targetWf c) fuel hP (fun h => ⟨c, hmem h, fun _ _ _ => rfl⟩) hsize S pos hrun

/-- **A Solana program through the full pipeline**, with the built-in syscalls. -/
theorem full_solana_run_mem_at (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23) {ir : PackedIrProg}
    (hir : ir = FusedPipeline.optimizePackedFusedFull.run (liftVerifiedProgramWithRaw prog text)) (order : Array UInt32) (hcode : 3 * (compileX64 ir (planIn order ir)).code.size < 2 ^ 31)
    (arch : X64Arch) (c : SyscallCfg) {P : TxPlacement} {cow : Nat → Bool} (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (hP : P.Wf cfg vm.mem cow)
    (hmem : P.answers = true → c.vm = cfg) (hsize : (compileX64 ir (planIn order ir)).code.size < P.codeLen) (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRunsMemAt arch P ver (compileX64 ir (planIn order ir)).code (solanaBuiltin_memorySyscalls c) cow vm code vmF pos :=
  full_tx_run_mem_at verified hcfg hsz hir order hcode arch _ (solanaBuiltin_targetWf c) fuel hP (fun h => ⟨c, hmem h, fun _ _ _ => rfl⟩) hsize S pos hrun

/-! ## In the placement that serves every transaction -/

/-- A verified program compiled as it is. -/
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
  exact solana_tx_run_mem_at verified hcfg hsz #[] hcode arch c fuel (txPlacement_wf hcfg.callDepth_lt S.mem cow) txPlacement_asks (room_of hcode) S pos hrun

/-- Through the Quick pipeline. -/
theorem quick_solana_run_mem (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23) {ir : PackedIrProg}
    (hir : ir = FusedPipeline.optimizePackedQuick.run (liftVerifiedProgramWithRaw prog text)) (hcode : 3 * (compileX64 ir (planOf ir)).code.size < 2 ^ 31)
    (arch : X64Arch) (c : SyscallCfg) (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRunsMem arch ir (planOf ir) (solanaBuiltin_memorySyscalls c) cow vm code vmF pos := by
  obtain ⟨h1, h2, -⟩ := verifyProgramWithConfig_raw_operandOk verified
  have hh := SameHeader.of_hdr (FusedPipeline.optimizePackedQuick_hdr (liftVerifiedProgramWithRaw prog text))
  rw [← hir] at hh
  have e1 : ir.version = ver := hh.1.trans h1
  have e2 : ir.cfg = cfg := hh.2.1.trans h2
  unfold TxRunsMem
  rw [e1, e2]
  exact quick_solana_run_mem_at verified hcfg hsz hir #[] hcode arch c fuel (txPlacement_wf hcfg.callDepth_lt S.mem cow) txPlacement_asks (room_of hcode) S pos hrun

/-- Through the full pipeline. -/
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
  exact full_solana_run_mem_at verified hcfg hsz hir #[] hcode arch c fuel (txPlacement_wf hcfg.callDepth_lt S.mem cow) txPlacement_asks (room_of hcode) S pos hrun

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
