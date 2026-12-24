import Trjitt.Backend.Arm64TxRun
import Trjitt.Backend.Arm64TargetCompile

/-!
# Every verified program on a transaction, against the reference interpreter (ARM64)

`target_tx_run_mem_at`: the image `compileArm64Target` writes, which is the one the C interface returns, does what the reference sBPF interpreter
computes: exit code, meter, halt pc, result and the final bytes of every region and account. The program is any the verifier accepts, of version 0
to 3, with any entry, for any configuration without gaps between stack frames, as it is or through either optimizer pipeline. No coverage check is
among the premises: the compiler falls back by itself. The blocks may be in any order (`order` is any layout hint). The host may keep everything where it likes (`TxPlacement.Wf`).
-/

namespace Trjitt.Backend.Arm64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.SvmSyscalls
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem
open Trjitt.Backend.Arm64AdequacyBundle Trjitt.Backend.Arm64TargetCompile
open Trjitt.Backend.X64ProgramWitness (TxStarts)
open Trjitt.Backend.X64PlannerCover (planOf)

/-- The placement as the adequacy theorems name it. -/
abbrev siteOf (P : TxPlacement) (ra : BitVec 64) : Arm64Site := ⟨P.code, P.ctx, P.frame, ra⟩

/-- **An adequate image runs as its program does**, on every transaction and in every placement. -/
theorem image_tx_run_mem_at {ir : PackedIrProg} {art : CompiledArtifact} (A : AdequateImage art ir.version ir.cfg ir)
    {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) (ra : BitVec 64)
    {P : TxPlacement} (hmem : P.answers = true → MemSyscalls.BuiltinMem sys) {cow : Nat → Bool} (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (hP : P.Wf art.code ir.cfg vm.mem) (S : TxStarts ir vm)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : TxRunsMemAt P ir.version art.code hsys hmem cow ra vm code vmF := by
  have C := txState_call (ra := ra) (cow := cow) S.mem hP
  let host : Arm64Host (siteOf P ra) art ir.version ir.cfg sys :=
    { env := P.env art.code, call := memoryHost ir.version _ hP.env hsys hmem, serves := memoryHost_serves _ _ _ hsys hmem, wf := hP.env, ctx := rfl, img := hP.image
      room := hP.room, deep := hP.deep
      place := ⟨hP.codeNe, by
        have c := hP.env.code_canon
        unfold Trjitt.Emit.MemAndCallSim.HostSpan.canonicalLa48 Trjitt.Emit.MemAndCallSim.la48UserLimit at c
        have c : P.code.toNat + _ < 2 ^ 47 := c
        show P.code.toNat + 2 ^ 32 ≤ 2 ^ 64
        omega⟩ }
  have E : Entered host vm (txState P art.code ra cow vm, .of vm) := ⟨C, tx_at hP, rfl, S.stack⟩
  exact ⟨hP.env, (packedSegmentSim_whole_run (A.sim _ host hwf) fuel vm _ (A.accepts _ host hwf S.entry E) hrun).imp_left
    fun ⟨k, m', hk, hs, hh⟩ => ⟨k, m', hk, hs, (A.holds _ host hwf hh).mem (memorySyscalls_notOk hsys)⟩⟩

section
variable {ver : Version} {text : ByteArray} {entry : Nat} {cfg : AgaveConfig} {prog : VerifiedProgram}

/-- **Every verified program, as it is or through either pipeline**, for any syscalls that write guest memory only. -/
theorem target_tx_run_mem_at (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23)
    (o : Option OptPreset) (order : Array UInt32) {ir : PackedIrProg} (hir : ir = runPreset o (liftVerifiedProgramWithRaw prog text))
    {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) (ra : BitVec 64) {P : TxPlacement} (hmem : P.answers = true → MemSyscalls.BuiltinMem sys) {cow : Nat → Bool}
    (hcode : (compileArm64Target order ir (planOf ir)).code.size ≠ 0) (fuel : Nat) {vm vmF : VmState} {code : ExitCode}
    (hP : P.Wf (compileArm64Target order ir (planOf ir)).code cfg vm.mem) (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm)
    (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmF) :
    TxRunsMemAt P ver (compileArm64Target order ir (planOf ir)).code hsys hmem cow ra vm code vmF := by
  obtain ⟨h1, h2, -⟩ := verifyProgramWithConfig_raw_operandOk verified
  obtain ⟨⟨e1, e2, -, -⟩, e5⟩ := runPreset_header o (liftVerifiedProgramWithRaw prog text)
  have wf0 := verifyProgramWithConfig_targetIrWf _ _ _ _ hcfg _ verified hsz
  have wf : TargetIrWf ir := by
    rw [hir]
    rcases o with _ | _ | _
    · exact wf0
    · exact optimizePackedFusedFull_targetIrWf _ wf0 (fresh_lifted prog text)
    · exact optimizePackedQuick_targetIrWf _ wf0 (fresh_lifted prog text)
  -- the run of the program the backend was given
  have hrun0 := (verifyProgramWithConfig_liftWithRaw_eq_sbpf ver text entry cfg prog verified (by omega) sys fuel vm).trans hrun
  have run : ∃ v, packedSemantics.runFuel ir sys fuel vm = .halt code v ∧ vmF.pc = v.pc ∧ vmF.cu = v.cu ∧ vmF.mem = v.mem ∧ (code = .ok → vmF.getReg 0 = v.getReg 0) := by
    rw [hir]
    have key : ∀ opt : VerifiedPackedPass packedSemantics.runFuel, ∃ v, packedSemantics.runFuel (opt.run (liftVerifiedProgramWithRaw prog text)) sys fuel vm = .halt code v ∧
        vmF.pc = v.pc ∧ vmF.cu = v.cu ∧ vmF.mem = v.mem ∧ (code = .ok → vmF.getReg 0 = v.getReg 0) := fun opt => by
      have hs := opt.sound (liftVerifiedProgramWithRaw prog text) sys hwf.pcWf fuel vm S.entry
      rw [hrun0] at hs
      revert hs
      cases packedSemantics.runFuel (opt.run (liftVerifiedProgramWithRaw prog text)) sys fuel vm with
      | cont => intro hs; exact hs.elim
      | halt code' v =>
        rintro ⟨rfl, q1, q2, q3, q4, q5⟩
        exact ⟨v, rfl, q1.symm, q2.symm, q4.symm, fun e => (q5 e).symm⟩
    rcases o with _ | o
    · exact ⟨vmF, hrun0, rfl, rfl, rfl, fun _ => rfl⟩
    · exact key o.pass
  obtain ⟨v, hv, q1, q2, q3, q4⟩ := run
  have A : AdequateImage (compileArm64Target order ir (planOf ir)) ir.version ir.cfg ir := by
    rw [hir] at hcode ⊢
    exact pipeline_adequate hcfg verified hsz o order (hir ▸ (buildMachPlan_canonicalWf _ wf.toPackedIrWf wf.numSlots_lt).laid) hcode
  have g1 : ir.version = ver := by rw [hir]; exact e1.trans h1
  have g2 : ir.cfg = cfg := by rw [hir]; exact e2.trans h2
  have S' : TxStarts ir vm := ⟨⟨S.entry.regsWf, S.entry.pc.trans (by rw [hir]; exact e5.symm), S.entry.frames⟩, by rw [hir, e1]; exact S.mem, by rw [hir, e1, e2]; exact S.stack⟩
  have h := image_tx_run_mem_at A hsys hwf ra (P := P) hmem (cow := cow) fuel (by rw [g2]; exact hP) S' hv
  rw [g1] at h
  exact h.congr q1 q2 q3 q4

/-- **A Solana program**, with every built-in syscall. -/
theorem target_solana_run_mem_at (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23)
    (o : Option OptPreset) (order : Array UInt32) {ir : PackedIrProg} (hir : ir = runPreset o (liftVerifiedProgramWithRaw prog text)) (c : SyscallCfg) (ra : BitVec 64) {P : TxPlacement}
    (hmem : P.answers = true → MemSyscalls.BuiltinMem (solanaBuiltinSyscallHandler c)) {cow : Nat → Bool}
    (hcode : (compileArm64Target order ir (planOf ir)).code.size ≠ 0) (fuel : Nat) {vm vmF : VmState} {code : ExitCode}
    (hP : P.Wf (compileArm64Target order ir (planOf ir)).code cfg vm.mem) (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm)
    (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRunsMemAt P ver (compileArm64Target order ir (planOf ir)).code (solanaBuiltin_memorySyscalls c) hmem cow ra vm code vmF :=
  target_tx_run_mem_at verified hcfg hsz o order hir _ (solanaBuiltin_targetWf c) ra hmem hcode fuel hP S hrun

/-- The same in the placement that serves every transaction. -/
theorem target_solana_run_mem (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23)
    (o : Option OptPreset) (order : Array UInt32) {ir : PackedIrProg} (hir : ir = runPreset o (liftVerifiedProgramWithRaw prog text)) (c : SyscallCfg) (ra : BitVec 64) (cow : Nat → Bool)
    (hcode : (compileArm64Target order ir (planOf ir)).code.size ≠ 0) (fuel : Nat) {vm vmF : VmState} {code : ExitCode}
    (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm) (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRunsMemAt (txPlacement cfg.maxCallDepth) ver (compileArm64Target order ir (planOf ir)).code (solanaBuiltin_memorySyscalls c) txPlacement_asks cow ra vm code vmF :=
  target_solana_run_mem_at verified hcfg hsz o order hir c ra txPlacement_asks hcode fuel (txPlacement_wf hcfg.callDepth_lt (Arm64TargetCompile.target_small _ _ _) S.mem) S hrun

end

#trjitt_verify_axioms image_tx_run_mem_at
#trjitt_verify_axioms target_tx_run_mem_at
#trjitt_verify_axioms target_solana_run_mem_at
#trjitt_verify_axioms target_solana_run_mem

end Trjitt.Backend.Arm64ProgramWitness
