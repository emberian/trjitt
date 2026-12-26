import Trjitt.Backend.Arm64TxRun
import Trjitt.Backend.Arm64TargetCompile

/-!
# Transaction observations for nonempty ARM64 target images

For verified programs with a nonempty `compileArm64Target` image, `target_tx_run_mem_at` compares the
unoptimized, Quick or full pipeline with the reference interpreter. The layout hint is arbitrary.
The host supplies a well-formed placement and a memory-only handler satisfying the target contract.

On return the meter and halt PC agree, including on `outOfCompute`.
Status agrees except that `syscallAbort` requires only a nonzero status. Only `ok` guarantees
r0 and final guest memory. For `outOfCompute` with positive units, the step bound may have
expired and no machine return is required.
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

/-- An adequate image in a well-formed placement.
    On return the meter and halt PC agree, including on `outOfCompute`.
    Status agrees except that `syscallAbort` requires only a nonzero status. Only `ok` guarantees
    r0 and final guest memory. For `outOfCompute` with positive units, the step bound may have
    expired and no machine return is required. -/
theorem image_tx_run_mem_at {ir : PackedIrProg} {art : CompiledArtifact} (A : AdequateImage art ir.version ir.cfg ir)
    {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) (ra : BitVec 64)
    {P : TxPlacement} (hmem : P.answers = true → MemSyscalls.BuiltinMem sys) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (hP : P.Wf art.code ir.cfg vm.mem) (S : TxStarts ir vm)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : TxRunsMemAt P ir.version art.code hsys hmem ra vm code vmF := by
  have C := txState_call (ra := ra) S.mem hP
  let host : Arm64Host (siteOf P ra) art ir.version ir.cfg sys :=
    { env := P.env art.code, call := memoryHost ir.version _ hP.env hsys hmem, serves := memoryHost_serves _ _ _ hsys hmem, wf := hP.env, ctx := rfl, img := hP.image
      room := hP.room, deep := hP.deep
      place := ⟨hP.codeNe, by
        have c := hP.env.code_canon
        unfold Trjitt.Emit.MemAndCallSim.HostSpan.canonicalLa48 Trjitt.Emit.MemAndCallSim.la48UserLimit at c
        have c : P.code.toNat + _ < 2 ^ 47 := c
        show P.code.toNat + 2 ^ 32 ≤ 2 ^ 64
        omega⟩ }
  have E : Entered host vm (txState P art.code ra vm, .of vm) := ⟨C, tx_at hP, rfl, S.stack⟩
  exact ⟨hP.env, (packedSegmentSim_whole_run (A.sim _ host hwf) fuel vm _ (A.accepts _ host hwf S.entry E) hrun).imp_left
    fun ⟨k, m', hk, hs, hh⟩ => ⟨k, m', hk, hs, A.holds _ host hwf hh⟩⟩

section
variable {ver : Version} {text : ByteArray} {entry : Nat} {cfg : AgaveConfig} {prog : VerifiedProgram}

/-- A nonempty target image for a verified program with the selected pipeline.
    On return the meter and halt PC agree, including on `outOfCompute`.
    Status agrees except that `syscallAbort` requires only a nonzero status. Only `ok` guarantees
    r0 and final guest memory. For `outOfCompute` with positive units, the step bound may have
    expired and no machine return is required. -/
theorem target_tx_run_mem_at (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23)
    (o : Option OptPreset) (order : Array UInt32) {ir : PackedIrProg} (hir : ir = runPreset o (liftVerifiedProgramWithRaw prog text))
    {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) (ra : BitVec 64) {P : TxPlacement} (hmem : P.answers = true → MemSyscalls.BuiltinMem sys)
    (hcode : (compileArm64Target order ir (planOf ir)).code.size ≠ 0) (fuel : Nat) {vm vmF : VmState} {code : ExitCode}
    (hP : P.Wf (compileArm64Target order ir (planOf ir)).code cfg vm.mem) (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm)
    (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmF) :
    TxRunsMemAt P ver (compileArm64Target order ir (planOf ir)).code hsys hmem ra vm code vmF := by
  obtain ⟨h1, h2, -⟩ := verifyProgramWithConfig_raw_operandOk verified
  obtain ⟨⟨e1, e2, -, -⟩, e5⟩ := runPreset_header o (liftVerifiedProgramWithRaw prog text)
  have wf0 := verifyProgramWithConfig_targetIrWf _ _ _ _ hcfg _ verified hsz
  have wf : TargetIrWf ir := by
    rw [hir]
    rcases o with _ | o
    · exact wf0
    · exact optPreset_targetIrWf o _ wf0 (fresh_lifted prog text)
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
  have S' : TxStarts ir vm := ⟨⟨S.entry.regsWf, S.entry.pc.trans (by rw [hir]; exact e5.symm), S.entry.frames⟩, by rw [hir, e1]; exact S.mem, S.units, by rw [hir, e1, e2]; exact S.stack⟩
  have h := image_tx_run_mem_at A hsys hwf ra (P := P) hmem fuel (by rw [g2]; exact hP) S' hv
  rw [g1] at h
  exact h.congr q1 q2 q3 q4

/-- A nonempty target image with the built-in Solana handler.
    On return the meter and halt PC agree, including on `outOfCompute`.
    Status agrees except that `syscallAbort` requires only a nonzero status. Only `ok` guarantees
    r0 and final guest memory. For `outOfCompute` with positive units, the step bound may have
    expired and no machine return is required. -/
theorem target_solana_run_mem_at (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23)
    (o : Option OptPreset) (order : Array UInt32) {ir : PackedIrProg} (hir : ir = runPreset o (liftVerifiedProgramWithRaw prog text)) (c : SyscallCfg) (ra : BitVec 64) {P : TxPlacement}
    (hmem : P.answers = true → MemSyscalls.BuiltinMem (solanaBuiltinSyscallHandler c))
    (hcode : (compileArm64Target order ir (planOf ir)).code.size ≠ 0) (fuel : Nat) {vm vmF : VmState} {code : ExitCode}
    (hP : P.Wf (compileArm64Target order ir (planOf ir)).code cfg vm.mem) (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm)
    (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRunsMemAt P ver (compileArm64Target order ir (planOf ir)).code (solanaBuiltin_memorySyscalls c) hmem ra vm code vmF :=
  target_tx_run_mem_at verified hcfg hsz o order hir _ (solanaBuiltin_targetWf c) ra hmem hcode fuel hP S hrun

/-- A nonempty target image with the built-in handler in the default placement.
    On return the meter and halt PC agree, including on `outOfCompute`.
    Status agrees except that `syscallAbort` requires only a nonzero status. Only `ok` guarantees
    r0 and final guest memory. For `outOfCompute` with positive units, the step bound may have
    expired and no machine return is required. -/
theorem target_solana_run_mem (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (hcfg : TargetConfigWf cfg) (hsz : text.size / 8 < 2 ^ 23)
    (o : Option OptPreset) (order : Array UInt32) {ir : PackedIrProg} (hir : ir = runPreset o (liftVerifiedProgramWithRaw prog text)) (c : SyscallCfg) (ra : BitVec 64) (cow : Nat → Bool)
    (hcode : (compileArm64Target order ir (planOf ir)).code.size ≠ 0) (fuel : Nat) {vm vmF : VmState} {code : ExitCode}
    (S : TxStarts (liftVerifiedProgramWithRaw prog text) vm) (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRunsMemAt (txPlacement cfg.maxCallDepth vm.mem cow) ver (compileArm64Target order ir (planOf ir)).code (solanaBuiltin_memorySyscalls c) (by simp [txPlacement_answers_eq_false]) ra vm code vmF :=
  target_solana_run_mem_at verified hcfg hsz o order hir c ra (by simp [txPlacement_answers_eq_false]) hcode fuel (txPlacement_wf hcfg.callDepth_lt (Arm64TargetCompile.target_small _ _ _) S.mem cow) S hrun

end

#trjitt_verify_axioms image_tx_run_mem_at
#trjitt_verify_axioms target_tx_run_mem_at
#trjitt_verify_axioms target_solana_run_mem_at
#trjitt_verify_axioms target_solana_run_mem

end Trjitt.Backend.Arm64ProgramWitness
