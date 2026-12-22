import Trjitt.Backend.X64TxEntry
import Trjitt.Backend.X64ProgramWitness
import Trjitt.SolanaMemorySyscalls

/-!
# Compiled programs on a transaction, with the built-in syscalls

`checked_tx_run`: a program that passes `coverB` runs as the guest does on memory with contents: a read-only
image, a heap, an input buffer and mapped accounts, some of them copy-on-write (`TxMem`). The syscalls may
write that memory (`MemorySyscalls`). The host exists (`memoryHost`), and so does the C call (`txEntry_call`).

* `lifted_tx_run`: a verified program compiled without the optimizer.
* `solana_tx_run`: the same against the reference sBPF interpreter, with `solanaBuiltinSyscallHandler`: every
  built-in Solana syscall, for every configuration.
* `quick_tx_run`, `full_tx_run`: the image of the optimized program, against the run of the program as verified;
  `quick_solana_run`, `full_solana_run` against the reference interpreter.
-/

namespace Trjitt.Backend.X64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.SvmSyscalls
open Trjitt.Tactics.FrameSpec
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64SliceSim Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64RunSlots Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64EntryLive Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ColdBroke Trjitt.Backend.X64CoverCheck

/-- The start states: a transaction's memory with a writable stack of the configured size, and `r10` on top of the
    first frame. The other registers and all contents are free. -/
structure TxBegins (ir : PackedIrProg) (vm : VmState) : Prop where
  entry : EntryState ir vm
  mem   : TxMem ir.version vm.mem
  size  : vm.mem.stack.data.size = ir.cfg.maxCallDepth * ir.cfg.stackFrameSize
  stack : vm.mem.stack.writable = true
  r10   : vm.getReg 10 = 0x200000000 + ir.cfg.stackFrameSize.toUInt64

/-- **The image runs as the guest does**: `Runs` on the memory of a transaction. `cow` says which writable accounts are
    still copy-on-write when the image is called. -/
def TxRuns (arch : X64Arch) (ir : PackedIrProg) (plan : MachPlan) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (cow : Nat → Bool)
    (vm : VmState) (code : ExitCode) (vmF : VmState) (pos : Nat) : Prop :=
  let a := txAbi ir.cfg.maxCallDepth vm.mem.extRegions.size
  (∃ (k : Nat) (m' : X64Arch.MachineState × HostSide), 1 ≤ k ∧
    StepN (arch.oracleMachine (memoryHost ir.version arch.profile (oracleEnv a) hsys)) k ((txEntry a (compileX64 ir plan).code cow vm, pos), .of vm) m' ∧
    Observed a code vmF m'.1.1) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0)

/-- **Every checked program with a small image, on every transaction**. -/
theorem checked_tx_run {ir : PackedIrProg} {plan : MachPlan} {fast : Bool}
    (hC : X64ProgramSim.Covered ir plan fast ∧ ∀ i, i < plan.blocks.size → ColdOk ir plan i)
    (hsize : (compileX64 ir plan).code.size < 2 ^ 31 - 4096) (F : StackFacts ir)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys)
    (hk : plan.hasSyscalls = true → SyscallKeeps sys) (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode}
    (S : TxBegins ir vm) (pos : Nat) (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) :
    TxRuns arch ir plan hsys cow vm code vmF pos := by
  obtain ⟨he, hm, hs, hw, hr10⟩ := S
  obtain ⟨f2, f3, f4, f5⟩ := F
  have hA := txEntry_call (prof := arch.profile) (cfg := ir.cfg) (cow := cow) (by rw [f2]; decide) hm hsize
  have X : Setting arch (txAbi ir.cfg.maxCallDepth vm.mem.extRegions.size) ir plan fast
      (memoryHost ir.version arch.profile (oracleEnv (txAbi ir.cfg.maxCallDepth vm.mem.extRegions.size)) hsys) :=
    ⟨hC.1, memoryHost_serves _ _ _ hsys, hwf, hk, hA.wf, hA.room, hA.pre.env.imgFits⟩
  have h10 : (vm.getReg 10).toNat = 0x200001000 := by rw [hr10, f3]; decide
  have hsz : vm.mem.stack.data.size = 262144 := by rw [hs, f2, f3]
  exact program_whole_run X (brokes X hC.2) (ridesAll X (brokes X hC.2)) fuel (m := ((_, pos), .of vm)) he
    (by unfold R10InStackBand; rw [h10]; decide)
    (fun _ => ⟨hw, by rw [hsz]; decide, by
      have eb : FrameGuest.stackBase.toNat = 0x200000000 := by decide
      constructor <;> rw [eb] <;> first
        | (rw [h10, f3]; decide)
        | (rw [h10, f4, f5, hsz]; decide)
        | (rw [hsz]; decide)⟩) rfl hA hrun

section
variable {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}

/-- **A verified program without the optimizer**, once `coverB` accepts it and its image is small. -/
theorem lifted_tx_run (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hv : ver.manualStackFrameBump = false) {plan : MachPlan}
    (hp : plan = buildMachPlan (liftVerifiedProgramWithRaw prog text) (FastFrontend.buildBlockBoundsCfg (liftVerifiedProgramWithRaw prog text)))
    (checked : coverB (liftVerifiedProgramWithRaw prog text) plan true = true)
    (hcode : 3 * (compileX64 (liftVerifiedProgramWithRaw prog text) plan).code.size < 2 ^ 31)
    (hids : (compileX64CodeBuf (liftVerifiedProgramWithRaw prog text) plan).2.size < 2 ^ 32)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) (hk : SyscallKeeps sys)
    (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : packedSemantics.runFuel (liftVerifiedProgramWithRaw prog text) sys fuel vm = .halt code vmF) :
    TxRuns arch (liftVerifiedProgramWithRaw prog text) plan hsys cow vm code vmF pos := by
  have wf := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
  have canon : CanonicalPlanWf packedSemantics (liftVerifiedProgramWithRaw prog text) plan := by
    rw [hp]; exact buildMachPlan_canonicalWf _ wf.toPackedIrWf wf.numSlots_lt
  obtain ⟨h1, h2, -⟩ := verifyProgramWithConfig_raw_operandOk verified
  have e1 : (liftVerifiedProgramWithRaw prog text).cfg = .forVersion ver := h2
  have e2 : (liftVerifiedProgramWithRaw prog text).version = ver := h1
  have F : StackFacts (liftVerifiedProgramWithRaw prog text) := by
    unfold StackFacts
    rw [e1, e2]
    refine ⟨rfl, rfl, ?_, rfl⟩
    unfold callFrameBump
    rw [hv]; rfl
  exact checked_tx_run (covered_of_check wf canon (.of_code hcode hids) (fun _ => lifted_frameSafe verified wf hv) checked) (by omega) F arch hsys hwf
    (fun _ => hk) cow fuel S pos hrun

/-- The built-in syscalls keep what compiled code relies on. -/
theorem solanaBuiltin_syscallKeeps (c : SyscallCfg) : SyscallKeeps (solanaBuiltinSyscallHandler c) where
  cont := fun hr h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := solanaBuiltin_keeps hr (.inl h)
    exact ⟨by rw [h4]; exact hr, h2, h3, h5, congrArg MemRegion.vaddr h1.rodata⟩
  halt := fun hr h => (solanaBuiltin_keeps hr (.inr ⟨_, h⟩)).2.2.2.2

/-- **A Solana program on a transaction.** What the reference interpreter computes with the built-in syscalls, the image
    computes: exit code, meter, halt pc and result. -/
theorem solana_tx_run (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hv : ver.manualStackFrameBump = false) {plan : MachPlan}
    (hp : plan = buildMachPlan (liftVerifiedProgramWithRaw prog text) (FastFrontend.buildBlockBoundsCfg (liftVerifiedProgramWithRaw prog text)))
    (checked : coverB (liftVerifiedProgramWithRaw prog text) plan true = true)
    (hcode : 3 * (compileX64 (liftVerifiedProgramWithRaw prog text) plan).code.size < 2 ^ 31)
    (hids : (compileX64CodeBuf (liftVerifiedProgramWithRaw prog text) plan).2.size < 2 ^ 32)
    (arch : X64Arch) (c : SyscallCfg) (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode}
    (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRuns arch (liftVerifiedProgramWithRaw prog text) plan (solanaBuiltin_memorySyscalls c) cow vm code vmF pos :=
  lifted_tx_run verified hsz hv hp checked hcode hids arch _ (solanaBuiltin_targetWf c) (solanaBuiltin_syscallKeeps c) cow fuel S pos
    ((verifyProgramWithConfig_liftWithRaw_eq_sbpf ver text entry (.forVersion ver) prog verified (by omega) _ fuel vm).trans hrun)

/-! ## Through the optimizer -/

theorem txRuns_congr {arch : X64Arch} {ir : PackedIrProg} {plan : MachPlan} {sys : SyscallHandler} {hsys : MemorySyscalls sys} {cow : Nat → Bool}
    {vm vmF vmF' : VmState} {code : ExitCode} {pos : Nat} (h : TxRuns arch ir plan hsys cow vm code vmF pos) (hpc : vmF'.pc = vmF.pc)
    (hcu : vmF'.cu = vmF.cu) (hr : code = .ok → vmF'.getReg 0 = vmF.getReg 0) : TxRuns arch ir plan hsys cow vm code vmF' pos := by
  rcases h with ⟨k, m', h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact .inl ⟨k, m', h1, h2, h3.clean, h3.exit, h3.abort, by rw [hcu]; exact h3.cu, by rw [hpc]; exact h3.haltPc, fun e => by rw [hr e]; exact h3.r0 e⟩
  · exact .inr ⟨h1, by rw [hcu]; exact h2⟩

/-- **A verified program through an optimizer pass, on a transaction**: a C call of the image returns what the run of the program as
    verified returns. -/
theorem pass_tx_run (opt : VerifiedPackedPass packedSemantics.runFuel)
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog)
    (hv : ver.manualStackFrameBump = false)
    (wf : TargetIrWf (opt.run (liftVerifiedProgramWithRaw prog text)))
    (safe : Trjitt.Ir.FrameSafe (opt.run (liftVerifiedProgramWithRaw prog text)))
    (hver : (opt.run (liftVerifiedProgramWithRaw prog text)).version = (liftVerifiedProgramWithRaw prog text).version)
    (hcfg : (opt.run (liftVerifiedProgramWithRaw prog text)).cfg = (liftVerifiedProgramWithRaw prog text).cfg) {plan : MachPlan}
    (hp : plan = buildMachPlan (opt.run (liftVerifiedProgramWithRaw prog text))
      (FastFrontend.buildBlockBoundsCfg (opt.run (liftVerifiedProgramWithRaw prog text))))
    (checked : coverB (opt.run (liftVerifiedProgramWithRaw prog text)) plan true = true)
    (hcode : 3 * (compileX64 (opt.run (liftVerifiedProgramWithRaw prog text)) plan).code.size < 2 ^ 31)
    (hids : (compileX64CodeBuf (opt.run (liftVerifiedProgramWithRaw prog text)) plan).2.size < 2 ^ 32)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) (hk : SyscallKeeps sys)
    (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : packedSemantics.runFuel (liftVerifiedProgramWithRaw prog text) sys fuel vm = .halt code vmF) :
    TxRuns arch (opt.run (liftVerifiedProgramWithRaw prog text)) plan hsys cow vm code vmF pos := by
  obtain ⟨hC, F⟩ := pass_covered opt verified hv wf safe hver hcfg hp checked hcode hids
  obtain ⟨he, hm, hs, hw, hr⟩ := S
  have S' : TxBegins (opt.run (liftVerifiedProgramWithRaw prog text)) vm :=
    ⟨⟨he.regsWf, he.pc.trans (opt.entryPc_eq _).symm, he.frames⟩, by rw [hver]; exact hm, by rw [hcfg]; exact hs, hw, by rw [hcfg]; exact hr⟩
  have hs := opt.sound (liftVerifiedProgramWithRaw prog text) sys hwf.pcWf fuel vm he
  rw [hrun] at hs
  revert hs
  cases ho : packedSemantics.runFuel (opt.run (liftVerifiedProgramWithRaw prog text)) sys fuel vm with
  | cont => intro hs; exact hs.elim
  | halt code' vmF' =>
    intro hs
    obtain ⟨rfl, q1, q2, q3, q4, q5⟩ := hs
    exact txRuns_congr (checked_tx_run hC (by omega) F arch hsys hwf (fun _ => hk) cow fuel S' pos ho) q1.symm q2.symm fun e => (q5 e).symm

/-- **The Quick pipeline on a transaction.** Mainnet's SPL Token passes the evaluations. -/
theorem quick_tx_run
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hv : ver.manualStackFrameBump = false) {ir : PackedIrProg}
    (hir : ir = FusedPipeline.optimizePackedQuick.run (liftVerifiedProgramWithRaw prog text))
    {plan : MachPlan} (hp : plan = buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)) (checked : coverB ir plan true = true)
    (hcode : 3 * (compileX64 ir plan).code.size < 2 ^ 31) (hids : (compileX64CodeBuf ir plan).2.size < 2 ^ 32)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) (hk : SyscallKeeps sys)
    (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : packedSemantics.runFuel (liftVerifiedProgramWithRaw prog text) sys fuel vm = .halt code vmF) :
    TxRuns arch ir plan hsys cow vm code vmF pos := by
  subst hir
  have wf0 := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
  have hh := SameHeader.of_hdr (FusedPipeline.optimizePackedQuick_hdr (liftVerifiedProgramWithRaw prog text))
  exact pass_tx_run _ verified hv (optimizePackedQuick_targetIrWf _ wf0) (optimizedQuick_frameSafe verified hv) hh.1 hh.2.1 hp checked hcode hids
    arch hsys hwf hk cow fuel S pos hrun

/-- **The full pipeline on a transaction**, for the programs whose blocks are all covered. -/
theorem full_tx_run
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hv : ver.manualStackFrameBump = false) {ir : PackedIrProg}
    (hir : ir = FusedPipeline.optimizePackedFusedFull.run (liftVerifiedProgramWithRaw prog text))
    {plan : MachPlan} (hp : plan = buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)) (checked : coverB ir plan true = true)
    (hcode : 3 * (compileX64 ir plan).code.size < 2 ^ 31) (hids : (compileX64CodeBuf ir plan).2.size < 2 ^ 32)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) (hk : SyscallKeeps sys)
    (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : packedSemantics.runFuel (liftVerifiedProgramWithRaw prog text) sys fuel vm = .halt code vmF) :
    TxRuns arch ir plan hsys cow vm code vmF pos := by
  have wf0 := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
  have h1 := optimizePackedFusedFull_targetIrWf _ wf0
  have h2 := optimizedFull_frameSafe verified hv
  obtain ⟨h3, h4, -⟩ := optimizePackedFusedFull_header (liftVerifiedProgramWithRaw prog text)
  generalize FusedPipeline.optimizePackedFusedFull = opt at *
  subst hir
  exact pass_tx_run opt verified hv h1 h2 h3 h4 hp checked hcode hids arch hsys hwf hk cow fuel S pos hrun

/-- **A Solana program through the Quick pipeline, on a transaction**: what the reference interpreter computes with the built-in
    syscalls, the image computes. -/
theorem quick_solana_run
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hv : ver.manualStackFrameBump = false) {ir : PackedIrProg}
    (hir : ir = FusedPipeline.optimizePackedQuick.run (liftVerifiedProgramWithRaw prog text))
    {plan : MachPlan} (hp : plan = buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)) (checked : coverB ir plan true = true)
    (hcode : 3 * (compileX64 ir plan).code.size < 2 ^ 31) (hids : (compileX64CodeBuf ir plan).2.size < 2 ^ 32)
    (arch : X64Arch) (c : SyscallCfg) (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode}
    (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRuns arch ir plan (solanaBuiltin_memorySyscalls c) cow vm code vmF pos :=
  quick_tx_run verified hsz hv hir hp checked hcode hids arch _ (solanaBuiltin_targetWf c) (solanaBuiltin_syscallKeeps c) cow fuel S pos
    ((verifyProgramWithConfig_liftWithRaw_eq_sbpf ver text entry (.forVersion ver) prog verified (by omega) _ fuel vm).trans hrun)

/-- The same through the full pipeline. -/
theorem full_solana_run
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hv : ver.manualStackFrameBump = false) {ir : PackedIrProg}
    (hir : ir = FusedPipeline.optimizePackedFusedFull.run (liftVerifiedProgramWithRaw prog text))
    {plan : MachPlan} (hp : plan = buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)) (checked : coverB ir plan true = true)
    (hcode : 3 * (compileX64 ir plan).code.size < 2 ^ 31) (hids : (compileX64CodeBuf ir plan).2.size < 2 ^ 32)
    (arch : X64Arch) (c : SyscallCfg) (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode}
    (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRuns arch ir plan (solanaBuiltin_memorySyscalls c) cow vm code vmF pos :=
  full_tx_run verified hsz hv hir hp checked hcode hids arch _ (solanaBuiltin_targetWf c) (solanaBuiltin_syscallKeeps c) cow fuel S pos
    ((verifyProgramWithConfig_liftWithRaw_eq_sbpf ver text entry (.forVersion ver) prog verified (by omega) _ fuel vm).trans hrun)

end

#trjitt_verify_axioms checked_tx_run
#trjitt_verify_axioms lifted_tx_run
#trjitt_verify_axioms solanaBuiltin_syscallKeeps
#trjitt_verify_axioms solana_tx_run
#trjitt_verify_axioms pass_tx_run
#trjitt_verify_axioms quick_tx_run
#trjitt_verify_axioms full_tx_run
#trjitt_verify_axioms quick_solana_run
#trjitt_verify_axioms full_solana_run

end Trjitt.Backend.X64ProgramWitness
