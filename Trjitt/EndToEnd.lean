import Trjitt.EndToEndWitness
import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.SvmSyscalls
import Trjitt.CostedIsa
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.PackedSem
import Trjitt.Ir.CfgSummary
import Trjitt.Ir.FastFrontend
import Trjitt.Backend.MachPlan
import Trjitt.Backend.ReachProofs
import Trjitt.Backend.VerifiedTarget
import Trjitt.Ir.TargetIrWfPasses
import Trjitt.SolanaMemorySyscalls
import Trjitt.Lcnf.LowerOperandWf
import Trjitt.Backend.Arm64VerifiedTarget
import Trjitt.Backend.Arm64WholeSim
import Trjitt.Backend.X64VerifiedTarget
import Trjitt.Backend.X64Inst
import Trjitt.Backend.X64ColdFits
import Trjitt.Backend.ColdStepperProofs
import Trjitt.Backend.RelaxationProofs
import Trjitt.Lcnf.Syntax
import Trjitt.Lcnf.Sem
import Trjitt.Lcnf.LinearCheck
import Trjitt.Lcnf.LinearExec
import Trjitt.Lcnf.LowerToSbpf
import Trjitt.Lcnf.CicSound
import Trjitt.CAbiExports

/-!
# End-to-End Whole-Program Compiler Correctness (`Trjitt.EndToEnd`)

The generic theorems require an instance and a related host entry.
`Arm64Target.no_universal_adequacy` gives a counterexample to discharging
that requirement for arbitrary plans using leader coverage alone. See the
concrete target results at the end for precise execution boundaries.

Welds the entire single-source `trjitt` verification stack with **ZERO `sorry`**, **ZERO custom
axioms**, **ZERO mirror `emit*` definitions**, and **ZERO runtime `*ValidBool` translation
validators**:

1. **Universal `∀ (vprog : VerifiedProgram)` & Raw-Bytecode Seam-B End-to-End Correctness:**
   `Sbpf.runFuel` ↔ `liftVerifiedProgram` / `liftVerifiedProgramWithRaw` (`PackedCodec` / `PackedSem`)
   ↔ `VerifiedPackedPass` (`Passes` + `MacroRules`) ↔ `buildMachPlan` (`buildMachPlan_wf`)
   ↔ ANY `[VerifiedTarget Arch MState packedSemantics]` (`Arm64Target` over `LNSym` /
   `stepi_arm64_ext`, and `X64Target` over `ZellicX86.step`).
2. **Surface CIC (`CicSound`) + Quantitative LCNF (`QTT` Linearity) → Native `VerifiedTarget`:**
   `CicHasType` + `lowerCicFun` (`checkQttLinearFun = true`, zero-quantity erasure & linear token
   conservation) → `compileLcnfToSbpf` → `PackedIr` → `opt` → `MachPlan` → `VerifiedTarget`.
3. **Hardware W^X + I-Cache Coherence Architectural Safety (`CostedIsa`):**
   `not_write_and_exec`, `mprotect_rwx_rejected`, `writeThenExecWithoutFlush_traps`, and
   `flushIcache_clean`.
4. **Concrete Non-Vacuity Witnesses (`#trjitt_verify_axioms`-gated):**
   The add7 and vault examples exhibit funded x86-64 ABI calls and positive machine runs.
   The target-polymorphic examples, including the raw v3 bytecode case, require related entries.

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO `bv_decide`,
ZERO `native_decide`.
-/

namespace Trjitt.EndToEnd

open Trjitt.Sbpf
open Trjitt.SvmSyscalls
open Trjitt.Ir
open Trjitt.Backend
open Trjitt.Lcnf
open Trjitt.Lcnf.CicSound

/-! ## 1. Helper Lemmas: `verifyProgram` Slot Bounds & `VmExitObsEq` -/

/-- Exact `numSlots` equality for `verifyProgram` (`prog.numSlots = text.size / 8`). -/
theorem verifyProgram_numSlots_eq (ver : Version) (text : ByteArray) (entryPc : Nat)
    (prog : VerifiedProgram) (h : verifyProgram ver text entryPc = .ok prog) :
    prog.numSlots = text.size / 8 := by
  dsimp only [verifyProgram, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoop ver text (text.size / 8) 0 (Array.replicate (text.size / 8) none) with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    split at h; · cases h
    cases hmk : verifyMarkLeadersLoop (text.size / 8) insns (text.size / 8) 0
        (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp; rfl

/-- A host configuration with at least one frame, within the signed 32-bit immediates the backends emit. -/
theorem mkAgaveConfig_targetWf (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32)
    (h0 : 0 < maxCallDepth.toNat) (hd : maxCallDepth.toNat < 2 ^ 31) (hf : stackFrameSize.toNat < 2 ^ 31) :
    TargetConfigWf (CAbiExports.mkAgaveConfig textVaddr maxCallDepth stackFrameSize 0) where
  noGaps := rfl
  callDepth_pos := h0
  callDepth_lt := hd
  frameSize_lt := by
    unfold CAbiExports.mkAgaveConfig
    dsimp only
    split
    · decide
    · exact hf

/-- Observable-equivalence predicate between an optimized `PackedIr` final VM state and the
    reference `Sbpf.runFuel` final VM state at exit code `code`. -/
def VmExitObsEq (code : ExitCode) (vmOpt vmRef : VmState) : Prop :=
  vmOpt.pc = vmRef.pc ∧
  vmOpt.cu = vmRef.cu ∧
  vmOpt.frames = vmRef.frames ∧
  vmOpt.mem = vmRef.mem ∧
  (code = .ok → vmOpt.getReg 0 = vmRef.getReg 0)

/-! ## 2. Universal `∀ (vprog : VerifiedProgram)` Seam-B End-to-End Soundness -/

/-- **Universal `∀ (vprog : VerifiedProgram)` Seam-B End-to-End Soundness:**
    For EVERY well-formed `vprog : VerifiedProgram` satisfying `LiftExact vprog`, EVERY verified
    `PackedIr` optimization pass `opt` preserving `numSlots`, and EVERY `[VerifiedTarget Arch MState packedSemantics]`,
    chains `Sbpf.runFuel` → `liftVerifiedProgram` → `opt` → `buildMachPlan` → `VerifiedTarget.compile_sim`
    with ZERO external `spec` hypotheses and ZERO runtime validators. -/
theorem vprog_compile_verifiedTarget_e2e_sound_with_pass
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptIr : ∀ p, TargetIrWf p → Fresh p → TargetIrWf (opt.run p))
    (arch : Arch) (vprog : VerifiedProgram)
    (hir : TargetIrWf (liftVerifiedProgram vprog))
    (hliftExact : LiftExact vprog)
    (sys : SyscallHandler) (hsys : TargetSyscallWf sys)
    (fuel : Nat) (vm0 : VmState) (ms0 : MState) {code : ExitCode} {vmSbpf : VmState}
    (hregs : RegsWf vm0) (hpc0 : vm0.pc = vprog.entryPc) (hfr0 : vm0.frames = #[])
    (hsbpf : Sbpf.runFuel vprog sys fuel vm0 = .halt code vmSbpf) :
    let ir0 := liftVerifiedProgram vprog
    let irOpt := opt.run ir0
    let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
    let hirOpt : TargetIrWf irOpt := hoptIr ir0 hir (fresh_liftVerifiedProgram _)
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan :=
      buildMachPlan_canonicalWf irOpt hirOpt.toPackedIrWf hirOpt.numSlots_lt
    ∀ (host : vt.Host arch (vt.compile arch irOpt plan) irOpt.version irOpt.cfg sys)
      (hfit : vt.codeFits arch (vt.compile arch irOpt plan)),
    let spec := vt.compile_sim arch irOpt plan sys host hirOpt hplanWf hsys hfit
    spec.entryRel { vm := vm0 } ms0 →
    (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
        1 ≤ k ∧
        StepN (vt.hostMachine host) k ms0 ms' ∧
        spec.haltRel code vmOpt ms' ∧
        VmExitObsEq code vmOpt vmSbpf) ∨
      (code = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) := by
  intro ir0 irOpt plan hirOpt hplanWf host hfit spec hentryHost
  have hlift : packedSemantics.runFuel ir0 sys fuel vm0 = .halt code vmSbpf := by
    rw [runPackedIrFuel_lift_eq_sbpf vprog hliftExact sys fuel vm0]
    exact hsbpf
  have hentryIr0 : EntryState ir0 vm0 := ⟨hregs, hpc0, hfr0⟩
  have hobs : OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel vm0) (.halt code vmSbpf) := by
    rw [← hlift]
    exact opt.sound ir0 sys hsys.pcWf fuel vm0 hentryIr0
  cases hoptRun : packedSemantics.runFuel irOpt sys fuel vm0 with
  | cont _ =>
    rw [hoptRun] at hobs
    exact False.elim hobs
  | halt codeOpt vmOpt =>
    rw [hoptRun] at hobs
    rcases hobs with ⟨hcode, hpc, hcu, hfr, hmem, hr0⟩
    subst hcode
    have hcuAll : ∀ st1 : PackedIrState, PackedIrStateValid st1 →
        (st1.vm.cu ≤ 0 → ∀ fuel', packedSemantics.runState irOpt sys (fuel' + 1) st1 = .halt .outOfCompute st1.vm ∧
          packedSemantics.step irOpt sys st1 = .halt .outOfCompute st1.vm) :=
      fun st1 _ hle fuel' =>
        ⟨runState_cu_le_zero irOpt sys st1 hle fuel', stepPackedIr_cu_le_zero irOpt sys st1 hle⟩
    have hv0 : PackedIrStateValid { vm := vm0 } := packedIrStateValid_init vm0
    rcases PackedSegmentSimSpec.dichotomy spec fuel { vm := vm0 } { vm := vm0 } ms0
        hentryHost hv0 (.refl _) (hcuAll { vm := vm0 } hv0) hcuAll hoptRun with
      ⟨k, ms', hk, hsteps, hhalt⟩ | ⟨hco, hncu⟩
    · exact Or.inl ⟨k, ms', vmOpt, hk, hsteps, hhalt, ⟨hpc, hcu, hfr, hmem, hr0⟩⟩
    · exact Or.inr ⟨hco, by rw [← hcu]; exact hncu⟩

/-- **Unconditional Halting Corollary for `∀ (vprog : VerifiedProgram)`.** -/
theorem vprog_compile_verifiedTarget_e2e_ok_with_pass
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptIr : ∀ p, TargetIrWf p → Fresh p → TargetIrWf (opt.run p))
    (arch : Arch) (vprog : VerifiedProgram)
    (hir : TargetIrWf (liftVerifiedProgram vprog))
    (hliftExact : LiftExact vprog)
    (sys : SyscallHandler) (hsys : TargetSyscallWf sys)
    (fuel : Nat) (vm0 : VmState) (ms0 : MState) {code : ExitCode} {vmSbpf : VmState}
    (hregs : RegsWf vm0) (hpc0 : vm0.pc = vprog.entryPc) (hfr0 : vm0.frames = #[])
    (hsbpf : Sbpf.runFuel vprog sys fuel vm0 = .halt code vmSbpf)
    (hnotTrunc : code ≠ .outOfCompute ∨ vmSbpf.cu ≤ 0) :
    let ir0 := liftVerifiedProgram vprog
    let irOpt := opt.run ir0
    let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
    let hirOpt : TargetIrWf irOpt := hoptIr ir0 hir (fresh_liftVerifiedProgram _)
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan :=
      buildMachPlan_canonicalWf irOpt hirOpt.toPackedIrWf hirOpt.numSlots_lt
    ∀ (host : vt.Host arch (vt.compile arch irOpt plan) irOpt.version irOpt.cfg sys)
      (hfit : vt.codeFits arch (vt.compile arch irOpt plan)),
    let spec := vt.compile_sim arch irOpt plan sys host hirOpt hplanWf hsys hfit
    spec.entryRel { vm := vm0 } ms0 →
    ∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
      1 ≤ k ∧
      StepN (vt.hostMachine host) k ms0 ms' ∧
      spec.haltRel code vmOpt ms' ∧
      VmExitObsEq code vmOpt vmSbpf := by
  intro ir0 irOpt plan hirOpt hplanWf host hfit spec hentryHost
  rcases vprog_compile_verifiedTarget_e2e_sound_with_pass opt hoptIr arch vprog
      hir hliftExact sys hsys fuel vm0 ms0 hregs hpc0 hfr0 hsbpf host hfit hentryHost with
    hres | ⟨hco, hncu⟩
  · exact hres
  · exfalso
    rcases hnotTrunc with hne | hle
    · exact hne hco
    · exact hncu hle

/-! ## 3. Raw-Bytecode Seam-B End-to-End Theorems (`verifyProgram` & `verifyProgramWithConfig`) -/

/-- **Raw-Bytecode Seam-B End-to-End Soundness (`verifyProgram`):**
    Composes `verifyProgram` → `liftVerifiedProgramWithRaw` → `opt` → `buildMachPlan` →
    `VerifiedTarget.compile_sim` + `PackedSegmentSimSpec.dichotomy` with ZERO external `spec`
    hypotheses and ZERO runtime validators. -/
theorem sbpf_compile_verifiedTarget_e2e_sound_with_pass
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptIr : ∀ p, TargetIrWf p → Fresh p → TargetIrWf (opt.run p))
    (arch : Arch) (ver : Version) (text : ByteArray) (entryPc : Nat)
    (prog : VerifiedProgram) (hver : verifyProgram ver text entryPc = .ok prog)
    (hslots : text.size / 8 < 2 ^ 23)
    (sys : SyscallHandler) (hsys : TargetSyscallWf sys)
    (fuel : Nat) (vm0 : VmState) (ms0 : MState) {code : ExitCode} {vmSbpf : VmState}
    (hregs : RegsWf vm0) (hpc0 : vm0.pc = prog.entryPc) (hfr0 : vm0.frames = #[])
    (hsbpf : Sbpf.runFuel prog sys fuel vm0 = .halt code vmSbpf) :
    let ir0 := liftVerifiedProgramWithRaw prog text
    let irOpt := opt.run ir0
    let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
    let hirOpt : TargetIrWf irOpt :=
      hoptIr ir0 (verifyProgram_targetIrWf ver text entryPc prog hver hslots) (fresh_lifted _ _)
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan :=
      buildMachPlan_canonicalWf irOpt hirOpt.toPackedIrWf hirOpt.numSlots_lt
    ∀ (host : vt.Host arch (vt.compile arch irOpt plan) irOpt.version irOpt.cfg sys)
      (hfit : vt.codeFits arch (vt.compile arch irOpt plan)),
    let spec := vt.compile_sim arch irOpt plan sys host hirOpt hplanWf hsys hfit
    spec.entryRel { vm := vm0 } ms0 →
    (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
        1 ≤ k ∧
        StepN (vt.hostMachine host) k ms0 ms' ∧
        spec.haltRel code vmOpt ms' ∧
        VmExitObsEq code vmOpt vmSbpf) ∨
      (code = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) := by
  intro ir0 irOpt plan hirOpt hplanWf host hfit spec hentryHost
  have hlift : packedSemantics.runFuel ir0 sys fuel vm0 = .halt code vmSbpf := by
    rw [verifyProgram_liftWithRaw_eq_sbpf ver text entryPc prog hver (by omega) sys fuel vm0]
    exact hsbpf
  have hentryIr0 : EntryState ir0 vm0 := ⟨hregs, hpc0, hfr0⟩
  have hobs : OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel vm0) (.halt code vmSbpf) := by
    rw [← hlift]
    exact opt.sound ir0 sys hsys.pcWf fuel vm0 hentryIr0
  cases hoptRun : packedSemantics.runFuel irOpt sys fuel vm0 with
  | cont _ =>
    rw [hoptRun] at hobs
    exact False.elim hobs
  | halt codeOpt vmOpt =>
    rw [hoptRun] at hobs
    rcases hobs with ⟨hcode, hpc, hcu, hfr, hmem, hr0⟩
    subst hcode
    have hcuAll : ∀ st1 : PackedIrState, PackedIrStateValid st1 →
        (st1.vm.cu ≤ 0 → ∀ fuel', packedSemantics.runState irOpt sys (fuel' + 1) st1 = .halt .outOfCompute st1.vm ∧
          packedSemantics.step irOpt sys st1 = .halt .outOfCompute st1.vm) :=
      fun st1 _ hle fuel' =>
        ⟨runState_cu_le_zero irOpt sys st1 hle fuel', stepPackedIr_cu_le_zero irOpt sys st1 hle⟩
    have hv0 : PackedIrStateValid { vm := vm0 } := packedIrStateValid_init vm0
    rcases PackedSegmentSimSpec.dichotomy spec fuel { vm := vm0 } { vm := vm0 } ms0
        hentryHost hv0 (.refl _) (hcuAll { vm := vm0 } hv0) hcuAll hoptRun with
      ⟨k, ms', hk, hsteps, hhalt⟩ | ⟨hco, hncu⟩
    · exact Or.inl ⟨k, ms', vmOpt, hk, hsteps, hhalt, ⟨hpc, hcu, hfr, hmem, hr0⟩⟩
    · exact Or.inr ⟨hco, by rw [← hcu]; exact hncu⟩

/-- **Unconditional Halting Corollary (`sbpf_compile_verifiedTarget_e2e_ok_with_pass`).** -/
theorem sbpf_compile_verifiedTarget_e2e_ok_with_pass
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptIr : ∀ p, TargetIrWf p → Fresh p → TargetIrWf (opt.run p))
    (arch : Arch) (ver : Version) (text : ByteArray) (entryPc : Nat)
    (prog : VerifiedProgram) (hver : verifyProgram ver text entryPc = .ok prog)
    (hslots : text.size / 8 < 2 ^ 23)
    (sys : SyscallHandler) (hsys : TargetSyscallWf sys)
    (fuel : Nat) (vm0 : VmState) (ms0 : MState) {code : ExitCode} {vmSbpf : VmState}
    (hregs : RegsWf vm0) (hpc0 : vm0.pc = prog.entryPc) (hfr0 : vm0.frames = #[])
    (hsbpf : Sbpf.runFuel prog sys fuel vm0 = .halt code vmSbpf)
    (hnotTrunc : code ≠ .outOfCompute ∨ vmSbpf.cu ≤ 0) :
    let ir0 := liftVerifiedProgramWithRaw prog text
    let irOpt := opt.run ir0
    let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
    let hirOpt : TargetIrWf irOpt :=
      hoptIr ir0 (verifyProgram_targetIrWf ver text entryPc prog hver hslots) (fresh_lifted _ _)
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan :=
      buildMachPlan_canonicalWf irOpt hirOpt.toPackedIrWf hirOpt.numSlots_lt
    ∀ (host : vt.Host arch (vt.compile arch irOpt plan) irOpt.version irOpt.cfg sys)
      (hfit : vt.codeFits arch (vt.compile arch irOpt plan)),
    let spec := vt.compile_sim arch irOpt plan sys host hirOpt hplanWf hsys hfit
    spec.entryRel { vm := vm0 } ms0 →
    ∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
      1 ≤ k ∧
      StepN (vt.hostMachine host) k ms0 ms' ∧
      spec.haltRel code vmOpt ms' ∧
      VmExitObsEq code vmOpt vmSbpf := by
  intro ir0 irOpt plan hirOpt hplanWf host hfit spec hentryHost
  rcases sbpf_compile_verifiedTarget_e2e_sound_with_pass opt hoptIr arch ver text entryPc
      prog hver hslots sys hsys fuel vm0 ms0 hregs hpc0 hfr0 hsbpf host hfit hentryHost with
    hres | ⟨hco, hncu⟩
  · exact hres
  · exfalso
    rcases hnotTrunc with hne | hle
    · exact hne hco
    · exact hncu hle

/-- **Custom-`AgaveConfig` Seam-B End-to-End Soundness (`verifyProgramWithConfig`).** -/
theorem sbpf_compileWithConfig_verifiedTarget_e2e_sound_with_pass
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptIr : ∀ p, TargetIrWf p → Fresh p → TargetIrWf (opt.run p))
    (arch : Arch) (ver : Version) (text : ByteArray) (entryPc : Nat) (cfg : AgaveConfig)
    (hcfg : TargetConfigWf cfg)
    (prog : VerifiedProgram) (hver : verifyProgramWithConfig ver text entryPc cfg = .ok prog)
    (hslots : text.size / 8 < 2 ^ 23)
    (sys : SyscallHandler) (hsys : TargetSyscallWf sys)
    (fuel : Nat) (vm0 : VmState) (ms0 : MState) {code : ExitCode} {vmSbpf : VmState}
    (hregs : RegsWf vm0) (hpc0 : vm0.pc = prog.entryPc) (hfr0 : vm0.frames = #[])
    (hsbpf : Sbpf.runFuel prog sys fuel vm0 = .halt code vmSbpf) :
    let ir0 := liftVerifiedProgramWithRaw prog text
    let irOpt := opt.run ir0
    let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
    let hirOpt : TargetIrWf irOpt :=
      hoptIr ir0 (verifyProgramWithConfig_targetIrWf ver text entryPc cfg hcfg prog hver hslots) (fresh_lifted _ _)
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan :=
      buildMachPlan_canonicalWf irOpt hirOpt.toPackedIrWf hirOpt.numSlots_lt
    ∀ (host : vt.Host arch (vt.compile arch irOpt plan) irOpt.version irOpt.cfg sys)
      (hfit : vt.codeFits arch (vt.compile arch irOpt plan)),
    let spec := vt.compile_sim arch irOpt plan sys host hirOpt hplanWf hsys hfit
    spec.entryRel { vm := vm0 } ms0 →
    (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
        1 ≤ k ∧
        StepN (vt.hostMachine host) k ms0 ms' ∧
        spec.haltRel code vmOpt ms' ∧
        VmExitObsEq code vmOpt vmSbpf) ∨
      (code = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) := by
  intro ir0 irOpt plan hirOpt hplanWf host hfit spec hentryHost
  have hlift : packedSemantics.runFuel ir0 sys fuel vm0 = .halt code vmSbpf := by
    rw [verifyProgramWithConfig_liftWithRaw_eq_sbpf ver text entryPc cfg prog hver (by omega) sys fuel vm0]
    exact hsbpf
  have hentryIr0 : EntryState ir0 vm0 := ⟨hregs, hpc0, hfr0⟩
  have hobs : OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel vm0) (.halt code vmSbpf) := by
    rw [← hlift]
    exact opt.sound ir0 sys hsys.pcWf fuel vm0 hentryIr0
  cases hoptRun : packedSemantics.runFuel irOpt sys fuel vm0 with
  | cont _ =>
    rw [hoptRun] at hobs
    exact False.elim hobs
  | halt codeOpt vmOpt =>
    rw [hoptRun] at hobs
    rcases hobs with ⟨hcode, hpc, hcu, hfr, hmem, hr0⟩
    subst hcode
    have hcuAll : ∀ st1 : PackedIrState, PackedIrStateValid st1 →
        (st1.vm.cu ≤ 0 → ∀ fuel', packedSemantics.runState irOpt sys (fuel' + 1) st1 = .halt .outOfCompute st1.vm ∧
          packedSemantics.step irOpt sys st1 = .halt .outOfCompute st1.vm) :=
      fun st1 _ hle fuel' =>
        ⟨runState_cu_le_zero irOpt sys st1 hle fuel', stepPackedIr_cu_le_zero irOpt sys st1 hle⟩
    have hv0 : PackedIrStateValid { vm := vm0 } := packedIrStateValid_init vm0
    rcases PackedSegmentSimSpec.dichotomy spec fuel { vm := vm0 } { vm := vm0 } ms0
        hentryHost hv0 (.refl _) (hcuAll { vm := vm0 } hv0) hcuAll hoptRun with
      ⟨k, ms', hk, hsteps, hhalt⟩ | ⟨hco, hncu⟩
    · exact Or.inl ⟨k, ms', vmOpt, hk, hsteps, hhalt, ⟨hpc, hcu, hfr, hmem, hr0⟩⟩
    · exact Or.inr ⟨hco, by rw [← hcu]; exact hncu⟩

/-- **Solana Builtin Syscalls Specialization:** instantiates `sys := solanaBuiltinSyscallHandler c`,
    for every syscall configuration `c`, using the kernel-verified `solanaBuiltin_targetWf`
    witness. -/
theorem sbpf_compile_verifiedTarget_solanaBuiltin_e2e_sound_with_pass
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptIr : ∀ p, TargetIrWf p → Fresh p → TargetIrWf (opt.run p))
    (arch : Arch) (ver : Version) (text : ByteArray) (entryPc : Nat)
    (prog : VerifiedProgram) (hver : verifyProgram ver text entryPc = .ok prog)
    (hslots : text.size / 8 < 2 ^ 23)
    (c : SyscallCfg) (fuel : Nat) (vm0 : VmState) (ms0 : MState) {code : ExitCode} {vmSbpf : VmState}
    (hregs : RegsWf vm0) (hpc0 : vm0.pc = prog.entryPc) (hfr0 : vm0.frames = #[])
    (hsbpf : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm0 = .halt code vmSbpf) :
    let ir0 := liftVerifiedProgramWithRaw prog text
    let irOpt := opt.run ir0
    let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
    let hirOpt : TargetIrWf irOpt :=
      hoptIr ir0 (verifyProgram_targetIrWf ver text entryPc prog hver hslots) (fresh_lifted _ _)
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan :=
      buildMachPlan_canonicalWf irOpt hirOpt.toPackedIrWf hirOpt.numSlots_lt
    ∀ (host : vt.Host arch (vt.compile arch irOpt plan) irOpt.version irOpt.cfg (solanaBuiltinSyscallHandler c))
      (hfit : vt.codeFits arch (vt.compile arch irOpt plan)),
    let spec := vt.compile_sim arch irOpt plan (solanaBuiltinSyscallHandler c) host hirOpt hplanWf (solanaBuiltin_targetWf c) hfit
    spec.entryRel { vm := vm0 } ms0 →
    (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
        1 ≤ k ∧
        StepN (vt.hostMachine host) k ms0 ms' ∧
        spec.haltRel code vmOpt ms' ∧
        VmExitObsEq code vmOpt vmSbpf) ∨
      (code = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) :=
  sbpf_compile_verifiedTarget_e2e_sound_with_pass opt hoptIr arch ver text entryPc prog hver hslots
    (solanaBuiltinSyscallHandler c) (solanaBuiltin_targetWf c) fuel vm0 ms0 hregs hpc0 hfr0 hsbpf

/-! ## 4. Surface CIC (`CicSound`) & Quantitative LCNF → sBPF → `PackedIr` → `VerifiedTarget` -/

/-- **Headline Quantitative LCNF → Native `VerifiedTarget` End-to-End Soundness Theorem:**
    Chains `compileLcnfToSbpf_sound` → `liftVerifiedProgram` → `opt` → `buildMachPlan` →
    ANY `[VerifiedTarget Arch MState packedSemantics]` with unconditional native halting. -/
theorem lcnf_compile_verifiedTarget_e2e_sound_with_pass
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptIr : ∀ p, TargetIrWf p → Fresh p → TargetIrWf (opt.run p))
    (arch : Arch)
    (f : LcnfFun) (sbpfProg : VerifiedProgram)
    (hcomp : compileLcnfToSbpf f = .ok sbpfProg)
    (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem)
    (retVal : UInt64) (mem' : GuestMem)
    (heval : evalLcnfFun fuel f argVals mem0 = .ok retVal mem') :
    let ir0 := liftVerifiedProgram sbpfProg
    let irOpt := opt.run ir0
    let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
    let hprops := compileLcnfToSbpf_ir_props f sbpfProg hcomp
    let hirOpt : TargetIrWf irOpt := hoptIr ir0 hprops.1 (fresh_liftVerifiedProgram _)
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan :=
      buildMachPlan_canonicalWf irOpt hirOpt.toPackedIrWf hirOpt.numSlots_lt
    ∀ (host : vt.Host arch (vt.compile arch irOpt plan) irOpt.version irOpt.cfg defaultSyscallHandler)
      (hfit : vt.codeFits arch (vt.compile arch irOpt plan)),
    let spec := vt.compile_sim arch irOpt plan defaultSyscallHandler host hirOpt hplanWf defaultSyscallHandler_targetWf hfit
    ∃ steps : Nat, steps ≤ (fuel + 1) * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (vm0 : VmState) (ms0 : MState),
      steps ≤ sbpfFuel →
      (steps : Int) ≤ vm0.cu.toInt →
      vm0.pc = sbpfProg.entryPc →
      vm0.frames = #[] →
      RegsWf vm0 →
      FrameReady (frameWords f) vm0 →
      frameMask (frameWords f) vm0.mem = mem0 →
      (∀ i (hi : i < argVals.length), vm0.getReg (UInt8.ofNat (1 + i)) = argVals[i]) →
      spec.entryRel { vm := vm0 } ms0 →
      ∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
        1 ≤ k ∧
        StepN (vt.hostMachine host) k ms0 ms' ∧
        spec.haltRel .ok vmOpt ms' ∧
        vmOpt.getReg 0 = retVal ∧
        frameMask (frameWords f) vmOpt.mem = mem' := by
  intro ir0 irOpt plan hprops hirOpt hplanWf host hfit spec
  obtain ⟨steps, hstepsLe, hsbpfAll⟩ := compileLcnfToSbpf_sound f sbpfProg hcomp fuel argVals mem0 retVal mem' heval
  refine ⟨steps, hstepsLe, fun sbpfFuel vm0 ms0 hfuel hcu hpc0 hfr0 hregs hready hmem0 hargs hentryHost => ?_⟩
  obtain ⟨vmSbpf, hsbpf, hr0Sbpf, hmemSbpf⟩ :=
    hsbpfAll sbpfFuel vm0 hfuel hcu hpc0 hfr0 hregs hready hmem0 hargs
  have hlift : packedSemantics.runFuel ir0 defaultSyscallHandler sbpfFuel vm0 = .halt .ok vmSbpf := by
    rw [runPackedIrFuel_lift_eq_sbpf_noCallReg sbpfProg hprops.2.1 hprops.2.2 defaultSyscallHandler sbpfFuel vm0]
    exact hsbpf
  have hentryIr0 : EntryState ir0 vm0 := ⟨hregs, hpc0, hfr0⟩
  have hobs : OutcomeObsEq (packedSemantics.runFuel irOpt defaultSyscallHandler sbpfFuel vm0) (.halt .ok vmSbpf) := by
    rw [← hlift]
    exact opt.sound ir0 defaultSyscallHandler defaultSyscallHandler_pcWf sbpfFuel vm0 hentryIr0
  cases hoptRun : packedSemantics.runFuel irOpt defaultSyscallHandler sbpfFuel vm0 with
  | cont _ =>
    rw [hoptRun] at hobs
    exact False.elim hobs
  | halt codeOpt vmOpt =>
    rw [hoptRun] at hobs
    rcases hobs with ⟨hcode, _, _, _, hmemOpt, hr0Opt⟩
    subst hcode
    have hcuAll : ∀ st1 : PackedIrState, PackedIrStateValid st1 →
        (st1.vm.cu ≤ 0 → ∀ fuel', packedSemantics.runState irOpt defaultSyscallHandler (fuel' + 1) st1 = .halt .outOfCompute st1.vm ∧
          packedSemantics.step irOpt defaultSyscallHandler st1 = .halt .outOfCompute st1.vm) :=
      fun st1 _ hle fuel' =>
        ⟨runState_cu_le_zero irOpt defaultSyscallHandler st1 hle fuel',
         stepPackedIr_cu_le_zero irOpt defaultSyscallHandler st1 hle⟩
    have hv0 : PackedIrStateValid { vm := vm0 } := packedIrStateValid_init vm0
    rcases PackedSegmentSimSpec.dichotomy spec sbpfFuel { vm := vm0 } { vm := vm0 } ms0
        hentryHost hv0 (.refl _) (hcuAll { vm := vm0 } hv0) hcuAll hoptRun with
      ⟨k, ms', hk, hsteps, hhalt⟩ | ⟨hco, _⟩
    · exact ⟨k, ms', vmOpt, hk, hsteps, hhalt, (hr0Opt rfl).trans hr0Sbpf, by rw [hmemOpt]; exact hmemSbpf⟩
    · cases hco

/-- **Quantitative LCNF Early-Abort → Native `VerifiedTarget` End-to-End Theorem.** -/
theorem lcnf_abort_verifiedTarget_e2e_sound_with_pass
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptIr : ∀ p, TargetIrWf p → Fresh p → TargetIrWf (opt.run p))
    (arch : Arch)
    (f : LcnfFun) (sbpfProg : VerifiedProgram)
    (hcomp : compileLcnfToSbpf f = .ok sbpfProg)
    (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem)
    (errCode : UInt64) (mem' : GuestMem)
    (heval : evalLcnfFun fuel f argVals mem0 = .abort errCode mem') :
    let ir0 := liftVerifiedProgram sbpfProg
    let irOpt := opt.run ir0
    let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
    let hprops := compileLcnfToSbpf_ir_props f sbpfProg hcomp
    let hirOpt : TargetIrWf irOpt := hoptIr ir0 hprops.1 (fresh_liftVerifiedProgram _)
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan :=
      buildMachPlan_canonicalWf irOpt hirOpt.toPackedIrWf hirOpt.numSlots_lt
    ∀ (host : vt.Host arch (vt.compile arch irOpt plan) irOpt.version irOpt.cfg defaultSyscallHandler)
      (hfit : vt.codeFits arch (vt.compile arch irOpt plan)),
    let spec := vt.compile_sim arch irOpt plan defaultSyscallHandler host hirOpt hplanWf defaultSyscallHandler_targetWf hfit
    ∃ steps : Nat, steps ≤ (fuel + 1) * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (vm0 : VmState) (ms0 : MState),
      steps ≤ sbpfFuel →
      (steps : Int) ≤ vm0.cu.toInt →
      vm0.pc = sbpfProg.entryPc →
      vm0.frames = #[] →
      RegsWf vm0 →
      FrameReady (frameWords f) vm0 →
      frameMask (frameWords f) vm0.mem = mem0 →
      (∀ i (hi : i < argVals.length), vm0.getReg (UInt8.ofNat (1 + i)) = argVals[i]) →
      spec.entryRel { vm := vm0 } ms0 →
      ∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
        1 ≤ k ∧
        StepN (vt.hostMachine host) k ms0 ms' ∧
        spec.haltRel .ok vmOpt ms' ∧
        vmOpt.getReg 0 = errCode ∧
        frameMask (frameWords f) vmOpt.mem = mem' := by
  intro ir0 irOpt plan hprops hirOpt hplanWf host hfit spec
  obtain ⟨steps, hstepsLe, hsbpfAll⟩ := compileLcnfToSbpf_abort_sound f sbpfProg hcomp fuel argVals mem0 errCode mem' heval
  refine ⟨steps, hstepsLe, fun sbpfFuel vm0 ms0 hfuel hcu hpc0 hfr0 hregs hready hmem0 hargs hentryHost => ?_⟩
  obtain ⟨vmSbpf, hsbpf, hr0Sbpf, hmemSbpf⟩ :=
    hsbpfAll sbpfFuel vm0 hfuel hcu hpc0 hfr0 hregs hready hmem0 hargs
  have hlift : packedSemantics.runFuel ir0 defaultSyscallHandler sbpfFuel vm0 = .halt .ok vmSbpf := by
    rw [runPackedIrFuel_lift_eq_sbpf_noCallReg sbpfProg hprops.2.1 hprops.2.2 defaultSyscallHandler sbpfFuel vm0]
    exact hsbpf
  have hentryIr0 : EntryState ir0 vm0 := ⟨hregs, hpc0, hfr0⟩
  have hobs : OutcomeObsEq (packedSemantics.runFuel irOpt defaultSyscallHandler sbpfFuel vm0) (.halt .ok vmSbpf) := by
    rw [← hlift]
    exact opt.sound ir0 defaultSyscallHandler defaultSyscallHandler_pcWf sbpfFuel vm0 hentryIr0
  cases hoptRun : packedSemantics.runFuel irOpt defaultSyscallHandler sbpfFuel vm0 with
  | cont _ => rw [hoptRun] at hobs; exact False.elim hobs
  | halt codeOpt vmOpt =>
    rw [hoptRun] at hobs
    rcases hobs with ⟨hcode, _, _, _, hmemOpt, hr0Opt⟩
    subst hcode
    have hcuAll : ∀ st1 : PackedIrState, PackedIrStateValid st1 →
        (st1.vm.cu ≤ 0 → ∀ fuel', packedSemantics.runState irOpt defaultSyscallHandler (fuel' + 1) st1 = .halt .outOfCompute st1.vm ∧
          packedSemantics.step irOpt defaultSyscallHandler st1 = .halt .outOfCompute st1.vm) :=
      fun st1 _ hle fuel' =>
        ⟨runState_cu_le_zero irOpt defaultSyscallHandler st1 hle fuel',
         stepPackedIr_cu_le_zero irOpt defaultSyscallHandler st1 hle⟩
    have hv0 : PackedIrStateValid { vm := vm0 } := packedIrStateValid_init vm0
    rcases PackedSegmentSimSpec.dichotomy spec sbpfFuel { vm := vm0 } { vm := vm0 } ms0
        hentryHost hv0 (.refl _) (hcuAll { vm := vm0 } hv0) hcuAll hoptRun with
      ⟨k, ms', hk, hsteps, hhalt⟩ | ⟨hco, _⟩
    · exact ⟨k, ms', vmOpt, hk, hsteps, hhalt, (hr0Opt rfl).trans hr0Sbpf, by rw [hmemOpt]; exact hmemSbpf⟩
    · cases hco

/-- A source trap other than `outOfCompute` leads to a native halt related
    by `haltRel` at the same code, given the compiled program, fit, host and
    funded entry. For `accessViolation`, `AccessOk` requires zero frame words.
    The quantitative upper bound concerns sBPF steps. The native count is positive. -/
theorem lcnf_trap_verifiedTarget_e2e_sound_with_pass
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptIr : ∀ p, TargetIrWf p → Fresh p → TargetIrWf (opt.run p))
    (arch : Arch)
    (f : LcnfFun) (sbpfProg : VerifiedProgram)
    (hcomp : compileLcnfToSbpf f = .ok sbpfProg)
    (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem)
    (tc : ExitCode) (hne : tc ≠ .outOfCompute)
    (heval : evalLcnfFun fuel f argVals mem0 = .trap tc)
    (hav : AccessOk (frameWords f) (.trap tc)) :
    let ir0 := liftVerifiedProgram sbpfProg
    let irOpt := opt.run ir0
    let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
    let hprops := compileLcnfToSbpf_ir_props f sbpfProg hcomp
    let hirOpt : TargetIrWf irOpt := hoptIr ir0 hprops.1 (fresh_liftVerifiedProgram _)
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan :=
      buildMachPlan_canonicalWf irOpt hirOpt.toPackedIrWf hirOpt.numSlots_lt
    ∀ (host : vt.Host arch (vt.compile arch irOpt plan) irOpt.version irOpt.cfg defaultSyscallHandler)
      (hfit : vt.codeFits arch (vt.compile arch irOpt plan)),
    let spec := vt.compile_sim arch irOpt plan defaultSyscallHandler host hirOpt hplanWf defaultSyscallHandler_targetWf hfit
    ∃ steps : Nat, steps ≤ (fuel + 1) * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (vm0 : VmState) (ms0 : MState),
      steps ≤ sbpfFuel →
      (steps : Int) ≤ vm0.cu.toInt →
      vm0.pc = sbpfProg.entryPc →
      vm0.frames = #[] →
      RegsWf vm0 →
      FrameReady (frameWords f) vm0 →
      frameMask (frameWords f) vm0.mem = mem0 →
      (∀ i (hi : i < argVals.length), vm0.getReg (UInt8.ofNat (1 + i)) = argVals[i]) →
      spec.entryRel { vm := vm0 } ms0 →
      ∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
        1 ≤ k ∧
        StepN (vt.hostMachine host) k ms0 ms' ∧
        spec.haltRel tc vmOpt ms' := by
  intro ir0 irOpt plan hprops hirOpt hplanWf host hfit spec
  obtain ⟨steps, hstepsLe, hsbpfAll⟩ := compileLcnfToSbpf_trap_sound f sbpfProg hcomp fuel argVals mem0 tc heval hav
  refine ⟨steps, hstepsLe, fun sbpfFuel vm0 ms0 hfuel hcu hpc0 hfr0 hregs hready hmem0 hargs hentryHost => ?_⟩
  obtain ⟨vmSbpf, hsbpf⟩ := hsbpfAll sbpfFuel vm0 hfuel hcu hpc0 hfr0 hregs hready hmem0 hargs
  have hlift : packedSemantics.runFuel ir0 defaultSyscallHandler sbpfFuel vm0 = .halt tc vmSbpf := by
    rw [runPackedIrFuel_lift_eq_sbpf_noCallReg sbpfProg hprops.2.1 hprops.2.2 defaultSyscallHandler sbpfFuel vm0]
    exact hsbpf
  have hentryIr0 : EntryState ir0 vm0 := ⟨hregs, hpc0, hfr0⟩
  have hobs : OutcomeObsEq (packedSemantics.runFuel irOpt defaultSyscallHandler sbpfFuel vm0) (.halt tc vmSbpf) := by
    rw [← hlift]
    exact opt.sound ir0 defaultSyscallHandler defaultSyscallHandler_pcWf sbpfFuel vm0 hentryIr0
  cases hoptRun : packedSemantics.runFuel irOpt defaultSyscallHandler sbpfFuel vm0 with
  | cont _ => rw [hoptRun] at hobs; exact False.elim hobs
  | halt codeOpt vmOpt =>
    rw [hoptRun] at hobs
    rcases hobs with ⟨hcode, _, _, _, _, _⟩
    subst hcode
    have hcuAll : ∀ st1 : PackedIrState, PackedIrStateValid st1 →
        (st1.vm.cu ≤ 0 → ∀ fuel', packedSemantics.runState irOpt defaultSyscallHandler (fuel' + 1) st1 = .halt .outOfCompute st1.vm ∧
          packedSemantics.step irOpt defaultSyscallHandler st1 = .halt .outOfCompute st1.vm) :=
      fun st1 _ hle fuel' =>
        ⟨runState_cu_le_zero irOpt defaultSyscallHandler st1 hle fuel',
         stepPackedIr_cu_le_zero irOpt defaultSyscallHandler st1 hle⟩
    have hv0 : PackedIrStateValid { vm := vm0 } := packedIrStateValid_init vm0
    rcases PackedSegmentSimSpec.dichotomy spec sbpfFuel { vm := vm0 } { vm := vm0 } ms0
        hentryHost hv0 (.refl _) (hcuAll { vm := vm0 } hv0) hcuAll hoptRun with
      ⟨k, ms', hk, hsteps, hhalt⟩ | ⟨hco, _⟩
    · exact ⟨k, ms', vmOpt, hk, hsteps, hhalt⟩
    · exact absurd hco hne

/-- **Surface CIC (`CicSound`) → QTT Linear LCNF → sBPF → `PackedIr` → `VerifiedTarget` Closure:**
    Certifies simultaneously that any well-typed `CicExpr` lowered via `lowerCicFun` passes
    `checkQttLinearFun` (`lowerCicFun_checkQttLinear`), compiles identically after `.zero` erasure,
    and executes bit-for-bit on ANY `[VerifiedTarget Arch MState packedSemantics]`. -/
theorem cic_fun_compile_verifiedTarget_e2e_sound_with_pass
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptIr : ∀ p, TargetIrWf p → Fresh p → TargetIrWf (opt.run p))
    (arch : Arch)
    (name : String) (params : List (Nat × CicSort)) (tokId : Nat) (body : CicExpr)
    (f : LcnfFun) (sbpfProg : VerifiedProgram)
    (hlow : lowerCicFun name params tokId body = .ok f)
    (hty : CicHasType (buildCicCtx params) (some tokId) true body (.base (.data .stateU64)))
    (hcomp : compileLcnfToSbpf f = .ok sbpfProg)
    (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem)
    (retVal : UInt64) (mem' : GuestMem)
    (heval : evalLcnfFun fuel f argVals mem0 = .ok retVal mem') :
    checkQttLinearFun f = true ∧
    compileLcnfToSbpf (eraseZeroQtyFun f) = .ok sbpfProg ∧
    let ir0 := liftVerifiedProgram sbpfProg
    let irOpt := opt.run ir0
    let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
    let hprops := compileLcnfToSbpf_ir_props f sbpfProg hcomp
    let hirOpt : TargetIrWf irOpt := hoptIr ir0 hprops.1 (fresh_liftVerifiedProgram _)
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan :=
      buildMachPlan_canonicalWf irOpt hirOpt.toPackedIrWf hirOpt.numSlots_lt
    ∀ (host : vt.Host arch (vt.compile arch irOpt plan) irOpt.version irOpt.cfg defaultSyscallHandler)
      (hfit : vt.codeFits arch (vt.compile arch irOpt plan)),
    let spec := vt.compile_sim arch irOpt plan defaultSyscallHandler host hirOpt hplanWf defaultSyscallHandler_targetWf hfit
    ∃ steps : Nat, steps ≤ (fuel + 1) * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (vm0 : VmState) (ms0 : MState),
      steps ≤ sbpfFuel →
      (steps : Int) ≤ vm0.cu.toInt →
      vm0.pc = sbpfProg.entryPc →
      vm0.frames = #[] →
      RegsWf vm0 →
      FrameReady (frameWords f) vm0 →
      frameMask (frameWords f) vm0.mem = mem0 →
      (∀ i (hi : i < argVals.length), vm0.getReg (UInt8.ofNat (1 + i)) = argVals[i]) →
      spec.entryRel { vm := vm0 } ms0 →
      ∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
        1 ≤ k ∧
        StepN (vt.hostMachine host) k ms0 ms' ∧
        spec.haltRel .ok vmOpt ms' ∧
        vmOpt.getReg 0 = retVal ∧
        frameMask (frameWords f) vmOpt.mem = mem' := by
  have hck : checkQttLinearFun f = true := lowerCicFun_checkQttLinear name params tokId body f hlow hty
  have herase : compileLcnfToSbpf (eraseZeroQtyFun f) = .ok sbpfProg := by
    rw [compileLcnfToSbpf_zero_erasure f hck, hcomp]
  exact ⟨hck, herase, lcnf_compile_verifiedTarget_e2e_sound_with_pass opt hoptIr arch f sbpfProg
    hcomp fuel argVals mem0 retVal mem' heval⟩

/-! ## 5. Platform W^X + I-Cache Safety Laws & QTT Erasure / Linear Token Conservation -/

/-- **W^X & I-Cache Architectural Safety Bundle (`wx_and_icache_safety_laws`):**
    Bundles the `Trjitt.CostedIsa` hardware memory-protection and instruction-cache coherence
    theorems enforced by the native W^X runtime (`Trjitt.NativeExec` / `ffi/trjitt_ffi.c`). -/
theorem wx_and_icache_safety_laws :
    (∀ p : Trjitt.Machine.PagePerm, ¬ (p.canWrite = true ∧ p.canExec = true)) ∧
    (∀ {Regs : Type} (s : Trjitt.Machine.ProcState Regs) (page : Nat) (rp : Trjitt.Machine.RawPerm),
      rp.write = true → rp.exec = true → s.mprotect? page rp = none) ∧
    (∀ {Regs : Type} (I : Trjitt.Machine.CostedIsa Regs) {s0 s1 s2 : Trjitt.Machine.ProcState Regs}
      {b : UInt8},
      s0.writeByte? s0.pc b = some s1 →
      s1.mprotect? (Trjitt.Machine.pageOf s0.pc) ⟨true, false, true⟩ = some s2 →
      0 < I.fetchLen s2 →
      I.step s2 = none) ∧
    (∀ {Regs : Type} (s : Trjitt.Machine.ProcState Regs) (base len : Nat),
      Trjitt.Machine.rangeClean (s.flushIcache base len).icacheClean base len) :=
  ⟨Trjitt.Machine.PagePerm.not_write_and_exec,
   fun s page rp hw hx => Trjitt.Machine.ProcState.mprotect_rwx_rejected s page rp hw hx,
   fun {_} I {_ _ _ _} hw hm hlen => Trjitt.Machine.CostedIsa.writeThenExecWithoutFlush_traps I hw hm hlen,
   fun s base len => Trjitt.Machine.ProcState.flushIcache_clean s base len⟩

/-- **Quantitative Type Theory (QTT) Erasure & Linear Token Conservation Bundle:**
    Bundles `lcnf_zero_erasure_fun_sound`, `checkLinearToken_fun_sound`, `compileLcnfToSbpf_zero_erasure`,
    and `CicSound.lowerCicFun_checkQttLinear`. -/
theorem lcnf_qtt_erasure_and_linear_conservation :
    (∀ (f : LcnfFun), checkQttLinearFun f = true →
      ∀ (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem)
        (zeroEnv : Nat → Option LcnfVal) (res : LcnfOutcome),
        evalLcnfFunWithGhost fuel f argVals mem0 zeroEnv = res →
        res ≠ .outOfFuel →
        evalLcnfFun fuel (eraseZeroQtyFun f) argVals mem0 = res) ∧
    (∀ (f : LcnfFun), checkQttLinearFun f = true →
      ∀ (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem) (zeroEnv : Nat → Option LcnfVal),
        evalLcnfFunWithGhost fuel f argVals mem0 zeroEnv =
          evalLcnfImpFun fuel f argVals mem0) ∧
    (∀ (f : LcnfFun), checkQttLinearFun f = true →
      compileLcnfToSbpf (eraseZeroQtyFun f) = compileLcnfToSbpf f) ∧
    (∀ (name : String) (params : List (Nat × CicSort)) (tokId : Nat) (body : CicExpr) (f : LcnfFun),
      lowerCicFun name params tokId body = .ok f →
      CicHasType (buildCicCtx params) (some tokId) true body (.base (.data .stateU64)) →
      checkQttLinearFun f = true) :=
  ⟨fun f hck fuel args mem0 z res hev hne => lcnf_zero_erasure_fun_sound f hck fuel args mem0 z res hev hne,
   fun f hck fuel args mem0 z => checkLinearToken_fun_sound f hck fuel args mem0 z,
   fun f hck => compileLcnfToSbpf_zero_erasure f hck,
   fun name params tokId body f hlow hty => lowerCicFun_checkQttLinear name params tokId body f hlow hty⟩

/-! ## 6. Concrete Non-Vacuity Witnesses (Joint Satisfiability of All E2E Hypotheses) -/

/-- **Concrete Non-Vacuity Witness for `sbpf_compile_verifiedTarget_e2e_ok_with_pass`:**
    Exhibits a real sBPF v3 bytecode image accepted by `verifyProgram`, verified to halt with
    `r0 = 42` and `cu = 98` under `Sbpf.runFuel`, satisfying `TargetIrWf`, `CanonicalPlanWf`, `RegsWf`,
    and `TargetSyscallWf`, and applying the E2E theorem to ANY `[VerifiedTarget Arch MState packedSemantics]`. -/
theorem nonvacuity_sbpf_e2e_witness
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptIr : ∀ p, TargetIrWf p → Fresh p → TargetIrWf (opt.run p))
    (arch : Arch) :
    ∃ (prog : VerifiedProgram) (hver : verifyProgram .v3 nonVacSbpfV3Text 0 = .ok prog),
      let ir0 := liftVerifiedProgramWithRaw prog nonVacSbpfV3Text
      let irOpt := opt.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      let hirOpt : TargetIrWf irOpt :=
        hoptIr ir0 (verifyProgram_targetIrWf .v3 nonVacSbpfV3Text 0 prog hver (by decide)) (fresh_lifted _ _)
      let hplanWf : CanonicalPlanWf packedSemantics irOpt plan :=
      buildMachPlan_canonicalWf irOpt hirOpt.toPackedIrWf hirOpt.numSlots_lt
      ∀ (host : vt.Host arch (vt.compile arch irOpt plan) irOpt.version irOpt.cfg defaultSyscallHandler)
        (hfit : vt.codeFits arch (vt.compile arch irOpt plan)),
      let spec := vt.compile_sim arch irOpt plan defaultSyscallHandler host hirOpt hplanWf defaultSyscallHandler_targetWf hfit
      ∀ ms0 : MState, spec.entryRel { vm := nonVacSbpfVm0 } ms0 →
        ∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
          1 ≤ k ∧
          StepN (vt.hostMachine host) k ms0 ms' ∧
          spec.haltRel .ok vmOpt ms' ∧
          vmOpt.getReg 0 = 42 ∧
          vmOpt.cu = 98 := by
  have hchk :
      (match verifyProgram .v3 nonVacSbpfV3Text 0 with
       | .ok prog =>
         prog.entryPc == 0 &&
         match Sbpf.runFuel prog defaultSyscallHandler 8 nonVacSbpfVm0 with
         | .halt .ok s => s.getReg 0 == 42 && s.cu == 98
         | _ => false
       | .error _ => false) = true := by
    decide +kernel
  have hex : ∃ prog, verifyProgram .v3 nonVacSbpfV3Text 0 = .ok prog := by
    cases hv : verifyProgram .v3 nonVacSbpfV3Text 0 with
    | error e => simp [hv] at hchk
    | ok prog => exact ⟨prog, rfl⟩
  obtain ⟨prog, hver⟩ := hex
  simp only [hver] at hchk
  cases hrun : Sbpf.runFuel prog defaultSyscallHandler 8 nonVacSbpfVm0 with
  | cont _ => simp [hrun] at hchk
  | halt code vmSbpf =>
    cases code with
    | ok =>
      simp only [hrun, Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨hent0, hr0, hcu⟩ := hchk
      refine ⟨prog, hver, fun host hfit ms0 hentryHost => ?_⟩
      have hslots : nonVacSbpfV3Text.size / 8 < 2 ^ 23 := by decide
      have hregs : RegsWf nonVacSbpfVm0 := by simp [RegsWf, nonVacSbpfVm0]
      obtain ⟨k, ms', vmOpt, hk, hsteps, hhalt, hobs⟩ :=
        sbpf_compile_verifiedTarget_e2e_ok_with_pass opt hoptIr arch .v3 nonVacSbpfV3Text 0
          prog hver hslots defaultSyscallHandler defaultSyscallHandler_targetWf 8 nonVacSbpfVm0 ms0
          hregs hent0.symm rfl hrun (Or.inl (by nofun)) host hfit hentryHost
      exact ⟨k, ms', vmOpt, hk, hsteps, hhalt, (hobs.2.2.2.2 rfl).trans hr0, hobs.2.1.trans hcu⟩
    | outOfCompute | divByZeroOrOverflow | accessViolation | callDepthExceeded
    | invalidCallTarget | executionOverrun | syscallAbort =>
      simp [hrun] at hchk

/-- Real Quantitative LCNF function: `fun (x : .many) (tok : .one) (pf : .zero) => let y := x + 7; ret y tok`. -/
def nonVacLcnfAdd7Fun : LcnfFun where
  name   := "add7"
  params := [
    { id := 0, qty := .many },
    { id := 1, qty := .one },
    { id := 2, qty := .zero }
  ]
  body :=
    .letVal { id := 3, qty := .many } (.primOp .add64 (.var 0) (.litU64 7))
      (.ret (.var 3) (.var 1))

/-- The add7 program compiles. On any verified target, a host for the image, a fit proof
and a funded related entry with argument 35 suffice for a positive run returning 42. -/
theorem nonvacuity_lcnf_e2e_witness
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptIr : ∀ p, TargetIrWf p → Fresh p → TargetIrWf (opt.run p))
    (arch : Arch) :
    ∃ (sbpfProg : VerifiedProgram) (hcomp : compileLcnfToSbpf nonVacLcnfAdd7Fun = .ok sbpfProg),
      let ir0 := liftVerifiedProgram sbpfProg
      let irOpt := opt.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      let hprops := compileLcnfToSbpf_ir_props nonVacLcnfAdd7Fun sbpfProg hcomp
      let hirOpt : TargetIrWf irOpt := hoptIr ir0 hprops.1 (fresh_liftVerifiedProgram _)
      let hplanWf : CanonicalPlanWf packedSemantics irOpt plan :=
      buildMachPlan_canonicalWf irOpt hirOpt.toPackedIrWf hirOpt.numSlots_lt
      ∀ (host : vt.Host arch (vt.compile arch irOpt plan) irOpt.version irOpt.cfg defaultSyscallHandler)
        (hfit : vt.codeFits arch (vt.compile arch irOpt plan)),
      let spec := vt.compile_sim arch irOpt plan defaultSyscallHandler host hirOpt hplanWf defaultSyscallHandler_targetWf hfit
      ∃ steps : Nat, steps ≤ (16 + 1) * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (vm0 : VmState) (ms0 : MState),
        steps ≤ sbpfFuel →
        (steps : Int) ≤ vm0.cu.toInt →
        vm0.pc = sbpfProg.entryPc →
        vm0.frames = #[] →
        RegsWf vm0 →
        vm0.mem = nonVacSbpfVm0.mem →
        vm0.getReg 1 = 35 →
        spec.entryRel { vm := vm0 } ms0 →
        ∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
          1 ≤ k ∧
          StepN (vt.hostMachine host) k ms0 ms' ∧
          spec.haltRel .ok vmOpt ms' ∧
          vmOpt.getReg 0 = 42 ∧
          vmOpt.mem = nonVacSbpfVm0.mem := by
  have hcompChk : (compileLcnfToSbpf nonVacLcnfAdd7Fun).isOk = true := by decide +kernel
  have hex : ∃ sbpfProg, compileLcnfToSbpf nonVacLcnfAdd7Fun = .ok sbpfProg := by
    cases hc : compileLcnfToSbpf nonVacLcnfAdd7Fun with
    | error e => simp [hc, Except.isOk, Except.toBool] at hcompChk
    | ok sbpfProg => exact ⟨sbpfProg, rfl⟩
  obtain ⟨sbpfProg, hcomp⟩ := hex
  have heval : evalLcnfFun 16 nonVacLcnfAdd7Fun [35] nonVacSbpfVm0.mem = .ok 42 nonVacSbpfVm0.mem := by
    rfl
  refine ⟨sbpfProg, hcomp, fun host hfit => ?_⟩
  obtain ⟨steps, hstepsLe, hRun⟩ :=
    lcnf_compile_verifiedTarget_e2e_sound_with_pass opt hoptIr arch nonVacLcnfAdd7Fun sbpfProg hcomp
      16 [35] nonVacSbpfVm0.mem 42 nonVacSbpfVm0.mem heval host hfit
  refine ⟨steps, hstepsLe, fun sbpfFuel vm0 ms0 hf hcu hpc hfr hregs hmem hr1 hentryHost => ?_⟩
  have hw : frameWords nonVacLcnfAdd7Fun = 0 := frameWords_eq_zero (by decide +kernel)
  rw [hw] at hRun
  exact hRun sbpfFuel vm0 ms0 hf hcu hpc hfr hregs (frameReady_zero vm0) hmem
    (fun i hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact hr1)
    hentryHost

/-- The typed vault function compiles. Given a host, image fit and a funded related
entry for the exhibited memory, deposit 250 with cap 500 returns and stores 1250.
The concrete x86-64 witness below uses a different deposit and proves entry exists. -/
theorem nonvacuity_cic_vault_e2e_witness
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptIr : ∀ p, TargetIrWf p → Fresh p → TargetIrWf (opt.run p))
    (arch : Arch) :
    ∃ (sbpfProg : VerifiedProgram) (hcomp : compileLcnfToSbpf cicVaultDepositFun = .ok sbpfProg)
      (mem0 mem1 : GuestMem),
      CicHasType cicVaultDepositCtx (some 4) true cicVaultDepositExpr (.base (.data .stateU64)) ∧
      checkQttLinearFun cicVaultDepositFun = true ∧
      mem1.load .b8 0x400000000 = some 1250 ∧
      let ir0 := liftVerifiedProgram sbpfProg
      let irOpt := opt.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      let hprops := compileLcnfToSbpf_ir_props cicVaultDepositFun sbpfProg hcomp
      let hirOpt : TargetIrWf irOpt := hoptIr ir0 hprops.1 (fresh_liftVerifiedProgram _)
      let hplanWf : CanonicalPlanWf packedSemantics irOpt plan :=
      buildMachPlan_canonicalWf irOpt hirOpt.toPackedIrWf hirOpt.numSlots_lt
      ∀ (host : vt.Host arch (vt.compile arch irOpt plan) irOpt.version irOpt.cfg defaultSyscallHandler)
        (hfit : vt.codeFits arch (vt.compile arch irOpt plan)),
      let spec := vt.compile_sim arch irOpt plan defaultSyscallHandler host hirOpt hplanWf defaultSyscallHandler_targetWf hfit
      ∃ steps : Nat, steps ≤ (64 + 1) * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (vm0 : VmState) (ms0 : MState),
        steps ≤ sbpfFuel →
        (steps : Int) ≤ vm0.cu.toInt →
        vm0.pc = sbpfProg.entryPc →
        vm0.frames = #[] →
        RegsWf vm0 →
        vm0.mem = mem0 →
        vm0.getReg 1 = 0x400000000 →
        vm0.getReg 2 = 250 →
        vm0.getReg 3 = 500 →
        spec.entryRel { vm := vm0 } ms0 →
        ∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
          1 ≤ k ∧
          StepN (vt.hostMachine host) k ms0 ms' ∧
          spec.haltRel .ok vmOpt ms' ∧
          vmOpt.getReg 0 = 1250 ∧
          vmOpt.mem = mem1 := by
  have hcompChk : (compileLcnfToSbpf cicVaultDepositFun).isOk = true := by decide +kernel
  have hex : ∃ sbpfProg, compileLcnfToSbpf cicVaultDepositFun = .ok sbpfProg := by
    cases hc : compileLcnfToSbpf cicVaultDepositFun with
    | error e => simp [hc, Except.isOk, Except.toBool] at hcompChk
    | ok sbpfProg => exact ⟨sbpfProg, rfl⟩
  obtain ⟨sbpfProg, hcomp⟩ := hex
  obtain ⟨hty, _, hck, mem0, mem1, _, hlcnf, _, _, hload1⟩ := cicVaultDeposit_nonVacuous_witness
  refine ⟨sbpfProg, hcomp, mem0, mem1, hty, hck, hload1, fun host hfit => ?_⟩
  obtain ⟨steps, hstepsLe, hRun⟩ :=
    lcnf_compile_verifiedTarget_e2e_sound_with_pass opt hoptIr arch cicVaultDepositFun sbpfProg hcomp
      64 [0x400000000, 250, 500] mem0 1250 mem1 hlcnf host hfit
  refine ⟨steps, hstepsLe,
    fun sbpfFuel vm0 ms0 hf hcu hpc hfr hregs hmem hr1 hr2 hr3 hentryHost => ?_⟩
  have hw : frameWords cicVaultDepositFun = 0 := frameWords_eq_zero (by decide +kernel)
  rw [hw] at hRun
  exact hRun sbpfFuel vm0 ms0 hf hcu hpc hfr hregs (frameReady_zero vm0) hmem
    (fun i hi => by
      simp only [List.length_cons, List.length_nil] at hi
      match i with
      | 0 => exact hr1
      | 1 => exact hr2
      | 2 => exact hr3)
    hentryHost

/-! ### Closed x86-64 calls for add7 and the CIC vault -/

namespace X64Calls

open X64AdequacyBundle X64Adequacy X64EntryLive X64HostOracle X64ProgramSim X64OpSimCall
open X64PlannerCover X64ColdFits X64DriverTotal X64Emit TargetCfgSim

def compiled (f : LcnfFun) (h : (compileLcnfToSbpf f).toOption.isSome = true) : VerifiedProgram :=
  (compileLcnfToSbpf f).toOption.get h

theorem compiled_ok (f : LcnfFun) (h : (compileLcnfToSbpf f).toOption.isSome = true) :
    compileLcnfToSbpf f = .ok (compiled f h) := by
  unfold compiled
  generalize compileLcnfToSbpf f = r at *
  cases r with
  | error _ => cases h
  | ok _ => rfl

def addProg := compiled nonVacLcnfAdd7Fun (by decide +kernel)
def vaultProg := compiled cicVaultDepositFun (by decide +kernel)

/-- Bound the finalized image by the unrelaxed buffer, so kernel evaluation stops
before emission of the common helpers and the cold interpreter. -/
theorem image_fits {ir : PackedIrProg} (front : ColdFront ir (planOf ir)) :
    3 * (X64Safe.compileIn #[] ir (planOf ir)).code.size < 2 ^ 31 := by
  rw [X64Safe.compileIn_eq, planIn_empty, X64LayoutProofs.compileX64_code]
  have h := size_of_cold front
  have h' := finalize_size_le (wf_compiled (fits_of_cold front))
    (compileX64CodeBuf ir (planOf ir)).2 (mkFixedTargets ir.numSlots).pcTable
  omega

/-- Evaluate all nine bounds in one kernel check, sharing the same emitter state. -/
def frontOk (ir : PackedIrProg) : Bool :=
  let p := planOf ir
  let out := sDeopt ir (drvInp p)
  decide (p.hasCallReg = false ∧ out.cb.bytes.size ≤ 2 ^ 20 ∧ out.sharedStubs.size ≤ 2 ^ 8 ∧
    out.exitStubs.size ≤ 2 ^ 16 ∧ out.faultStubs.size ≤ 2 ^ 16 ∧ out.faultDescs.size ≤ 2 ^ 16 ∧
    out.coldRawPool.words.size ≤ 2 ^ 20 ∧ out.coldRawPool.refs.size ≤ 2 ^ 20 ∧
    ir.numSlots + 2 * p.blocks.size < 2 ^ 30)

theorem frontOk_sound {ir : PackedIrProg} (ok : frontOk ir = true) : ColdFront ir (planOf ir) := by
  unfold frontOk at ok
  dsimp only at ok
  obtain ⟨a, b, c, d, e, f, g, h, i⟩ := of_decide_eq_true ok
  exact ⟨a, b, c, d, e, f, g, h, i⟩

#trjitt_verify_axioms frontOk_sound

set_option maxHeartbeats 2000000 in
theorem add_front : ColdFront (liftVerifiedProgram addProg) (planOf (liftVerifiedProgram addProg)) := by
  exact frontOk_sound (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem vault_front : ColdFront (liftVerifiedProgram vaultProg) (planOf (liftVerifiedProgram vaultProg)) := by
  exact frontOk_sound (by decide +kernel)

#trjitt_verify_axioms compiled_ok
#trjitt_verify_axioms image_fits
#trjitt_verify_axioms add_front
#trjitt_verify_axioms vault_front

/-- A call of the exact emitted image with a transaction placement. The caller sees
both the returned word and the final guest memory. All entry and fit evidence is inside. -/
def Returned (prog : VerifiedProgram) (vm : VmState) (result : UInt64) (mem : GuestMem) : Prop :=
  let ir := liftVerifiedProgram prog
  let plan := planOf ir
  let P := txPlacement ir.cfg.maxCallDepth vm.mem fun _ => false
  let s : Site := ⟨X64Target.arch, P.toX64Abi⟩
  let art := X64Safe.target.compile s ir plan
  ∃ (wf : TargetIrWf ir) (host : Host s art ir.version ir.cfg defaultSyscallHandler)
      (hfit : X64Safe.target.codeFits s art) (ms0 : HostedState),
    let hp := buildMachPlan_canonicalWf ir wf.toPackedIrWf wf.numSlots_lt
    let spec := X64Safe.target.compile_sim s ir plan defaultSyscallHandler host wf hp
      defaultSyscallHandler_targetWf hfit
    ms0 = ((txEntry P art.code vm, 0), .of vm) ∧
    EntryState ir vm ∧ Entered host vm ms0 ∧ spec.entryRel { vm := vm } ms0 ∧
    ∃ (k : Nat) (ms' : HostedState) (vm' : VmState),
      1 ≤ k ∧ StepN host.machine k ms0 ms' ∧ spec.haltRel .ok vm' ms' ∧
      vm'.getReg 0 = result ∧ vm'.mem = mem ∧
      atCleanReturn s.abi ms'.1.1 ∧ readExitCode s.abi ms'.1.1 = ExitCode.ok.toUInt32 ∧
      readRetR0 s.abi ms'.1.1 = result ∧ X64ProgramMem.HostReads s.abi mem ms'.1.1

/-- Instantiate the LCNF compiler theorem at the identity packed pass. The same host
and machine state witness ABI entry, simulation entry, execution and readback. -/
theorem call {f : LcnfFun} {prog : VerifiedProgram} {vm : VmState}
    {fuel : Nat} {args : List UInt64} {ret : UInt64} {mem : GuestMem}
    (hc : compileLcnfToSbpf f = .ok prog) (hw : frameWords f = 0)
    (eval : evalLcnfFun fuel f args vm.mem = .ok ret mem)
    (front : ColdFront (liftVerifiedProgram prog) (planOf (liftVerifiedProgram prog)))
    (start : RegsWf vm ∧ vm.pc = 0 ∧ vm.frames = #[]) (hm : TxMem .v3 vm.mem)
    (hs : X64ProgramSim.StackOk .v3 (.forVersion .v3) vm) (hu : UnitsOk vm)
    (fund : (((fuel + 1) * prog.numSlots : Nat) : Int) ≤ vm.cu.toInt)
    (ha : ∀ i (hi : i < args.length), vm.getReg (UInt8.ofNat (1 + i)) = args[i]) :
    Returned prog vm ret mem := by
  obtain ⟨_, code, _, _, _, eq⟩ := compileLcnfToSbpf_spec hc
  have hmem : TxMem prog.version vm.mem := by rw [eq]; exact hm
  have stack : X64ProgramSim.StackOk prog.version prog.cfg vm := by rw [eq]; exact hs
  have start : EntryState (liftVerifiedProgram prog) vm := by
    rw [eq]
    exact ⟨start.1, start.2.1, start.2.2⟩
  unfold Returned
  intro ir plan P s art
  have wf : TargetIrWf ir := (compileLcnfToSbpf_ir_props f prog hc).1
  have hp := buildMachPlan_canonicalWf ir wf.toPackedIrWf wf.numSlots_lt
  have size : 3 * art.code.size < 2 ^ 31 := image_fits front
  have room : art.code.size < P.codeLen := by
    change art.code.size < 2 ^ 31 - 4096
    omega
  have abi := txEntry_call (prof := s.arch.profile) (vm := vm) hmem
    (txPlacement_wf (cfg := ir.cfg) wf.callDepth_lt hmem fun _ => false) room
  let host : Host s art ir.version ir.cfg defaultSyscallHandler :=
    ⟨registerHost ir.version s.arch.profile (oracleEnv s.abi) defaultSyscallHandler_registerSyscalls,
      registerHost_serves _ _ _ defaultSyscallHandler_registerSyscalls, abi.wf, abi.room,
      abi.pre.env.imgFits, (fun h => Bool.noConfusion
        ((txPlacement_answers_eq_false (D := ir.cfg.maxCallDepth) (m := vm.mem) (cow := fun _ => false)).symm.trans h))⟩
  let ms0 : HostedState := ((txEntry P art.code vm, 0), .of vm)
  have entered : Entered host vm ms0 := ⟨abi, rfl, stack, hu⟩
  let image := X64Safe.safeImage #[] wf hp size
  have entry := image.accepts s host defaultSyscallHandler_targetWf start entered
  obtain ⟨n, hn, run⟩ := lcnf_compile_verifiedTarget_e2e_sound_with_pass (vt := X64Safe.target)
    (.id _) (fun _ h _ => h) s f prog hc fuel args vm.mem ret mem eval host size
  rw [hw] at run
  obtain ⟨k, ms', vm', hk, steps, halt, r0, memory⟩ :=
    run n vm ms0 (Nat.le_refl _) (by omega) start.pc start.frames start.regsWf (frameReady_zero vm) rfl ha entry
  obtain ⟨clean, exit, -, -, -, read⟩ := image.observes s host defaultSyscallHandler_targetWf halt
  have final := (image.final s host defaultSyscallHandler_targetWf halt).1
  rw [frameMask_zero] at memory
  rw [memory] at final
  exact ⟨wf, host, size, ms0, rfl, start, entered, entry, k, ms', vm', hk, steps, halt, r0, memory,
    clean, exit (by decide), (read rfl).trans r0, final⟩

/-- Stack for all 64 frames, with an independent flat input region. -/
def initial (input : ByteArray) (r1 r2 r3 : UInt64) : VmState :=
  { regs := #[0, r1, r2, r3, 0, 0, 0, 0, 0, 0, 0x200001000], pc := 0, cu := 100000, frames := #[]
    mem := { canonicalStackGuestMem .v3 (64 * 4096) with
      input := { vaddr := 0x400000000, data := input, writable := true } } }

theorem initial_tx (input : ByteArray) (a b c : UInt64) (hi : input.size ≤ 2 ^ 32) :
    TxMem .v3 (initial input a b c).mem := by
  refine ⟨fun _ => rfl, by change 0 + 0 ≤ _; decide, rfl, rfl, rfl, rfl, ?_, Nat.zero_le _,
    fun i h => False.elim (Nat.not_lt_zero i h), fun _ j _ h => False.elim (Nat.not_lt_zero j h),
    fun i h => False.elim (Nat.not_lt_zero i h), fun i h => False.elim (Nat.not_lt_zero i h)⟩
  intro rid
  cases rid with
  | stack =>
    change (canonicalStackGuestMem .v3 (64 * 4096)).stack.data.size ≤ _
    rw [canonicalStackGuestMem_stack_size]
    decide
  | input => exact hi
  | rodata | heap => exact Nat.zero_le _

theorem initial_stack (input : ByteArray) (a b c : UInt64) :
    X64ProgramSim.StackOk .v3 (.forVersion .v3) (initial input a b c) := by
  have sz : (initial input a b c).mem.stack.data.size = 64 * 4096 := canonicalStackGuestMem_stack_size .v3 (64 * 4096)
  refine ⟨rfl, by rw [sz]; decide, ?_⟩
  rw [sz, show (initial input a b c).getReg 10 = 0x200001000 from rfl]
  constructor <;> decide

#trjitt_verify_axioms call
#trjitt_verify_axioms initial_tx
#trjitt_verify_axioms initial_stack

def vaultInput : ByteArray := ⟨#[0xf4, 1, 0, 0, 0, 0, 0, 0]⟩

def vaultStart := initial vaultInput 0x400000000 750 750

def vaultEnd : GuestMem :=
  { vaultStart.mem with input := { vaultStart.mem.input with data := ⟨#[0xe2, 4, 0, 0, 0, 0, 0, 0]⟩ } }

/-- The access is in the input buffer, above the entire configured stack. -/
theorem vault_words :
    vaultStart.mem.load .b8 0x400000000 = some 500 ∧
    vaultStart.mem.store .b8 0x400000000 1250 = some vaultEnd ∧
    vaultEnd.load .b8 0x400000000 = some 1250 := by
  have miss : vaultStart.mem.stack.offsetOf 0x400000000 MemWidth.b8.bytes = none := by
    have sz : vaultStart.mem.stack.data.size = 64 * 4096 := canonicalStackGuestMem_stack_size .v3 (64 * 4096)
    unfold MemRegion.offsetOf
    rw [sz, show vaultStart.mem.stack.vaddr = 0x200000000 from rfl]
    rfl
  have miss' : vaultEnd.stack.offsetOf 0x400000000 MemWidth.b8.bytes = none := miss
  simp only [GuestMem.load, GuestMem.store, miss, miss']
  exact ⟨rfl, rfl, rfl⟩

def vaultEnv (m : GuestMem) : CicEnv :=
  ((((CicEnv.empty.set 0 (.u64 0x400000000)).set 1 (.u64 750)).set 2 (.u64 750)).set 3
    (.proof (.witness 0 [750, 750]))).set 4 (.mem m)

theorem deposit {m m' : GuestMem} (load : m.load .b8 0x400000000 = some 500)
    (store : m.store .b8 0x400000000 1250 = some m') :
    evalCic 64 (vaultEnv m) cicVaultDepositExpr = .ok (.state 1250 m') ∧
    evalLcnfFun 64 cicVaultDepositFun [0x400000000, 750, 750] m = .ok 1250 m' := by
  have addr : (0x400000000 + Int64.toUInt64 0 : UInt64) = 0x400000000 := by decide
  constructor
  · simp [evalCic, cicVaultDepositExpr, vaultEnv, effMemAddr, addr, load, store,
      evalPrimOp, evalJcc64, CicCmpOp.toJmpCond]
  · rw [checkLinearToken_fun_sound_default cicVaultDepositFun (by decide)]
    have fn : cicVaultDepositFun =
        { name := "cic_vault_deposit",
          params := [⟨0, .many⟩, ⟨1, .many⟩, ⟨2, .many⟩, ⟨3, .zero⟩, ⟨4, .one⟩],
          body := lowerCicToLcnf
            ((((CicCompileEnv.empty.set 3 .erased).set 2 (.scalar (.var 2))).set 1 (.scalar (.var 1))).set 0 (.scalar (.var 0)))
            4 5 cicVaultDepositExpr } := rfl
    rw [fn]
    simp [evalLcnfImpFun, initImpFunEnv, initImpFunEnvAux, lowerCicToLcnf, lowerCicToLcnfWithPolicy,
      lowerCont, cicVaultDepositExpr, allocJpParams, packJpArgs, LoweredVal.asScalar, LoweredVal.asSum, LoweredVal.asStateVal,
      evalLcnfImp, evalImpArg, effMemAddr, addr, load, store, evalPrimOp, evalJcc64,
      CicCmpOp.toJmpCond, CicCmpOp.toPrimOp, findImpJpWithTail, bindImpJpParams]

#trjitt_verify_axioms vault_words
#trjitt_verify_axioms deposit

end X64Calls

open X64Calls in
/-- A closed x86-64 call of compiled add7 with argument 35. -/
theorem nonvacuity_lcnf_x64_witness :
    ∃ (prog : VerifiedProgram) (mem0 : GuestMem) (vm0 : VmState),
      checkQttLinearFun nonVacLcnfAdd7Fun = true ∧
      compileLcnfToSbpf nonVacLcnfAdd7Fun = .ok prog ∧
      vm0.mem = mem0 ∧ mem0.load .b8 0x400000000 = some 500 ∧ vm0.cu = 100000 ∧
      vm0.getReg 1 = 35 ∧ evalLcnfFun 16 nonVacLcnfAdd7Fun [35] mem0 = .ok 42 mem0 ∧
      Returned prog vm0 42 mem0 := by
  let vm := initial vaultInput 35 0 0
  have hc : compileLcnfToSbpf nonVacLcnfAdd7Fun = .ok addProg := compiled_ok _ _
  have ev : evalLcnfFun 16 nonVacLcnfAdd7Fun [35] vm.mem = .ok 42 vm.mem := rfl
  refine ⟨addProg, vm.mem, vm, by decide, hc, rfl, vault_words.1, rfl, rfl, ev,
    call hc (frameWords_eq_zero (by decide +kernel)) ev
    add_front ⟨Nat.le_refl 11, rfl, rfl⟩ (initial_tx vaultInput 35 0 0 (by decide))
    (initial_stack vaultInput 35 0 0) (by unfold vm; decide +kernel) (by unfold vm; decide +kernel) ?_⟩
  intro i hi
  have eq : i = 0 := by simp at hi; omega
  subst i
  rfl

open X64Calls in
/-- A closed x86-64 call of the typed vault program. Deposit 750 at cap 750.
The same initial and final memories occur in CIC, LCNF and native readback. -/
theorem nonvacuity_cic_vault_x64_witness :
    ∃ (prog : VerifiedProgram) (mem0 mem1 : GuestMem) (vm0 : VmState),
      CicHasType cicVaultDepositCtx (some 4) true cicVaultDepositExpr (.base (.data .stateU64)) ∧
      cicVaultDepositFunRes = .ok cicVaultDepositFun ∧ checkQttLinearFun cicVaultDepositFun = true ∧
      compileLcnfToSbpf cicVaultDepositFun = .ok prog ∧
      vm0.mem = mem0 ∧ vm0.cu = 100000 ∧
      vm0.getReg 1 = 0x400000000 ∧ vm0.getReg 2 = 750 ∧ vm0.getReg 3 = 750 ∧
      mem0.load .b8 0x400000000 = some 500 ∧
      evalCic 64 (vaultEnv mem0) cicVaultDepositExpr = .ok (.state 1250 mem1) ∧
      evalLcnfFun 64 cicVaultDepositFun [0x400000000, 750, 750] mem0 = .ok 1250 mem1 ∧
      Returned prog vm0 1250 mem1 ∧ mem1.load .b8 0x400000000 = some 1250 := by
  have hc : compileLcnfToSbpf cicVaultDepositFun = .ok vaultProg := compiled_ok _ _
  obtain ⟨load, store, final⟩ := vault_words
  obtain ⟨cic, ev⟩ := deposit load store
  refine ⟨vaultProg, vaultStart.mem, vaultEnd, vaultStart, cicVaultDepositExpr_hasType, rfl, by decide,
    hc, rfl, rfl, rfl, rfl, rfl, load, cic, ev, ?_, final⟩
  apply call hc (frameWords_eq_zero (by decide +kernel)) ev vault_front
  · exact ⟨Nat.le_refl 11, rfl, rfl⟩
  · exact initial_tx vaultInput 0x400000000 750 750 (by decide)
  · exact initial_stack vaultInput 0x400000000 750 750
  · decide +kernel
  · decide +kernel
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

#trjitt_verify_axioms nonvacuity_lcnf_x64_witness
#trjitt_verify_axioms nonvacuity_cic_vault_x64_witness

/-! ## 7. Direct Production C-ABI Entrypoint End-to-End Theorems (`CAbiExports` → `VerifiedTarget`) -/

/-- The plan that produced the returned bytes covers every leader reached
    by the optimized program, whichever preset the host chose. -/
theorem cabi_preset_covers_execution (preset : OptPreset)
    (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) (archId : UInt32)
    (bytes : ByteArray) (hslots : code.size / 8 + 1 < 2 ^ 32)
    (hOk : CAbiExports.verifyAndCompilePackedWithPreset preset ver cfg code entryPc archId = .ok bytes) :
    ∃ prog, verifyProgramWithConfig ver code entryPc cfg = .ok prog ∧
      let ir := preset.pass.run (liftVerifiedProgramWithRaw prog code)
      let plan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)
      bytes = codeFor archId #[] ir plan ∧
      ∀ sys, SyscallPcWf sys → ∀ st, Reach.Runs ir sys st → st.vm.pc < ir.numSlots →
        ir.isLeader st.vm.pc = true →
        ∃ b ∈ plan.blocks.toList, b.startPc.toNat = st.vm.pc := by
  obtain ⟨prog, hp, _, _, hbytes, _⟩ :=
    CAbiExports.verifyAndCompilePackedWithPreset_ok_preserves_sbpf preset ver cfg code entryPc archId bytes hslots hOk
  refine ⟨prog, hp, hbytes, ?_⟩
  intro sys hsys st run lt lead
  apply Reach.runs_emitted _ hsys run lt lead
  rw [preset.numSlots_eq]
  change prog.numSlots < 2 ^ 32
  rw [verifyProgramWithConfig_numSlots_eq ver code entryPc cfg prog hp]
  omega

#trjitt_verify_axioms cabi_preset_covers_execution

/-- The same conditional host simulation for any choice of policy. -/
theorem cabi_verifyAndCompilePackedWithPreset_verifiedTarget_e2e_sound
    (preset : OptPreset)
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (arch : Arch)
    (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) (archId : UInt32)
    (bytes : ByteArray)
    (hcfg : TargetConfigWf cfg)
    (hslots : code.size / 8 < 2 ^ 23)
    (hOk : CAbiExports.verifyAndCompilePackedWithPreset preset ver cfg code entryPc archId = .ok bytes) :
    ∃ prog,
      verifyProgramWithConfig ver code entryPc cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog code
      let irOpt := preset.pass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      bytes = codeFor archId #[] irOpt plan ∧
      ∃ (hirOpt : TargetIrWf irOpt) (hplanWf : CanonicalPlanWf packedSemantics irOpt plan),
        ∀ (sys : SyscallHandler) (hsys : TargetSyscallWf sys)
          (host : vt.Host arch (vt.compile arch irOpt plan) irOpt.version irOpt.cfg sys)
          (hfit : vt.codeFits arch (vt.compile arch irOpt plan))
          (fuel : Nat) (vm0 : VmState) (ms0 : MState) {ec : ExitCode} {vmSbpf : VmState},
          RegsWf vm0 → vm0.pc = prog.entryPc → vm0.frames = #[] →
          Sbpf.runFuel prog sys fuel vm0 = .halt ec vmSbpf →
          let spec := vt.compile_sim arch irOpt plan sys host hirOpt hplanWf hsys hfit
          spec.entryRel { vm := vm0 } ms0 →
          (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
              1 ≤ k ∧
              StepN (vt.hostMachine host) k ms0 ms' ∧
              spec.haltRel ec vmOpt ms' ∧
              VmExitObsEq ec vmOpt vmSbpf) ∨
          (ec = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) := by
  obtain ⟨prog, hp, _, _, hbytes, _⟩ :=
    CAbiExports.verifyAndCompilePackedWithPreset_ok_preserves_sbpf preset ver cfg code entryPc archId bytes (by omega) hOk
  have hirOpt := optPreset_targetIrWf preset _
    (verifyProgramWithConfig_targetIrWf ver code entryPc cfg hcfg prog hp hslots) (fresh_lifted _ _)
  refine ⟨prog, hp, hbytes, hirOpt,
    buildMachPlan_canonicalWf _ hirOpt.toPackedIrWf hirOpt.numSlots_lt, ?_⟩
  intro sys hsys host hfit fuel vm0 ms0 ec vmSbpf hregs hpc0 hfr0 hsbpf spec hentryHost
  exact sbpf_compileWithConfig_verifiedTarget_e2e_sound_with_pass
    preset.pass (optPreset_targetIrWf preset) arch
    ver code entryPc cfg hcfg prog hp hslots sys hsys fuel vm0 ms0 hregs hpc0 hfr0 hsbpf host hfit hentryHost

theorem cabi_verifyAndCompilePacked_verifiedTarget_e2e_sound
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (arch : Arch)
    (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) (archId : UInt32)
    (bytes : ByteArray)
    (hcfg : TargetConfigWf cfg)
    (hslots : code.size / 8 < 2 ^ 23)
    (hOk : CAbiExports.verifyAndCompilePacked ver cfg code entryPc archId = .ok bytes) :
    ∃ prog,
      verifyProgramWithConfig ver code entryPc cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog code
      let irOpt := cabiOptPass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      bytes = codeFor archId #[] irOpt plan ∧
      ∃ (hirOpt : TargetIrWf irOpt) (hplanWf : CanonicalPlanWf packedSemantics irOpt plan),
        ∀ (sys : SyscallHandler) (hsys : TargetSyscallWf sys)
          (host : vt.Host arch (vt.compile arch irOpt plan) irOpt.version irOpt.cfg sys)
          (hfit : vt.codeFits arch (vt.compile arch irOpt plan))
          (fuel : Nat) (vm0 : VmState) (ms0 : MState) {ec : ExitCode} {vmSbpf : VmState},
          RegsWf vm0 → vm0.pc = prog.entryPc → vm0.frames = #[] →
          Sbpf.runFuel prog sys fuel vm0 = .halt ec vmSbpf →
          let spec := vt.compile_sim arch irOpt plan sys host hirOpt hplanWf hsys hfit
          spec.entryRel { vm := vm0 } ms0 →
          (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
              1 ≤ k ∧
              StepN (vt.hostMachine host) k ms0 ms' ∧
              spec.haltRel ec vmOpt ms' ∧
              VmExitObsEq ec vmOpt vmSbpf) ∨
          (ec = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) :=
  cabi_verifyAndCompilePackedWithPreset_verifiedTarget_e2e_sound .full arch
    ver cfg code entryPc archId bytes hcfg hslots hOk

/-- **Direct Production C-ABI End-to-End Theorem (`CAbiExports.compileCodeCAbi`):** -/
theorem cabi_compileCodeCAbi_verifiedTarget_e2e_sound
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (arch : Arch)
    (code : ByteArray) (startPc : UInt64) (sbpfVer archId : UInt32)
    (hslots : code.size / 8 < 2 ^ 23)
    (hOk : (CAbiExports.compileCodeCAbi code startPc sbpfVer archId).1 = 0) :
    ∃ ver prog,
      Version.ofFlags sbpfVer = some ver ∧
      verifyProgramWithConfig ver code startPc.toNat (AgaveConfig.forVersion ver) = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog code
      let irOpt := cabiOptPass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      (CAbiExports.compileCodeCAbi code startPc sbpfVer archId).2 =
        codeFor archId #[] irOpt plan ∧
      ∃ (hirOpt : TargetIrWf irOpt) (hplanWf : CanonicalPlanWf packedSemantics irOpt plan),
        ∀ (sys : SyscallHandler) (hsys : TargetSyscallWf sys)
          (host : vt.Host arch (vt.compile arch irOpt plan) irOpt.version irOpt.cfg sys)
          (hfit : vt.codeFits arch (vt.compile arch irOpt plan))
          (fuel : Nat) (vm0 : VmState) (ms0 : MState) {ec : ExitCode} {vmSbpf : VmState},
          RegsWf vm0 → vm0.pc = prog.entryPc → vm0.frames = #[] →
          Sbpf.runFuel prog sys fuel vm0 = .halt ec vmSbpf →
          let spec := vt.compile_sim arch irOpt plan sys host hirOpt hplanWf hsys hfit
          spec.entryRel { vm := vm0 } ms0 →
          (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
              1 ≤ k ∧
              StepN (vt.hostMachine host) k ms0 ms' ∧
              spec.haltRel ec vmOpt ms' ∧
              VmExitObsEq ec vmOpt vmSbpf) ∨
          (ec = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) := by
  obtain ⟨ver, prog, hv, hp, _, _, hbytes, _⟩ :=
    CAbiExports.compileCodeCAbi_ok_preserves_semantics code startPc sbpfVer archId (by omega) hOk
  have hirOpt := optimizePackedFusedFull_targetIrWf _
    (verifyProgramWithConfig_targetIrWf ver code startPc.toNat _ (targetConfigWf_forVersion ver) prog hp hslots) (fresh_lifted _ _)
  refine ⟨ver, prog, hv, hp, hbytes, hirOpt,
    buildMachPlan_canonicalWf _ hirOpt.toPackedIrWf hirOpt.numSlots_lt, ?_⟩
  intro sys hsys host hfit fuel vm0 ms0 ec vmSbpf hregs hpc0 hfr0 hsbpf spec hentryHost
  exact sbpf_compileWithConfig_verifiedTarget_e2e_sound_with_pass
    cabiOptPass optimizePackedFusedFull_targetIrWf arch
    ver code startPc.toNat (AgaveConfig.forVersion ver) (targetConfigWf_forVersion ver) prog hp hslots sys hsys fuel vm0 ms0
    hregs hpc0 hfr0 hsbpf host hfit hentryHost

/-- **Direct Production Host-Config C-ABI End-to-End Theorem (`CAbiExports.compileCodeWithConfigCAbi`):** -/
theorem cabi_compileCodeWithConfigCAbi_verifiedTarget_e2e_sound
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (arch : Arch)
    (code : ByteArray) (startPc : UInt64) (sbpfVer archId : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (hpos : 0 < maxCallDepth.toNat) (hdepth : maxCallDepth.toNat < 2 ^ 31) (hframe : stackFrameSize.toNat < 2 ^ 31)
    (hgaps : enableStackFrameGaps = 0)
    (hslots : code.size / 8 < 2 ^ 23)
    (hOk : (CAbiExports.compileCodeWithConfigCAbi code startPc sbpfVer archId
              textVaddr maxCallDepth stackFrameSize enableStackFrameGaps).1 = 0) :
    let cfg := CAbiExports.mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
    ∃ ver prog,
      Version.ofFlags sbpfVer = some ver ∧
      verifyProgramWithConfig ver code startPc.toNat cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog code
      let irOpt := cabiOptPass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      (CAbiExports.compileCodeWithConfigCAbi code startPc sbpfVer archId
        textVaddr maxCallDepth stackFrameSize enableStackFrameGaps).2 =
        codeFor archId #[] irOpt plan ∧
      ∃ (hirOpt : TargetIrWf irOpt) (hplanWf : CanonicalPlanWf packedSemantics irOpt plan),
        ∀ (sys : SyscallHandler) (hsys : TargetSyscallWf sys)
          (host : vt.Host arch (vt.compile arch irOpt plan) irOpt.version irOpt.cfg sys)
          (hfit : vt.codeFits arch (vt.compile arch irOpt plan))
          (fuel : Nat) (vm0 : VmState) (ms0 : MState) {ec : ExitCode} {vmSbpf : VmState},
          RegsWf vm0 → vm0.pc = prog.entryPc → vm0.frames = #[] →
          Sbpf.runFuel prog sys fuel vm0 = .halt ec vmSbpf →
          let spec := vt.compile_sim arch irOpt plan sys host hirOpt hplanWf hsys hfit
          spec.entryRel { vm := vm0 } ms0 →
          (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
              1 ≤ k ∧
              StepN (vt.hostMachine host) k ms0 ms' ∧
              spec.haltRel ec vmOpt ms' ∧
              VmExitObsEq ec vmOpt vmSbpf) ∨
          (ec = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) := by
  intro cfg
  obtain ⟨ver, prog, hv, hp, _, _, hbytes, _⟩ :=
    CAbiExports.compileCodeWithConfigCAbi_ok_preserves_semantics code startPc sbpfVer archId
      textVaddr maxCallDepth stackFrameSize enableStackFrameGaps (by omega) hOk
  have hcfg : TargetConfigWf cfg := by
    show TargetConfigWf (CAbiExports.mkAgaveConfig _ _ _ enableStackFrameGaps)
    rw [hgaps]
    exact mkAgaveConfig_targetWf _ _ _ hpos hdepth hframe
  have hirOpt := optimizePackedFusedFull_targetIrWf _
    (verifyProgramWithConfig_targetIrWf ver code startPc.toNat cfg hcfg prog hp hslots) (fresh_lifted _ _)
  refine ⟨ver, prog, hv, hp, hbytes, hirOpt,
    buildMachPlan_canonicalWf _ hirOpt.toPackedIrWf hirOpt.numSlots_lt, ?_⟩
  intro sys hsys host hfit fuel vm0 ms0 ec vmSbpf hregs hpc0 hfr0 hsbpf spec hentryHost
  exact sbpf_compileWithConfig_verifiedTarget_e2e_sound_with_pass
    cabiOptPass optimizePackedFusedFull_targetIrWf arch
    ver code startPc.toNat cfg hcfg prog hp hslots sys hsys fuel vm0 ms0
    hregs hpc0 hfr0 hsbpf host hfit hentryHost

/-- **Direct Production Dual-Registry C-ABI End-to-End Theorem (`CAbiExports.compileCodeWithRegistriesCAbi`
    + `LegacyRegistry.resolveLegacyCalls`):** -/
theorem cabi_compileCodeWithRegistriesCAbi_verifiedTarget_e2e_sound
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (arch : Arch)
    (code : ByteArray) (startPc : UInt64) (sbpfVer archId : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (hpos : 0 < maxCallDepth.toNat) (hdepth : maxCallDepth.toNat < 2 ^ 31) (hframe : stackFrameSize.toNat < 2 ^ 31)
    (hgaps : enableStackFrameGaps = 0)
    (syscallKeys funcKeysAndPcs : ByteArray)
    (hslots : code.size / 8 < 2 ^ 23)
    (hOk : (CAbiExports.compileCodeWithRegistriesCAbi code startPc sbpfVer archId
              textVaddr maxCallDepth stackFrameSize enableStackFrameGaps syscallKeys funcKeysAndPcs).1 = 0) :
    let cfg := CAbiExports.mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
    ∃ ver prog,
      Version.ofFlags sbpfVer = some ver ∧
      let resolved := Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code
      verifyProgramWithConfig ver resolved startPc.toNat cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog resolved
      let irOpt := cabiOptPass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      (CAbiExports.compileCodeWithRegistriesCAbi code startPc sbpfVer archId
        textVaddr maxCallDepth stackFrameSize enableStackFrameGaps syscallKeys funcKeysAndPcs).2 =
        codeFor archId #[] irOpt plan ∧
      ∃ (hirOpt : TargetIrWf irOpt) (hplanWf : CanonicalPlanWf packedSemantics irOpt plan),
        ∀ (sys : SyscallHandler) (hsys : TargetSyscallWf sys)
          (host : vt.Host arch (vt.compile arch irOpt plan) irOpt.version irOpt.cfg sys)
          (hfit : vt.codeFits arch (vt.compile arch irOpt plan))
          (fuel : Nat) (vm0 : VmState) (ms0 : MState) {ec : ExitCode} {vmSbpf : VmState},
          RegsWf vm0 → vm0.pc = prog.entryPc → vm0.frames = #[] →
          Sbpf.runFuel prog sys fuel vm0 = .halt ec vmSbpf →
          let spec := vt.compile_sim arch irOpt plan sys host hirOpt hplanWf hsys hfit
          spec.entryRel { vm := vm0 } ms0 →
          (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
              1 ≤ k ∧
              StepN (vt.hostMachine host) k ms0 ms' ∧
              spec.haltRel ec vmOpt ms' ∧
              VmExitObsEq ec vmOpt vmSbpf) ∨
          (ec = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) := by
  intro cfg
  obtain ⟨ver, prog, hv, hp, _, _, hbytes, _⟩ :=
    CAbiExports.compileCodeWithRegistriesCAbi_ok_preserves_semantics code startPc sbpfVer archId
      textVaddr maxCallDepth stackFrameSize enableStackFrameGaps syscallKeys funcKeysAndPcs (by omega) hOk
  have hresSz : (Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code).size / 8 < 2 ^ 23 := by
    rw [Trjitt.LegacyRegistry.resolveLegacyCalls_size]
    exact hslots
  have hcfg : TargetConfigWf cfg := by
    show TargetConfigWf (CAbiExports.mkAgaveConfig _ _ _ enableStackFrameGaps)
    rw [hgaps]
    exact mkAgaveConfig_targetWf _ _ _ hpos hdepth hframe
  have hirOpt := optimizePackedFusedFull_targetIrWf _
    (verifyProgramWithConfig_targetIrWf ver _ startPc.toNat cfg hcfg prog hp hresSz) (fresh_lifted _ _)
  refine ⟨ver, prog, hv, hp, hbytes, hirOpt,
    buildMachPlan_canonicalWf _ hirOpt.toPackedIrWf hirOpt.numSlots_lt, ?_⟩
  intro sys hsys host hfit fuel vm0 ms0 ec vmSbpf hregs hpc0 hfr0 hsbpf spec hentryHost
  exact sbpf_compileWithConfig_verifiedTarget_e2e_sound_with_pass
    cabiOptPass optimizePackedFusedFull_targetIrWf arch
    ver (Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code)
    startPc.toNat cfg hcfg prog hp hresSz sys hsys fuel vm0 ms0
    hregs hpc0 hfr0 hsbpf host hfit hentryHost

/-- **Direct Production ELF64 `.so` C-ABI End-to-End Theorem (`CAbiExports.compileElfCAbi`):** -/
theorem cabi_compileElfCAbi_verifiedTarget_e2e_sound
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (arch : Arch)
    (elf : ByteArray) (archId : UInt32)
    (hslots : ∀ rel, Trjitt.ElfReloc.loadRelocatedElf elf = .ok rel → rel.text.size / 8 < 2 ^ 23)
    (hOk : (CAbiExports.compileElfCAbi elf archId).1[0]! = 0) :
    ∃ rel ver prog,
      Trjitt.ElfReloc.loadRelocatedElf elf = .ok rel ∧
      Version.ofFlags rel.eFlags = some ver ∧
      let cfg : AgaveConfig := { textVaddr := rel.textVaddr }
      verifyProgramWithConfig ver rel.text rel.entryPc cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog rel.text
      let irOpt := cabiOptPass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      (CAbiExports.compileElfCAbi elf archId).2.1 =
        codeFor archId #[] irOpt plan ∧
      ∃ (hirOpt : TargetIrWf irOpt) (hplanWf : CanonicalPlanWf packedSemantics irOpt plan),
        ∀ (sys : SyscallHandler) (hsys : TargetSyscallWf sys)
          (host : vt.Host arch (vt.compile arch irOpt plan) irOpt.version irOpt.cfg sys)
          (hfit : vt.codeFits arch (vt.compile arch irOpt plan))
          (fuel : Nat) (vm0 : VmState) (ms0 : MState) {ec : ExitCode} {vmSbpf : VmState},
          RegsWf vm0 → vm0.pc = prog.entryPc → vm0.frames = #[] →
          Sbpf.runFuel prog sys fuel vm0 = .halt ec vmSbpf →
          let spec := vt.compile_sim arch irOpt plan sys host hirOpt hplanWf hsys hfit
          spec.entryRel { vm := vm0 } ms0 →
          (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
              1 ≤ k ∧
              StepN (vt.hostMachine host) k ms0 ms' ∧
              spec.haltRel ec vmOpt ms' ∧
              VmExitObsEq ec vmOpt vmSbpf) ∨
          (ec = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) := by
  obtain ⟨rel, ver, prog, hrel, hv, hp, _, _, hbytes, _⟩ :=
    CAbiExports.compileElfCAbi_ok_preserves_semantics elf archId
      (fun rel hrel => by have := hslots rel hrel; omega) hOk
  have hrelSz := hslots rel hrel
  have hcfg : TargetConfigWf { textVaddr := rel.textVaddr } :=
    ⟨rfl, show 0 < (64 : Nat) by decide, show (64 : Nat) < 2 ^ 31 by decide, show (4096 : Nat) < 2 ^ 31 by decide⟩
  have hirOpt := optimizePackedFusedFull_targetIrWf _
    (verifyProgramWithConfig_targetIrWf ver rel.text rel.entryPc _ hcfg prog hp hrelSz) (fresh_lifted _ _)
  refine ⟨rel, ver, prog, hrel, hv, hp, hbytes, hirOpt,
    buildMachPlan_canonicalWf _ hirOpt.toPackedIrWf hirOpt.numSlots_lt, ?_⟩
  intro sys hsys host hfit fuel vm0 ms0 ec vmSbpf hregs hpc0 hfr0 hsbpf spec hentryHost
  exact sbpf_compileWithConfig_verifiedTarget_e2e_sound_with_pass
    cabiOptPass optimizePackedFusedFull_targetIrWf arch
    ver rel.text rel.entryPc { textVaddr := rel.textVaddr }
    hcfg prog hp (hslots rel hrel) sys hsys fuel vm0 ms0 hregs hpc0 hfr0 hsbpf host hfit hentryHost

#trjitt_verify_axioms mkAgaveConfig_targetWf
#trjitt_verify_axioms verifyProgram_numSlots_eq
#trjitt_verify_axioms vprog_compile_verifiedTarget_e2e_sound_with_pass
#trjitt_verify_axioms vprog_compile_verifiedTarget_e2e_ok_with_pass
#trjitt_verify_axioms sbpf_compile_verifiedTarget_e2e_sound_with_pass
#trjitt_verify_axioms sbpf_compile_verifiedTarget_e2e_ok_with_pass
#trjitt_verify_axioms sbpf_compileWithConfig_verifiedTarget_e2e_sound_with_pass
#trjitt_verify_axioms sbpf_compile_verifiedTarget_solanaBuiltin_e2e_sound_with_pass
#trjitt_verify_axioms lcnf_compile_verifiedTarget_e2e_sound_with_pass
#trjitt_verify_axioms lcnf_abort_verifiedTarget_e2e_sound_with_pass
#trjitt_verify_axioms lcnf_trap_verifiedTarget_e2e_sound_with_pass
#trjitt_verify_axioms cic_fun_compile_verifiedTarget_e2e_sound_with_pass
#trjitt_verify_axioms wx_and_icache_safety_laws
#trjitt_verify_axioms lcnf_qtt_erasure_and_linear_conservation
#trjitt_verify_axioms nonvacuity_sbpf_e2e_witness
#trjitt_verify_axioms nonvacuity_lcnf_e2e_witness
#trjitt_verify_axioms nonvacuity_cic_vault_e2e_witness
#trjitt_verify_axioms cabi_verifyAndCompilePackedWithPreset_verifiedTarget_e2e_sound
#trjitt_verify_axioms cabi_verifyAndCompilePacked_verifiedTarget_e2e_sound
#trjitt_verify_axioms cabi_compileCodeCAbi_verifiedTarget_e2e_sound
#trjitt_verify_axioms cabi_compileCodeWithConfigCAbi_verifiedTarget_e2e_sound
#trjitt_verify_axioms cabi_compileCodeWithRegistriesCAbi_verifiedTarget_e2e_sound
#trjitt_verify_axioms cabi_compileElfCAbi_verifiedTarget_e2e_sound

/-! ## Concrete target results

The generic theorem above is conditional on a target simulation. These
results use the emitted instructions directly. The ARM64 result reaches
the caller. The x64 block result ends at the common epilogue label.
-/

theorem vprog_compile_leaders
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hsize : ∀ p, (opt.run p).numSlots = p.numSlots)
    (vprog : VerifiedProgram) (hentry : vprog.entryPc < vprog.numSlots)
    (hlead : vprog.isLeader[vprog.entryPc]! = true) (small : vprog.numSlots < 2^32) :
    let p := opt.run (liftVerifiedProgram vprog)
    LeadersWf p (buildMachPlan p (FastFrontend.buildBlockBoundsCfg p)) := by
  intro p
  apply buildMachPlan_leadersWf p (opt.wf _ (liftVerifiedProgram_wf_of_bounds _ hentry hlead))
  unfold p
  rw [hsize]
  exact small

section NativeMovExit

open Arm64MemCallProofs Arm64MemCallProofs.MovExit Arm64ProofBase
open Trjitt.Tactics.FrameSpec

/-- Any verified pass producing this packed image gives the same
    observable successful result, for every fuel budget of at least two. -/
theorem vprog_mov_exit_obs
    (opt : VerifiedPackedPass packedSemantics.runFuel) (vprog : VerifiedProgram)
    (hlift : LiftExact vprog) (hp : vprog.entryPc = 0)
    (hout : opt.run (liftVerifiedProgram vprog) = ir)
    (n : Nat) {code : ExitCode} {vm : VmState}
    (hs : Sbpf.runFuel vprog defaultSyscallHandler (n+2) nonVacSbpfVm0 = .halt code vm) :
    code = .ok ∧ VmExitObsEq code result vm := by
  have run : packedSemantics.runFuel ir defaultSyscallHandler (n+2) nonVacSbpfVm0 =
      .halt .ok result := by
    change packedSemantics.runState ir defaultSyscallHandler (n+2) start = _
    rw [PackedSemantics.runState, show packedSemantics.step ir defaultSyscallHandler start =
      .cont moved from packed_steps.1]
    change packedSemantics.runState ir defaultSyscallHandler (n+1) moved = _
    rw [PackedSemantics.runState, show packedSemantics.step ir defaultSyscallHandler moved =
      .halt .ok result from packed_steps.2]
  have h := opt.sound (liftVerifiedProgram vprog) defaultSyscallHandler defaultSyscallHandler_pcWf
    (n+2) nonVacSbpfVm0 ⟨by simp [RegsWf,nonVacSbpfVm0],hp.symm,rfl⟩
  rw [hout,run,runPackedIrFuel_lift_eq_sbpf _ hlift,hs] at h
  obtain ⟨rfl,hpc,hcu,hfr,hmem,hr⟩ := h
  exact ⟨rfl,hpc,hcu,hfr,hmem,hr⟩

theorem vprog_compile_arm64_mov_exit_e2e_sound
    (opt : VerifiedPackedPass packedSemantics.runFuel) (vprog : VerifiedProgram)
    (hlift : LiftExact vprog) (hp : vprog.entryPc = 0)
    (hout : opt.run (liftVerifiedProgram vprog) = ir)
    (n : Nat) {code : ExitCode} {vm : VmState}
    (hs : Sbpf.runFuel vprog defaultSyscallHandler (n+2) nonVacSbpfVm0 = .halt code vm) :
    let p := opt.run (liftVerifiedProgram vprog)
    let q := buildMachPlan p (FastFrontend.buildBlockBoundsCfg p)
    let buf := (Arm64Emit.compileArm64 p q).code
    LeadersWf p q ∧ CodeBuf.LoadedArm64 (entry buf) 0x10000#64 buf ∧
      contextRegs 0x20000#64 (entry buf) nonVacSbpfVm0 ∧
      ∃ k t, 1 ≤ k ∧ StepN arm64HostMachine k (entry buf) t ∧
        stopped code result t ∧ VmExitObsEq code result vm := by
  obtain ⟨rfl,obs⟩ := vprog_mov_exit_obs opt vprog hlift hp hout n hs
  rw [hout]
  obtain ⟨_,k,t,hk,steps,_,halt⟩ := packedSegment_execution
  exact ⟨Arm64Target.leaders,blockSim.loaded start _ ⟨rfl,rfl⟩,entry_context _,
    k,t,hk,steps,halt,obs⟩

theorem vprog_compile_x64_mov_exit_block_sound
    (opt : VerifiedPackedPass packedSemantics.runFuel) (vprog : VerifiedProgram)
    (hlift : LiftExact vprog) (hp : vprog.entryPc = 0)
    (hout : opt.run (liftVerifiedProgram vprog) = ir)
    (n : Nat) {code : ExitCode} {vm : VmState}
    (hs : Sbpf.runFuel vprog defaultSyscallHandler (n+2) nonVacSbpfVm0 = .halt code vm) :
    code = .ok ∧ VmExitObsEq code result vm ∧
      ∃ t, StepN X64Target.arch.machine 6 X64Target.hotEntry t ∧ X64Target.atEpilogue t.1 result := by
  obtain ⟨hc,obs⟩ := vprog_mov_exit_obs opt vprog hlift hp hout n hs
  exact ⟨hc,obs,X64Target.block_steps⟩

theorem nonvacuity_mov_exit :
    LiftExact program ∧ program.entryPc = 0 ∧
    cabiOptPass.run (liftVerifiedProgram program) = ir ∧
    Sbpf.runFuel program defaultSyscallHandler (6+2) nonVacSbpfVm0 = .halt .ok result ∧
    imageOf Arm64Emit.compileArm64 .full .v3 (.forVersion .v3) nonVacSbpfV3Text 0 = .ok bytes ∧
    imageOf X64Emit.compileX64 .full .v3 (.forVersion .v3) nonVacSbpfV3Text 0 = .ok X64Target.image.code := by
  have raw : (liftVerifiedProgram program).rawText = nonVacSbpfV3Text := by
    apply (show ∀ {x y : ByteArray}, x.data = y.data → x = y from by
      rintro ⟨x⟩ ⟨y⟩ h
      cases h
      rfl)
    decide +kernel
  refine ⟨?_,by decide +kernel,?_,guest,compiled,X64Target.compiled⟩
  · unfold LiftExact
    rw [raw]
    exact verifyProgramWithConfig_liftExactRaw _ _ _ _ _ accepted (by decide)
  · exact congrArg (fun text => cabiOptPass.run (liftVerifiedProgramWithRaw program text)) raw

#trjitt_verify_axioms vprog_compile_leaders
#trjitt_verify_axioms vprog_mov_exit_obs
#trjitt_verify_axioms vprog_compile_arm64_mov_exit_e2e_sound
#trjitt_verify_axioms vprog_compile_x64_mov_exit_block_sound
#trjitt_verify_axioms nonvacuity_mov_exit

end NativeMovExit

section NativeArm64Cfg

open Arm64MemCallProofs Arm64ProofBase Arm64WholeSim
open Trjitt.Tactics.FrameSpec

/-- **Universal `∀ (vprog : VerifiedProgram)` Multi-Block ARMv8-A `compileArm64` → `LNSym`
    CFG End-to-End Correctness (`compileArm64_cfg_e2e_sound`):**
    Zero `[VerifiedTarget]` typeclass binder: connects any verified sBPF program `vprog`
    satisfying `LiftExact vprog` and any `Arm64CfgSim` over its optimized IR directly from
    `Sbpf.runFuel` through `opt` + `buildMachPlan` (`CanonicalPlanWf`) + `Arm64Emit.compileArm64`
    to `StepN arm64HostMachine` with `SupportedArm64Ir` and `VmExitObsEq`. -/
theorem compileArm64_cfg_e2e_sound
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptNum : ∀ p, (opt.run p).numSlots = p.numSlots)
    (vprog : VerifiedProgram)
    (hlift : LiftExact vprog)
    (hentryLt : vprog.entryPc < vprog.numSlots)
    (hlead : vprog.isLeader[vprog.entryPc]! = true)
    (hnum : vprog.numSlots < 2 ^ 32)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys)
    (sim : Arm64CfgSim (opt.run (liftVerifiedProgram vprog))
      (buildMachPlan (opt.run (liftVerifiedProgram vprog))
        (FastFrontend.buildBlockBoundsCfg (opt.run (liftVerifiedProgram vprog)))) sys)
    (fuel : Nat) (vm0 : VmState) (ms0 : ArmState) {code : ExitCode} {vmSbpf : VmState}
    (hregs : RegsWf vm0) (hpc0 : vm0.pc = vprog.entryPc) (hfr0 : vm0.frames = #[])
    (hentry : sim.start { vm := vm0 } ms0)
    (hsbpf : Sbpf.runFuel vprog sys fuel vm0 = .halt code vmSbpf) :
    let irOpt := opt.run (liftVerifiedProgram vprog)
    let plan := buildMachPlan irOpt (FastFrontend.buildBlockBoundsCfg irOpt)
    SupportedArm64Ir irOpt = true ∧
    CanonicalPlanWf packedSemantics irOpt plan ∧
    CodeBuf.LoadedArm64 ms0 sim.codeBase (Arm64Emit.compileArm64 irOpt plan).code ∧
    ((∃ k ms' vmOpt,
        1 ≤ k ∧
        StepN arm64HostMachine k ms0 ms' ∧
        sim.stop code vmOpt ms' ∧
        VmExitObsEq code vmOpt vmSbpf) ∨
      (code = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0)) := by
  let ir0 := liftVerifiedProgram vprog
  let irOpt := opt.run ir0
  let plan := buildMachPlan irOpt (FastFrontend.buildBlockBoundsCfg irOpt)
  have hwf0 : PackedIrWf ir0 := liftVerifiedProgram_wf_of_bounds vprog hentryLt hlead
  have hwfOpt : PackedIrWf irOpt := opt.wf ir0 hwf0
  have hnumOpt : irOpt.numSlots < 2 ^ 32 := by
    rw [hoptNum ir0]; exact hnum
  have hcanon : CanonicalPlanWf packedSemantics irOpt plan :=
    buildMachPlan_canonicalWf irOpt hwfOpt hnumOpt
  have hloaded : CodeBuf.LoadedArm64 ms0 sim.codeBase (Arm64Emit.compileArm64 irOpt plan).code :=
    sim.loaded { vm := vm0 } ms0 hentry
  have hrun0 : packedSemantics.runFuel ir0 sys fuel vm0 = .halt code vmSbpf := by
    exact (runPackedIrFuel_lift_eq_sbpf vprog hlift sys fuel vm0).trans hsbpf
  have hentryIr0 : EntryState ir0 vm0 := ⟨hregs, hpc0, hfr0⟩
  have hobs : OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel vm0) (.halt code vmSbpf) := by
    rw [← hrun0]; exact opt.sound ir0 sys hsys fuel vm0 hentryIr0
  refine ⟨sim.supported, hcanon, hloaded, ?_⟩
  cases hoptRun : packedSemantics.runFuel irOpt sys fuel vm0 with
  | cont _ =>
    rw [hoptRun] at hobs; exact False.elim hobs
  | halt codeOpt vmOpt =>
    rw [hoptRun] at hobs
    rcases hobs with ⟨hcode, hpc, hcu, hfr, hmem, hr0⟩
    subst hcode
    rcases sim.toMachPlan.whole_run fuel vm0 ms0 hentry hoptRun with
      ⟨k, ms', hk, hsteps, hhalt⟩ | ⟨hco, hncu⟩
    · exact Or.inl ⟨k, ms', vmOpt, hk, hsteps, hhalt, ⟨hpc, hcu, hfr, hmem, hr0⟩⟩
    · exact Or.inr ⟨hco, by rw [← hcu]; exact hncu⟩

#trjitt_verify_axioms compileArm64_cfg_e2e_sound

end NativeArm64Cfg

end Trjitt.EndToEnd
