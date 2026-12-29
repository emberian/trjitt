-- SPDX-License-Identifier: Apache-2.0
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
import Trjitt.Backend.Arm64VerifiedTarget
import Trjitt.Backend.Arm64WholeSim
import Trjitt.Backend.X64VerifiedTarget
import Trjitt.Backend.X64Inst
import Trjitt.Backend.X64ColdFits
import Trjitt.Backend.ColdStepperProofs
import Trjitt.Backend.RelaxationProofs
import Trjitt.CAbiExportsProofs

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
  have hirOpt := Trjitt.Ir.OptPreset.full_targetIrWf _
    (verifyProgramWithConfig_targetIrWf ver rel.text rel.entryPc _ hcfg prog hp hrelSz) (fresh_lifted _ _)
  refine ⟨rel, ver, prog, hrel, hv, hp, hbytes, hirOpt,
    buildMachPlan_canonicalWf _ hirOpt.toPackedIrWf hirOpt.numSlots_lt, ?_⟩
  intro sys hsys host hfit fuel vm0 ms0 ec vmSbpf hregs hpc0 hfr0 hsbpf spec hentryHost
  exact sbpf_compileWithConfig_verifiedTarget_e2e_sound_with_pass
    cabiOptPass Trjitt.Ir.OptPreset.full_targetIrWf arch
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
#trjitt_verify_axioms cabi_verifyAndCompilePackedWithPreset_verifiedTarget_e2e_sound
#trjitt_verify_axioms cabi_verifyAndCompilePacked_verifiedTarget_e2e_sound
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
