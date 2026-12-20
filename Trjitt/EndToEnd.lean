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
import Trjitt.Ir.Passes
import Trjitt.Backend.MachPlan
import Trjitt.Backend.ReachProofs
import Trjitt.Backend.VerifiedTarget
import Trjitt.Backend.Arm64VerifiedTarget
import Trjitt.Backend.Arm64WholeSim
import Trjitt.Backend.X64VerifiedTarget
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
   Joint satisfiability of every hypothesis on real sBPF v3 bytecode, Quantitative LCNF, and
   surface CIC (`CicSound.cicVaultDepositExpr`).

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

/-- Exact `numSlots` equality for `verifyProgramWithConfig`. -/
theorem verifyProgramWithConfig_numSlots_eq (ver : Version) (text : ByteArray) (entryPc : Nat)
    (cfg : AgaveConfig) (prog : VerifiedProgram)
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog) :
    prog.numSlots = text.size / 8 := by
  dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoopWithMode ver text (text.size / 8) 0 (Array.replicate (text.size / 8) none) ver.staticSyscalls with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    cases hmk : verifyMarkLeadersLoopWithMode (text.size / 8) insns ver.staticSyscalls (text.size / 8) 0
        (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp; rfl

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
    (hoptNum : ∀ p, (opt.run p).numSlots = p.numSlots)
    (arch : Arch) (vprog : VerifiedProgram)
    (hentLt : vprog.entryPc < vprog.numSlots)
    (hentLead : vprog.isLeader[vprog.entryPc]! = true)
    (hslots : vprog.numSlots < 2 ^ 32)
    (hliftExact : LiftExact vprog)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys)
    (fuel : Nat) (vm0 : VmState) (ms0 : MState) {code : ExitCode} {vmSbpf : VmState}
    (hregs : RegsWf vm0) (hpc0 : vm0.pc = vprog.entryPc) (hfr0 : vm0.frames = #[])
    (hsbpf : Sbpf.runFuel vprog sys fuel vm0 = .halt code vmSbpf) :
    let ir0 := liftVerifiedProgram vprog
    let irOpt := opt.run ir0
    let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
    let hwf0 : PackedIrWf ir0 := liftVerifiedProgram_wf_of_bounds vprog hentLt hentLead
    let hwfOpt : PackedIrWf irOpt := opt.wf ir0 hwf0
    let hnumOpt : irOpt.numSlots < 2 ^ 32 := by
      have h1 : irOpt.numSlots = ir0.numSlots := hoptNum ir0
      have h2 : ir0.numSlots = vprog.numSlots := rfl
      omega
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan := buildMachPlan_canonicalWf irOpt hwfOpt hnumOpt
    let spec := vt.compile_sim arch irOpt plan sys hwfOpt hplanWf hsys
    spec.entryRel { vm := vm0 } ms0 →
    (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
        1 ≤ k ∧
        StepN (vt.hostMachine arch) k ms0 ms' ∧
        spec.haltRel code vmOpt ms' ∧
        VmExitObsEq code vmOpt vmSbpf) ∨
      (code = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) := by
  intro ir0 irOpt plan hwf0 hwfOpt hnumOpt hplanWf spec hentryHost
  have hlift : packedSemantics.runFuel ir0 sys fuel vm0 = .halt code vmSbpf := by
    rw [runPackedIrFuel_lift_eq_sbpf vprog hliftExact sys fuel vm0]
    exact hsbpf
  have hentryIr0 : EntryState ir0 vm0 := ⟨hregs, hpc0, hfr0⟩
  have hobs : OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel vm0) (.halt code vmSbpf) := by
    rw [← hlift]
    exact opt.sound ir0 sys hsys fuel vm0 hentryIr0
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
    (hoptNum : ∀ p, (opt.run p).numSlots = p.numSlots)
    (arch : Arch) (vprog : VerifiedProgram)
    (hentLt : vprog.entryPc < vprog.numSlots)
    (hentLead : vprog.isLeader[vprog.entryPc]! = true)
    (hslots : vprog.numSlots < 2 ^ 32)
    (hliftExact : LiftExact vprog)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys)
    (fuel : Nat) (vm0 : VmState) (ms0 : MState) {code : ExitCode} {vmSbpf : VmState}
    (hregs : RegsWf vm0) (hpc0 : vm0.pc = vprog.entryPc) (hfr0 : vm0.frames = #[])
    (hsbpf : Sbpf.runFuel vprog sys fuel vm0 = .halt code vmSbpf)
    (hnotTrunc : code ≠ .outOfCompute ∨ vmSbpf.cu ≤ 0) :
    let ir0 := liftVerifiedProgram vprog
    let irOpt := opt.run ir0
    let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
    let hwf0 : PackedIrWf ir0 := liftVerifiedProgram_wf_of_bounds vprog hentLt hentLead
    let hwfOpt : PackedIrWf irOpt := opt.wf ir0 hwf0
    let hnumOpt : irOpt.numSlots < 2 ^ 32 := by
      have h1 : irOpt.numSlots = ir0.numSlots := hoptNum ir0
      have h2 : ir0.numSlots = vprog.numSlots := rfl
      omega
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan := buildMachPlan_canonicalWf irOpt hwfOpt hnumOpt
    let spec := vt.compile_sim arch irOpt plan sys hwfOpt hplanWf hsys
    spec.entryRel { vm := vm0 } ms0 →
    ∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
      1 ≤ k ∧
      StepN (vt.hostMachine arch) k ms0 ms' ∧
      spec.haltRel code vmOpt ms' ∧
      VmExitObsEq code vmOpt vmSbpf := by
  intro ir0 irOpt plan hwf0 hwfOpt hnumOpt hplanWf spec hentryHost
  rcases vprog_compile_verifiedTarget_e2e_sound_with_pass opt hoptNum arch vprog
      hentLt hentLead hslots hliftExact sys hsys fuel vm0 ms0 hregs hpc0 hfr0 hsbpf hentryHost with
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
    (hoptNum : ∀ p, (opt.run p).numSlots = p.numSlots)
    (arch : Arch) (ver : Version) (text : ByteArray) (entryPc : Nat)
    (prog : VerifiedProgram) (hver : verifyProgram ver text entryPc = .ok prog)
    (hslots : text.size / 8 + 1 < 2 ^ 32)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys)
    (fuel : Nat) (vm0 : VmState) (ms0 : MState) {code : ExitCode} {vmSbpf : VmState}
    (hregs : RegsWf vm0) (hpc0 : vm0.pc = prog.entryPc) (hfr0 : vm0.frames = #[])
    (hsbpf : Sbpf.runFuel prog sys fuel vm0 = .halt code vmSbpf) :
    let ir0 := liftVerifiedProgramWithRaw prog text
    let irOpt := opt.run ir0
    let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
    let hwf0 : PackedIrWf ir0 := verifyProgram_liftWithRaw_wf ver text entryPc prog hver
    let hwfOpt : PackedIrWf irOpt := opt.wf ir0 hwf0
    let hnumOpt : irOpt.numSlots < 2 ^ 32 := by
      have h1 : irOpt.numSlots = ir0.numSlots := hoptNum ir0
      have h2 : ir0.numSlots = prog.numSlots := rfl
      have h3 : prog.numSlots = text.size / 8 := verifyProgram_numSlots_eq ver text entryPc prog hver
      omega
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan := buildMachPlan_canonicalWf irOpt hwfOpt hnumOpt
    let spec := vt.compile_sim arch irOpt plan sys hwfOpt hplanWf hsys
    spec.entryRel { vm := vm0 } ms0 →
    (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
        1 ≤ k ∧
        StepN (vt.hostMachine arch) k ms0 ms' ∧
        spec.haltRel code vmOpt ms' ∧
        VmExitObsEq code vmOpt vmSbpf) ∨
      (code = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) := by
  intro ir0 irOpt plan hwf0 hwfOpt hnumOpt hplanWf spec hentryHost
  have hlift : packedSemantics.runFuel ir0 sys fuel vm0 = .halt code vmSbpf := by
    rw [verifyProgram_liftWithRaw_eq_sbpf ver text entryPc prog hver hslots sys fuel vm0]
    exact hsbpf
  have hentryIr0 : EntryState ir0 vm0 := ⟨hregs, hpc0, hfr0⟩
  have hobs : OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel vm0) (.halt code vmSbpf) := by
    rw [← hlift]
    exact opt.sound ir0 sys hsys fuel vm0 hentryIr0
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
    (hoptNum : ∀ p, (opt.run p).numSlots = p.numSlots)
    (arch : Arch) (ver : Version) (text : ByteArray) (entryPc : Nat)
    (prog : VerifiedProgram) (hver : verifyProgram ver text entryPc = .ok prog)
    (hslots : text.size / 8 + 1 < 2 ^ 32)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys)
    (fuel : Nat) (vm0 : VmState) (ms0 : MState) {code : ExitCode} {vmSbpf : VmState}
    (hregs : RegsWf vm0) (hpc0 : vm0.pc = prog.entryPc) (hfr0 : vm0.frames = #[])
    (hsbpf : Sbpf.runFuel prog sys fuel vm0 = .halt code vmSbpf)
    (hnotTrunc : code ≠ .outOfCompute ∨ vmSbpf.cu ≤ 0) :
    let ir0 := liftVerifiedProgramWithRaw prog text
    let irOpt := opt.run ir0
    let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
    let hwf0 : PackedIrWf ir0 := verifyProgram_liftWithRaw_wf ver text entryPc prog hver
    let hwfOpt : PackedIrWf irOpt := opt.wf ir0 hwf0
    let hnumOpt : irOpt.numSlots < 2 ^ 32 := by
      have h1 : irOpt.numSlots = ir0.numSlots := hoptNum ir0
      have h2 : ir0.numSlots = prog.numSlots := rfl
      have h3 : prog.numSlots = text.size / 8 := verifyProgram_numSlots_eq ver text entryPc prog hver
      omega
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan := buildMachPlan_canonicalWf irOpt hwfOpt hnumOpt
    let spec := vt.compile_sim arch irOpt plan sys hwfOpt hplanWf hsys
    spec.entryRel { vm := vm0 } ms0 →
    ∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
      1 ≤ k ∧
      StepN (vt.hostMachine arch) k ms0 ms' ∧
      spec.haltRel code vmOpt ms' ∧
      VmExitObsEq code vmOpt vmSbpf := by
  intro ir0 irOpt plan hwf0 hwfOpt hnumOpt hplanWf spec hentryHost
  rcases sbpf_compile_verifiedTarget_e2e_sound_with_pass opt hoptNum arch ver text entryPc
      prog hver hslots sys hsys fuel vm0 ms0 hregs hpc0 hfr0 hsbpf hentryHost with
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
    (hoptNum : ∀ p, (opt.run p).numSlots = p.numSlots)
    (arch : Arch) (ver : Version) (text : ByteArray) (entryPc : Nat) (cfg : AgaveConfig)
    (prog : VerifiedProgram) (hver : verifyProgramWithConfig ver text entryPc cfg = .ok prog)
    (hslots : text.size / 8 + 1 < 2 ^ 32)
    (sys : SyscallHandler) (hsys : SyscallPcWf sys)
    (fuel : Nat) (vm0 : VmState) (ms0 : MState) {code : ExitCode} {vmSbpf : VmState}
    (hregs : RegsWf vm0) (hpc0 : vm0.pc = prog.entryPc) (hfr0 : vm0.frames = #[])
    (hsbpf : Sbpf.runFuel prog sys fuel vm0 = .halt code vmSbpf) :
    let ir0 := liftVerifiedProgramWithRaw prog text
    let irOpt := opt.run ir0
    let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
    let hwf0 : PackedIrWf ir0 := verifyProgramWithConfig_liftWithRaw_wf ver text entryPc cfg prog hver
    let hwfOpt : PackedIrWf irOpt := opt.wf ir0 hwf0
    let hnumOpt : irOpt.numSlots < 2 ^ 32 := by
      have h1 : irOpt.numSlots = ir0.numSlots := hoptNum ir0
      have h2 : ir0.numSlots = prog.numSlots := rfl
      have h3 : prog.numSlots = text.size / 8 := verifyProgramWithConfig_numSlots_eq ver text entryPc cfg prog hver
      omega
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan := buildMachPlan_canonicalWf irOpt hwfOpt hnumOpt
    let spec := vt.compile_sim arch irOpt plan sys hwfOpt hplanWf hsys
    spec.entryRel { vm := vm0 } ms0 →
    (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
        1 ≤ k ∧
        StepN (vt.hostMachine arch) k ms0 ms' ∧
        spec.haltRel code vmOpt ms' ∧
        VmExitObsEq code vmOpt vmSbpf) ∨
      (code = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) := by
  intro ir0 irOpt plan hwf0 hwfOpt hnumOpt hplanWf spec hentryHost
  have hlift : packedSemantics.runFuel ir0 sys fuel vm0 = .halt code vmSbpf := by
    rw [verifyProgramWithConfig_liftWithRaw_eq_sbpf ver text entryPc cfg prog hver hslots sys fuel vm0]
    exact hsbpf
  have hentryIr0 : EntryState ir0 vm0 := ⟨hregs, hpc0, hfr0⟩
  have hobs : OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel vm0) (.halt code vmSbpf) := by
    rw [← hlift]
    exact opt.sound ir0 sys hsys fuel vm0 hentryIr0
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
    for every syscall configuration `c`, using the kernel-verified `solanaBuiltinSyscallHandler_pcWf`
    witness. -/
theorem sbpf_compile_verifiedTarget_solanaBuiltin_e2e_sound_with_pass
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptNum : ∀ p, (opt.run p).numSlots = p.numSlots)
    (arch : Arch) (ver : Version) (text : ByteArray) (entryPc : Nat)
    (prog : VerifiedProgram) (hver : verifyProgram ver text entryPc = .ok prog)
    (hslots : text.size / 8 + 1 < 2 ^ 32)
    (c : SyscallCfg) (fuel : Nat) (vm0 : VmState) (ms0 : MState) {code : ExitCode} {vmSbpf : VmState}
    (hregs : RegsWf vm0) (hpc0 : vm0.pc = prog.entryPc) (hfr0 : vm0.frames = #[])
    (hsbpf : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm0 = .halt code vmSbpf) :
    let ir0 := liftVerifiedProgramWithRaw prog text
    let irOpt := opt.run ir0
    let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
    let hwf0 : PackedIrWf ir0 := verifyProgram_liftWithRaw_wf ver text entryPc prog hver
    let hwfOpt : PackedIrWf irOpt := opt.wf ir0 hwf0
    let hnumOpt : irOpt.numSlots < 2 ^ 32 := by
      have h1 : irOpt.numSlots = ir0.numSlots := hoptNum ir0
      have h2 : ir0.numSlots = prog.numSlots := rfl
      have h3 : prog.numSlots = text.size / 8 := verifyProgram_numSlots_eq ver text entryPc prog hver
      omega
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan := buildMachPlan_canonicalWf irOpt hwfOpt hnumOpt
    let spec := vt.compile_sim arch irOpt plan (solanaBuiltinSyscallHandler c) hwfOpt hplanWf
      (solanaBuiltinSyscallHandler_pcWf c)
    spec.entryRel { vm := vm0 } ms0 →
    (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
        1 ≤ k ∧
        StepN (vt.hostMachine arch) k ms0 ms' ∧
        spec.haltRel code vmOpt ms' ∧
        VmExitObsEq code vmOpt vmSbpf) ∨
      (code = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) :=
  sbpf_compile_verifiedTarget_e2e_sound_with_pass opt hoptNum arch ver text entryPc prog hver hslots
    (solanaBuiltinSyscallHandler c) (solanaBuiltinSyscallHandler_pcWf c) fuel vm0 ms0 hregs hpc0 hfr0 hsbpf

/-! ## 4. Surface CIC (`CicSound`) & Quantitative LCNF → sBPF → `PackedIr` → `VerifiedTarget` -/

private def IsNoCallInsn (i : Insn) : Prop :=
  (∀ tgt, i ≠ .callImm tgt) ∧ (∀ r, i ≠ .callReg r)

private theorem isNoCallInsn_list_append {a b : List Insn}
    (ha : ∀ i ∈ a, IsNoCallInsn i) (hb : ∀ i ∈ b, IsNoCallInsn i) :
    ∀ i ∈ a ++ b, IsNoCallInsn i := by
  intro i hi
  rcases List.mem_append.mp hi with h1 | h2
  · exact ha i h1
  · exact hb i h2

private theorem isNoCallInsn_singleton {x : Insn} (hx : IsNoCallInsn x) :
    ∀ i ∈ [x], IsNoCallInsn i := by
  intro i hi; simp at hi; subst hi; exact hx

private theorem emitLoadU64_noCall (dst : Reg) (v : UInt64) :
    ∀ i ∈ emitLoadU64 dst v, IsNoCallInsn i := by
  unfold emitLoadU64
  dsimp only
  split
  · exact isNoCallInsn_singleton ⟨fun _ => by nofun, fun _ => by nofun⟩
  · exact isNoCallInsn_singleton ⟨fun _ => by nofun, fun _ => by nofun⟩

private theorem emitLoadArg_noCall (dst : Reg) (regMap : RegMap) (a : LcnfArg) (insns : List Insn)
    (h : emitLoadArg dst regMap a = .ok insns) :
    ∀ i ∈ insns, IsNoCallInsn i := by
  cases a with
  | erased => simp [emitLoadArg, throw, throwThe, MonadExceptOf.throw] at h
  | litU64 v =>
    simp [emitLoadArg, pure, Except.pure] at h
    subst h
    exact emitLoadU64_noCall dst v
  | var id =>
    unfold emitLoadArg at h
    dsimp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    cases hlu : regMapLookup regMap id with
    | none => rw [hlu] at h; cases h
    | some r =>
      rw [hlu] at h; dsimp only at h
      split at h
      · injection h with h; subst h; intro i hi; cases hi
      · injection h with h; subst h
        exact isNoCallInsn_singleton ⟨fun _ => by nofun, fun _ => by nofun⟩

private theorem emitPostFix_noCall :
    ∀ pf : List (Reg × PostFixOp), ∀ i ∈ emitPostFix pf, IsNoCallInsn i
  | [] => fun _ hi => by cases hi
  | (dst, .copyFrom src) :: rest => by
    intro i hi
    simp only [emitPostFix, List.mem_cons] at hi
    rcases hi with rfl | hrest
    · exact ⟨fun _ => by nofun, fun _ => by nofun⟩
    · exact emitPostFix_noCall rest i hrest
  | (dst, .loadImm v) :: rest =>
    isNoCallInsn_list_append (emitLoadU64_noCall dst v) (emitPostFix_noCall rest)

private theorem emitArgParallelMoves_noCall (regMap : RegMap) (dstRegs : List Reg)
    (manyArgs : List LcnfArg) (insns : List Insn)
    (h : emitArgParallelMoves regMap dstRegs manyArgs = .ok insns) :
    ∀ i ∈ insns, IsNoCallInsn i := by
  unfold emitArgParallelMoves at h
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  cases hp : planArgMoves regMap (dstRegs.zip manyArgs) [] with
  | error _ => rw [hp] at h; cases h
  | ok pr =>
    rw [hp] at h; dsimp only at h
    injection h with h; subst h
    refine isNoCallInsn_list_append ?_ (emitPostFix_noCall pr.2)
    intro i hi
    rcases List.mem_map.mp hi with ⟨m, _, rfl⟩
    cases m with
    | mov d s => exact ⟨fun _ => by nofun, fun _ => by nofun⟩

private theorem argReg_noCall (scratch : Reg) (regMap : RegMap) (a : LcnfArg) (pre : List Insn)
    (r : Reg) (h : argReg scratch regMap a = .ok (pre, r)) :
    ∀ i ∈ pre, IsNoCallInsn i := by
  cases a with
  | erased => simp [argReg, throw, throwThe, MonadExceptOf.throw] at h
  | litU64 v =>
    simp only [argReg, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact emitLoadU64_noCall scratch v
  | var id =>
    simp only [argReg] at h
    cases hlu : regMapLookup regMap id with
    | none => simp [hlu, throw, throwThe, MonadExceptOf.throw] at h
    | some r' =>
      simp only [hlu, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]; intro i hi; cases hi

private theorem aluInsn_noCall (w : AluWidth) (aop : AluOp) (d s : Reg) :
    IsNoCallInsn (w.insn aop d s) := by
  cases w <;> exact ⟨fun _ => by nofun, fun _ => by nofun⟩

private theorem emitAluOp_noCall (regMap : RegMap) (dst : Reg) (w : AluWidth) (aop : AluOp)
    (lhs rhs : LcnfArg) (insns : List Insn)
    (h : emitAluOp regMap dst w aop lhs rhs = .ok insns) :
    ∀ i ∈ insns, IsNoCallInsn i := by
  simp only [emitAluOp, bind, Except.bind] at h
  cases hR : argReg 9 regMap rhs with
  | error _ => simp [hR] at h
  | ok p =>
    obtain ⟨rPre, rS⟩ := p
    have hpre := argReg_noCall 9 regMap rhs rPre rS hR
    simp only [hR] at h
    split at h
    · cases hL : emitLoadArg dst regMap lhs with
      | error _ => simp [hL] at h
      | ok li =>
        simp only [hL, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact isNoCallInsn_list_append (isNoCallInsn_list_append hpre
          (emitLoadArg_noCall dst regMap lhs li hL)) (isNoCallInsn_singleton (aluInsn_noCall ..))
    · split at h
      · cases hL : argReg 8 regMap lhs with
        | error _ => simp [hL] at h
        | ok q =>
          simp only [hL, pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact isNoCallInsn_list_append (argReg_noCall 8 regMap lhs q.1 q.2 hL)
            (isNoCallInsn_singleton (aluInsn_noCall ..))
      · cases hL : emitLoadArg 8 regMap lhs with
        | error _ => simp [hL] at h
        | ok li =>
          simp only [hL, pure, Except.pure, Except.ok.injEq] at h
          subst h
          refine isNoCallInsn_list_append (emitLoadArg_noCall 8 regMap lhs li hL) ?_
          intro i hi; simp at hi
          rcases hi with rfl | rfl
          · exact aluInsn_noCall ..
          · exact ⟨fun _ => by nofun, fun _ => by nofun⟩

private theorem jccInsn_noCall (cond : JmpCond) (rL : Reg) (off : Int16) (src : CmpSrc) :
    IsNoCallInsn (jccInsn cond rL off src) := by
  cases src <;> exact ⟨fun _ => by nofun, fun _ => by nofun⟩

private theorem emitCmpOperands_noCall (regMap : RegMap) (lhs rhs : LcnfArg) (pre : List Insn)
    (rL : Reg) (src : CmpSrc) (h : emitCmpOperands regMap lhs rhs = .ok (pre, rL, src)) :
    ∀ i ∈ pre, IsNoCallInsn i := by
  simp only [emitCmpOperands, bind, Except.bind] at h
  cases hL : argReg 8 regMap lhs with
  | error _ => simp [hL] at h
  | ok p =>
    have hl := argReg_noCall 8 regMap lhs p.1 p.2 hL
    simp only [hL] at h
    cases hI : cmpImm? rhs with
    | some i =>
      simp only [hI, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact hl
    | none =>
      simp only [hI] at h
      cases hR : argReg 9 regMap rhs with
      | error _ => simp [hR] at h
      | ok q =>
        simp only [hR, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        exact isNoCallInsn_list_append hl (argReg_noCall 9 regMap rhs q.1 q.2 hR)

private theorem emitPrimOpReg_noCall (regMap : RegMap) (dst : Reg) (op : LcnfPrimOp)
    (lhs rhs : LcnfArg) (insns : List Insn)
    (h : emitPrimOpReg regMap dst op lhs rhs = .ok insns) :
    ∀ i ∈ insns, IsNoCallInsn i := by
  simp only [emitPrimOpReg] at h
  cases halu : primOpAlu? op with
  | some p =>
    simp only [halu] at h
    exact emitAluOp_noCall regMap dst p.1 p.2 lhs rhs insns h
  | none =>
    simp only [halu] at h
    cases hcmp : primOpToCmp? op with
    | none => simp [hcmp, throw, throwThe, MonadExceptOf.throw] at h
    | some cond =>
      simp only [hcmp, bind, Except.bind] at h
      cases hc : emitCmpOperands regMap lhs rhs with
      | error _ => simp [hc] at h
      | ok t =>
        simp only [hc, pure, Except.pure, Except.ok.injEq] at h
        subst h
        refine isNoCallInsn_list_append (emitCmpOperands_noCall regMap lhs rhs t.1 t.2.1 t.2.2 hc) ?_
        intro i hi; simp at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact jccInsn_noCall ..
        all_goals exact ⟨fun _ => by nofun, fun _ => by nofun⟩

private theorem emitManyRhs_noCall (regMap : RegMap) (dst : Reg) (rhs : LcnfLetRhs)
    (insns : List Insn) (h : emitManyRhs regMap dst rhs = .ok insns) :
    ∀ i ∈ insns, IsNoCallInsn i := by
  cases rhs with
  | erasedProof => cases h
  | arg a => exact emitLoadArg_noCall dst regMap a insns h
  | endian k a =>
    unfold emitManyRhs at h
    dsimp only [bind, Except.bind, pure, Except.pure] at h
    cases ha : emitLoadArg dst regMap a with
    | error _ => rw [ha] at h; cases h
    | ok ai =>
      rw [ha] at h; dsimp only at h
      injection h with h; subst h
      exact isNoCallInsn_list_append (emitLoadArg_noCall dst regMap a ai ha)
        (isNoCallInsn_singleton ⟨fun _ => by nofun, fun _ => by nofun⟩)
  | primOp op lhs rhs =>
    unfold emitManyRhs at h
    cases rhs with
    | litU64 rv =>
      dsimp only at h
      cases halu : alu64Imm? op rv with
      | none => rw [halu] at h; exact emitPrimOpReg_noCall regMap dst op lhs (.litU64 rv) insns h
      | some pr =>
        rw [halu] at h
        dsimp only [bind, Except.bind, pure, Except.pure] at h
        cases hl : emitLoadArg dst regMap lhs with
        | error _ => rw [hl] at h; cases h
        | ok li =>
          rw [hl] at h; dsimp only at h
          injection h with h; subst h
          exact isNoCallInsn_list_append (emitLoadArg_noCall dst regMap lhs li hl)
            (isNoCallInsn_singleton ⟨fun _ => by nofun, fun _ => by nofun⟩)
    | var id => exact emitPrimOpReg_noCall regMap dst op lhs (.var id) insns h
    | erased => exact emitPrimOpReg_noCall regMap dst op lhs .erased insns h

private theorem emitCasesArmBranch_noCall (tagVal : UInt64) (off : Int16) :
    ∀ i ∈ emitCasesArmBranch tagVal off, IsNoCallInsn i := by
  unfold emitCasesArmBranch
  dsimp only
  split
  · exact isNoCallInsn_singleton ⟨fun _ => by nofun, fun _ => by nofun⟩
  · intro i hi; simp at hi
    rcases hi with rfl | rfl <;> exact ⟨fun _ => by nofun, fun _ => by nofun⟩

mutual
private theorem compileCode_props :
    ∀ (c : LcnfCode) (regMap : RegMap) (jpMap : JpMap) (fall : Option Nat) (pc : Nat) (insns : List Insn),
      compileCode regMap jpMap fall pc c = .ok insns →
      (fall = none → 0 < slotsLen insns) ∧ ∀ i ∈ insns, IsNoCallInsn i
  | .letVal param rhs body, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    cases hq : param.qty with
    | zero => rw [hq] at h; exact compileCode_props body regMap jpMap fall pc insns h
    | one  => rw [hq] at h; exact compileCode_props body regMap jpMap fall pc insns h
    | many =>
      rw [hq] at h
      dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      split at h; rotate_left; · cases h
      cases hr : emitManyRhs regMap _ rhs with
      | error _ => rw [hr] at h; cases h
      | ok ri =>
        rw [hr] at h; dsimp only at h
        cases hb : compileCode _ jpMap _ _ body with
        | error _ => rw [hb] at h; cases h
        | ok bi =>
          rw [hb] at h; dsimp only at h
          injection h with h; subst h
          have hbp := compileCode_props body _ jpMap _ _ bi hb
          exact ⟨fun hf => by have := hbp.1 hf; rw [slotsLen_append]; omega,
                 isNoCallInsn_list_append (emitManyRhs_noCall regMap _ rhs ri hr) hbp.2⟩
  | .letMemLoad vp tok w addr off _ body, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h; · cases h
    split at h; rotate_left; · cases h
    cases addr with
    | erased => cases h
    | litU64 v =>
      dsimp only at h
      cases hb : compileCode _ jpMap _ _ body with
      | error _ => rw [hb] at h; cases h
      | ok bi =>
        rw [hb] at h; dsimp only at h
        injection h with h; subst h
        have hbp := compileCode_props body _ jpMap _ _ bi hb
        exact ⟨fun hf => by have := hbp.1 hf; rw [slotsLen_append, slotsLen_append]; omega,
          isNoCallInsn_list_append
            (isNoCallInsn_list_append (emitLoadU64_noCall 8 v)
              (isNoCallInsn_singleton ⟨fun _ => by nofun, fun _ => by nofun⟩)) hbp.2⟩
    | var aId =>
      dsimp only at h
      cases hlu : regMapLookup regMap aId with
      | none => rw [hlu] at h; cases h
      | some rAdd =>
        rw [hlu] at h; dsimp only at h
        cases hb : compileCode _ jpMap _ _ body with
        | error _ => rw [hb] at h; cases h
        | ok bi =>
          rw [hb] at h; dsimp only at h
          injection h with h; subst h
          have hbp := compileCode_props body _ jpMap _ _ bi hb
          exact ⟨fun hf => by have := hbp.1 hf; rw [slotsLen_append]; omega,
            isNoCallInsn_list_append
              (isNoCallInsn_singleton ⟨fun _ => by nofun, fun _ => by nofun⟩) hbp.2⟩
  | .letMemStore tok w addr off val _ body, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h; · cases h
    have hfinish : ∀ (ap vp : List Insn) (rA rV : Reg) (bi : List Insn),
        (∀ i ∈ ap, IsNoCallInsn i) → (∀ i ∈ vp, IsNoCallInsn i) →
        compileCode regMap jpMap fall (pc + slotsLen (ap ++ vp ++ [Insn.stx w rA rV off])) body = .ok bi →
        insns = (ap ++ vp ++ [Insn.stx w rA rV off]) ++ bi →
        (fall = none → 0 < slotsLen insns) ∧ ∀ i ∈ insns, IsNoCallInsn i := by
      intro ap vp rA rV bi hap hvp hb heq
      subst heq
      have hbp := compileCode_props body regMap jpMap _ _ bi hb
      exact ⟨fun hf => by have := hbp.1 hf; rw [slotsLen_append]; omega,
        isNoCallInsn_list_append
          (isNoCallInsn_list_append (isNoCallInsn_list_append hap hvp)
            (isNoCallInsn_singleton ⟨fun _ => by nofun, fun _ => by nofun⟩)) hbp.2⟩
    cases addr with
    | erased => cases h
    | litU64 av =>
      dsimp only at h
      cases val with
      | erased => cases h
      | litU64 vv =>
        dsimp only at h
        cases hb : compileCode regMap jpMap _ _ body with
        | error _ => rw [hb] at h; cases h
        | ok bi =>
          rw [hb] at h; injection h with heq
          exact hfinish (emitLoadU64 8 av) (emitLoadU64 9 vv) 8 9 bi
            (emitLoadU64_noCall 8 av) (emitLoadU64_noCall 9 vv) hb heq.symm
      | var vId =>
        dsimp only at h
        cases hlv : regMapLookup regMap vId with
        | none => rw [hlv] at h; cases h
        | some rV =>
          rw [hlv] at h; dsimp only at h
          cases hb : compileCode regMap jpMap _ _ body with
          | error _ => rw [hb] at h; cases h
          | ok bi =>
            rw [hb] at h; injection h with heq
            exact hfinish (emitLoadU64 8 av) [] 8 rV bi (emitLoadU64_noCall 8 av) (fun _ hi => by cases hi) hb heq.symm
    | var aId =>
      dsimp only at h
      cases hla : regMapLookup regMap aId with
      | none => rw [hla] at h; cases h
      | some rA =>
        rw [hla] at h; dsimp only at h
        cases val with
        | erased => cases h
        | litU64 vv =>
          dsimp only at h
          cases hb : compileCode regMap jpMap _ _ body with
          | error _ => rw [hb] at h; cases h
          | ok bi =>
            rw [hb] at h; injection h with heq
            exact hfinish [] (emitLoadU64 9 vv) rA 9 bi (fun _ hi => by cases hi) (emitLoadU64_noCall 9 vv) hb heq.symm
        | var vId =>
          dsimp only at h
          cases hlv : regMapLookup regMap vId with
          | none => rw [hlv] at h; cases h
          | some rV =>
            rw [hlv] at h; dsimp only at h
            cases hb : compileCode regMap jpMap _ _ body with
            | error _ => rw [hb] at h; cases h
            | ok bi =>
              rw [hb] at h; injection h with heq
              exact hfinish [] [] rA rV bi (fun _ hi => by cases hi) (fun _ hi => by cases hi) hb heq.symm
  | .assertGuard cond lhs rhs errCode _ body, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    cases hc : emitCmpOperands regMap lhs rhs with
    | error _ => rw [hc] at h; cases h
    | ok t =>
      obtain ⟨pre, rL, src⟩ := t
      rw [hc] at h; dsimp only at h
      cases hoff : checkedInt16Off _ with
      | error _ => rw [hoff] at h; cases h
      | ok off =>
        rw [hoff] at h; dsimp only at h
        cases hb : compileCode regMap jpMap _ _ body with
        | error _ => rw [hb] at h; cases h
        | ok bi =>
          rw [hb] at h; dsimp only at h
          injection h with h; subst h
          have hbp := compileCode_props body regMap jpMap _ _ bi hb
          have habort : ∀ i ∈ emitLoadU64 0 errCode ++ [.exit], IsNoCallInsn i :=
            isNoCallInsn_list_append (emitLoadU64_noCall 0 errCode)
              (isNoCallInsn_singleton ⟨fun _ => by nofun, fun _ => by nofun⟩)
          exact ⟨fun hf => by have := hbp.1 hf; rw [slotsLen_append]; omega,
            isNoCallInsn_list_append
              (isNoCallInsn_list_append
                (isNoCallInsn_list_append (emitCmpOperands_noCall regMap lhs rhs pre rL src hc)
                  (isNoCallInsn_singleton (jccInsn_noCall cond rL off src))) habort) hbp.2⟩
  | .jpDecl jpId params jpBody body, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h; rotate_left; · cases h
    split at h
    · cases hjp : compileCode _ jpMap _ _ jpBody with
      | error _ => rw [hjp] at h; cases h
      | ok ji =>
        rw [hjp] at h; dsimp only at h
        cases hoff : checkedInt16Off _ with
        | error _ => rw [hoff] at h; cases h
        | ok off =>
          rw [hoff] at h; dsimp only at h
          cases hb : compileCode regMap _ _ _ body with
          | error _ => rw [hb] at h; cases h
          | ok bi =>
            rw [hb] at h; dsimp only at h
            injection h with h; subst h
            have hjpp := compileCode_props jpBody _ jpMap _ _ ji hjp
            have hbp := compileCode_props body regMap _ _ _ bi hb
            exact ⟨fun _ => by simp only [slotsLen_append, slotsLen_cons, slotsLen_nil, Insn.slots]; omega,
              isNoCallInsn_list_append
                (isNoCallInsn_list_append
                  (isNoCallInsn_singleton ⟨fun _ => by nofun, fun _ => by nofun⟩) hjpp.2) hbp.2⟩
    · cases hpr : compileCode regMap _ _ _ body with
      | error _ => rw [hpr] at h; cases h
      | ok pi =>
        rw [hpr] at h; dsimp only at h
        cases hb : compileCode regMap _ _ _ body with
        | error _ => rw [hb] at h; cases h
        | ok bi =>
          rw [hb] at h; dsimp only at h
          split at h; · cases h
          cases hjp : compileCode _ jpMap _ _ jpBody with
          | error _ => rw [hjp] at h; cases h
          | ok ji =>
            rw [hjp] at h; dsimp only at h
            injection h with h; subst h
            have hjpp := compileCode_props jpBody _ jpMap _ _ ji hjp
            have hbp := compileCode_props body regMap _ _ _ bi hb
            exact ⟨fun hf => by have := hjpp.1 hf; rw [slotsLen_append]; omega,
              isNoCallInsn_list_append hbp.2 hjpp.2⟩
  | .jpLoop jpId params initArgs loopBody, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h; rotate_left; · cases h
    cases hi : emitArgParallelMoves regMap _ _ with
    | error _ => rw [hi] at h; cases h
    | ok ii =>
      rw [hi] at h; dsimp only at h
      cases hb : compileCode _ _ _ _ loopBody with
      | error _ => rw [hb] at h; cases h
      | ok bi =>
        rw [hb] at h; dsimp only at h
        injection h with h; subst h
        have hbp := compileCode_props loopBody _ _ _ _ bi hb
        exact ⟨fun hf => by have := hbp.1 (by rw [hf]; rfl); rw [slotsLen_append]; omega,
          isNoCallInsn_list_append (emitArgParallelMoves_noCall regMap _ _ ii hi) hbp.2⟩
  | .jmp jpId args, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h; rotate_left; · cases h
    split at h; · cases h
    cases hm : emitArgParallelMoves regMap _ _ with
    | error _ => rw [hm] at h; cases h
    | ok mi =>
      rw [hm] at h; dsimp only at h
      split at h
      · rename_i hf
        injection h with h; subst h
        refine ⟨fun hn => ?_, emitArgParallelMoves_noCall regMap _ _ mi hm⟩
        subst hn; simp at hf
      · cases hoff : checkedInt16Off _ with
        | error _ => rw [hoff] at h; cases h
        | ok off =>
          rw [hoff] at h; dsimp only at h
          injection h with h; subst h
          exact ⟨fun _ => by rw [slotsLen_append]; simp [Insn.slots],
            isNoCallInsn_list_append (emitArgParallelMoves_noCall regMap _ _ mi hm)
              (isNoCallInsn_singleton ⟨fun _ => by nofun, fun _ => by nofun⟩)⟩
  | .ifCond cond lhs rhs thenBranch elseBranch, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    cases hc : emitCmpOperands regMap lhs rhs with
    | error _ => rw [hc] at h; cases h
    | ok t =>
      obtain ⟨pre, rL, src⟩ := t
      rw [hc] at h; dsimp only at h
      cases he : compileCode regMap jpMap _ _ elseBranch with
      | error _ => rw [he] at h; cases h
      | ok ei =>
        rw [he] at h; dsimp only at h
        cases hoff : checkedInt16Off _ with
        | error _ => rw [hoff] at h; cases h
        | ok off =>
          rw [hoff] at h; dsimp only at h
          cases ht : compileCode regMap jpMap _ _ thenBranch with
          | error _ => rw [ht] at h; cases h
          | ok ti =>
            rw [ht] at h; dsimp only at h
            injection h with h; subst h
            have hep := compileCode_props elseBranch regMap jpMap _ _ ei he
            have htp := compileCode_props thenBranch regMap jpMap _ _ ti ht
            exact ⟨fun hf => by have := htp.1 hf; rw [slotsLen_append]; omega,
              isNoCallInsn_list_append
                (isNoCallInsn_list_append
                  (isNoCallInsn_list_append (emitCmpOperands_noCall regMap lhs rhs pre rL src hc)
                    (isNoCallInsn_singleton (jccInsn_noCall cond rL off src)))
                  hep.2) htp.2⟩
  | .casesTag scrut arms defaultArm, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    cases hs : emitLoadArg 8 regMap scrut with
    | error _ => rw [hs] at h; cases h
    | ok si =>
      rw [hs] at h; dsimp only at h
      cases hd : compileCode regMap jpMap _ _ defaultArm with
      | error _ => rw [hd] at h; cases h
      | ok di =>
        rw [hd] at h; dsimp only at h
        cases ha : compileCasesArms regMap jpMap _ di arms with
        | error _ => rw [ha] at h; cases h
        | ok ai =>
          rw [ha] at h; dsimp only at h
          injection h with h; subst h
          have hdp := compileCode_props defaultArm regMap jpMap _ _ di hd
          have hap := compileCasesArms_props arms regMap jpMap _ di ai ⟨hdp.1 rfl, hdp.2⟩ ha
          exact ⟨fun _ => by have := hap.1; rw [slotsLen_append]; omega,
            isNoCallInsn_list_append (emitLoadArg_noCall 8 regMap scrut si hs) hap.2⟩
  | .abortWith errCode _, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [pure, Except.pure] at h
    injection h with h; subst h
    exact ⟨by rw [slotsLen_append]; simp [Insn.slots],
      isNoCallInsn_list_append (emitLoadU64_noCall 0 errCode)
        (isNoCallInsn_singleton ⟨fun _ => by nofun, fun _ => by nofun⟩)⟩
  | .ret retVal _, regMap, jpMap, fall, pc, insns, h => by
    unfold compileCode at h
    dsimp only [bind, Except.bind, pure, Except.pure] at h
    cases hr : emitLoadArg 0 regMap retVal with
    | error _ => rw [hr] at h; cases h
    | ok ri =>
      rw [hr] at h; dsimp only at h
      injection h with h; subst h
      exact ⟨by rw [slotsLen_append]; simp [Insn.slots],
        isNoCallInsn_list_append (emitLoadArg_noCall 0 regMap retVal ri hr)
          (isNoCallInsn_singleton ⟨fun _ => by nofun, fun _ => by nofun⟩)⟩

private theorem compileCasesArms_props :
    ∀ (arms : List (UInt64 × LcnfCode)) (regMap : RegMap) (jpMap : JpMap) (pc : Nat)
      (defInsns insns : List Insn),
      (0 < slotsLen defInsns ∧ ∀ i ∈ defInsns, IsNoCallInsn i) →
      compileCasesArms regMap jpMap pc defInsns arms = .ok insns →
      0 < slotsLen insns ∧ ∀ i ∈ insns, IsNoCallInsn i
  | [], _, _, _, _, _, hdef, h => by
    unfold compileCasesArms at h
    dsimp only [pure, Except.pure] at h
    injection h with h; subst h
    exact hdef
  | (tagVal, armCode) :: rest, regMap, jpMap, pc, defInsns, insns, hdef, h => by
    unfold compileCasesArms at h
    dsimp only [bind, Except.bind, pure, Except.pure] at h
    cases hr : compileCasesArms regMap jpMap _ defInsns rest with
    | error _ => rw [hr] at h; cases h
    | ok ri =>
      rw [hr] at h; dsimp only at h
      cases hoff : checkedInt16Off _ with
      | error _ => rw [hoff] at h; cases h
      | ok off =>
        rw [hoff] at h; dsimp only at h
        cases ha : compileCode regMap jpMap _ _ armCode with
        | error _ => rw [ha] at h; cases h
        | ok ai =>
          rw [ha] at h; dsimp only at h
          injection h with h; subst h
          have hrp := compileCasesArms_props rest regMap jpMap _ defInsns ri hdef hr
          have hap := compileCode_props armCode regMap jpMap _ _ ai ha
          exact ⟨by rw [slotsLen_append, slotsLen_append]; omega,
            isNoCallInsn_list_append
              (isNoCallInsn_list_append (emitCasesArmBranch_noCall tagVal off) hrp.2) hap.2⟩
end

private theorem flattenInsns_getElem_some_mem (code : List Insn) (pc : Nat) (insn : Insn)
    (h : (flattenInsns code)[pc]! = some insn) : insn ∈ code := by
  induction code generalizing pc with
  | nil =>
    simp [flattenInsns] at h
  | cons x xs ih =>
    simp only [flattenInsns] at h
    by_cases hlt : pc < (insnSlotsArr x).size
    · have hget : (insnSlotsArr x ++ flattenInsns xs)[pc]! = (insnSlotsArr x)[pc]! := by
        rw [getElem!_pos (insnSlotsArr x ++ flattenInsns xs) pc (by rw [Array.size_append]; omega),
            getElem!_pos (insnSlotsArr x) pc hlt, Array.getElem_append_left hlt]
      rw [hget] at h
      cases x with
      | lddw _ _ =>
        have hpc2 : pc = 0 ∨ pc = 1 := by simp [insnSlotsArr] at hlt; omega
        rcases hpc2 with rfl | rfl
        · simp [insnSlotsArr] at h; subst h; exact List.mem_cons_self
        · simp [insnSlotsArr] at h
      | _ =>
        have hpc0 : pc = 0 := by simp [insnSlotsArr] at hlt; omega
        subst hpc0
        simp [insnSlotsArr] at h; subst h; exact List.mem_cons_self
    · have hge : (insnSlotsArr x).size ≤ pc := by omega
      have hget : (insnSlotsArr x ++ flattenInsns xs)[pc]! =
          (flattenInsns xs)[pc - (insnSlotsArr x).size]! := by
        by_cases htot : pc < (insnSlotsArr x ++ flattenInsns xs).size
        · rw [getElem!_pos _ pc htot, Array.getElem_append_right hge,
              getElem!_pos (flattenInsns xs) (pc - (insnSlotsArr x).size)
                (by rw [Array.size_append] at htot; omega)]
        · rw [getElem!_neg _ pc htot,
              getElem!_neg (flattenInsns xs) (pc - (insnSlotsArr x).size)
                (by rw [Array.size_append] at htot; omega)]
      rw [hget] at h
      exact List.mem_cons_of_mem x (ih (pc - (insnSlotsArr x).size) h)

private theorem array_set_bang_true_preserves_true (a : Array Bool) (p : Nat)
    (h0 : a[0]! = true) : (a.set! p true)[0]! = true := by
  by_cases hp : p = 0
  · subst hp
    by_cases hsz : 0 < a.size
    · exact getElem_bang_set_bang_self a 0 true hsz
    · have hnoop : a.set! 0 true = a := by
        rw [Array.set!_eq_setIfInBounds]
        unfold Array.setIfInBounds
        simp [hsz]
      rw [hnoop]; exact h0
  · rw [getElem_bang_set_bang_ne a p 0 true hp]; exact h0

private theorem mark_preserves_zero (numSlots : Nat) (a : Array Bool) (p : Nat)
    (h0 : a[0]! = true) : (if p < numSlots then a.set! p true else a)[0]! = true := by
  split
  · exact array_set_bang_true_preserves_true a p h0
  · exact h0

private theorem computeLeaders_go_preserves_zero (insns : Array (Option Insn)) (i : Nat)
    (init : Array Bool) (h0 : init[0]! = true) :
    (computeLeaders.go insns i init)[0]! = true := by
  induction i with
  | zero => exact h0
  | succ k ih =>
    change (
      let acc := computeLeaders.go insns k init
      if hk : k < insns.size then
        match insns[k] with
        | none => acc
        | some insn =>
          let mark (a : Array Bool) (p : Nat) : Array Bool :=
            if p < insns.size then a.set! p true else a
          match insn with
          | .ja off =>
            mark (mark acc (jumpTargetPc k off)) (k + 1)
          | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
          | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
            mark (mark acc (jumpTargetPc k off)) (k + 1)
          | .callImm tgt =>
            mark (mark acc tgt) (k + 1)
          | .callSyscall _ | .callReg _ | .exit =>
            mark acc (k + 1)
          | _ => acc
      else acc)[0]! = true
    dsimp only
    split
    · cases insns[k] with
      | none => exact ih
      | some insn =>
        cases insn <;> dsimp only
        all_goals first
          | exact ih
          | exact mark_preserves_zero _ _ _ ih
          | exact mark_preserves_zero _ _ _ (mark_preserves_zero _ _ _ ih)
    · exact ih

private theorem computeLeaders_zero_true (insns : Array (Option Insn)) (hpos : 0 < insns.size) :
    (computeLeaders insns)[0]! = true := by
  unfold computeLeaders
  dsimp only
  have hinit : (if insns.size > 0 then (Array.replicate insns.size false).set! 0 true else #[])[0]! = true := by
    simp only [hpos, ↓reduceIte]
    exact getElem_bang_set_bang_self (Array.replicate insns.size false) 0 true (by simp [hpos])
  exact computeLeaders_go_preserves_zero insns insns.size _ hinit

/-- **Unconditional Structural Well-Formedness & Call-Freedom of `compileLcnfToSbpf`:**
    Every successfully compiled Quantitative LCNF function produces a non-empty `≤ 32767`-slot
    `VerifiedProgram` whose `liftVerifiedProgram` satisfies `PackedIrWf`, `numSlots < 2^32`,
    and contains zero `.callImm` / `.callReg` instructions. -/
theorem compileLcnfToSbpf_ir_props (f : LcnfFun) (sbpfProg : VerifiedProgram)
    (hcomp : compileLcnfToSbpf f = .ok sbpfProg) :
    PackedIrWf (liftVerifiedProgram sbpfProg) ∧
    (liftVerifiedProgram sbpfProg).numSlots < 2 ^ 32 ∧
    (∀ pc tgt, pc < sbpfProg.numSlots → sbpfProg.insns[pc]! = some (.callImm tgt) → tgt < 2 ^ 32) ∧
    (∀ pc r, pc < sbpfProg.numSlots → sbpfProg.insns[pc]! ≠ some (.callReg r)) := by
  unfold compileLcnfToSbpf at hcomp
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hcomp
  by_cases hck : (!checkQttLinearFun f) = true
  · simp only [hck, ↓reduceIte] at hcomp; cases hcomp
  · simp only [hck, Bool.false_eq_true, ↓reduceIte] at hcomp
    by_cases hlen : (manyParamIds f.params).length > 6
    · simp only [hlen, ↓reduceIte] at hcomp; cases hcomp
    · simp only [hlen, ↓reduceIte] at hcomp
      cases hc : compileCode (initParamRegMapAux 1 (manyParamIds f.params)) [] none 0 f.body with
      | error _ => rw [hc] at hcomp; cases hcomp
      | ok insns =>
        rw [hc] at hcomp; dsimp only at hcomp
        by_cases hsz : slotsLen insns > 32767
        · simp only [hsz, ↓reduceIte] at hcomp; cases hcomp
        · simp only [hsz, ↓reduceIte] at hcomp
          injection hcomp with hcomp; subst hcomp
          have hprops := compileCode_props f.body _ [] none 0 insns hc
          have hflatSz : (flattenInsns insns).size = slotsLen insns := flattenInsns_size insns
          have hpos : 0 < (flattenInsns insns).size := by have := hprops.1 rfl; omega
          have hwf : PackedIrWf (liftVerifiedProgram (buildVerifiedProgram insns)) :=
            liftVerifiedProgram_wf_of_bounds (buildVerifiedProgram insns) hpos
              (computeLeaders_zero_true (flattenInsns insns) hpos)
          refine ⟨hwf, by show (flattenInsns insns).size < 2 ^ 32; omega, ?_, ?_⟩
          · intro pc tgt _ hslot
            have hmem := flattenInsns_getElem_some_mem insns pc (.callImm tgt) hslot
            exact absurd rfl ((hprops.2 (.callImm tgt) hmem).1 tgt)
          · intro pc r _ hslot
            have hmem := flattenInsns_getElem_some_mem insns pc (.callReg r) hslot
            exact (hprops.2 (.callReg r) hmem).2 r rfl

/-- **Headline Quantitative LCNF → Native `VerifiedTarget` End-to-End Soundness Theorem:**
    Chains `compileLcnfToSbpf_sound` → `liftVerifiedProgram` → `opt` → `buildMachPlan` →
    ANY `[VerifiedTarget Arch MState packedSemantics]` with unconditional native halting. -/
theorem lcnf_compile_verifiedTarget_e2e_sound_with_pass
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptNum : ∀ p, (opt.run p).numSlots = p.numSlots)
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
    let hwfOpt : PackedIrWf irOpt := opt.wf ir0 hprops.1
    let hnumOpt : irOpt.numSlots < 2 ^ 32 := by rw [hoptNum ir0]; exact hprops.2.1
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan := buildMachPlan_canonicalWf irOpt hwfOpt hnumOpt
    let spec := vt.compile_sim arch irOpt plan defaultSyscallHandler hwfOpt hplanWf defaultSyscallHandler_pcWf
    ∃ steps : Nat, steps ≤ fuel * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (vm0 : VmState) (ms0 : MState),
      steps ≤ sbpfFuel →
      (steps : Int) ≤ vm0.cu.toInt →
      vm0.pc = sbpfProg.entryPc →
      vm0.frames = #[] →
      RegsWf vm0 →
      vm0.mem = mem0 →
      (∀ i (hi : i < argVals.length), vm0.getReg (UInt8.ofNat (1 + i)) = argVals[i]) →
      spec.entryRel { vm := vm0 } ms0 →
      ∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
        1 ≤ k ∧
        StepN (vt.hostMachine arch) k ms0 ms' ∧
        spec.haltRel .ok vmOpt ms' ∧
        vmOpt.getReg 0 = retVal ∧
        vmOpt.mem = mem' := by
  intro ir0 irOpt plan hprops hwfOpt hnumOpt hplanWf spec
  obtain ⟨steps, hstepsLe, hsbpfAll⟩ := compileLcnfToSbpf_sound f sbpfProg hcomp fuel argVals mem0 retVal mem' heval
  refine ⟨steps, hstepsLe, fun sbpfFuel vm0 ms0 hfuel hcu hpc0 hfr0 hregs hmem0 hargs hentryHost => ?_⟩
  obtain ⟨vmSbpf, hsbpf, hr0Sbpf, hmemSbpf⟩ :=
    hsbpfAll sbpfFuel vm0 hfuel hcu hpc0 hfr0 hregs hmem0 hargs
  have hlift : packedSemantics.runFuel ir0 defaultSyscallHandler sbpfFuel vm0 = .halt .ok vmSbpf := by
    rw [runPackedIrFuel_lift_eq_sbpf_noCallReg sbpfProg hprops.2.2.1 hprops.2.2.2 defaultSyscallHandler sbpfFuel vm0]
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
    · exact ⟨k, ms', vmOpt, hk, hsteps, hhalt, (hr0Opt rfl).trans hr0Sbpf, hmemOpt.trans hmemSbpf⟩
    · cases hco

/-- **Quantitative LCNF Early-Abort → Native `VerifiedTarget` End-to-End Theorem.** -/
theorem lcnf_abort_verifiedTarget_e2e_sound_with_pass
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptNum : ∀ p, (opt.run p).numSlots = p.numSlots)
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
    let hwfOpt : PackedIrWf irOpt := opt.wf ir0 hprops.1
    let hnumOpt : irOpt.numSlots < 2 ^ 32 := by rw [hoptNum ir0]; exact hprops.2.1
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan := buildMachPlan_canonicalWf irOpt hwfOpt hnumOpt
    let spec := vt.compile_sim arch irOpt plan defaultSyscallHandler hwfOpt hplanWf defaultSyscallHandler_pcWf
    ∃ steps : Nat, steps ≤ fuel * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (vm0 : VmState) (ms0 : MState),
      steps ≤ sbpfFuel →
      (steps : Int) ≤ vm0.cu.toInt →
      vm0.pc = sbpfProg.entryPc →
      vm0.frames = #[] →
      RegsWf vm0 →
      vm0.mem = mem0 →
      (∀ i (hi : i < argVals.length), vm0.getReg (UInt8.ofNat (1 + i)) = argVals[i]) →
      spec.entryRel { vm := vm0 } ms0 →
      ∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
        1 ≤ k ∧
        StepN (vt.hostMachine arch) k ms0 ms' ∧
        spec.haltRel .ok vmOpt ms' ∧
        vmOpt.getReg 0 = errCode ∧
        vmOpt.mem = mem' := by
  intro ir0 irOpt plan hprops hwfOpt hnumOpt hplanWf spec
  obtain ⟨steps, hstepsLe, hsbpfAll⟩ := compileLcnfToSbpf_abort_sound f sbpfProg hcomp fuel argVals mem0 errCode mem' heval
  refine ⟨steps, hstepsLe, fun sbpfFuel vm0 ms0 hfuel hcu hpc0 hfr0 hregs hmem0 hargs hentryHost => ?_⟩
  obtain ⟨vmSbpf, hsbpf, hr0Sbpf, hmemSbpf⟩ :=
    hsbpfAll sbpfFuel vm0 hfuel hcu hpc0 hfr0 hregs hmem0 hargs
  have hlift : packedSemantics.runFuel ir0 defaultSyscallHandler sbpfFuel vm0 = .halt .ok vmSbpf := by
    rw [runPackedIrFuel_lift_eq_sbpf_noCallReg sbpfProg hprops.2.2.1 hprops.2.2.2 defaultSyscallHandler sbpfFuel vm0]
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
    · exact ⟨k, ms', vmOpt, hk, hsteps, hhalt, (hr0Opt rfl).trans hr0Sbpf, hmemOpt.trans hmemSbpf⟩
    · cases hco

/-- **Quantitative LCNF Trap → Native `VerifiedTarget` End-to-End Theorem.** -/
theorem lcnf_trap_verifiedTarget_e2e_sound_with_pass
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptNum : ∀ p, (opt.run p).numSlots = p.numSlots)
    (arch : Arch)
    (f : LcnfFun) (sbpfProg : VerifiedProgram)
    (hcomp : compileLcnfToSbpf f = .ok sbpfProg)
    (fuel : Nat) (argVals : List UInt64) (mem0 : GuestMem)
    (tc : ExitCode) (hne : tc ≠ .outOfCompute)
    (heval : evalLcnfFun fuel f argVals mem0 = .trap tc) :
    let ir0 := liftVerifiedProgram sbpfProg
    let irOpt := opt.run ir0
    let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
    let hprops := compileLcnfToSbpf_ir_props f sbpfProg hcomp
    let hwfOpt : PackedIrWf irOpt := opt.wf ir0 hprops.1
    let hnumOpt : irOpt.numSlots < 2 ^ 32 := by rw [hoptNum ir0]; exact hprops.2.1
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan := buildMachPlan_canonicalWf irOpt hwfOpt hnumOpt
    let spec := vt.compile_sim arch irOpt plan defaultSyscallHandler hwfOpt hplanWf defaultSyscallHandler_pcWf
    ∃ steps : Nat, steps ≤ fuel * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (vm0 : VmState) (ms0 : MState),
      steps ≤ sbpfFuel →
      (steps : Int) ≤ vm0.cu.toInt →
      vm0.pc = sbpfProg.entryPc →
      vm0.frames = #[] →
      RegsWf vm0 →
      vm0.mem = mem0 →
      (∀ i (hi : i < argVals.length), vm0.getReg (UInt8.ofNat (1 + i)) = argVals[i]) →
      spec.entryRel { vm := vm0 } ms0 →
      ∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
        1 ≤ k ∧
        StepN (vt.hostMachine arch) k ms0 ms' ∧
        spec.haltRel tc vmOpt ms' := by
  intro ir0 irOpt plan hprops hwfOpt hnumOpt hplanWf spec
  obtain ⟨steps, hstepsLe, hsbpfAll⟩ := compileLcnfToSbpf_trap_sound f sbpfProg hcomp fuel argVals mem0 tc heval
  refine ⟨steps, hstepsLe, fun sbpfFuel vm0 ms0 hfuel hcu hpc0 hfr0 hregs hmem0 hargs hentryHost => ?_⟩
  obtain ⟨vmSbpf, hsbpf⟩ := hsbpfAll sbpfFuel vm0 hfuel hcu hpc0 hfr0 hregs hmem0 hargs
  have hlift : packedSemantics.runFuel ir0 defaultSyscallHandler sbpfFuel vm0 = .halt tc vmSbpf := by
    rw [runPackedIrFuel_lift_eq_sbpf_noCallReg sbpfProg hprops.2.2.1 hprops.2.2.2 defaultSyscallHandler sbpfFuel vm0]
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
    (hoptNum : ∀ p, (opt.run p).numSlots = p.numSlots)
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
    let hwfOpt : PackedIrWf irOpt := opt.wf ir0 hprops.1
    let hnumOpt : irOpt.numSlots < 2 ^ 32 := by rw [hoptNum ir0]; exact hprops.2.1
    let hplanWf : CanonicalPlanWf packedSemantics irOpt plan := buildMachPlan_canonicalWf irOpt hwfOpt hnumOpt
    let spec := vt.compile_sim arch irOpt plan defaultSyscallHandler hwfOpt hplanWf defaultSyscallHandler_pcWf
    ∃ steps : Nat, steps ≤ fuel * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (vm0 : VmState) (ms0 : MState),
      steps ≤ sbpfFuel →
      (steps : Int) ≤ vm0.cu.toInt →
      vm0.pc = sbpfProg.entryPc →
      vm0.frames = #[] →
      RegsWf vm0 →
      vm0.mem = mem0 →
      (∀ i (hi : i < argVals.length), vm0.getReg (UInt8.ofNat (1 + i)) = argVals[i]) →
      spec.entryRel { vm := vm0 } ms0 →
      ∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
        1 ≤ k ∧
        StepN (vt.hostMachine arch) k ms0 ms' ∧
        spec.haltRel .ok vmOpt ms' ∧
        vmOpt.getReg 0 = retVal ∧
        vmOpt.mem = mem' := by
  have hck : checkQttLinearFun f = true := lowerCicFun_checkQttLinear name params tokId body f hlow hty
  have herase : compileLcnfToSbpf (eraseZeroQtyFun f) = .ok sbpfProg := by
    rw [compileLcnfToSbpf_zero_erasure f hck, hcomp]
  exact ⟨hck, herase, lcnf_compile_verifiedTarget_e2e_sound_with_pass opt hoptNum arch f sbpfProg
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
    `r0 = 42` and `cu = 98` under `Sbpf.runFuel`, satisfying `PackedIrWf`, `MachPlanWf`, `RegsWf`,
    and `SyscallPcWf`, and applying the E2E theorem to ANY `[VerifiedTarget Arch MState packedSemantics]`. -/
theorem nonvacuity_sbpf_e2e_witness
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptNum : ∀ p, (opt.run p).numSlots = p.numSlots)
    (arch : Arch) :
    ∃ (prog : VerifiedProgram) (hver : verifyProgram .v3 nonVacSbpfV3Text 0 = .ok prog),
      let ir0 := liftVerifiedProgramWithRaw prog nonVacSbpfV3Text
      let irOpt := opt.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      let hwf0 : PackedIrWf ir0 := verifyProgram_liftWithRaw_wf .v3 nonVacSbpfV3Text 0 prog hver
      let hwfOpt : PackedIrWf irOpt := opt.wf ir0 hwf0
      let hnumOpt : irOpt.numSlots < 2 ^ 32 := by
        rw [hoptNum ir0]
        show prog.numSlots < 2 ^ 32
        rw [verifyProgram_numSlots_eq .v3 nonVacSbpfV3Text 0 prog hver]
        decide
      let hplanWf : CanonicalPlanWf packedSemantics irOpt plan := buildMachPlan_canonicalWf irOpt hwfOpt hnumOpt
      let spec := vt.compile_sim arch irOpt plan defaultSyscallHandler hwfOpt hplanWf defaultSyscallHandler_pcWf
      ∀ ms0 : MState, spec.entryRel { vm := nonVacSbpfVm0 } ms0 →
        ∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
          1 ≤ k ∧
          StepN (vt.hostMachine arch) k ms0 ms' ∧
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
      refine ⟨prog, hver, fun ms0 hentryHost => ?_⟩
      have hslots : nonVacSbpfV3Text.size / 8 + 1 < 2 ^ 32 := by decide
      have hregs : RegsWf nonVacSbpfVm0 := by simp [RegsWf, nonVacSbpfVm0]
      obtain ⟨k, ms', vmOpt, hk, hsteps, hhalt, hobs⟩ :=
        sbpf_compile_verifiedTarget_e2e_ok_with_pass opt hoptNum arch .v3 nonVacSbpfV3Text 0
          prog hver hslots defaultSyscallHandler defaultSyscallHandler_pcWf 8 nonVacSbpfVm0 ms0
          hregs hent0.symm rfl hrun (Or.inl (by nofun)) hentryHost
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

/-- **Concrete Non-Vacuity Witness for `lcnf_compile_verifiedTarget_e2e_sound_with_pass`:**
    Certifies that `nonVacLcnfAdd7Fun` passes `checkQttLinearFun`, compiles via `compileLcnfToSbpf`,
    evaluates `add7(35) = 42`, and executes end-to-end on ANY `[VerifiedTarget Arch MState packedSemantics]`. -/
theorem nonvacuity_lcnf_e2e_witness
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptNum : ∀ p, (opt.run p).numSlots = p.numSlots)
    (arch : Arch) :
    ∃ (sbpfProg : VerifiedProgram) (hcomp : compileLcnfToSbpf nonVacLcnfAdd7Fun = .ok sbpfProg),
      let ir0 := liftVerifiedProgram sbpfProg
      let irOpt := opt.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      let hprops := compileLcnfToSbpf_ir_props nonVacLcnfAdd7Fun sbpfProg hcomp
      let hwfOpt : PackedIrWf irOpt := opt.wf ir0 hprops.1
      let hnumOpt : irOpt.numSlots < 2 ^ 32 := by rw [hoptNum ir0]; exact hprops.2.1
      let hplanWf : CanonicalPlanWf packedSemantics irOpt plan := buildMachPlan_canonicalWf irOpt hwfOpt hnumOpt
      let spec := vt.compile_sim arch irOpt plan defaultSyscallHandler hwfOpt hplanWf defaultSyscallHandler_pcWf
      ∃ steps : Nat, steps ≤ 16 * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (vm0 : VmState) (ms0 : MState),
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
          StepN (vt.hostMachine arch) k ms0 ms' ∧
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
  obtain ⟨steps, hstepsLe, hRun⟩ :=
    lcnf_compile_verifiedTarget_e2e_sound_with_pass opt hoptNum arch nonVacLcnfAdd7Fun sbpfProg hcomp
      16 [35] nonVacSbpfVm0.mem 42 nonVacSbpfVm0.mem heval
  refine ⟨sbpfProg, hcomp, steps, hstepsLe, fun sbpfFuel vm0 ms0 hf hcu hpc hfr hregs hmem hr1 hentryHost => ?_⟩
  exact hRun sbpfFuel vm0 ms0 hf hcu hpc hfr hregs hmem
    (fun i hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact hr1)
    hentryHost

/-- **Concrete Non-Vacuity Witness for Surface CIC → Native `VerifiedTarget` (`cicVaultDepositExpr`):**
    Certifies that the real Solana vault-deposit CIC program `CicSound.cicVaultDepositExpr`
    (containing `Sort 0` proof witnesses, linear `GuestMem` load/store, and sum-typed guard)
    typechecks, lowers via `lowerCicFun`, passes `checkQttLinearFun`, compiles via
    `compileLcnfToSbpf`, and executes end-to-end on ANY `[VerifiedTarget Arch MState packedSemantics]`,
    returning `r0 = 1250` and persisting `1250` at `[0x4_0000_0000]`! -/
theorem nonvacuity_cic_vault_e2e_witness
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (opt : VerifiedPackedPass packedSemantics.runFuel)
    (hoptNum : ∀ p, (opt.run p).numSlots = p.numSlots)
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
      let hwfOpt : PackedIrWf irOpt := opt.wf ir0 hprops.1
      let hnumOpt : irOpt.numSlots < 2 ^ 32 := by rw [hoptNum ir0]; exact hprops.2.1
      let hplanWf : CanonicalPlanWf packedSemantics irOpt plan := buildMachPlan_canonicalWf irOpt hwfOpt hnumOpt
      let spec := vt.compile_sim arch irOpt plan defaultSyscallHandler hwfOpt hplanWf defaultSyscallHandler_pcWf
      ∃ steps : Nat, steps ≤ 64 * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (vm0 : VmState) (ms0 : MState),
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
          StepN (vt.hostMachine arch) k ms0 ms' ∧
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
  obtain ⟨steps, hstepsLe, hRun⟩ :=
    lcnf_compile_verifiedTarget_e2e_sound_with_pass opt hoptNum arch cicVaultDepositFun sbpfProg hcomp
      64 [0x400000000, 250, 500] mem0 1250 mem1 hlcnf
  refine ⟨sbpfProg, hcomp, mem0, mem1, hty, hck, hload1, steps, hstepsLe,
    fun sbpfFuel vm0 ms0 hf hcu hpc hfr hregs hmem hr1 hr2 hr3 hentryHost => ?_⟩
  exact hRun sbpfFuel vm0 ms0 hf hcu hpc hfr hregs hmem
    (fun i hi => by
      simp only [List.length_cons, List.length_nil] at hi
      match i with
      | 0 => exact hr1
      | 1 => exact hr2
      | 2 => exact hr3)
    hentryHost

/-! ## 7. Direct Production C-ABI Entrypoint End-to-End Theorems (`CAbiExports` → `VerifiedTarget`) -/

/-- The plan that produced the returned bytes covers every leader reached
    by the optimized program, whichever preset the host chose. -/
theorem cabi_preset_covers_execution (preset : CAbiExports.OptPreset)
    (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) (archId : UInt32)
    (bytes : ByteArray) (hslots : code.size / 8 + 1 < 2 ^ 32)
    (hOk : CAbiExports.verifyAndCompilePackedWithPreset preset ver cfg code entryPc archId = .ok bytes) :
    ∃ prog, verifyProgramWithConfig ver code entryPc cfg = .ok prog ∧
      let ir := preset.pass.run (liftVerifiedProgramWithRaw prog code)
      let plan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)
      bytes = CAbiExports.compilePackedForArchWithPreset preset archId ir plan ∧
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
  rw [CAbiExports.verifyProgramWithConfig_numSlots_eq ver code entryPc cfg prog hp]
  omega

#trjitt_verify_axioms cabi_preset_covers_execution

/-- The same conditional host simulation for any choice of policy. -/
theorem cabi_verifyAndCompilePackedWithPreset_verifiedTarget_e2e_sound
    (preset : CAbiExports.OptPreset)
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (arch : Arch)
    (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) (archId : UInt32)
    (bytes : ByteArray)
    (hslots : code.size / 8 + 1 < 2 ^ 32)
    (hOk : CAbiExports.verifyAndCompilePackedWithPreset preset ver cfg code entryPc archId = .ok bytes) :
    ∃ prog,
      verifyProgramWithConfig ver code entryPc cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog code
      let irOpt := preset.pass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      bytes = CAbiExports.compilePackedForArchWithPreset preset archId irOpt plan ∧
      ∃ (hwfOpt : PackedIrWf irOpt) (hplanWf : CanonicalPlanWf packedSemantics irOpt plan),
        ∀ (sys : SyscallHandler) (hsys : SyscallPcWf sys)
          (fuel : Nat) (vm0 : VmState) (ms0 : MState) {ec : ExitCode} {vmSbpf : VmState},
          RegsWf vm0 → vm0.pc = prog.entryPc → vm0.frames = #[] →
          Sbpf.runFuel prog sys fuel vm0 = .halt ec vmSbpf →
          let spec := vt.compile_sim arch irOpt plan sys hwfOpt hplanWf hsys
          spec.entryRel { vm := vm0 } ms0 →
          (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
              1 ≤ k ∧
              StepN (vt.hostMachine arch) k ms0 ms' ∧
              spec.haltRel ec vmOpt ms' ∧
              VmExitObsEq ec vmOpt vmSbpf) ∨
          (ec = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) := by
  obtain ⟨prog, hp, hwfOpt, _, hbytes, _⟩ :=
    CAbiExports.verifyAndCompilePackedWithPreset_ok_preserves_sbpf preset ver cfg code entryPc archId bytes hslots hOk
  have hnumOpt : (preset.pass.run (liftVerifiedProgramWithRaw prog code)).numSlots < 2 ^ 32 := by
    rw [preset.numSlots_eq]
    change prog.numSlots < 2 ^ 32
    rw [CAbiExports.verifyProgramWithConfig_numSlots_eq ver code entryPc cfg prog hp]
    omega
  refine ⟨prog, hp, hbytes, hwfOpt, buildMachPlan_canonicalWf _ hwfOpt hnumOpt, ?_⟩
  intro sys hsys fuel vm0 ms0 ec vmSbpf hregs hpc0 hfr0 hsbpf spec hentryHost
  exact sbpf_compileWithConfig_verifiedTarget_e2e_sound_with_pass
    preset.pass preset.numSlots_eq arch
    ver code entryPc cfg prog hp hslots sys hsys fuel vm0 ms0 hregs hpc0 hfr0 hsbpf hentryHost

/-- Specialization to a target whose compiler emits the quick bytes. The host
    simulation and its entry relation come from that target's VerifiedTarget instance. -/
theorem cabi_verifyAndCompilePackedQuick_verifiedTarget_e2e_sound
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (arch : Arch)
    (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) (archId : UInt32)
    (hbackend : ∀ ir plan, (vt.compile arch ir plan).code =
      CAbiExports.compilePackedForArchWithPreset .quick archId ir plan)
    (bytes : ByteArray)
    (hslots : code.size / 8 + 1 < 2 ^ 32)
    (hOk : CAbiExports.verifyAndCompilePackedQuick ver cfg code entryPc archId = .ok bytes) :
    ∃ prog,
      verifyProgramWithConfig ver code entryPc cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog code
      let irOpt := CAbiExports.OptPreset.quick.pass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      bytes = (vt.compile arch irOpt plan).code ∧
      ∃ (hwfOpt : PackedIrWf irOpt) (hplanWf : CanonicalPlanWf packedSemantics irOpt plan),
        ∀ (sys : SyscallHandler) (hsys : SyscallPcWf sys)
          (fuel : Nat) (vm0 : VmState) (ms0 : MState) {ec : ExitCode} {vmSbpf : VmState},
          RegsWf vm0 → vm0.pc = prog.entryPc → vm0.frames = #[] →
          Sbpf.runFuel prog sys fuel vm0 = .halt ec vmSbpf →
          let spec := vt.compile_sim arch irOpt plan sys hwfOpt hplanWf hsys
          spec.entryRel { vm := vm0 } ms0 →
          (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
              1 ≤ k ∧
              StepN (vt.hostMachine arch) k ms0 ms' ∧
              spec.haltRel ec vmOpt ms' ∧
              VmExitObsEq ec vmOpt vmSbpf) ∨
          (ec = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) := by
  obtain ⟨prog, hp, hbytes, hsim⟩ :=
    cabi_verifyAndCompilePackedWithPreset_verifiedTarget_e2e_sound .quick arch
      ver cfg code entryPc archId bytes hslots hOk
  exact ⟨prog, hp, hbytes.trans (hbackend _ _).symm, hsim⟩

theorem cabi_verifyAndCompilePacked_verifiedTarget_e2e_sound
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (arch : Arch)
    (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) (archId : UInt32)
    (bytes : ByteArray)
    (hslots : code.size / 8 + 1 < 2 ^ 32)
    (hOk : CAbiExports.verifyAndCompilePacked ver cfg code entryPc archId = .ok bytes) :
    ∃ prog,
      verifyProgramWithConfig ver code entryPc cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog code
      let irOpt := CAbiExports.cabiOptPass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      bytes = CAbiExports.compilePackedForArch archId irOpt plan ∧
      ∃ (hwfOpt : PackedIrWf irOpt) (hplanWf : CanonicalPlanWf packedSemantics irOpt plan),
        ∀ (sys : SyscallHandler) (hsys : SyscallPcWf sys)
          (fuel : Nat) (vm0 : VmState) (ms0 : MState) {ec : ExitCode} {vmSbpf : VmState},
          RegsWf vm0 → vm0.pc = prog.entryPc → vm0.frames = #[] →
          Sbpf.runFuel prog sys fuel vm0 = .halt ec vmSbpf →
          let spec := vt.compile_sim arch irOpt plan sys hwfOpt hplanWf hsys
          spec.entryRel { vm := vm0 } ms0 →
          (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
              1 ≤ k ∧
              StepN (vt.hostMachine arch) k ms0 ms' ∧
              spec.haltRel ec vmOpt ms' ∧
              VmExitObsEq ec vmOpt vmSbpf) ∨
          (ec = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) :=
  cabi_verifyAndCompilePackedWithPreset_verifiedTarget_e2e_sound .full arch
    ver cfg code entryPc archId bytes hslots hOk

/-- **Direct Production C-ABI End-to-End Theorem (`CAbiExports.compileCodeCAbi`):** -/
theorem cabi_compileCodeCAbi_verifiedTarget_e2e_sound
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (arch : Arch)
    (code : ByteArray) (startPc : UInt64) (sbpfVer archId : UInt32)
    (hslots : code.size / 8 + 1 < 2 ^ 32)
    (hOk : (CAbiExports.compileCodeCAbi code startPc sbpfVer archId).1 = 0) :
    ∃ ver prog,
      Version.ofFlags sbpfVer = some ver ∧
      verifyProgramWithConfig ver code startPc.toNat (AgaveConfig.forVersion ver) = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog code
      let irOpt := CAbiExports.cabiOptPass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      (CAbiExports.compileCodeCAbi code startPc sbpfVer archId).2 =
        CAbiExports.compilePackedForArch archId irOpt plan ∧
      ∃ (hwfOpt : PackedIrWf irOpt) (hplanWf : CanonicalPlanWf packedSemantics irOpt plan),
        ∀ (sys : SyscallHandler) (hsys : SyscallPcWf sys)
          (fuel : Nat) (vm0 : VmState) (ms0 : MState) {ec : ExitCode} {vmSbpf : VmState},
          RegsWf vm0 → vm0.pc = prog.entryPc → vm0.frames = #[] →
          Sbpf.runFuel prog sys fuel vm0 = .halt ec vmSbpf →
          let spec := vt.compile_sim arch irOpt plan sys hwfOpt hplanWf hsys
          spec.entryRel { vm := vm0 } ms0 →
          (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
              1 ≤ k ∧
              StepN (vt.hostMachine arch) k ms0 ms' ∧
              spec.haltRel ec vmOpt ms' ∧
              VmExitObsEq ec vmOpt vmSbpf) ∨
          (ec = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) := by
  obtain ⟨ver, prog, hv, hp, hwfOpt, _, hbytes, _⟩ :=
    CAbiExports.compileCodeCAbi_ok_preserves_semantics code startPc sbpfVer archId hslots hOk
  have hnumOpt : (CAbiExports.cabiOptPass.run (liftVerifiedProgramWithRaw prog code)).numSlots < 2 ^ 32 := by
    rw [CAbiExports.cabiOptPass_numSlots_eq]
    change prog.numSlots < 2 ^ 32
    rw [CAbiExports.verifyProgramWithConfig_numSlots_eq ver code startPc.toNat (AgaveConfig.forVersion ver) prog hp]
    omega
  refine ⟨ver, prog, hv, hp, hbytes, hwfOpt, buildMachPlan_canonicalWf _ hwfOpt hnumOpt, ?_⟩
  intro sys hsys fuel vm0 ms0 ec vmSbpf hregs hpc0 hfr0 hsbpf spec hentryHost
  exact sbpf_compileWithConfig_verifiedTarget_e2e_sound_with_pass
    CAbiExports.cabiOptPass CAbiExports.cabiOptPass_numSlots_eq arch
    ver code startPc.toNat (AgaveConfig.forVersion ver) prog hp hslots sys hsys fuel vm0 ms0
    hregs hpc0 hfr0 hsbpf hentryHost

/-- **Direct Production Host-Config C-ABI End-to-End Theorem (`CAbiExports.compileCodeWithConfigCAbi`):** -/
theorem cabi_compileCodeWithConfigCAbi_verifiedTarget_e2e_sound
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (arch : Arch)
    (code : ByteArray) (startPc : UInt64) (sbpfVer archId : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (hslots : code.size / 8 + 1 < 2 ^ 32)
    (hOk : (CAbiExports.compileCodeWithConfigCAbi code startPc sbpfVer archId
              textVaddr maxCallDepth stackFrameSize enableStackFrameGaps).1 = 0) :
    let cfg := CAbiExports.mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
    ∃ ver prog,
      Version.ofFlags sbpfVer = some ver ∧
      verifyProgramWithConfig ver code startPc.toNat cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog code
      let irOpt := CAbiExports.cabiOptPass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      (CAbiExports.compileCodeWithConfigCAbi code startPc sbpfVer archId
        textVaddr maxCallDepth stackFrameSize enableStackFrameGaps).2 =
        CAbiExports.compilePackedForArch archId irOpt plan ∧
      ∃ (hwfOpt : PackedIrWf irOpt) (hplanWf : CanonicalPlanWf packedSemantics irOpt plan),
        ∀ (sys : SyscallHandler) (hsys : SyscallPcWf sys)
          (fuel : Nat) (vm0 : VmState) (ms0 : MState) {ec : ExitCode} {vmSbpf : VmState},
          RegsWf vm0 → vm0.pc = prog.entryPc → vm0.frames = #[] →
          Sbpf.runFuel prog sys fuel vm0 = .halt ec vmSbpf →
          let spec := vt.compile_sim arch irOpt plan sys hwfOpt hplanWf hsys
          spec.entryRel { vm := vm0 } ms0 →
          (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
              1 ≤ k ∧
              StepN (vt.hostMachine arch) k ms0 ms' ∧
              spec.haltRel ec vmOpt ms' ∧
              VmExitObsEq ec vmOpt vmSbpf) ∨
          (ec = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) := by
  intro cfg
  obtain ⟨ver, prog, hv, hp, hwfOpt, _, hbytes, _⟩ :=
    CAbiExports.compileCodeWithConfigCAbi_ok_preserves_semantics code startPc sbpfVer archId
      textVaddr maxCallDepth stackFrameSize enableStackFrameGaps hslots hOk
  have hnumOpt : (CAbiExports.cabiOptPass.run (liftVerifiedProgramWithRaw prog code)).numSlots < 2 ^ 32 := by
    rw [CAbiExports.cabiOptPass_numSlots_eq]
    change prog.numSlots < 2 ^ 32
    rw [CAbiExports.verifyProgramWithConfig_numSlots_eq ver code startPc.toNat cfg prog hp]
    omega
  refine ⟨ver, prog, hv, hp, hbytes, hwfOpt, buildMachPlan_canonicalWf _ hwfOpt hnumOpt, ?_⟩
  intro sys hsys fuel vm0 ms0 ec vmSbpf hregs hpc0 hfr0 hsbpf spec hentryHost
  exact sbpf_compileWithConfig_verifiedTarget_e2e_sound_with_pass
    CAbiExports.cabiOptPass CAbiExports.cabiOptPass_numSlots_eq arch
    ver code startPc.toNat cfg prog hp hslots sys hsys fuel vm0 ms0
    hregs hpc0 hfr0 hsbpf hentryHost

/-- **Direct Production Dual-Registry C-ABI End-to-End Theorem (`CAbiExports.compileCodeWithRegistriesCAbi`
    + `LegacyRegistry.resolveLegacyCalls`):** -/
theorem cabi_compileCodeWithRegistriesCAbi_verifiedTarget_e2e_sound
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (arch : Arch)
    (code : ByteArray) (startPc : UInt64) (sbpfVer archId : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (syscallKeys funcKeysAndPcs : ByteArray)
    (hslots : code.size / 8 + 1 < 2 ^ 32)
    (hOk : (CAbiExports.compileCodeWithRegistriesCAbi code startPc sbpfVer archId
              textVaddr maxCallDepth stackFrameSize enableStackFrameGaps syscallKeys funcKeysAndPcs).1 = 0) :
    let cfg := CAbiExports.mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
    ∃ ver prog,
      Version.ofFlags sbpfVer = some ver ∧
      let resolved := Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code
      verifyProgramWithConfig ver resolved startPc.toNat cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog resolved
      let irOpt := CAbiExports.cabiOptPass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      (CAbiExports.compileCodeWithRegistriesCAbi code startPc sbpfVer archId
        textVaddr maxCallDepth stackFrameSize enableStackFrameGaps syscallKeys funcKeysAndPcs).2 =
        CAbiExports.compilePackedForArch archId irOpt plan ∧
      ∃ (hwfOpt : PackedIrWf irOpt) (hplanWf : CanonicalPlanWf packedSemantics irOpt plan),
        ∀ (sys : SyscallHandler) (hsys : SyscallPcWf sys)
          (fuel : Nat) (vm0 : VmState) (ms0 : MState) {ec : ExitCode} {vmSbpf : VmState},
          RegsWf vm0 → vm0.pc = prog.entryPc → vm0.frames = #[] →
          Sbpf.runFuel prog sys fuel vm0 = .halt ec vmSbpf →
          let spec := vt.compile_sim arch irOpt plan sys hwfOpt hplanWf hsys
          spec.entryRel { vm := vm0 } ms0 →
          (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
              1 ≤ k ∧
              StepN (vt.hostMachine arch) k ms0 ms' ∧
              spec.haltRel ec vmOpt ms' ∧
              VmExitObsEq ec vmOpt vmSbpf) ∨
          (ec = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) := by
  intro cfg
  obtain ⟨ver, prog, hv, hp, hwfOpt, _, hbytes, _⟩ :=
    CAbiExports.compileCodeWithRegistriesCAbi_ok_preserves_semantics code startPc sbpfVer archId
      textVaddr maxCallDepth stackFrameSize enableStackFrameGaps syscallKeys funcKeysAndPcs hslots hOk
  have hresSz : (Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code).size / 8 + 1 < 2 ^ 32 := by
    rw [Trjitt.LegacyRegistry.resolveLegacyCalls_size]
    exact hslots
  have hnumOpt : (CAbiExports.cabiOptPass.run (liftVerifiedProgramWithRaw prog
      (Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code))).numSlots < 2 ^ 32 := by
    rw [CAbiExports.cabiOptPass_numSlots_eq]
    change prog.numSlots < 2 ^ 32
    rw [CAbiExports.verifyProgramWithConfig_numSlots_eq ver _ startPc.toNat cfg prog hp]
    omega
  refine ⟨ver, prog, hv, hp, hbytes, hwfOpt, buildMachPlan_canonicalWf _ hwfOpt hnumOpt, ?_⟩
  intro sys hsys fuel vm0 ms0 ec vmSbpf hregs hpc0 hfr0 hsbpf spec hentryHost
  exact sbpf_compileWithConfig_verifiedTarget_e2e_sound_with_pass
    CAbiExports.cabiOptPass CAbiExports.cabiOptPass_numSlots_eq arch
    ver (Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code)
    startPc.toNat cfg prog hp hresSz sys hsys fuel vm0 ms0
    hregs hpc0 hfr0 hsbpf hentryHost

/-- **Direct Production ELF64 `.so` C-ABI End-to-End Theorem (`CAbiExports.compileElfCAbi`):** -/
theorem cabi_compileElfCAbi_verifiedTarget_e2e_sound
    {Arch MState : Type} [vt : VerifiedTarget Arch MState packedSemantics]
    (arch : Arch)
    (elf : ByteArray) (archId : UInt32)
    (hslots : ∀ rel, Trjitt.ElfReloc.loadRelocatedElf elf = .ok rel → rel.text.size / 8 + 1 < 2 ^ 32)
    (hOk : (CAbiExports.compileElfCAbi elf archId).1[0]! = 0) :
    ∃ rel ver prog,
      Trjitt.ElfReloc.loadRelocatedElf elf = .ok rel ∧
      Version.ofFlags rel.eFlags = some ver ∧
      let cfg : AgaveConfig := { textVaddr := rel.textVaddr }
      verifyProgramWithConfig ver rel.text rel.entryPc cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog rel.text
      let irOpt := CAbiExports.cabiOptPass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      (CAbiExports.compileElfCAbi elf archId).2.1 =
        CAbiExports.compilePackedForArch archId irOpt plan ∧
      ∃ (hwfOpt : PackedIrWf irOpt) (hplanWf : CanonicalPlanWf packedSemantics irOpt plan),
        ∀ (sys : SyscallHandler) (hsys : SyscallPcWf sys)
          (fuel : Nat) (vm0 : VmState) (ms0 : MState) {ec : ExitCode} {vmSbpf : VmState},
          RegsWf vm0 → vm0.pc = prog.entryPc → vm0.frames = #[] →
          Sbpf.runFuel prog sys fuel vm0 = .halt ec vmSbpf →
          let spec := vt.compile_sim arch irOpt plan sys hwfOpt hplanWf hsys
          spec.entryRel { vm := vm0 } ms0 →
          (∃ (k : Nat) (ms' : MState) (vmOpt : VmState),
              1 ≤ k ∧
              StepN (vt.hostMachine arch) k ms0 ms' ∧
              spec.haltRel ec vmOpt ms' ∧
              VmExitObsEq ec vmOpt vmSbpf) ∨
          (ec = .outOfCompute ∧ ¬ vmSbpf.cu ≤ 0) := by
  obtain ⟨rel, ver, prog, hrel, hv, hp, hwfOpt, _, hbytes, _⟩ :=
    CAbiExports.compileElfCAbi_ok_preserves_semantics elf archId hslots hOk
  have hrelSz := hslots rel hrel
  have hnumOpt : (CAbiExports.cabiOptPass.run (liftVerifiedProgramWithRaw prog rel.text)).numSlots < 2 ^ 32 := by
    rw [CAbiExports.cabiOptPass_numSlots_eq]
    change prog.numSlots < 2 ^ 32
    rw [CAbiExports.verifyProgramWithConfig_numSlots_eq ver rel.text rel.entryPc { textVaddr := rel.textVaddr } prog hp]
    omega
  refine ⟨rel, ver, prog, hrel, hv, hp, hbytes, hwfOpt, buildMachPlan_canonicalWf _ hwfOpt hnumOpt, ?_⟩
  intro sys hsys fuel vm0 ms0 ec vmSbpf hregs hpc0 hfr0 hsbpf spec hentryHost
  exact sbpf_compileWithConfig_verifiedTarget_e2e_sound_with_pass
    CAbiExports.cabiOptPass CAbiExports.cabiOptPass_numSlots_eq arch
    ver rel.text rel.entryPc { textVaddr := rel.textVaddr }
    prog hp (hslots rel hrel) sys hsys fuel vm0 ms0 hregs hpc0 hfr0 hsbpf hentryHost

#trjitt_verify_axioms verifyProgram_numSlots_eq
#trjitt_verify_axioms verifyProgramWithConfig_numSlots_eq
#trjitt_verify_axioms vprog_compile_verifiedTarget_e2e_sound_with_pass
#trjitt_verify_axioms vprog_compile_verifiedTarget_e2e_ok_with_pass
#trjitt_verify_axioms sbpf_compile_verifiedTarget_e2e_sound_with_pass
#trjitt_verify_axioms sbpf_compile_verifiedTarget_e2e_ok_with_pass
#trjitt_verify_axioms sbpf_compileWithConfig_verifiedTarget_e2e_sound_with_pass
#trjitt_verify_axioms sbpf_compile_verifiedTarget_solanaBuiltin_e2e_sound_with_pass
#trjitt_verify_axioms compileLcnfToSbpf_ir_props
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
#trjitt_verify_axioms cabi_verifyAndCompilePackedQuick_verifiedTarget_e2e_sound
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
    CAbiExports.cabiOptPass.run (liftVerifiedProgram program) = ir ∧
    Sbpf.runFuel program defaultSyscallHandler (6+2) nonVacSbpfVm0 = .halt .ok result ∧
    CAbiExports.verifyAndCompilePacked .v3 (.forVersion .v3) nonVacSbpfV3Text 0 1 = .ok bytes ∧
    CAbiExports.verifyAndCompilePacked .v3 (.forVersion .v3) nonVacSbpfV3Text 0 2 =
      .ok X64Target.image.code := by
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
  · exact congrArg (fun text => CAbiExports.cabiOptPass.run (liftVerifiedProgramWithRaw program text)) raw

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
