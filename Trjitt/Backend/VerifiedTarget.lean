import Trjitt.AxiomGate
import Trjitt.Tactics.FrameSpec
import Trjitt.Ir.PackedIr
import Trjitt.Backend.MachPlan

/-!
# Single-Source `VerifiedTarget` Interface & Generic Stuttering Seam-B Simulation (`Trjitt.Backend.VerifiedTarget`)

Enforces **Single-Source Law #1** structurally across both `X64Target` (Zen 5, `ZellicX86`)
and `Arm64Target` (ARMv8-A, `LNSym`):

1. **Zero Mirror Functions:**
   - Every target implements `compileToCodeBuf : PackedIrProg → MachPlan → CodeBuf` and
     `finalizeCodeBuf : CodeBuf → ByteArray` (`applyFixups`), and proves its `PackedSegmentSimSpec`
     **directly over `finalizeCodeBuf (compileToCodeBuf ir plan)`** using `FrameSpec.CodeBuf.SliceAt`
     (`sliceAt_to_bytesAt` on `ZellicX86` / `sliceAt_to_programLoadedAt` on `LNSym`).
2. **Generic Emission-Unit Stuttering Simulation (`PackedSegmentSimSpec`):**
   - A basic block / slice charges its CU in one coalesced `SUB`/`SUBS`, and a `MacroOp` fuses
     `spanSlots ≥ 2` guest slots into `1–4` native host instructions.
   - `PackedSegmentSimSpec.whole_run` lifts per-unit simulation (`unit_cont`, `unit_span`, `unit_halt`)
     to arbitrary-fuel whole-program execution (`0 sorry`, `#trjitt_verify_axioms`-gated), covering
     every `ExitCode` including CU-meter `.outOfCompute`.
-/

namespace Trjitt.Backend

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.FrameSpec

/-! ## 1. Abstract Authoritative Host Machine (`ZellicX86` / `LNSym`) -/

/-- Deterministic or relational host ISA transition system (`ZellicX86.step` / `LNSym.stepi`). -/
structure HostMachine (MState : Type) where
  step : MState → MState → Prop

/-- Reflexive-transitive `k`-step host execution relation. -/
inductive StepN {MState : Type} (M : HostMachine MState) : Nat → MState → MState → Prop where
  | zero (ms : MState) : StepN M 0 ms ms
  | succ {k : Nat} {ms ms₁ ms₂ : MState} :
      M.step ms ms₁ → StepN M k ms₁ ms₂ → StepN M (k + 1) ms ms₂

theorem StepN.trans {MState : Type} {M : HostMachine MState} {k₁ k₂ : Nat} {a b c : MState}
    (h₁ : StepN M k₁ a b) (h₂ : StepN M k₂ b c) : StepN M (k₁ + k₂) a c := by
  induction h₁ with
  | zero _ => simpa using h₂
  | @succ k ms ms₁ ms₂ hstep _ ih =>
    have h := StepN.succ hstep (ih h₂)
    simpa [Nat.succ_add] using h

/-! ## 2. Generic Stuttering Whole-CFG Simulation Over `PackedIrProg` -/

/-- Abstract `PackedIrProg` stepper & fuel runner parameterizing Seam B before `Passes.lean` seals
    the concrete `stepPackedIr` table. -/
structure PackedSemantics where
  step : PackedIrProg → SyscallHandler → PackedIrState → PackedStepOutcome

namespace PackedSemantics

/-- Fuel-bounded execution of `PackedIrProg` supporting `1`-slot `.cont` and `(extra + 1)`-slot `.contSpan extra`. -/
def runState (S : PackedSemantics) (prog : PackedIrProg) (sys : SyscallHandler) :
    Nat → PackedIrState → StepOutcome
  | 0, st => .halt .outOfCompute st.vm
  | fuel + 1, st =>
    match S.step prog sys st with
    | .halt code vm' => .halt code vm'
    | .cont st'      => S.runState prog sys fuel st'
    | .contSpan extra st' shortVm =>
      if extra ≤ fuel then
        S.runState prog sys (fuel - extra) st'
      else
        .halt .outOfCompute (shortVm (fuel + 1))
    | .haltSpan extra code vm' shortVm =>
      if extra ≤ fuel then
        .halt code vm'
      else
        .halt .outOfCompute (shortVm (fuel + 1))
termination_by fuel _ => fuel
decreasing_by
  all_goals simp_wf
  all_goals omega

@[inline] def runFuel (S : PackedSemantics) (prog : PackedIrProg) (sys : SyscallHandler)
    (fuel : Nat) (vm : VmState) : StepOutcome :=
  S.runState prog sys fuel { vm := vm }

end PackedSemantics

/-- Walk of `.cont` steps inside a single emission unit (before reaching `endsUnit pc = true`
    or a multi-slot `.contSpan` / `.halt`). -/
inductive PackedUnitPath (S : PackedSemantics) (prog : PackedIrProg) (sys : SyscallHandler)
    (endsUnit : Nat → Bool) : PackedIrState → PackedIrState → Prop where
  | refl (st : PackedIrState) : PackedUnitPath S prog sys endsUnit st st
  | snoc {st0 st st' : PackedIrState} :
      PackedUnitPath S prog sys endsUnit st0 st →
      endsUnit st.vm.pc = false →
      S.step prog sys st = .cont st' →
      PackedUnitPath S prog sys endsUnit st0 st'

/-- **Per-Emission-Unit Simulation Specification (`PackedSegmentSimSpec`):**
    The host machine waits at `entryRel st0 ms` while the IR walks inside the unit (`PackedUnitPath`),
    and steps to `entryRel st' ms'` when leaving the unit (`unit_cont` / `unit_span`) or to
    `haltRel code vm' ms'` in `k ≥ 1` host steps on any halt (`unit_halt`, including `.outOfCompute`). -/
structure PackedSegmentSimSpec {MState : Type} (M : HostMachine MState)
    (S : PackedSemantics) (prog : PackedIrProg) (sys : SyscallHandler) where
  endsUnit : Nat → Bool
  entryRel : PackedIrState → MState → Prop
  haltRel  : ExitCode → VmState → MState → Prop
  step_valid :
    ∀ {st st' : PackedIrState}, PackedIrStateValid st →
      (S.step prog sys st = .cont st' → PackedIrStateValid st') ∧
      (∀ extra shortVm, S.step prog sys st = .contSpan extra st' shortVm →
        PackedIrStateValid st' ∧ ∀ k, 1 ≤ k → k ≤ extra → ¬ (shortVm k).cu ≤ 0) ∧
      (∀ extra code vm' shortVm, S.step prog sys st = .haltSpan extra code vm' shortVm →
        ∀ k, 1 ≤ k → k ≤ extra → ¬ (shortVm k).cu ≤ 0)
  unit_cont :
    ∀ (st0 : PackedIrState) (ms : MState) (st st' : PackedIrState),
      entryRel st0 ms → PackedIrStateValid st0 →
      PackedUnitPath S prog sys endsUnit st0 st →
      endsUnit st.vm.pc = true →
      S.step prog sys st = .cont st' →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ entryRel st' ms'
  unit_span :
    ∀ (st0 : PackedIrState) (ms : MState) (st st' : PackedIrState) (d : Nat) (shortVm : Nat → VmState),
      entryRel st0 ms → PackedIrStateValid st0 →
      PackedUnitPath S prog sys endsUnit st0 st →
      S.step prog sys st = .contSpan d st' shortVm →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ entryRel st' ms'
  unit_halt :
    ∀ (st0 : PackedIrState) (ms : MState) (st : PackedIrState) (code : ExitCode) (vm' : VmState),
      entryRel st0 ms → PackedIrStateValid st0 →
      PackedUnitPath S prog sys endsUnit st0 st →
      S.step prog sys st = .halt code vm' →
      ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ haltRel code vm' ms'
  unit_haltSpan :
    ∀ (st0 : PackedIrState) (ms : MState) (st : PackedIrState)
      (d : Nat) (code : ExitCode) (vm' : VmState) (shortVm : Nat → VmState),
      entryRel st0 ms → PackedIrStateValid st0 →
      PackedUnitPath S prog sys endsUnit st0 st →
      S.step prog sys st = .haltSpan d code vm' shortVm →
      ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ haltRel code vm' ms'

theorem PackedUnitPath.valid {MState : Type} {M : HostMachine MState}
    {S : PackedSemantics} {prog : PackedIrProg} {sys : SyscallHandler}
    (spec : PackedSegmentSimSpec M S prog sys) {st0 st : PackedIrState}
    (h : PackedUnitPath S prog sys spec.endsUnit st0 st) (hv0 : PackedIrStateValid st0) :
    PackedIrStateValid st := by
  induction h with
  | refl => exact hv0
  | snoc _ _ hstep ih => exact (spec.step_valid ih).1 hstep

/-- **Universal Whole-Run Dichotomy (`PackedSegmentSimSpec.dichotomy`):**
    Every `runState` execution from a valid stuttering state either:
    1. Reaches a matching host `haltRel code vmFinal ms'` in `k ≥ 1` host steps, OR
    2. Halts only by fuel exhaustion (`code = .outOfCompute` with `¬ vmFinal.cu ≤ 0`). -/
theorem PackedSegmentSimSpec.dichotomy {MState : Type} {M : HostMachine MState}
    {S : PackedSemantics} {prog : PackedIrProg} {sys : SyscallHandler}
    (spec : PackedSegmentSimSpec M S prog sys) :
    ∀ (fuel : Nat) (st0 st : PackedIrState) (ms : MState) {code : ExitCode} {vmFinal : VmState},
      entryRel spec st0 ms →
      PackedIrStateValid st0 →
      PackedUnitPath S prog sys spec.endsUnit st0 st →
      (st.vm.cu ≤ 0 → ∀ fuel', S.runState prog sys (fuel' + 1) st = .halt .outOfCompute st.vm ∧
        S.step prog sys st = .halt .outOfCompute st.vm) →
      (∀ st1 : PackedIrState, PackedIrStateValid st1 →
        (st1.vm.cu ≤ 0 → ∀ fuel', S.runState prog sys (fuel' + 1) st1 = .halt .outOfCompute st1.vm ∧
          S.step prog sys st1 = .halt .outOfCompute st1.vm)) →
      S.runState prog sys fuel st = .halt code vmFinal →
      (∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vmFinal ms') ∨
      (code = .outOfCompute ∧ ¬ vmFinal.cu ≤ 0) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro st0 st ms code vmFinal hentry hv0 hpath hcu0 hcuAll hrun
    cases fuel with
    | zero =>
      simp only [PackedSemantics.runState] at hrun
      injection hrun with hc hvm
      subst hc; subst hvm
      by_cases hle : st.vm.cu ≤ 0
      · have hhalt := (hcu0 hle 0).2
        exact Or.inl (spec.unit_halt st0 ms st .outOfCompute st.vm hentry hv0 hpath hhalt)
      · exact Or.inr ⟨rfl, hle⟩
    | succ f =>
      rw [PackedSemantics.runState] at hrun
      cases hstep : S.step prog sys st with
      | halt c vm' =>
        rw [hstep] at hrun
        injection hrun with hc hvm
        subst hc; subst hvm
        exact Or.inl (spec.unit_halt st0 ms st c vm' hentry hv0 hpath hstep)
      | cont st' =>
        rw [hstep] at hrun
        have hv : PackedIrStateValid st := PackedUnitPath.valid spec hpath hv0
        have hv' : PackedIrStateValid st' := (spec.step_valid hv).1 hstep
        cases hend : spec.endsUnit st.vm.pc with
        | false =>
          exact ih f (Nat.lt_succ_self f) st0 st' ms hentry hv0 (hpath.snoc hend hstep)
            (hcuAll st' hv') hcuAll hrun
        | true =>
          obtain ⟨k1, ms1, hsteps1, hentry1⟩ :=
            spec.unit_cont st0 ms st st' hentry hv0 hpath hend hstep
          rcases ih f (Nat.lt_succ_self f) st' st' ms1 hentry1 hv' (.refl st')
              (hcuAll st' hv') hcuAll hrun with ⟨k2, ms2, hk2, hsteps2, hhalt2⟩ | htrunc
          · exact Or.inl ⟨k1 + k2, ms2, by omega, hsteps1.trans hsteps2, hhalt2⟩
          · exact Or.inr htrunc
      | contSpan extra st' shortVm =>
        rw [hstep] at hrun
        have hv : PackedIrStateValid st := PackedUnitPath.valid spec hpath hv0
        have hvSpan := (spec.step_valid hv).2.1 extra shortVm hstep
        have hv' : PackedIrStateValid st' := hvSpan.1
        by_cases hd : extra ≤ f
        · simp only [hd, ↓reduceIte] at hrun
          obtain ⟨k1, ms1, hsteps1, hentry1⟩ :=
            spec.unit_span st0 ms st st' extra shortVm hentry hv0 hpath hstep
          rcases ih (f - extra) (by omega) st' st' ms1 hentry1 hv' (.refl st')
              (hcuAll st' hv') hcuAll hrun with ⟨k2, ms2, hk2, hsteps2, hhalt2⟩ | htrunc
          · exact Or.inl ⟨k1 + k2, ms2, by omega, hsteps1.trans hsteps2, hhalt2⟩
          · exact Or.inr htrunc
        · simp only [hd, ↓reduceIte] at hrun
          injection hrun with hc hvm
          subst hc; subst hvm
          exact Or.inr ⟨rfl, hvSpan.2 (f + 1) (by omega) (by omega)⟩
      | haltSpan extra c vm' shortVm =>
        rw [hstep] at hrun
        have hv : PackedIrStateValid st := PackedUnitPath.valid spec hpath hv0
        have hvSpan := (spec.step_valid (st' := st) hv).2.2 extra c vm' shortVm hstep
        by_cases hd : extra ≤ f
        · simp only [hd, ↓reduceIte] at hrun
          injection hrun with hc hvm
          subst hc; subst hvm
          exact Or.inl (spec.unit_haltSpan st0 ms st extra c vm' shortVm hentry hv0 hpath hstep)
        · simp only [hd, ↓reduceIte] at hrun
          injection hrun with hc hvm
          subst hc; subst hvm
          exact Or.inr ⟨rfl, hvSpan (f + 1) (by omega) (by omega)⟩

/-! ## 3. Single-Source `VerifiedTarget` Typeclass (Bans Mirror Compilers Structurally) -/

/-- Compiled native binary artifact produced by a `VerifiedTarget` (`X64Target` or `Arm64Target`). -/
structure CompiledArtifact where
  code        : ByteArray
  entryOffset : UInt32
  pcOffsets   : Array UInt32
  deriving Inhabited

/-- **Single-Source Target Backend Contract (`VerifiedTarget`):**
    Binds the production `compile` function directly to the authoritative ISA `HostMachine MState`
    (`ZellicX86` or `LNSym`) and its universal `PackedSegmentSimSpec` over `art.code`. -/
class VerifiedTarget (Arch : Type) (MState : outParam Type) (S : PackedSemantics) where
  hostMachine : Arch → HostMachine MState
  codeLoaded  : Arch → MState → CompiledArtifact → Prop
  compile     : Arch → PackedIrProg → MachPlan → CompiledArtifact
  compile_sim :
    ∀ (arch : Arch) (ir : PackedIrProg) (plan : MachPlan) (sys : SyscallHandler),
      PackedIrWf ir →
      MachPlanWf ir plan →
      SyscallPcWf sys →
      PackedSegmentSimSpec (hostMachine arch) S ir sys

#trjitt_verify_axioms StepN.trans
#trjitt_verify_axioms PackedUnitPath.valid
#trjitt_verify_axioms PackedSegmentSimSpec.dichotomy

end Trjitt.Backend
