import Trjitt.AxiomGate
import Trjitt.Cfg.MultiBlock
import Trjitt.Pass.FullPipeline

/-!
# Emission-unit simulation (`Trjitt.Cfg.SegmentSim`)

The shipped emitters do not give every IR op its own host code. A basic block charges its CU
with one `SUBS`, adjacent IR ops fuse into one host instruction (`LDP`/`STP` pairs, super-ALU
idioms, `MOV+UDIV`), and one guest pc can have several host addresses (hot path, cold per-op
slow path, `callx` landing). What *is* local is the emission unit: from the host address where a
unit starts, the unit's code runs to the start of the next unit, or to a halt.

`SegmentSimSpec` states exactly those per-unit facts. A unit ends after the IR step taken at a pc
with `endsUnit pc = true` (for the block emitters: the last op of a basic block), or after any
fused 2-CU step. `UnitPath st0 st` says the IR walked from the unit start `st0` to `st` through
`.cont` steps at pcs that do not end the unit. The obligations are:

* `unit_cont` / `unit_fused`: from `entryRel st0 ms`, once the IR leaves the unit with
  `st → st'`, the host reaches `entryRel st' ms'` (any number of steps);
* `unit_halt`: if the IR halts anywhere inside the unit, the host reaches `haltRel` in `k ≥ 1`
  steps.

`SegmentSimSpec.toIrSimSpec` turns these into the stuttering `IrSimSpec` (the host waits at the
unit start while the IR walks through the unit), so the whole-run theorems apply unchanged.
`SegmentSimSpec.optimizeSbpfFull_sound` composes with the full verified optimizer.
-/

namespace Trjitt.Cfg.SegmentSim

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Pass.Peephole
open Trjitt.Pass.FullPipeline
open Trjitt.Pass.Contract
open Trjitt.Cfg.MultiBlock

/-- IR walk inside one emission unit: `.cont` steps taken at pcs that do not end the unit. -/
inductive UnitPath (prog : IrProg) (sys : SyscallHandler) (endsUnit : Nat → Bool) :
    IrState → IrState → Prop where
  | refl (st : IrState) : UnitPath prog sys endsUnit st st
  | snoc {st0 st st' : IrState} :
      UnitPath prog sys endsUnit st0 st →
      endsUnit st.vm.pc = false →
      stepIr prog sys st = .cont st' →
      UnitPath prog sys endsUnit st0 st'

/-- A `UnitPath` from a valid state ends in a valid state. -/
theorem UnitPath.valid {prog : IrProg} {sys : SyscallHandler} {endsUnit : Nat → Bool}
    {st0 st : IrState} (h : UnitPath prog sys endsUnit st0 st) (hval : IrStateValid st0) :
    IrStateValid st := by
  induction h with
  | refl => exact hval
  | snoc _ _ hstep ih => exact (stepIr_preserves_valid prog _ ih).1 hstep

/-- **Per-emission-unit simulation obligations.** See the module docstring. -/
structure SegmentSimSpec {MState : Type} (M : HostMachine MState)
    (prog : IrProg) (sys : SyscallHandler) where
  endsUnit : Nat → Bool
  entryRel : IrState → MState → Prop
  haltRel  : ExitCode → VmState → MState → Prop
  unit_cont :
    ∀ (st0 : IrState) (ms : MState) (st st' : IrState),
      entryRel st0 ms → IrStateValid st0 →
      UnitPath prog sys endsUnit st0 st →
      endsUnit st.vm.pc = true →
      stepIr prog sys st = .cont st' →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ entryRel st' ms'
  unit_fused :
    ∀ (st0 : IrState) (ms : MState) (st st' : IrState),
      entryRel st0 ms → IrStateValid st0 →
      UnitPath prog sys endsUnit st0 st →
      stepIr prog sys st = .contFused2 st' →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ entryRel st' ms'
  unit_halt :
    ∀ (st0 : IrState) (ms : MState) (st : IrState) (code : ExitCode) (vm' : VmState),
      entryRel st0 ms → IrStateValid st0 →
      UnitPath prog sys endsUnit st0 st →
      stepIr prog sys st = .halt code vm' →
      ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ haltRel code vm' ms'

/-- The stuttering simulation induced by per-unit obligations: the host waits at the start of
the current unit while the IR walks through it. -/
def SegmentSimSpec.toIrSimSpec {MState : Type} {M : HostMachine MState}
    {prog : IrProg} {sys : SyscallHandler} (spec : SegmentSimSpec M prog sys) :
    IrSimSpec M prog sys where
  simRel st ms := ∃ st0, spec.entryRel st0 ms ∧ IrStateValid st0 ∧
    UnitPath prog sys spec.endsUnit st0 st
  haltRel := spec.haltRel
  local_cont st ms st' _ _ hsim hstep := by
    obtain ⟨st0, hentry, hval0, hpath⟩ := hsim
    cases hend : spec.endsUnit st.vm.pc with
    | false => exact ⟨0, ms, .zero ms, st0, hentry, hval0, hpath.snoc hend hstep⟩
    | true =>
      obtain ⟨k, ms', hsteps, hentry'⟩ := spec.unit_cont st0 ms st st' hentry hval0 hpath hend hstep
      have hval' : IrStateValid st' :=
        (stepIr_preserves_valid prog sys (hpath.valid hval0)).1 hstep
      exact ⟨k, ms', hsteps, st', hentry', hval', .refl st'⟩
  local_contFused2 st ms st' _ _ hsim hstep := by
    obtain ⟨st0, hentry, hval0, hpath⟩ := hsim
    obtain ⟨k, ms', hsteps, hentry'⟩ := spec.unit_fused st0 ms st st' hentry hval0 hpath hstep
    have hval' : IrStateValid st' :=
      (stepIr_preserves_valid prog sys (hpath.valid hval0)).2 hstep
    exact ⟨k, ms', hsteps, st', hentry', hval', .refl st'⟩
  local_halt st ms code vm' _ hsim hstep := by
    obtain ⟨st0, hentry, hval0, hpath⟩ := hsim
    exact spec.unit_halt st0 ms st code vm' hentry hval0 hpath hstep

/-- **Whole-run theorem from per-unit obligations.** Every IR run from a unit start either halts
with the host in `haltRel` (any exit code, CU-meter `.outOfCompute` included), or is a fuel
truncation with the CU meter still positive. -/
theorem SegmentSimSpec.whole_run {MState : Type} {M : HostMachine MState}
    {prog : IrProg} {sys : SyscallHandler} (spec : SegmentSimSpec M prog sys)
    (fuel : Nat) (vm : VmState) (ms : MState) {code : ExitCode} {vmFinal : VmState}
    (hentry : spec.entryRel { vm := vm } ms)
    (hrun : runIrFuel prog sys fuel vm = .halt code vmFinal) :
    (∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vmFinal ms') ∨
    (code = .outOfCompute ∧ ¬ vmFinal.cu ≤ 0) := by
  obtain ⟨c', vm', hrun', hdisj⟩ := spec.toIrSimSpec.dichotomy fuel { vm := vm } ms
    (irStateValid_init vm) ⟨_, hentry, irStateValid_init vm, .refl _⟩
  unfold runIrFuel at hrun
  rw [hrun] at hrun'
  injection hrun' with hc hvm
  subst hc; subst hvm
  rcases hdisj with h | ⟨hcode, hcu, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨hcode, hcu⟩

/-- **Optimizer + backend composition from per-unit obligations.** For every sBPF program, every
well-formed syscall handler, every entry state and every fuel: if the source program halts with
`(code, vmOrig)`, then a backend meeting the per-unit obligations for `optimizeSbpfFull prog`
reaches `haltRel code vmOpt` for an IR final state `vmOpt` that agrees with `vmOrig` on exit code,
pc, CU, frames, memory and (on `.ok`) `r0` — unless the run was cut off by fuel while CU remained.
`.outOfCompute` from the CU meter is one of the matched halts. -/
theorem SegmentSimSpec.optimizeSbpfFull_sound {MState : Type} {M : HostMachine MState}
    (prog : VerifiedProgram) {sys : SyscallHandler} (hsys : SyscallPcWf sys)
    (spec : SegmentSimSpec M (optimizeSbpfFull prog) sys)
    (fuel : Nat) (vm : VmState) (hwf : RegsWf vm)
    (hpc : vm.pc = prog.entryPc) (hframes : vm.frames = #[]) (ms : MState)
    {code : ExitCode} {vmOrig : VmState}
    (hentry : spec.entryRel { vm := vm } ms)
    (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmOrig) :
    ∃ vmOpt : VmState,
      ((∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vmOpt ms') ∨
       (code = .outOfCompute ∧ ¬ vmOrig.cu ≤ 0)) ∧
      vmOpt.pc = vmOrig.pc ∧ vmOpt.cu = vmOrig.cu ∧ vmOpt.frames = vmOrig.frames ∧
      vmOpt.mem = vmOrig.mem ∧ (code = .ok → vmOpt.getReg 0 = vmOrig.getReg 0) := by
  obtain ⟨vmOpt, hrunOpt, hpcEq, hcuEq, hfrEq, hmemEq, hr0Eq⟩ :=
    optimizeSbpfFull_preserves_halt prog hsys fuel vm hwf hpc hframes hrun
  refine ⟨vmOpt, ?_, hpcEq, hcuEq, hfrEq, hmemEq, hr0Eq⟩
  rcases spec.whole_run fuel vm ms hentry hrunOpt with h | ⟨hcode, hcu⟩
  · exact Or.inl h
  · exact Or.inr ⟨hcode, hcuEq ▸ hcu⟩

#trjitt_verify_axioms UnitPath.valid
#trjitt_verify_axioms SegmentSimSpec.whole_run
#trjitt_verify_axioms SegmentSimSpec.optimizeSbpfFull_sound

end Trjitt.Cfg.SegmentSim
