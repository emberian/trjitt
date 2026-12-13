import Arm.Exec
import ZellicX86.Spec.Step
import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Pass.Ir
import Trjitt.Pass.Pipeline
import Trjitt.CostedIsa
import Trjitt.Tactics.LnsymSim
import Trjitt.Tactics.ZellicX86Sim
import Trjitt.Emit.Arm64Encoder

/-!
# Universal Whole-CFG & Arbitrary-Loop Forward Simulation Engine (`Trjitt.Cfg.MultiBlock`)

Jitterbug (OSDI'20) / CompCert factored `pcMap` forward simulation engine lifting local per-PC,
per-IR-op (including 2-CU `fusedCmpBranch`), and per-basic-block emitter proofs to **whole-CFG
programs with arbitrary diamond branches, backward loop edges (`ja -k`, `jcc -k`), early exits,
and exact Solana CU metering** for ALL `fuel : Nat`.

Instantiated directly for all authoritative host machines:
1. Unmodified `leanprover/LNSym` ARMv8-A (`Arm.stepi` / `Arm.run`).
2. Extended ARMv8-A (`Arm64Encoder.stepi_arm64` / `run_arm64`) adding `UDIV`/`SDIV`/`MSUB`.
3. `Trjitt.Machine.CostedIsa` (`lnsymCostedIsa`) with full multi-word W^X `mprotect` +
   `flushIcache` arena publication (`publishAndFlush_enables_fetch`, `publishWithoutFlush_traps`).
4. `ZellicX86` Linux/x86-64 (`ZellicX86.step` / `ZellicX86.run`), universally quantified over
   ALL quiet environment oracles and ALL Intel/AMD undefined-flag resolutions.

Also includes a complete, non-vacuous multi-block forward-branch + backward-loop ARMv8-A
compilation proof (`CBZ`, `ADD`, `SUBS`, `B.NE -8`, `RET`) proved universally for all
`(n : Nat) (acc x : UInt64)` directly over unmodified `LNSym` `Arm.run`.

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO `bv_decide`,
ZERO `native_decide`.
-/

namespace Trjitt.Cfg.MultiBlock

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Pass.Peephole
open Trjitt.Pass.Pipeline
open Trjitt.Machine
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.Arm64Encoder

/-! ## 1. Generic Host Machine & Multi-Step Transition Closures -/

/-- Abstract authoritative host machine equipped with a 64-bit program counter projection and
a single-instruction step relation (`ms ⟶₁ ms'`). -/
structure HostMachine (MState : Type) where
  /-- Current 64-bit host program counter (`PC` on ARMv8-A, `RIP` on x86-64). -/
  hostPc : MState → BitVec 64
  /-- Single authoritative host instruction step relation. -/
  step   : MState → MState → Prop

/-- Exact `k`-step host transition relation. -/
inductive StepN {MState : Type} (M : HostMachine MState) : Nat → MState → MState → Prop where
  | zero (s : MState) : StepN M 0 s s
  | succ {n : Nat} {s s₁ s₂ : MState} :
      M.step s s₁ → StepN M n s₁ s₂ → StepN M (n + 1) s s₂

/-- Reflexive-transitive closure (`k ≥ 0` steps). -/
def StarStep {MState : Type} (M : HostMachine MState) (s s' : MState) : Prop :=
  ∃ k, StepN M k s s'

/-- Transitive closure (`k ≥ 1` steps, guaranteeing strict forward progress). -/
def PlusStep {MState : Type} (M : HostMachine MState) (s s' : MState) : Prop :=
  ∃ k, 1 ≤ k ∧ StepN M k s s'

theorem StepN.single {MState : Type} {M : HostMachine MState} {s s' : MState}
    (h : M.step s s') : StepN M 1 s s' :=
  .succ h (.zero s')

theorem StepN.trans {MState : Type} {M : HostMachine MState}
    {m n : Nat} {s₁ s₂ s₃ : MState}
    (h₁ : StepN M m s₁ s₂) (h₂ : StepN M n s₂ s₃) :
    StepN M (m + n) s₁ s₃ := by
  induction h₁ with
  | zero _ => simpa using h₂
  | succ hstep _ ih =>
    rw [Nat.succ_add]
    exact .succ hstep (ih h₂)

theorem StarStep.refl {MState : Type} {M : HostMachine MState} (s : MState) :
    StarStep M s s :=
  ⟨0, .zero s⟩

theorem StarStep.trans {MState : Type} {M : HostMachine MState} {s₁ s₂ s₃ : MState}
    (h₁ : StarStep M s₁ s₂) (h₂ : StarStep M s₂ s₃) :
    StarStep M s₁ s₃ := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  exact ⟨k₁ + k₂, hk₁.trans hk₂⟩

theorem PlusStep.toStar {MState : Type} {M : HostMachine MState} {s₁ s₂ : MState}
    (h : PlusStep M s₁ s₂) : StarStep M s₁ s₂ := by
  obtain ⟨k, _, hk⟩ := h
  exact ⟨k, hk⟩

theorem PlusStep.trans {MState : Type} {M : HostMachine MState} {s₁ s₂ s₃ : MState}
    (h₁ : PlusStep M s₁ s₂) (h₂ : PlusStep M s₂ s₃) :
    PlusStep M s₁ s₃ := by
  obtain ⟨k₁, hk₁pos, hk₁⟩ := h₁
  obtain ⟨k₂, _, hk₂⟩ := h₂
  exact ⟨k₁ + k₂, by omega, hk₁.trans hk₂⟩

theorem PlusStep.trans_star {MState : Type} {M : HostMachine MState} {s₁ s₂ s₃ : MState}
    (h₁ : PlusStep M s₁ s₂) (h₂ : StarStep M s₂ s₃) :
    PlusStep M s₁ s₃ := by
  obtain ⟨k₁, hk₁pos, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  exact ⟨k₁ + k₂, by omega, hk₁.trans hk₂⟩

theorem StarStep.trans_plus {MState : Type} {M : HostMachine MState} {s₁ s₂ s₃ : MState}
    (h₁ : StarStep M s₁ s₂) (h₂ : PlusStep M s₂ s₃) :
    PlusStep M s₁ s₃ := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂pos, hk₂⟩ := h₂
  exact ⟨k₁ + k₂, by omega, hk₁.trans hk₂⟩

/-! ## 2. Factored `pcMap` Whole-CFG & Arbitrary-Loop Simulation Theorems -/

/-- Helper: whenever `Sbpf.stepInsn` continues, `vm.pc < prog.numSlots` and `0 < vm.cu.toInt`. -/
theorem stepInsn_cont_bounds {prog : VerifiedProgram} {sys : SyscallHandler} {vm vm' : VmState}
    (h : stepInsn prog sys vm = .cont vm') :
    vm.pc < prog.numSlots ∧ ¬ (vm.cu ≤ 0) := by
  unfold stepInsn at h
  by_cases hcu : vm.cu ≤ 0
  · simp [hcu] at h
  · by_cases hpc : vm.pc ≥ prog.numSlots
    · simp [hcu, hpc] at h
    · exact ⟨by omega, hcu⟩

/-- **Jitterbug / CompCert Factored `pcMap` Simulation Specification (`PcMapSimSpec`)**
for an sBPF `VerifiedProgram` compiled onto any host machine `M`.

The backend only discharges the **local single-PC diagram** (`local_cont`, `local_halt`, and
optionally `local_overrun`); `liftLocalStepToWholeCfg_sound` automatically lifts it to
arbitrary multi-block diamond CFGs, backward loops (`ja -k`, `jcc -k`), early exits, and
exact CU exhaustion for all `fuel : Nat`. -/
structure PcMapSimSpec {MState : Type} (M : HostMachine MState)
    (prog : VerifiedProgram) (sys : SyscallHandler) where
  /-- Layout map from sBPF instruction slot `pc` to native host entry address. -/
  pcMap        : Nat → BitVec 64
  /-- Host epilogue / return target address. -/
  epilogueAddr : BitVec 64
  /-- Architectural simulation relation at sBPF instruction boundaries. -/
  simRel       : VmState → MState → Prop
  /-- Post-halt observation relation (exact `ExitCode`, return register `r0`, memory, CU). -/
  haltRel      : ExitCode → VmState → MState → Prop
  /-- Local continuation step: every in-bounds `stepInsn = .cont vm'` is simulated by
  `k ≥ 1` host steps landing at `pcMap vm'.pc` and preserving `simRel`. -/
  local_cont :
    ∀ (vm : VmState) (ms : MState) (vm' : VmState),
      vm.pc < prog.numSlots →
      M.hostPc ms = pcMap vm.pc →
      simRel vm ms →
      stepInsn prog sys vm = .cont vm' →
      ∃ (k : Nat) (ms' : MState),
        1 ≤ k ∧ StepN M k ms ms' ∧ M.hostPc ms' = pcMap vm'.pc ∧ simRel vm' ms'
  /-- Local in-bounds halt step: every in-bounds `stepInsn = .halt code vm'` is simulated by
  `k ≥ 1` host steps reaching `haltRel code vm' ms'`. -/
  local_halt :
    ∀ (vm : VmState) (ms : MState) (code : ExitCode) (vm' : VmState),
      vm.pc < prog.numSlots →
      M.hostPc ms = pcMap vm.pc →
      simRel vm ms →
      stepInsn prog sys vm = .halt code vm' →
      ∃ (k : Nat) (ms' : MState),
        1 ≤ k ∧ StepN M k ms ms' ∧ haltRel code vm' ms'
  /-- Out-of-bounds PC halt step (overrun stub at `pcMap vm.pc`, or vacuous when `simRel`
  enforces `vm.pc < prog.numSlots`). -/
  local_overrun :
    ∀ (vm : VmState) (ms : MState) (code : ExitCode) (vm' : VmState),
      prog.numSlots ≤ vm.pc →
      M.hostPc ms = pcMap vm.pc →
      simRel vm ms →
      stepInsn prog sys vm = .halt code vm' →
      ∃ (k : Nat) (ms' : MState),
        1 ≤ k ∧ StepN M k ms ms' ∧ haltRel code vm' ms'

/-- Convenience constructor when `simRel` maintains the closed-CFG invariant `vm.pc < prog.numSlots`. -/
def PcMapSimSpec.ofClosedCfg {MState : Type} {M : HostMachine MState}
    {prog : VerifiedProgram} {sys : SyscallHandler}
    (pcMap : Nat → BitVec 64)
    (epilogueAddr : BitVec 64)
    (simRel : VmState → MState → Prop)
    (haltRel : ExitCode → VmState → MState → Prop)
    (hClosed : ∀ vm ms, simRel vm ms → vm.pc < prog.numSlots)
    (local_cont :
      ∀ (vm : VmState) (ms : MState) (vm' : VmState),
        vm.pc < prog.numSlots →
        M.hostPc ms = pcMap vm.pc →
        simRel vm ms →
        stepInsn prog sys vm = .cont vm' →
        ∃ (k : Nat) (ms' : MState),
          1 ≤ k ∧ StepN M k ms ms' ∧ M.hostPc ms' = pcMap vm'.pc ∧ simRel vm' ms')
    (local_halt :
      ∀ (vm : VmState) (ms : MState) (code : ExitCode) (vm' : VmState),
        vm.pc < prog.numSlots →
        M.hostPc ms = pcMap vm.pc →
        simRel vm ms →
        stepInsn prog sys vm = .halt code vm' →
        ∃ (k : Nat) (ms' : MState),
          1 ≤ k ∧ StepN M k ms ms' ∧ haltRel code vm' ms') :
    PcMapSimSpec M prog sys where
  pcMap := pcMap
  epilogueAddr := epilogueAddr
  simRel := simRel
  haltRel := haltRel
  local_cont := local_cont
  local_halt := local_halt
  local_overrun := fun vm ms _ _ hge _ hsim _ => absurd (hClosed vm ms hsim) (by omega)

/-- Unified local halt dispatch covering both in-bounds and out-of-bounds PCs. -/
theorem PcMapSimSpec.dispatch_halt {MState : Type} {M : HostMachine MState}
    {prog : VerifiedProgram} {sys : SyscallHandler}
    (spec : PcMapSimSpec M prog sys)
    {vm vm' : VmState} {ms : MState} {code : ExitCode}
    (hpc : M.hostPc ms = spec.pcMap vm.pc)
    (hsim : spec.simRel vm ms)
    (hhalt : stepInsn prog sys vm = .halt code vm') :
    ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vm' ms' := by
  by_cases hlt : vm.pc < prog.numSlots
  · exact spec.local_halt vm ms code vm' hlt hpc hsim hhalt
  · exact spec.local_overrun vm ms code vm' (by omega) hpc hsim hhalt

/-- **Universal Whole-CFG Forward Simulation Dichotomy (`liftLocalStepToWholeCfg_dichotomy`):**
For EVERY `fuel : Nat` and EVERY matching `(vm, ms)` pair, executing `Sbpf.runFuel prog sys fuel vm`
either:
1. Halts via `stepInsn` within `fuel` steps, in which case the host executes `k ≥ 1` steps to
   `ms'` satisfying `spec.haltRel code vmFinal ms'`; OR
2. Continues cleanly for all `fuel` guest steps (`runFuel` returns `.halt .outOfCompute vmFinal`
   at the `fuel = 0` cutoff), in which case the host executes `k ≥ fuel` steps to `ms'` at
   `M.hostPc ms' = spec.pcMap vmFinal.pc` satisfying `spec.simRel vmFinal ms'`. -/
theorem liftLocalStepToWholeCfg_dichotomy {MState : Type} {M : HostMachine MState}
    {prog : VerifiedProgram} {sys : SyscallHandler}
    (spec : PcMapSimSpec M prog sys) :
    ∀ (fuel : Nat) (vm : VmState) (ms : MState),
      M.hostPc ms = spec.pcMap vm.pc →
      spec.simRel vm ms →
      ∃ (code : ExitCode) (vmFinal : VmState),
        Sbpf.runFuel prog sys fuel vm = .halt code vmFinal ∧
        ((∃ (k : Nat) (ms' : MState),
            1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vmFinal ms') ∨
         (code = .outOfCompute ∧
          ∃ (k : Nat) (ms' : MState),
            fuel ≤ k ∧ StepN M k ms ms' ∧
            M.hostPc ms' = spec.pcMap vmFinal.pc ∧ spec.simRel vmFinal ms')) := by
  intro fuel
  induction fuel with
  | zero =>
    intro vm ms hpc hsim
    exact ⟨.outOfCompute, vm, rfl, Or.inr ⟨rfl, 0, ms, Nat.le_refl 0, .zero ms, hpc, hsim⟩⟩
  | succ n ih =>
    intro vm ms hpc hsim
    cases hstep : stepInsn prog sys vm with
    | halt code vm' =>
      obtain ⟨k, ms', hk, hsteps, hhalt⟩ := spec.dispatch_halt hpc hsim hstep
      exact ⟨code, vm', by simp [Sbpf.runFuel, hstep], Or.inl ⟨k, ms', hk, hsteps, hhalt⟩⟩
    | cont vm₁ =>
      have hlt : vm.pc < prog.numSlots := (stepInsn_cont_bounds hstep).1
      obtain ⟨k₁, ms₁, hk₁, hsteps₁, hpc₁, hsim₁⟩ := spec.local_cont vm ms vm₁ hlt hpc hsim hstep
      obtain ⟨code, vmFinal, hrun, hdisj⟩ := ih vm₁ ms₁ hpc₁ hsim₁
      refine ⟨code, vmFinal, by simp [Sbpf.runFuel, hstep, hrun], ?_⟩
      rcases hdisj with ⟨k₂, ms₂, hk₂, hsteps₂, hhalt₂⟩ | ⟨hcode, k₂, ms₂, hk₂, hsteps₂, hpc₂, hsim₂⟩
      · exact Or.inl ⟨k₁ + k₂, ms₂, by omega, hsteps₁.trans hsteps₂, hhalt₂⟩
      · exact Or.inr ⟨hcode, k₁ + k₂, ms₂, by omega, hsteps₁.trans hsteps₂, hpc₂, hsim₂⟩

/-- **Crown Universal Whole-CFG & Arbitrary-Loop Simulation Theorem (`liftLocalStepToWholeCfg_sound`):**
For ALL `fuel : Nat`, if `Sbpf.runFuel prog sys fuel vm = .halt code vmFinal` and the program
genuinely halted (i.e., `code ≠ .outOfCompute ∨ vmFinal.cu ≤ 0`, so `fuel` did not cut off a
still-live execution with remaining CU), then there exist `k ≥ 1` host steps reaching `ms'`
such that `spec.haltRel code vmFinal ms'` holds!

Handles arbitrary multi-block CFGs, diamond joins, backward loop edges (`ja -k`, `jcc -k`),
early exits, and Solana CU exhaustion universally. -/
theorem liftLocalStepToWholeCfg_sound {MState : Type} {M : HostMachine MState}
    {prog : VerifiedProgram} {sys : SyscallHandler}
    (spec : PcMapSimSpec M prog sys)
    (fuel : Nat) (vm : VmState) (ms : MState)
    {code : ExitCode} {vmFinal : VmState}
    (hpc : M.hostPc ms = spec.pcMap vm.pc)
    (hsim : spec.simRel vm ms)
    (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmFinal)
    (hgenuine : code ≠ .outOfCompute ∨ vmFinal.cu ≤ 0) :
    ∃ (k : Nat) (ms' : MState),
      1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vmFinal ms' := by
  obtain ⟨c', vm', hrun', hdisj⟩ := liftLocalStepToWholeCfg_dichotomy spec fuel vm ms hpc hsim
  rw [hrun] at hrun'
  injection hrun' with hc hvm
  subst hc; subst hvm
  rcases hdisj with hdone | ⟨hcode, k₁, ms₁, _, hsteps₁, hpc₁, hsim₁⟩
  · exact hdone
  · rcases hgenuine with hne | hcu
    · exact absurd hcode hne
    · have hstepOoc : stepInsn prog sys vmFinal = .halt .outOfCompute vmFinal := by
        simp [stepInsn, hcu]
      obtain ⟨k₂, ms₂, hk₂, hsteps₂, hhalt₂⟩ := spec.dispatch_halt hpc₁ hsim₁ hstepOoc
      rw [hcode]
      exact ⟨k₁ + k₂, ms₂, by omega, hsteps₁.trans hsteps₂, hhalt₂⟩

/-! ### 2.2 Basic-Block-at-a-Time Simulation (`GuestSteps` & `BlockSimSpec`) -/

/-- Exact `m`-step guest `Sbpf.stepInsn` trace (used for basic-block-level JIT compilation and
batched per-block Solana CU metering). -/
inductive GuestSteps (prog : VerifiedProgram) (sys : SyscallHandler) :
    Nat → VmState → StepOutcome → Prop where
  | zero (vm : VmState) :
      GuestSteps prog sys 0 vm (.cont vm)
  | stepCont {m : Nat} {vm vm₁ : VmState} {out : StepOutcome} :
      stepInsn prog sys vm = .cont vm₁ →
      GuestSteps prog sys m vm₁ out →
      GuestSteps prog sys (m + 1) vm out
  | stepHalt {vm vm' : VmState} {code : ExitCode} :
      stepInsn prog sys vm = .halt code vm' →
      GuestSteps prog sys 1 vm (.halt code vm')

theorem GuestSteps.runFuel_eq {prog : VerifiedProgram} {sys : SyscallHandler}
    {m : Nat} {vm : VmState} {out : StepOutcome}
    (hsteps : GuestSteps prog sys m vm out) :
    ∀ fuel, m ≤ fuel →
      Sbpf.runFuel prog sys fuel vm =
        match out with
        | .cont vm' => Sbpf.runFuel prog sys (fuel - m) vm'
        | .halt code vm' => .halt code vm' := by
  induction hsteps with
  | zero vm0 =>
    intro fuel _
    simp
  | @stepCont m' vm0 vm1 out' hstep _ ih =>
    intro fuel hle
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Sbpf.runFuel, hstep]
    have hres := ih f (by omega)
    cases out' with
    | cont vm' =>
      have hsub : f + 1 - (m' + 1) = f - m' := by omega
      simpa [hsub] using hres
    | halt code vm' =>
      simpa using hres
  | stepHalt hstep =>
    intro fuel hle
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp [Sbpf.runFuel, hstep]

theorem GuestSteps.runFuel_cont {prog : VerifiedProgram} {sys : SyscallHandler}
    {m fuel : Nat} {vm vm' : VmState}
    (hsteps : GuestSteps prog sys m vm (.cont vm'))
    (hle : m ≤ fuel) :
    Sbpf.runFuel prog sys fuel vm = Sbpf.runFuel prog sys (fuel - m) vm' := by
  simpa using hsteps.runFuel_eq fuel hle

theorem GuestSteps.runFuel_halt {prog : VerifiedProgram} {sys : SyscallHandler}
    {m fuel : Nat} {vm vm' : VmState} {code : ExitCode}
    (hsteps : GuestSteps prog sys m vm (.halt code vm'))
    (hle : m ≤ fuel) :
    Sbpf.runFuel prog sys fuel vm = .halt code vm' := by
  simpa using hsteps.runFuel_eq fuel hle

theorem GuestSteps.runFuel_ooc_of_lt {prog : VerifiedProgram} {sys : SyscallHandler}
    {m : Nat} {vm : VmState} {out : StepOutcome}
    (hsteps : GuestSteps prog sys m vm out) :
    ∀ fuel, fuel < m → ∃ vmFinal, Sbpf.runFuel prog sys fuel vm = .halt .outOfCompute vmFinal := by
  induction hsteps with
  | zero _ => intro _ hlt; omega
  | stepCont hstep _ ih =>
    intro fuel hlt
    cases fuel with
    | zero => exact ⟨_, rfl⟩
    | succ f =>
      simp only [Sbpf.runFuel, hstep]
      exact ih f (by omega)
  | stepHalt _ =>
    intro fuel hlt
    cases fuel with
    | zero => exact ⟨_, rfl⟩
    | succ f => omega

/-- **Basic-Block-Level Whole-CFG Simulation Specification (`BlockSimSpec`):**
Allows a JIT backend to simulate an entire basic block (multiple sBPF instructions `m ≥ 1`
with batched CU checking, fused compare-and-branch, or register-cached windows) in one local
diagram between block leaders `pcMap vm.pc → pcMap vm'.pc`! -/
structure BlockSimSpec {MState : Type} (M : HostMachine MState)
    (prog : VerifiedProgram) (sys : SyscallHandler) where
  pcMap        : Nat → BitVec 64
  epilogueAddr : BitVec 64
  simRel       : VmState → MState → Prop
  haltRel      : ExitCode → VmState → MState → Prop
  /-- Local block step diagram: from any block-boundary state `(vm, ms)` at `pcMap vm.pc`,
  either `m ≥ 1` guest steps advance to the next block boundary `(vm', ms')` at `pcMap vm'.pc`
  in `k ≥ 1` host steps, OR `m ≥ 1` guest steps halt at `(code, vm')` matching `haltRel` in
  `k ≥ 1` host steps. -/
  local_block :
    ∀ (vm : VmState) (ms : MState),
      M.hostPc ms = pcMap vm.pc →
      simRel vm ms →
      (∃ (m : Nat) (vm' : VmState) (k : Nat) (ms' : MState),
        1 ≤ m ∧ 1 ≤ k ∧
        GuestSteps prog sys m vm (.cont vm') ∧
        StepN M k ms ms' ∧
        M.hostPc ms' = pcMap vm'.pc ∧
        simRel vm' ms') ∨
      (∃ (m : Nat) (code : ExitCode) (vm' : VmState) (k : Nat) (ms' : MState),
        1 ≤ m ∧ 1 ≤ k ∧
        GuestSteps prog sys m vm (.halt code vm') ∧
        StepN M k ms ms' ∧
        haltRel code vm' ms')

/-- **Universal Basic-Block Whole-CFG & Loop Simulation Theorem (`liftBlockStepToWholeCfg_sound`):**
By strong induction on `fuel`, any `BlockSimSpec` lifts to whole-CFG execution across arbitrary
branches, loops, and batched-CU basic blocks. Whenever `Sbpf.runFuel prog sys fuel vm = .halt code vmFinal`
and the run reaches a genuine block halt within `fuel` steps (`code ≠ .outOfCompute`), the host
reaches `spec.haltRel code vmFinal ms'` in `k ≥ 1` steps! -/
theorem liftBlockStepToWholeCfg_dichotomy {MState : Type} {M : HostMachine MState}
    {prog : VerifiedProgram} {sys : SyscallHandler}
    (spec : BlockSimSpec M prog sys) :
    ∀ (fuel : Nat) (vm : VmState) (ms : MState),
      M.hostPc ms = spec.pcMap vm.pc →
      spec.simRel vm ms →
      ∃ (code : ExitCode) (vmFinal : VmState),
        Sbpf.runFuel prog sys fuel vm = .halt code vmFinal ∧
        ((∃ (k : Nat) (ms' : MState),
            1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vmFinal ms') ∨
         (code = .outOfCompute ∧
          ∃ (k : Nat) (ms' : MState) (rem : Nat) (vmMid : VmState),
            StepN M k ms ms' ∧
            M.hostPc ms' = spec.pcMap vmMid.pc ∧
            spec.simRel vmMid ms' ∧
            Sbpf.runFuel prog sys rem vmMid = .halt .outOfCompute vmFinal)) := by
  intro fuel
  refine Nat.strongRecOn (motive := fun fuel =>
    ∀ (vm : VmState) (ms : MState),
      M.hostPc ms = spec.pcMap vm.pc →
      spec.simRel vm ms →
      ∃ (code : ExitCode) (vmFinal : VmState),
        Sbpf.runFuel prog sys fuel vm = .halt code vmFinal ∧
        ((∃ (k : Nat) (ms' : MState),
            1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vmFinal ms') ∨
         (code = .outOfCompute ∧
          ∃ (k : Nat) (ms' : MState) (rem : Nat) (vmMid : VmState),
            StepN M k ms ms' ∧
            M.hostPc ms' = spec.pcMap vmMid.pc ∧
            spec.simRel vmMid ms' ∧
            Sbpf.runFuel prog sys rem vmMid = .halt .outOfCompute vmFinal))) fuel ?_
  intro fuel ih vm ms hpc hsim
  rcases spec.local_block vm ms hpc hsim with
    ⟨m, vm₁, k₁, ms₁, hmpos, hk₁pos, hguest, hhost, hpc₁, hsim₁⟩ |
    ⟨m, code, vm', k₁, ms₁, hmpos, hk₁pos, hguest, hhost, hhalt⟩
  · by_cases hle : m ≤ fuel
    · have hrun_eq := hguest.runFuel_cont hle
      have hlt : fuel - m < fuel := by omega
      obtain ⟨code, vmFinal, hrun₁, hdisj⟩ := ih (fuel - m) hlt vm₁ ms₁ hpc₁ hsim₁
      refine ⟨code, vmFinal, hrun_eq.trans hrun₁, ?_⟩
      rcases hdisj with ⟨k₂, ms₂, hk₂, hhost₂, hhalt₂⟩ | ⟨hcode, k₂, ms₂, rem, vmMid, hhost₂, hpc₂, hsim₂, hrem⟩
      · exact Or.inl ⟨k₁ + k₂, ms₂, by omega, hhost.trans hhost₂, hhalt₂⟩
      · exact Or.inr ⟨hcode, k₁ + k₂, ms₂, rem, vmMid, hhost.trans hhost₂, hpc₂, hsim₂, hrem⟩
    · obtain ⟨vmFinal, hrun⟩ := hguest.runFuel_ooc_of_lt fuel (by omega)
      exact ⟨.outOfCompute, vmFinal, hrun, Or.inr ⟨rfl, 0, ms, fuel, vm, .zero ms, hpc, hsim, hrun⟩⟩
  · by_cases hle : m ≤ fuel
    · exact ⟨code, vm', hguest.runFuel_halt hle, Or.inl ⟨k₁, ms₁, hk₁pos, hhost, hhalt⟩⟩
    · obtain ⟨vmFinal, hrun⟩ := hguest.runFuel_ooc_of_lt fuel (by omega)
      exact ⟨.outOfCompute, vmFinal, hrun, Or.inr ⟨rfl, 0, ms, fuel, vm, .zero ms, hpc, hsim, hrun⟩⟩

/-- Headline whole-CFG theorem for basic-block-level JIT backends (`BlockSimSpec`). -/
theorem liftBlockStepToWholeCfg_sound {MState : Type} {M : HostMachine MState}
    {prog : VerifiedProgram} {sys : SyscallHandler}
    (spec : BlockSimSpec M prog sys)
    (fuel : Nat) (vm : VmState) (ms : MState)
    {code : ExitCode} {vmFinal : VmState}
    (hpc : M.hostPc ms = spec.pcMap vm.pc)
    (hsim : spec.simRel vm ms)
    (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmFinal)
    (hnotOoc : code ≠ .outOfCompute) :
    ∃ (k : Nat) (ms' : MState),
      1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vmFinal ms' := by
  obtain ⟨c', vm', hrun', hdisj⟩ := liftBlockStepToWholeCfg_dichotomy spec fuel vm ms hpc hsim
  rw [hrun] at hrun'
  injection hrun' with hc hvm
  subst hc; subst hvm
  rcases hdisj with hdone | ⟨hcode, _⟩
  · exact hdone
  · exact absurd hcode hnotOoc

/-! ### 2.3 Optimized `IrProg` Whole-CFG Simulation (`IrPcMapSimSpec`, Supporting `fusedCmpBranch`!) -/

/-- Helper: whenever `stepIr` continues (1-CU `.cont` or 2-CU `.contFused2`), `st.vm.pc < prog.numSlots`. -/
theorem stepIr_cont_pc_lt {prog : IrProg} {sys : SyscallHandler} {st st' : IrState}
    (h : stepIr prog sys st = .cont st' ∨ stepIr prog sys st = .contFused2 st') :
    st.vm.pc < prog.numSlots := by
  unfold stepIr at h
  by_cases hcu : st.vm.cu ≤ 0
  · simp [hcu] at h
  · by_cases hpc : st.vm.pc ≥ prog.numSlots
    · simp [hcu, hpc] at h
    · omega

/-- When the CU meter is exhausted, `stepIr` halts with `.outOfCompute` and the unchanged state. -/
theorem stepIr_halt_ooc_of_cu_le (prog : IrProg) (sys : SyscallHandler) (st : IrState)
    (h : st.vm.cu ≤ 0) : stepIr prog sys st = .halt .outOfCompute st.vm := by
  unfold stepIr; simp [h]

theorem stepFastMemOp_ne_contFused2 (body : FastMemOp) (st : IrState) (nextPc : Nat) (st' : IrState) :
    stepFastMemOp body st nextPc ≠ .contFused2 st' := by
  unfold stepFastMemOp
  cases body <;> simp only <;> split <;> simp

theorem stepSbpfIr_ne_contFused2 (prog : IrProg) (sys : SyscallHandler) (insn : Insn) (st st' : IrState) :
    stepSbpfIr prog sys insn st ≠ .contFused2 st' := by
  unfold stepSbpfIr
  cases insn <;> simp only <;> (repeat' split) <;> simp

/-- A fused 2-CU branch only continues when the meter is still positive after its first CU. -/
theorem stepIr_contFused2_cu_pos {prog : IrProg} {sys : SyscallHandler} {st st' : IrState}
    (h : stepIr prog sys st = .contFused2 st') : ¬ st.vm.cu - 1 ≤ 0 := by
  unfold stepIr at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i op _
  cases op with
  | sbpf insn => exact absurd h (stepSbpfIr_ne_contFused2 _ _ _ _ _)
  | fusedCmpBranch fb c =>
    simp only at h
    split at h
    · simp at h
    split at h
    · simp at h
    · assumption
  | checkedWindow => exact absurd h (stepFastMemOp_ne_contFused2 _ _ _ _)
  | fastMemLoad => exact absurd h (stepFastMemOp_ne_contFused2 _ _ _ _)
  | fastMemStoreReg => exact absurd h (stepFastMemOp_ne_contFused2 _ _ _ _)
  | fastMemStoreImm => exact absurd h (stepFastMemOp_ne_contFused2 _ _ _ _)
  | _ => simp only at h; (repeat' split at h) <;> simp at h

/-- **Stuttering `IrProg` simulation specification (`IrSimSpec`).**

The host position is part of `simRel` rather than a function of the guest pc, and a continuing
IR step may be matched by zero host steps. This is what a block-granular emitter needs: the
shipped emitters charge a whole block's CU with one instruction, fuse several IR ops into one
host instruction, and give one guest pc several host addresses (hot path, cold slow path,
`callx` landing). A relation that keeps the host at the start of the current emission unit while
the IR walks through it, and lets the host run the whole unit on the unit's last IR step,
satisfies these obligations. Halting still requires at least one host step (the epilogue). -/
structure IrSimSpec {MState : Type} (M : HostMachine MState)
    (prog : IrProg) (sys : SyscallHandler) where
  simRel  : IrState → MState → Prop
  haltRel : ExitCode → VmState → MState → Prop
  local_cont :
    ∀ (st : IrState) (ms : MState) (st' : IrState),
      st.vm.pc < prog.numSlots →
      IrStateValid st →
      simRel st ms →
      stepIr prog sys st = .cont st' →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ simRel st' ms'
  local_contFused2 :
    ∀ (st : IrState) (ms : MState) (st' : IrState),
      st.vm.pc < prog.numSlots →
      IrStateValid st →
      simRel st ms →
      stepIr prog sys st = .contFused2 st' →
      ∃ (k : Nat) (ms' : MState), StepN M k ms ms' ∧ simRel st' ms'
  local_halt :
    ∀ (st : IrState) (ms : MState) (code : ExitCode) (vm' : VmState),
      IrStateValid st →
      simRel st ms →
      stepIr prog sys st = .halt code vm' →
      ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ haltRel code vm' ms'

/-- **Whole-run dichotomy for `IrSimSpec`.** Every IR run either ends in a halt the host matches
(any exit code, including a CU-meter `.outOfCompute`), or the interpreter's *fuel* ran out while
the CU meter was still positive, in which case the host is in sync at the cut-off state.
The second case is exactly fuel truncation: a run that exhausts the CU meter is in the first. -/
theorem IrSimSpec.dichotomy {MState : Type} {M : HostMachine MState}
    {prog : IrProg} {sys : SyscallHandler} (spec : IrSimSpec M prog sys) :
    ∀ (fuel : Nat) (st : IrState) (ms : MState),
      IrStateValid st →
      spec.simRel st ms →
      ∃ (code : ExitCode) (vmFinal : VmState),
        runIrState prog sys fuel st = .halt code vmFinal ∧
        ((∃ (k : Nat) (ms' : MState),
            1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vmFinal ms') ∨
         (code = .outOfCompute ∧ ¬ vmFinal.cu ≤ 0 ∧
          ∃ (k : Nat) (ms' : MState) (stMid : IrState),
            StepN M k ms ms' ∧ IrStateValid stMid ∧ spec.simRel stMid ms' ∧
            (vmFinal = stMid.vm ∨
             vmFinal = { stMid.vm with cu := stMid.vm.cu - 1, pc := stMid.vm.pc + 1 }))) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ih =>
  intro st ms hval hsim
  cases fuel with
  | zero =>
    by_cases hcu : st.vm.cu ≤ 0
    · obtain ⟨k, ms', hk, hsteps, hhalt⟩ :=
        spec.local_halt st ms .outOfCompute st.vm hval hsim (stepIr_halt_ooc_of_cu_le prog sys st hcu)
      exact ⟨.outOfCompute, st.vm, rfl, Or.inl ⟨k, ms', hk, hsteps, hhalt⟩⟩
    · exact ⟨.outOfCompute, st.vm, rfl,
        Or.inr ⟨rfl, hcu, 0, ms, st, .zero ms, hval, hsim, Or.inl rfl⟩⟩
  | succ n =>
    cases hstep : stepIr prog sys st with
    | halt code vm' =>
      obtain ⟨k, ms', hk, hsteps, hhalt⟩ := spec.local_halt st ms code vm' hval hsim hstep
      exact ⟨code, vm', by simp [runIrState, hstep], Or.inl ⟨k, ms', hk, hsteps, hhalt⟩⟩
    | cont st₁ =>
      have hlt := stepIr_cont_pc_lt (Or.inl hstep)
      have hval₁ := (stepIr_preserves_valid prog sys hval).1 hstep
      obtain ⟨k₁, ms₁, hsteps₁, hsim₁⟩ := spec.local_cont st ms st₁ hlt hval hsim hstep
      obtain ⟨code, vmFinal, hrun, hdisj⟩ := ih n (Nat.lt_succ_self n) st₁ ms₁ hval₁ hsim₁
      refine ⟨code, vmFinal, by simp [runIrState, hstep, hrun], ?_⟩
      rcases hdisj with ⟨k₂, ms₂, hk₂, hsteps₂, hhalt₂⟩ | ⟨hcode, hcu, k₂, ms₂, stMid, hsteps₂, hval₂, hsim₂, hvmEq⟩
      · exact Or.inl ⟨k₁ + k₂, ms₂, by omega, hsteps₁.trans hsteps₂, hhalt₂⟩
      · exact Or.inr ⟨hcode, hcu, k₁ + k₂, ms₂, stMid, hsteps₁.trans hsteps₂, hval₂, hsim₂, hvmEq⟩
    | contFused2 st₁ =>
      cases n with
      | zero =>
        exact ⟨.outOfCompute, { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 },
          by simp [runIrState, hstep],
          Or.inr ⟨rfl, stepIr_contFused2_cu_pos hstep, 0, ms, st, .zero ms, hval, hsim, Or.inr rfl⟩⟩
      | succ m =>
        have hlt := stepIr_cont_pc_lt (Or.inr hstep)
        have hval₁ := (stepIr_preserves_valid prog sys hval).2 hstep
        obtain ⟨k₁, ms₁, hsteps₁, hsim₁⟩ := spec.local_contFused2 st ms st₁ hlt hval hsim hstep
        obtain ⟨code, vmFinal, hrun, hdisj⟩ := ih m (by omega) st₁ ms₁ hval₁ hsim₁
        refine ⟨code, vmFinal, by simp [runIrState, hstep, hrun], ?_⟩
        rcases hdisj with ⟨k₂, ms₂, hk₂, hsteps₂, hhalt₂⟩ | ⟨hcode, hcu, k₂, ms₂, stMid, hsteps₂, hval₂, hsim₂, hvmEq⟩
        · exact Or.inl ⟨k₁ + k₂, ms₂, by omega, hsteps₁.trans hsteps₂, hhalt₂⟩
        · exact Or.inr ⟨hcode, hcu, k₁ + k₂, ms₂, stMid, hsteps₁.trans hsteps₂, hval₂, hsim₂, hvmEq⟩

/-- **Whole-run soundness for `IrSimSpec`, `.outOfCompute` included.** Whenever the IR run halts
with `code` and the halt is not a fuel truncation (`code ≠ .outOfCompute`, or the CU meter is
exhausted: `vmFinal.cu ≤ 0`), the host reaches `haltRel code vmFinal` in `k ≥ 1` steps. A CU-meter
`.outOfCompute` is matched like any other halt. -/
theorem IrSimSpec.sound {MState : Type} {M : HostMachine MState}
    {prog : IrProg} {sys : SyscallHandler} (spec : IrSimSpec M prog sys)
    (fuel : Nat) (vm : VmState) (ms : MState)
    {code : ExitCode} {vmFinal : VmState}
    (hsim : spec.simRel { vm := vm } ms)
    (hrun : runIrFuel prog sys fuel vm = .halt code vmFinal)
    (hgenuine : code ≠ .outOfCompute ∨ vmFinal.cu ≤ 0) :
    ∃ (k : Nat) (ms' : MState), 1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vmFinal ms' := by
  obtain ⟨c', vm', hrun', hdisj⟩ := spec.dichotomy fuel { vm := vm } ms (irStateValid_init vm) hsim
  unfold runIrFuel at hrun
  rw [hrun] at hrun'
  injection hrun' with hc hvm
  subst hc; subst hvm
  rcases hdisj with hdone | ⟨hcode, hcu, _⟩
  · exact hdone
  · rcases hgenuine with h | h
    · exact absurd hcode h
    · exact absurd h hcu


/-- **Optimized `IrProg` Factored `pcMap` Simulation Specification (`IrPcMapSimSpec`):**
Directly targets the output of `Trjitt.Pass.Pipeline.optimizeSbpf` (`peephole >>> windowedRce >>> dynamicFrame`),
supporting ALL `IrStepOutcome` transitions including 2-CU `fusedCmpBranch` (`.contFused2`),
`checkedWindow`/`fastMem*`, and `frameBump`/`fastStack*`! -/
structure IrPcMapSimSpec {MState : Type} (M : HostMachine MState)
    (prog : IrProg) (sys : SyscallHandler) where
  pcMap        : Nat → BitVec 64
  epilogueAddr : BitVec 64
  simRel       : IrState → MState → Prop
  haltRel      : ExitCode → VmState → MState → Prop
  /-- Standard 1-fuel IR step (`stepIr = .cont st'`). -/
  local_cont :
    ∀ (st : IrState) (ms : MState) (st' : IrState),
      st.vm.pc < prog.numSlots →
      M.hostPc ms = pcMap st.vm.pc →
      IrStateValid st →
      simRel st ms →
      stepIr prog sys st = .cont st' →
      ∃ (k : Nat) (ms' : MState),
        1 ≤ k ∧ StepN M k ms ms' ∧ M.hostPc ms' = pcMap st'.vm.pc ∧ simRel st' ms'
  /-- Fused 2-CU compare-and-branch IR step (`stepIr = .contFused2 st'`). -/
  local_contFused2 :
    ∀ (st : IrState) (ms : MState) (st' : IrState),
      st.vm.pc < prog.numSlots →
      M.hostPc ms = pcMap st.vm.pc →
      IrStateValid st →
      simRel st ms →
      stepIr prog sys st = .contFused2 st' →
      ∃ (k : Nat) (ms' : MState),
        1 ≤ k ∧ StepN M k ms ms' ∧ M.hostPc ms' = pcMap st'.vm.pc ∧ simRel st' ms'
  /-- Any IR halt (`stepIr = .halt code vm'`, in-bounds or overrun). -/
  local_halt :
    ∀ (st : IrState) (ms : MState) (code : ExitCode) (vm' : VmState),
      M.hostPc ms = pcMap st.vm.pc →
      IrStateValid st →
      simRel st ms →
      stepIr prog sys st = .halt code vm' →
      ∃ (k : Nat) (ms' : MState),
        1 ≤ k ∧ StepN M k ms ms' ∧ haltRel code vm' ms'

/-- Every factored `pcMap` spec is a stuttering spec whose relation pins the host pc. -/
def IrPcMapSimSpec.toIrSimSpec {MState : Type} {M : HostMachine MState}
    {prog : IrProg} {sys : SyscallHandler} (spec : IrPcMapSimSpec M prog sys) :
    IrSimSpec M prog sys where
  simRel st ms := M.hostPc ms = spec.pcMap st.vm.pc ∧ spec.simRel st ms
  haltRel := spec.haltRel
  local_cont st ms st' hlt hval hsim hstep := by
    obtain ⟨k, ms', _, hsteps, hpc', hsim'⟩ := spec.local_cont st ms st' hlt hsim.1 hval hsim.2 hstep
    exact ⟨k, ms', hsteps, hpc', hsim'⟩
  local_contFused2 st ms st' hlt hval hsim hstep := by
    obtain ⟨k, ms', _, hsteps, hpc', hsim'⟩ :=
      spec.local_contFused2 st ms st' hlt hsim.1 hval hsim.2 hstep
    exact ⟨k, ms', hsteps, hpc', hsim'⟩
  local_halt st ms code vm' hval hsim hstep := spec.local_halt st ms code vm' hsim.1 hval hsim.2 hstep

/-- Universal `IrProg` whole-CFG forward simulation dichotomy (strong induction on `fuel` to
handle both 1-fuel `.cont` and 2-fuel `.contFused2` transitions cleanly). -/
theorem liftIrLocalStepToWholeCfg_dichotomy {MState : Type} {M : HostMachine MState}
    {prog : IrProg} {sys : SyscallHandler}
    (spec : IrPcMapSimSpec M prog sys) :
    ∀ (fuel : Nat) (st : IrState) (ms : MState),
      M.hostPc ms = spec.pcMap st.vm.pc →
      IrStateValid st →
      spec.simRel st ms →
      ∃ (code : ExitCode) (vmFinal : VmState),
        runIrState prog sys fuel st = .halt code vmFinal ∧
        ((∃ (k : Nat) (ms' : MState),
            1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vmFinal ms') ∨
         (code = .outOfCompute ∧
          ∃ (k : Nat) (ms' : MState) (stMid : IrState),
            StepN M k ms ms' ∧
            M.hostPc ms' = spec.pcMap stMid.vm.pc ∧
            IrStateValid stMid ∧
            spec.simRel stMid ms' ∧
            (vmFinal = stMid.vm ∨ vmFinal = { stMid.vm with cu := stMid.vm.cu - 1, pc := stMid.vm.pc + 1 }))) := by
  intro fuel st ms hpc hval hsim
  obtain ⟨code, vmFinal, hrun, hdisj⟩ := spec.toIrSimSpec.dichotomy fuel st ms hval ⟨hpc, hsim⟩
  refine ⟨code, vmFinal, hrun, ?_⟩
  rcases hdisj with h | ⟨hcode, _, k, ms', stMid, hsteps, hval', ⟨hpc', hsim'⟩, hvm⟩
  · exact Or.inl h
  · exact Or.inr ⟨hcode, k, ms', stMid, hsteps, hpc', hval', hsim', hvm⟩

/-- **Universal Optimized `IrProg` Whole-CFG Simulation Theorem (`liftIrLocalStepToWholeCfg_sound`):**
For ALL `fuel : Nat` and ALL `vm : VmState`, whenever `runIrFuel prog sys fuel vm = .halt code vmFinal`
and the halt is not a fuel truncation (`code ≠ .outOfCompute` or the CU meter is exhausted), the host
machine executes `k ≥ 1` steps to `ms'` satisfying `spec.haltRel code vmFinal ms'`. -/
theorem liftIrLocalStepToWholeCfg_sound {MState : Type} {M : HostMachine MState}
    {prog : IrProg} {sys : SyscallHandler}
    (spec : IrPcMapSimSpec M prog sys)
    (fuel : Nat) (vm : VmState) (ms : MState)
    {code : ExitCode} {vmFinal : VmState}
    (hpc : M.hostPc ms = spec.pcMap vm.pc)
    (hsim : spec.simRel { vm := vm } ms)
    (hrun : runIrFuel prog sys fuel vm = .halt code vmFinal)
    (hgenuine : code ≠ .outOfCompute ∨ vmFinal.cu ≤ 0) :
    ∃ (k : Nat) (ms' : MState),
      1 ≤ k ∧ StepN M k ms ms' ∧ spec.haltRel code vmFinal ms' :=
  spec.toIrSimSpec.sound fuel vm ms ⟨hpc, hsim⟩ hrun hgenuine

/-- **Composed Optimizer + Whole-CFG Backend Theorem (`optimizeSbpf_compose_irWholeCfg_sound`):**
Composes `Trjitt.Pass.Pipeline.optimizeSbpf_sound` (`peephole >>> windowedRce >>> dynamicFrame`)
directly with `liftIrLocalStepToWholeCfg_sound`: if the original unoptimized sBPF program
`prog : VerifiedProgram` halts with `(code, vmOrig)` (not a fuel truncation), then ANY backend
simulating `optimizeSbpf prog` reaches `ms'` in `k ≥ 1` host steps matching an IR final state
`vmOpt` with the EXACT same `code`, `pc`, `cu`, `frames`, `mem`, and (on `.ok`) return value `r0`! -/
theorem optimizeSbpf_compose_irWholeCfg_sound {MState : Type} {M : HostMachine MState}
    (prog : VerifiedProgram) {sys : SyscallHandler} (hsys : SyscallWf sys)
    (spec : IrPcMapSimSpec M (optimizeSbpf prog) sys)
    (fuel : Nat) (vm : VmState) (hwf : RegsWf vm) (ms : MState)
    {code : ExitCode} {vmOrig : VmState}
    (hpc : M.hostPc ms = spec.pcMap vm.pc)
    (hsim : spec.simRel { vm := vm } ms)
    (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmOrig)
    (hgenuine : code ≠ .outOfCompute ∨ vmOrig.cu ≤ 0) :
    ∃ (vmOpt : VmState) (k : Nat) (ms' : MState),
      1 ≤ k ∧
      StepN M k ms ms' ∧
      spec.haltRel code vmOpt ms' ∧
      vmOpt.pc = vmOrig.pc ∧
      vmOpt.cu = vmOrig.cu ∧
      vmOpt.frames = vmOrig.frames ∧
      vmOpt.mem = vmOrig.mem ∧
      (code = .ok → vmOpt.getReg 0 = vmOrig.getReg 0) := by
  obtain ⟨vmOpt, hrunOpt, hpcEq, hcuEq, hfrEq, hmemEq, hr0Eq⟩ :=
    optimizeSbpf_preserves_halt prog hsys fuel vm hwf hrun
  obtain ⟨k, ms', hk, hsteps, hhalt⟩ :=
    liftIrLocalStepToWholeCfg_sound spec fuel vm ms hpc hsim hrunOpt (hcuEq ▸ hgenuine)
  exact ⟨vmOpt, k, ms', hk, hsteps, hhalt, hpcEq, hcuEq, hfrEq, hmemEq, hr0Eq⟩

/-! ## 3. Authoritative Host Machine Instantiations -/

/-! ### 3.1 Unmodified `leanprover/LNSym` ARMv8-A (`Arm.stepi` / `Arm.run`) -/

/-- Authoritative unmodified `leanprover/LNSym` ARMv8-A host machine (`Arm.stepi` / `Arm.run`). -/
def lnsymHostMachine : HostMachine ArmState where
  hostPc := fun s => r .PC s
  step   := fun s s' => s' = stepi s

theorem stepN_lnsym_iff (k : Nat) (s s' : ArmState) :
    StepN lnsymHostMachine k s s' ↔ s' = run k s := by
  constructor
  · intro h
    induction h with
    | zero _ => rfl
    | succ hstep _ ih =>
      simp only [lnsymHostMachine] at hstep
      rw [run_opener_general, ← hstep]
      exact ih
  · intro h
    induction k generalizing s with
    | zero =>
      simp only [run_opener_zero] at h
      subst h
      exact .zero _
    | succ n ih =>
      rw [run_opener_general] at h
      exact .succ rfl (ih (stepi s) h)

/-- Whole-CFG sBPF simulation instantiated directly on unmodified `LNSym` `Arm.run`. -/
theorem lnsym_wholeCfg_sound {prog : VerifiedProgram} {sys : SyscallHandler}
    (spec : PcMapSimSpec lnsymHostMachine prog sys)
    (fuel : Nat) (vm : VmState) (s : ArmState)
    {code : ExitCode} {vmFinal : VmState}
    (hpc : r .PC s = spec.pcMap vm.pc)
    (hsim : spec.simRel vm s)
    (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmFinal)
    (hgenuine : code ≠ .outOfCompute ∨ vmFinal.cu ≤ 0) :
    ∃ k : Nat, 1 ≤ k ∧ spec.haltRel code vmFinal (run k s) := by
  obtain ⟨k, s', hk, hsteps, hhalt⟩ :=
    liftLocalStepToWholeCfg_sound spec fuel vm s hpc hsim hrun hgenuine
  rw [stepN_lnsym_iff] at hsteps
  subst hsteps
  exact ⟨k, hk, hhalt⟩

/-- Whole-CFG optimized `IrProg` simulation instantiated on unmodified `LNSym` `Arm.run`. -/
theorem lnsym_irWholeCfg_sound {prog : IrProg} {sys : SyscallHandler}
    (spec : IrPcMapSimSpec lnsymHostMachine prog sys)
    (fuel : Nat) (vm : VmState) (s : ArmState)
    {code : ExitCode} {vmFinal : VmState}
    (hpc : r .PC s = spec.pcMap vm.pc)
    (hsim : spec.simRel { vm := vm } s)
    (hrun : runIrFuel prog sys fuel vm = .halt code vmFinal)
    (hgenuine : code ≠ .outOfCompute ∨ vmFinal.cu ≤ 0) :
    ∃ k : Nat, 1 ≤ k ∧ spec.haltRel code vmFinal (run k s) := by
  obtain ⟨k, s', hk, hsteps, hhalt⟩ :=
    liftIrLocalStepToWholeCfg_sound spec fuel vm s hpc hsim hrun hgenuine
  rw [stepN_lnsym_iff] at hsteps
  subst hsteps
  exact ⟨k, hk, hhalt⟩

/-- Basic-block whole-CFG simulation instantiated on unmodified `LNSym` `Arm.run`. -/
theorem lnsym_blockWholeCfg_sound {prog : VerifiedProgram} {sys : SyscallHandler}
    (spec : BlockSimSpec lnsymHostMachine prog sys)
    (fuel : Nat) (vm : VmState) (s : ArmState)
    {code : ExitCode} {vmFinal : VmState}
    (hpc : r .PC s = spec.pcMap vm.pc)
    (hsim : spec.simRel vm s)
    (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmFinal)
    (hnotOoc : code ≠ .outOfCompute) :
    ∃ k : Nat, 1 ≤ k ∧ spec.haltRel code vmFinal (run k s) := by
  obtain ⟨k, s', hk, hsteps, hhalt⟩ :=
    liftBlockStepToWholeCfg_sound spec fuel vm s hpc hsim hrun hnotOoc
  rw [stepN_lnsym_iff] at hsteps
  subst hsteps
  exact ⟨k, hk, hhalt⟩

/-! ### 3.2 Extended ARMv8-A (`Arm64Encoder.stepi_arm64` / `run_arm64`) -/

/-- Extended ARMv8-A host machine (`LNSym` + DDI 0487 `UDIV`/`SDIV`/`MSUB`). -/
def arm64HostMachine : HostMachine ArmState where
  hostPc := fun s => r .PC s
  step   := fun s s' => s' = stepi_arm64 s

theorem stepN_arm64_iff (k : Nat) (s s' : ArmState) :
    StepN arm64HostMachine k s s' ↔ s' = run_arm64 k s := by
  constructor
  · intro h
    induction h with
    | zero _ => rfl
    | succ hstep _ ih =>
      simp only [arm64HostMachine] at hstep
      rw [run_arm64_succ, ← hstep]
      exact ih
  · intro h
    induction k generalizing s with
    | zero =>
      simp only [run_arm64_zero] at h
      subst h
      exact .zero _
    | succ n ih =>
      rw [run_arm64_succ] at h
      exact .succ rfl (ih (stepi_arm64 s) h)

/-- Whole-CFG sBPF simulation instantiated on `Arm64Encoder.run_arm64`. -/
theorem arm64_wholeCfg_sound {prog : VerifiedProgram} {sys : SyscallHandler}
    (spec : PcMapSimSpec arm64HostMachine prog sys)
    (fuel : Nat) (vm : VmState) (s : ArmState)
    {code : ExitCode} {vmFinal : VmState}
    (hpc : r .PC s = spec.pcMap vm.pc)
    (hsim : spec.simRel vm s)
    (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmFinal)
    (hgenuine : code ≠ .outOfCompute ∨ vmFinal.cu ≤ 0) :
    ∃ k : Nat, 1 ≤ k ∧ spec.haltRel code vmFinal (run_arm64 k s) := by
  obtain ⟨k, s', hk, hsteps, hhalt⟩ :=
    liftLocalStepToWholeCfg_sound spec fuel vm s hpc hsim hrun hgenuine
  rw [stepN_arm64_iff] at hsteps
  subst hsteps
  exact ⟨k, hk, hhalt⟩

/-- Whole-CFG optimized `IrProg` simulation instantiated on `Arm64Encoder.run_arm64`. -/
theorem arm64_irWholeCfg_sound {prog : IrProg} {sys : SyscallHandler}
    (spec : IrPcMapSimSpec arm64HostMachine prog sys)
    (fuel : Nat) (vm : VmState) (s : ArmState)
    {code : ExitCode} {vmFinal : VmState}
    (hpc : r .PC s = spec.pcMap vm.pc)
    (hsim : spec.simRel { vm := vm } s)
    (hrun : runIrFuel prog sys fuel vm = .halt code vmFinal)
    (hgenuine : code ≠ .outOfCompute ∨ vmFinal.cu ≤ 0) :
    ∃ k : Nat, 1 ≤ k ∧ spec.haltRel code vmFinal (run_arm64 k s) := by
  obtain ⟨k, s', hk, hsteps, hhalt⟩ :=
    liftIrLocalStepToWholeCfg_sound spec fuel vm s hpc hsim hrun hgenuine
  rw [stepN_arm64_iff] at hsteps
  subst hsteps
  exact ⟨k, hk, hhalt⟩

/-! ### 3.3 `CostedIsa` (`lnsymCostedIsa`) + W^X / `flushIcache` Multi-Word Arena Publication -/

/-- Host machine wrapper for ANY authoritative `CostedIsa Regs`: every step requires
`I.step s = some s'` (passing W^X `readExec` and `icacheClean` checks with ZERO traps!). -/
def costedIsaHostMachine {Regs : Type} (I : CostedIsa Regs) : HostMachine (ProcState Regs) where
  hostPc := fun s => BitVec.ofNat 64 s.pc
  step   := fun s s' => I.step s = some s'

/-- Every `StepN (costedIsaHostMachine I) k s s'` corresponds to exact trap-free `I.after k s = s'`,
preserves the W^X page table `pages`, and preserves all memory outside `readWrite` pages! -/
theorem stepN_costedIsa_after {Regs : Type} (I : CostedIsa Regs)
    {k : Nat} {s s' : ProcState Regs}
    (h : StepN (costedIsaHostMachine I) k s s') :
    I.after k s = s' ∧
    s'.pages = s.pages ∧
    FramePreserved (fun a => s.pages (pageOf a) = some .readWrite) s.mem s'.mem := by
  induction h with
  | zero s₀ =>
    exact ⟨rfl, rfl, FramePreserved.refl _ _⟩
  | @succ n s₀ s₁ s₂ hstep _ ih =>
    obtain ⟨hafter, hpages, hframe⟩ := ih
    have hst : I.step s₀ = some s₁ := hstep
    have hp01 : s₁.pages = s₀.pages := I.step_preserves_pages hst
    have hf01 : FramePreserved (fun a => s₀.pages (pageOf a) = some .readWrite) s₀.mem s₁.mem :=
      I.step_preserves_nonWritable hst
    refine ⟨?_, hpages.trans hp01, ?_⟩
    · simp only [CostedIsa.after, hst, hafter]
    · have hf12 : FramePreserved (fun a => s₀.pages (pageOf a) = some .readWrite) s₁.mem s₂.mem := by
        intro a ha
        exact hframe a (by rw [hp01]; exact ha)
      exact hf01.trans hf12

/-- Write a contiguous byte slice `bs` into `s` starting at `base` using W^X-checked `writeByte?`. -/
def writeBytesAux {Regs : Type} (base : Nat) (bs : ByteArray) :
    Nat → ProcState Regs → Option (ProcState Regs)
  | 0, s => some s
  | n + 1, s =>
    match writeBytesAux base bs n s with
    | none => none
    | some s₁ =>
      if h : n < bs.size then
        s₁.writeByte? (base + n) bs[n]
      else
        some s₁

/-- Write an entire emitted JIT code buffer `bs` into `readWrite` arena pages starting at `base`. -/
def writeBytes? {Regs : Type} (s : ProcState Regs) (base : Nat) (bs : ByteArray) :
    Option (ProcState Regs) :=
  writeBytesAux base bs bs.size s

/-- Apply `mprotect?` to a list of page indices. -/
def mprotectPages? {Regs : Type} (s : ProcState Regs) (pages : List Nat) (rp : RawPerm) :
    Option (ProcState Regs) :=
  pages.foldlM (fun st pg => st.mprotect? pg rp) s

/-- Full W^X + I-cache JIT code publication pipeline:
1. Emit machine-code bytes into `readWrite` arena via `writeBytes?` (marks bytes dirty in I-cache).
2. Flip every covered page in `[pageOf base .. pageOf (base + bs.size - 1)]` to `readExec` (`R+X`,
   never `RWX`) via `mprotectPages?`.
3. Execute explicit instruction-cache coherence flush `flushIcache base bs.size`. -/
def publishWithoutFlush? {Regs : Type} (s : ProcState Regs) (base : Nat) (bs : ByteArray) :
    Option (ProcState Regs) := do
  let s₁ ← writeBytes? s base bs
  if bs.size = 0 then
    pure s₁
  else
    let firstPage := pageOf base
    let lastPage  := pageOf (base + bs.size - 1)
    let pageList  := (List.range (lastPage - firstPage + 1)).map (fun k => firstPage + k)
    mprotectPages? s₁ pageList ⟨true, false, true⟩

def publishAndFlush? {Regs : Type} (s : ProcState Regs) (base : Nat) (bs : ByteArray) :
    Option (ProcState Regs) := do
  let s₂ ← publishWithoutFlush? s base bs
  pure (s₂.flushIcache base bs.size)

private theorem writeBytesAux_props {Regs : Type} (base : Nat) (bs : ByteArray) :
    ∀ (n : Nat) (hn : n ≤ bs.size) (s s' : ProcState Regs),
      writeBytesAux base bs n s = some s' →
      s'.pc = s.pc ∧
      s'.pages = s.pages ∧
      (∀ i (hi : i < n), s'.mem (base + i) = bs[i]'(by omega)) ∧
      (∀ i, i < n → s'.icacheClean (base + i) = false) ∧
      FramePreserved (fun a => base ≤ a ∧ a < base + n) s.mem s'.mem := by
  intro n
  induction n with
  | zero =>
    intro _ s s' h
    simp only [writeBytesAux, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ hi => absurd hi (Nat.not_lt_zero _), FramePreserved.refl _ _⟩
  | succ k ih =>
    intro hle s s' h
    simp only [writeBytesAux] at h
    cases hprev : writeBytesAux base bs k s with
    | none => simp [hprev] at h
    | some s₁ =>
      have hklt : k < bs.size := by omega
      simp only [hprev, hklt, ↓reduceDIte] at h
      obtain ⟨hpc₁, hpg₁, hmem₁, hdir₁, hfr₁⟩ := ih (by omega) s s₁ hprev
      have hwb := h
      unfold ProcState.writeByte? at h
      split at h
      · injection h with h; subst h
        refine ⟨hpc₁, hpg₁, ?_, ?_, ?_⟩
        · intro i hi
          by_cases hik : i = k
          · subst hik; simp
          · have hne : base + i ≠ base + k := by omega
            have hbeq : (base + i == base + k) = false := beq_false_of_ne hne
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            exact hmem₁ i (by omega)
        · intro i hi
          by_cases hik : i = k
          · subst hik; simp
          · have hne : base + i ≠ base + k := by omega
            have hbeq : (base + i == base + k) = false := beq_false_of_ne hne
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            exact hdir₁ i (by omega)
        · intro a ha
          have hne : a ≠ base + k := by omega
          have hbeq : (a == base + k) = false := beq_false_of_ne hne
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          exact hfr₁ a (by omega)
      · cases h

private theorem mprotectPages?_props {Regs : Type} (rp : RawPerm) (perm : PagePerm)
    (hperm : PagePerm.ofRaw? rp = some perm) :
    ∀ (ps : List Nat) (s s' : ProcState Regs),
      mprotectPages? s ps rp = some s' →
      s'.pc = s.pc ∧
      s'.mem = s.mem ∧
      s'.icacheClean = s.icacheClean ∧
      (∀ p, p ∈ ps → s'.pages p = some perm) ∧
      (∀ p, p ∉ ps → s'.pages p = s.pages p) := by
  intro ps
  induction ps with
  | nil =>
    intro s s' h
    simp only [mprotectPages?, List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, fun _ hm => (by cases hm), fun _ _ => rfl⟩
  | cons hd tl ih =>
    intro s s' h
    simp only [mprotectPages?, List.foldlM_cons, bind, Option.bind] at h
    cases hstep : s.mprotect? hd rp with
    | none => simp [hstep] at h
    | some s₁ =>
      simp only [hstep] at h
      obtain ⟨hpc₂, hmem₂, hcl₂, hin₂, hout₂⟩ := ih s₁ s' h
      have hm1 := hstep
      unfold ProcState.mprotect? at hstep
      cases hpg : s.pages hd with
      | none => simp [hpg] at hstep
      | some _ =>
        simp only [hpg, hperm, Option.some.injEq] at hstep
        subst hstep
        refine ⟨hpc₂, hmem₂, hcl₂, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | htl
          · by_cases hmem : p ∈ tl
            · exact hin₂ p hmem
            · rw [hout₂ p hmem]; simp
          · exact hin₂ p htl
        · intro p hp
          have hne : p ≠ hd := fun heq => hp (List.mem_cons.mpr (Or.inl heq))
          have hnt : p ∉ tl := fun htl => hp (List.mem_cons.mpr (Or.inr htl))
          rw [hout₂ p hnt]
          have hbeq : (p == hd) = false := beq_false_of_ne hne
          simp [hbeq]

/-- **Multi-Word Arena Publication Theorem (`publishAndFlush?_enables_fetch`):**
Publishing emitted machine code `bs` into RW arena pages at `base`, flipping those pages to RX
via `mprotectPages?`, and executing `flushIcache base bs.size` establishes:
1. `bytesAt s'.mem base bs` (exact machine-code bytes installed),
2. `rangeExecutable s'.pages base bs.size` (every byte on a `readExec` page),
3. `rangeClean s'.icacheClean base bs.size` (every byte clean in the instruction cache), and
4. `FramePreserved` outside `[base, base + bs.size)`. -/
theorem publishAndFlush?_enables_fetch {Regs : Type} {s s' : ProcState Regs}
    {base : Nat} {bs : ByteArray}
    (hpub : publishAndFlush? s base bs = some s') :
    bytesAt s'.mem base bs ∧
    rangeExecutable s'.pages base bs.size ∧
    rangeClean s'.icacheClean base bs.size ∧
    FramePreserved (fun a => base ≤ a ∧ a < base + bs.size) s.mem s'.mem := by
  unfold publishAndFlush? publishWithoutFlush? at hpub
  simp only [bind, Option.bind, pure] at hpub
  cases hw : writeBytes? s base bs with
  | none => simp [hw] at hpub
  | some s₁ =>
    simp only [hw] at hpub
    obtain ⟨_, _, hmem₁, _, hfr₁⟩ := writeBytesAux_props base bs bs.size (Nat.le_refl _) s s₁ hw
    by_cases hsz : bs.size = 0
    · simp only [hsz, ↓reduceIte, Option.some.injEq] at hpub
      subst hpub
      refine ⟨fun i hi => by omega, fun i hi => by omega, fun i hi => by omega, ?_⟩
      simpa [hsz, ProcState.flushIcache] using hfr₁
    · simp only [hsz, ↓reduceIte] at hpub
      let firstPage := pageOf base
      let lastPage  := pageOf (base + bs.size - 1)
      let pageList  := (List.range (lastPage - firstPage + 1)).map (fun k => firstPage + k)
      cases hm : mprotectPages? s₁ pageList ⟨true, false, true⟩ with
      | none => simp [firstPage, lastPage, pageList, hm] at hpub
      | some s₂ =>
        simp only [firstPage, lastPage, pageList, hm, Option.some.injEq] at hpub
        subst hpub
        have hrx : PagePerm.ofRaw? ⟨true, false, true⟩ = some .readExec := rfl
        obtain ⟨_, hmem₂, _, hin₂, _⟩ := mprotectPages?_props ⟨true, false, true⟩ .readExec hrx pageList s₁ s₂ hm
        refine ⟨?_, ?_, ProcState.flushIcache_clean s₂ base bs.size, ?_⟩
        · intro i hi
          change s₂.mem (base + i) = bs[i]
          rw [hmem₂]
          exact hmem₁ i hi
        · intro i hi
          change s₂.pages (pageOf (base + i)) = some .readExec
          apply hin₂
          simp only [pageList, List.mem_map, List.mem_range]
          have hlo : pageOf base ≤ pageOf (base + i) :=
            Nat.div_le_div_right (Nat.le_add_right base i)
          have hhi : pageOf (base + i) ≤ pageOf (base + bs.size - 1) :=
            Nat.div_le_div_right (by omega)
          exact ⟨pageOf (base + i) - firstPage, by omega, by omega⟩
        · change FramePreserved (fun a => base ≤ a ∧ a < base + bs.size) s.mem s₂.mem
          rw [hmem₂]
          exact hfr₁

/-- **Missing `flushIcache` Traps Theorem (`publishWithoutFlush?_traps`):**
Writing non-empty emitted machine code `bs` into RW pages and flipping them to RX via
`publishWithoutFlush?` WITHOUT executing `flushIcache` causes `I.step` (including
`lnsymCostedIsa.step`) to TRAP (`= none`) on fetch at `base`! -/
theorem publishWithoutFlush?_traps {Regs : Type} (I : CostedIsa Regs)
    {s s' : ProcState Regs} {bs : ByteArray}
    (hpub : publishWithoutFlush? s s.pc bs = some s')
    (hne : 0 < bs.size)
    (hlen : 0 < I.fetchLen s') :
    I.step s' = none := by
  unfold publishWithoutFlush? at hpub
  simp only [bind, Option.bind, pure] at hpub
  cases hw : writeBytes? s s.pc bs with
  | none => simp [hw] at hpub
  | some s₁ =>
    have hne0 : bs.size ≠ 0 := by omega
    simp only [hw, hne0, ↓reduceIte] at hpub
    obtain ⟨hpc₁, _, _, hdir₁, _⟩ := writeBytesAux_props s.pc bs bs.size (Nat.le_refl _) s s₁ hw
    let firstPage := pageOf s.pc
    let lastPage  := pageOf (s.pc + bs.size - 1)
    let pageList  := (List.range (lastPage - firstPage + 1)).map (fun k => firstPage + k)
    have hrx : PagePerm.ofRaw? ⟨true, false, true⟩ = some .readExec := rfl
    obtain ⟨hpc₂, _, hcl₂, _, _⟩ := mprotectPages?_props ⟨true, false, true⟩ .readExec hrx pageList s₁ s' hpub
    have hpcEq : s'.pc = s.pc := hpc₂.trans hpc₁
    have hdirty : s'.icacheClean (s'.pc + 0) = false := by
      rw [hpcEq, hcl₂]
      exact hdir₁ 0 hne
    exact I.dirtyIcache_traps s' 0 hlen hdirty

/-- Whole-CFG simulation instantiated directly on `lnsymCostedIsa` (`CostedIsa.after` with
exact W^X frame preservation and zero traps!). -/
theorem lnsymCostedIsa_wholeCfg_sound (lat : CacheLatency)
    {prog : VerifiedProgram} {sys : SyscallHandler}
    (spec : PcMapSimSpec (costedIsaHostMachine (lnsymCostedIsa lat)) prog sys)
    (fuel : Nat) (vm : VmState) (s : ProcState LnsymRegs)
    {code : ExitCode} {vmFinal : VmState}
    (hpc : BitVec.ofNat 64 s.pc = spec.pcMap vm.pc)
    (hsim : spec.simRel vm s)
    (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmFinal)
    (hgenuine : code ≠ .outOfCompute ∨ vmFinal.cu ≤ 0) :
    ∃ (k : Nat) (s' : ProcState LnsymRegs),
      1 ≤ k ∧
      (lnsymCostedIsa lat).after k s = s' ∧
      s'.pages = s.pages ∧
      FramePreserved (fun a => s.pages (pageOf a) = some .readWrite) s.mem s'.mem ∧
      spec.haltRel code vmFinal s' := by
  obtain ⟨k, s', hk, hsteps, hhalt⟩ :=
    liftLocalStepToWholeCfg_sound spec fuel vm s hpc hsim hrun hgenuine
  obtain ⟨hafter, hpages, hframe⟩ := stepN_costedIsa_after (lnsymCostedIsa lat) hsteps
  exact ⟨k, s', hk, hafter, hpages, hframe, hhalt⟩

/-! ### 3.4 `ZellicX86` Linux/x86-64 (Universal Over ALL Quiet Oracles & Undefined-Flag Choices!) -/

/-- Host machine wrapper for `ZellicX86` at a fixed environment oracle `o : ZellicX86.Oracle`,
tracking `(s, t) : ZellicX86.State × Nat` (architectural state + oracle stream position). -/
def zellicX86HostMachine (prof : ZellicX86.Profile) (o : ZellicX86.Oracle) :
    HostMachine (ZellicX86.State × Nat) where
  hostPc := fun st => st.1.cpu.rip
  step   := fun st st' => ZellicX86.run prof o 1 st.1 st.2 = (.running st'.1, [], st'.2)

/-- Exact equivalence between `StepN (zellicX86HostMachine prof o) k` and `ZellicX86.run prof o k`! -/
theorem stepN_zellicX86_iff (prof : ZellicX86.Profile) (o : ZellicX86.Oracle)
    (k : Nat) (s s' : ZellicX86.State) (t t' : Nat) :
    StepN (zellicX86HostMachine prof o) k (s, t) (s', t') ↔
      ZellicX86.run prof o k s t = (.running s', [], t') := by
  constructor
  · intro h
    generalize hst1 : (s, t) = p1 at h
    generalize hst2 : (s', t') = p2 at h
    induction h generalizing s t s' t' with
    | zero p =>
      subst hst1
      injection hst2 with hs ht
      subst hs; subst ht
      rfl
    | succ hstep hrest ih =>
      rename_i n p_a p_b p_c
      cases p_b with
      | mk s1 t1 =>
        subst hst1
        have hrun1 : ZellicX86.run prof o 1 s t = (.running s1, [], t1) := hstep
        have hrunN : ZellicX86.run prof o n s1 t1 = (.running s', [], t') := ih s1 s' t1 t' rfl hst2
        have hadd := Trjitt.Tactics.ZellicX86Sim.run_add prof o 1 n s t s1 t1 hrun1
        simpa [Nat.add_comm] using hadd.trans hrunN
  · intro h
    induction k generalizing s t with
    | zero =>
      simp only [ZellicX86.run, Prod.mk.injEq, ZellicX86.Status.running.injEq] at h
      obtain ⟨rfl, _, rfl⟩ := h
      exact .zero (s, t)
    | succ n ih =>
      simp only [ZellicX86.run] at h
      cases hst : (ZellicX86.step prof s).runStream o t with
      | mk sr t1 =>
        cases sr with
        | stopped out => simp [hst] at h
        | running s1 ev =>
          simp only [hst] at h
          cases hrem : ZellicX86.run prof o n s1 t1 with
          | mk st2 rem =>
            cases rem with
            | mk evs t2 =>
              simp only [hrem, Prod.mk.injEq, ZellicX86.Status.running.injEq] at h
              obtain ⟨hst2, hevs, ht2⟩ := h
              subst hst2; subst ht2
              have hevNil := List.append_eq_nil_iff.mp hevs
              have hstep1 : (zellicX86HostMachine prof o).step (s, t) (s1, t1) := by
                change ZellicX86.run prof o 1 s t = (.running s1, [], t1)
                simp [ZellicX86.run, hst, hevNil.1]
              have hrest : ZellicX86.run prof o n s1 t1 = (.running s', [], t2) := by
                rw [hrem, hevNil.2]
              exact .succ hstep1 (ih s1 t1 hrest)

/-- Strict forward-progress (`k ≥ 1`) universal multi-step reachability over `ZellicX86.run`,
universally quantifying over EVERY quiet oracle `o` (ALL Intel/AMD undefined-flag choices!). -/
def ExecReachPlus (prof : ZellicX86.Profile) (s : ZellicX86.State) (P : ZellicX86.State → Prop) : Prop :=
  ∀ (o : ZellicX86.Oracle), QuietOracle o → ∀ (t : Nat),
    ∃ k s' t', 1 ≤ k ∧ ZellicX86.run prof o k s t = (.running s', [], t') ∧ P s'

theorem ExecReachPlus.of_steps {prof : ZellicX86.Profile} {k : Nat} (hk : 1 ≤ k)
    {s : ZellicX86.State} {P : ZellicX86.State → Prop}
    (h : ExecSteps prof k s P) : ExecReachPlus prof s P := by
  intro o ho t
  obtain ⟨s', t', hrun, hp⟩ := h o ho t
  exact ⟨k, s', t', hk, hrun, hp⟩

theorem ExecReachPlus.toExecReach {prof : ZellicX86.Profile} {s : ZellicX86.State}
    {P : ZellicX86.State → Prop} (h : ExecReachPlus prof s P) :
    ExecReach prof s P := by
  intro o ho t
  obtain ⟨k, s', t', _, hrun, hp⟩ := h o ho t
  exact ⟨k, s', t', hrun, hp⟩

/-- **Jitterbug Factored `pcMap` Simulation Specification for `ZellicX86` (`ZellicPcMapSimSpec`):**
Local diagrams use `ExecReachPlus`, universally quantifying over ALL Intel/AMD undefined-flag
choices in `ZellicX86.Req`! -/
structure ZellicPcMapSimSpec (prof : ZellicX86.Profile)
    (prog : VerifiedProgram) (sys : SyscallHandler) where
  pcMap        : Nat → BitVec 64
  epilogueAddr : BitVec 64
  simRel       : VmState → ZellicX86.State → Prop
  haltRel      : ExitCode → VmState → ZellicX86.State → Prop
  local_cont :
    ∀ (vm : VmState) (s : ZellicX86.State) (vm' : VmState),
      vm.pc < prog.numSlots →
      s.cpu.rip = pcMap vm.pc →
      simRel vm s →
      stepInsn prog sys vm = .cont vm' →
      ExecReachPlus prof s (fun s' => s'.cpu.rip = pcMap vm'.pc ∧ simRel vm' s')
  local_halt :
    ∀ (vm : VmState) (s : ZellicX86.State) (code : ExitCode) (vm' : VmState),
      vm.pc < prog.numSlots →
      s.cpu.rip = pcMap vm.pc →
      simRel vm s →
      stepInsn prog sys vm = .halt code vm' →
      ExecReachPlus prof s (fun s' => haltRel code vm' s')
  local_overrun :
    ∀ (vm : VmState) (s : ZellicX86.State) (code : ExitCode) (vm' : VmState),
      prog.numSlots ≤ vm.pc →
      s.cpu.rip = pcMap vm.pc →
      simRel vm s →
      stepInsn prog sys vm = .halt code vm' →
      ExecReachPlus prof s (fun s' => haltRel code vm' s')

/-- Lower a `ZellicPcMapSimSpec` to a `PcMapSimSpec (zellicX86HostMachine prof o)` for any quiet oracle `o`. -/
def ZellicPcMapSimSpec.toHostSpec {prof : ZellicX86.Profile}
    {prog : VerifiedProgram} {sys : SyscallHandler}
    (spec : ZellicPcMapSimSpec prof prog sys)
    (o : ZellicX86.Oracle) (ho : QuietOracle o) :
    PcMapSimSpec (zellicX86HostMachine prof o) prog sys where
  pcMap := spec.pcMap
  epilogueAddr := spec.epilogueAddr
  simRel := fun vm st => spec.simRel vm st.1
  haltRel := fun code vm st => spec.haltRel code vm st.1
  local_cont := by
    intro vm st vm' hlt hpc hsim hstep
    obtain ⟨k, s', t', hk, hrun, hpc', hsim'⟩ :=
      spec.local_cont vm st.1 vm' hlt hpc hsim hstep o ho st.2
    exact ⟨k, (s', t'), hk, (stepN_zellicX86_iff prof o k st.1 s' st.2 t').mpr hrun, hpc', hsim'⟩
  local_halt := by
    intro vm st code vm' hlt hpc hsim hstep
    obtain ⟨k, s', t', hk, hrun, hhalt⟩ :=
      spec.local_halt vm st.1 code vm' hlt hpc hsim hstep o ho st.2
    exact ⟨k, (s', t'), hk, (stepN_zellicX86_iff prof o k st.1 s' st.2 t').mpr hrun, hhalt⟩
  local_overrun := by
    intro vm st code vm' hge hpc hsim hstep
    obtain ⟨k, s', t', hk, hrun, hhalt⟩ :=
      spec.local_overrun vm st.1 code vm' hge hpc hsim hstep o ho st.2
    exact ⟨k, (s', t'), hk, (stepN_zellicX86_iff prof o k st.1 s' st.2 t').mpr hrun, hhalt⟩

/-- **Universal Whole-CFG & Arbitrary-Loop Simulation Theorem for `ZellicX86` (`zellicX86_wholeCfg_sound`):**
Proves `ExecReachPlus prof s (spec.haltRel code vmFinal)` universally across ALL quiet environment
oracles `o` and ALL Intel/AMD undefined-flag choices! -/
theorem zellicX86_wholeCfg_sound {prof : ZellicX86.Profile}
    {prog : VerifiedProgram} {sys : SyscallHandler}
    (spec : ZellicPcMapSimSpec prof prog sys)
    (fuel : Nat) (vm : VmState) (s : ZellicX86.State)
    {code : ExitCode} {vmFinal : VmState}
    (hpc : s.cpu.rip = spec.pcMap vm.pc)
    (hsim : spec.simRel vm s)
    (hrun : Sbpf.runFuel prog sys fuel vm = .halt code vmFinal)
    (hgenuine : code ≠ .outOfCompute ∨ vmFinal.cu ≤ 0) :
    ExecReachPlus prof s (spec.haltRel code vmFinal) := by
  intro o ho t
  obtain ⟨k, ⟨s', t'⟩, hk, hsteps, hhalt⟩ :=
    liftLocalStepToWholeCfg_sound (spec.toHostSpec o ho) fuel vm (s, t) hpc hsim hrun hgenuine
  exact ⟨k, s', t', hk, (stepN_zellicX86_iff prof o k s s' t t').mp hsteps, hhalt⟩

/-- Optimized `IrProg` factored `pcMap` simulation spec for `ZellicX86` (supporting `fusedCmpBranch`). -/
structure ZellicIrPcMapSimSpec (prof : ZellicX86.Profile)
    (prog : IrProg) (sys : SyscallHandler) where
  pcMap        : Nat → BitVec 64
  epilogueAddr : BitVec 64
  simRel       : IrState → ZellicX86.State → Prop
  haltRel      : ExitCode → VmState → ZellicX86.State → Prop
  local_cont :
    ∀ (st : IrState) (s : ZellicX86.State) (st' : IrState),
      st.vm.pc < prog.numSlots →
      s.cpu.rip = pcMap st.vm.pc →
      IrStateValid st →
      simRel st s →
      stepIr prog sys st = .cont st' →
      ExecReachPlus prof s (fun s' => s'.cpu.rip = pcMap st'.vm.pc ∧ simRel st' s')
  local_contFused2 :
    ∀ (st : IrState) (s : ZellicX86.State) (st' : IrState),
      st.vm.pc < prog.numSlots →
      s.cpu.rip = pcMap st.vm.pc →
      IrStateValid st →
      simRel st s →
      stepIr prog sys st = .contFused2 st' →
      ExecReachPlus prof s (fun s' => s'.cpu.rip = pcMap st'.vm.pc ∧ simRel st' s')
  local_halt :
    ∀ (st : IrState) (s : ZellicX86.State) (code : ExitCode) (vm' : VmState),
      s.cpu.rip = pcMap st.vm.pc →
      IrStateValid st →
      simRel st s →
      stepIr prog sys st = .halt code vm' →
      ExecReachPlus prof s (fun s' => haltRel code vm' s')

def ZellicIrPcMapSimSpec.toHostSpec {prof : ZellicX86.Profile}
    {prog : IrProg} {sys : SyscallHandler}
    (spec : ZellicIrPcMapSimSpec prof prog sys)
    (o : ZellicX86.Oracle) (ho : QuietOracle o) :
    IrPcMapSimSpec (zellicX86HostMachine prof o) prog sys where
  pcMap := spec.pcMap
  epilogueAddr := spec.epilogueAddr
  simRel := fun st m => spec.simRel st m.1
  haltRel := fun code vm m => spec.haltRel code vm m.1
  local_cont := by
    intro st m st' hlt hpc hval hsim hstep
    obtain ⟨k, s', t', hk, hrun, hpc', hsim'⟩ :=
      spec.local_cont st m.1 st' hlt hpc hval hsim hstep o ho m.2
    exact ⟨k, (s', t'), hk, (stepN_zellicX86_iff prof o k m.1 s' m.2 t').mpr hrun, hpc', hsim'⟩
  local_contFused2 := by
    intro st m st' hlt hpc hval hsim hstep
    obtain ⟨k, s', t', hk, hrun, hpc', hsim'⟩ :=
      spec.local_contFused2 st m.1 st' hlt hpc hval hsim hstep o ho m.2
    exact ⟨k, (s', t'), hk, (stepN_zellicX86_iff prof o k m.1 s' m.2 t').mpr hrun, hpc', hsim'⟩
  local_halt := by
    intro st m code vm' hpc hval hsim hstep
    obtain ⟨k, s', t', hk, hrun, hhalt⟩ :=
      spec.local_halt st m.1 code vm' hpc hval hsim hstep o ho m.2
    exact ⟨k, (s', t'), hk, (stepN_zellicX86_iff prof o k m.1 s' m.2 t').mpr hrun, hhalt⟩

/-- Universal whole-CFG `IrProg` simulation for `ZellicX86` across ALL quiet oracles. -/
theorem zellicX86_irWholeCfg_sound {prof : ZellicX86.Profile}
    {prog : IrProg} {sys : SyscallHandler}
    (spec : ZellicIrPcMapSimSpec prof prog sys)
    (fuel : Nat) (vm : VmState) (s : ZellicX86.State)
    {code : ExitCode} {vmFinal : VmState}
    (hpc : s.cpu.rip = spec.pcMap vm.pc)
    (hsim : spec.simRel { vm := vm } s)
    (hrun : runIrFuel prog sys fuel vm = .halt code vmFinal)
    (hgenuine : code ≠ .outOfCompute ∨ vmFinal.cu ≤ 0) :
    ExecReachPlus prof s (spec.haltRel code vmFinal) := by
  intro o ho t
  obtain ⟨k, ⟨s', t'⟩, hk, hsteps, hhalt⟩ :=
    liftIrLocalStepToWholeCfg_sound (spec.toHostSpec o ho) fuel vm (s, t) hpc hsim hrun hgenuine
  exact ⟨k, s', t', hk, (stepN_zellicX86_iff prof o k s s' t t').mp hsteps, hhalt⟩

/-! ## 4. Concrete Multi-Block Forward-Branch & Backward-Loop ARMv8-A Proof Over Unmodified `LNSym`

Concrete end-to-end proof of a multi-block counted accumulation loop:
```
  while (r2 != 0) {
    r0 += r1;
    r2 -= 1;
  }
  return r0;
```
compiled to 5 real 32-bit ARMv8-A machine words:
- Word 0 (`base + 0`):  `CBZ  X2, +16`    (forward branch to `RET` if `r2 == 0`)
- Word 1 (`base + 4`):  `ADD  X0, X0, X1` (loop body accumulation)
- Word 2 (`base + 8`):  `SUBS X2, X2, #1` (flag-setting decrement setting `Z = (X2 == 0)`)
- Word 3 (`base + 12`): `B.NE -8`         (backward loop edge to `base + 4`)
- Word 4 (`base + 16`): `RET  X30`        (return to caller epilogue)

Proved universally for `∀ (n : Nat) (acc x : UInt64)` directly over unmodified `LNSym` `Arm.run`,
both as a closed-form algebraic correctness theorem (`mulLoop_lnsym_closed_form`) AND as a
concrete non-vacuous instantiation of `lnsym_wholeCfg_sound` (`mulLoop_wholeCfg_lnsym_sound`)!
-/

section ConcreteArm64Loop

/-- Pure-kernel `LNSym.stepi` execution lemma for `SUBS Xd, Xn, #imm12` (`sh = 0`, `rd ≠ 31#5`). -/
theorem stepi_encodeSubsImm64 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSubsImm64 rd rn imm12 0#1)) :
    stepi s =
      w (.GPR rd) (r (.GPR rn) s - (0#52 ++ imm12))
        (write_pstate (AddWithCarry (r (.GPR rn) s) (~~~(0#52 ++ imm12)) 1#1).snd
          (w .PC (addr + 4#64) s)) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch
        (decode_encodeSubsImm64 rd rn imm12 0#1)]
  simp [exec_inst, DPI.exec_add_sub_imm, trjitt_arm64_simp, h_rd, h_pc]

/-- sBPF multi-block counted loop program (`while r2 != 0 { r0 += r1; r2 -= 1 }; exit`). -/
def mulLoopSbpfProg : VerifiedProgram where
  version   := .v0
  entryPc   := 0
  numSlots  := 5
  insns     := #[
    some (.jcc64Imm .eq 2 3 0),     -- PC 0: if r2 == 0 goto PC 4
    some (.alu64Reg .add 0 1),      -- PC 1: r0 += r1
    some (.alu64Imm .sub 2 1),      -- PC 2: r2 -= 1
    some (.jcc64Imm .ne 2 (-3) 0),  -- PC 3: if r2 != 0 goto PC 1 (backward loop edge!)
    some .exit                      -- PC 4: return r0
  ]
  isLeader  := #[true, true, false, false, true]
  blocks    := #[
    { startPc := 0, endPc := 1, insnCount := 1 },
    { startPc := 1, endPc := 4, insnCount := 3 },
    { startPc := 4, endPc := 5, insnCount := 1 }
  ]
  pcToBlock := #[some 0, some 1, none, none, some 2]

/-- Emitted 5-word ARMv8-A machine code for `mulLoopSbpfProg` (`CBZ`, `ADD`, `SUBS`, `B.NE -8`, `RET`). -/
def mulLoopArmWords : List (BitVec 32) :=
  [ encodeCbz64 2#5 4#19,                      -- base + 0:  CBZ  X2, +16
    encodeAddReg64 0#5 0#5 1#5,                -- base + 4:  ADD  X0, X0, X1
    encodeSubsImm64 2#5 2#5 1#12 0#1,          -- base + 8:  SUBS X2, X2, #1
    encodeBcond Cond.ne (BitVec.ofInt 19 (-2)),-- base + 12: B.NE -8
    encodeRet 30#5 ]                           -- base + 16: RET  X30

private theorem offset_cbz_4 : BitVec.signExtend 64 ((4#19) ++ 0b00#2) = 16#64 := by decide
private theorem offset_bne_neg2 : BitVec.signExtend 64 ((BitVec.ofInt 19 (-2)) ++ 0b00#2) = BitVec.ofInt 64 (-8) := by decide
private theorem zero_append_1_12 : (0#52 ++ 1#12 : BitVec 64) = 1#64 := by decide

private theorem base_add_4_add_4 (base : BitVec 64) : base + 4#64 + 4#64 = base + 8#64 := by
  rw [BitVec.add_assoc]; congr 1

private theorem base_add_8_add_4 (base : BitVec 64) : base + 8#64 + 4#64 = base + 12#64 := by
  rw [BitVec.add_assoc]; congr 1

private theorem base_add_12_add_4 (base : BitVec 64) : base + 12#64 + 4#64 = base + 16#64 := by
  rw [BitVec.add_assoc]; congr 1

private theorem base_add_12_sub_8 (base : BitVec 64) :
    base + 12#64 + BitVec.ofInt 64 (-8) = base + 4#64 := by
  rw [BitVec.add_assoc]
  have h : (12#64 : BitVec 64) + BitVec.ofInt 64 (-8) = 4#64 := by decide
  rw [h]

private theorem r_pc_write_pstate (p : PState) (s : ArmState) :
    r .PC (write_pstate p s) = r .PC s := by
  simp [write_pstate, trjitt_arm64_simp]

private theorem r_err_write_pstate (p : PState) (s : ArmState) :
    r .ERR (write_pstate p s) = r .ERR s := by
  simp [write_pstate, trjitt_arm64_simp]

private theorem r_gpr_write_pstate (i : BitVec 5) (p : PState) (s : ArmState) :
    r (.GPR i) (write_pstate p s) = r (.GPR i) s := by
  simp [write_pstate, trjitt_arm64_simp]

private theorem r_z_write_pstate (p : PState) (s : ArmState) :
    r (.FLAG .Z) (write_pstate p s) = p.z := by
  simp [write_pstate, trjitt_arm64_simp]

private theorem programLoadedAt_write_pstate {s : ArmState} {base : BitVec 64}
    {words : List (BitVec 32)} {p : PState} (h : ProgramLoadedAt s base words) :
    ProgramLoadedAt (write_pstate p s) base words := by
  simp only [write_pstate]
  exact programLoadedAt_w (programLoadedAt_w (programLoadedAt_w (programLoadedAt_w h)))

/-- Exact single-body iteration lemma (`ADD` -> `SUBS` -> `B.NE -8`) on unmodified `LNSym` `Arm.run 3`. -/
theorem mulLoop_body_step_lnsym (s : ArmState) (base : BitVec 64) (rem : Nat)
    (h_prog : ProgramLoadedAt s base mulLoopArmWords)
    (h_err : r .ERR s = .None)
    (h_pc : r .PC s = base + 4#64)
    (h_r2 : r (.GPR 2#5) s = BitVec.ofNat 64 (rem + 1))
    (h_lt : rem + 1 < 2 ^ 64) :
    let s' := run 3 s
    r .ERR s' = .None ∧
    ProgramLoadedAt s' base mulLoopArmWords ∧
    r (.GPR 0#5) s' = r (.GPR 0#5) s + r (.GPR 1#5) s ∧
    r (.GPR 1#5) s' = r (.GPR 1#5) s ∧
    r (.GPR 2#5) s' = BitVec.ofNat 64 rem ∧
    r (.GPR 30#5) s' = r (.GPR 30#5) s ∧
    r .PC s' = (if rem = 0 then base + 16#64 else base + 4#64) := by
  have hf1 : fetch_inst (base + 4#64) s = some (encodeAddReg64 0#5 0#5 1#5) := by
    simpa [mulLoopArmWords] using h_prog.fetch_at 1 (by decide)
  have hs1 : stepi s = w (.GPR 0#5) (r (.GPR 0#5) s + r (.GPR 1#5) s) (w .PC (base + 8#64) s) := by
    rw [stepi_encodeAddReg64 s (base + 4#64) 0#5 0#5 1#5 (by decide) (by decide) (by decide) h_err h_pc hf1,
        base_add_4_add_4]
  let s1 := stepi s
  have h1_prog : ProgramLoadedAt s1 base mulLoopArmWords := by
    change ProgramLoadedAt (stepi s) base mulLoopArmWords
    rw [hs1]; exact programLoadedAt_w (programLoadedAt_w h_prog)
  have h1_err : r .ERR s1 = .None := by
    change r .ERR (stepi s) = .None
    rw [hs1]; simp [trjitt_arm64_simp, h_err]
  have h1_pc : r .PC s1 = base + 8#64 := by
    change r .PC (stepi s) = base + 8#64
    rw [hs1]; simp [trjitt_arm64_simp]
  have h1_r0 : r (.GPR 0#5) s1 = r (.GPR 0#5) s + r (.GPR 1#5) s := by
    change r (.GPR 0#5) (stepi s) = _
    rw [hs1]; simp [trjitt_arm64_simp]
  have h1_r1 : r (.GPR 1#5) s1 = r (.GPR 1#5) s := by
    change r (.GPR 1#5) (stepi s) = _
    rw [hs1]; rw [r_of_w_different (by decide), r_of_w_different (by decide)]
  have h1_r2 : r (.GPR 2#5) s1 = BitVec.ofNat 64 (rem + 1) := by
    change r (.GPR 2#5) (stepi s) = _
    rw [hs1]; rw [r_of_w_different (by decide), r_of_w_different (by decide)]; exact h_r2
  have h1_r30 : r (.GPR 30#5) s1 = r (.GPR 30#5) s := by
    change r (.GPR 30#5) (stepi s) = _
    rw [hs1]; rw [r_of_w_different (by decide), r_of_w_different (by decide)]
  have hf2 : fetch_inst (base + 8#64) s1 = some (encodeSubsImm64 2#5 2#5 1#12 0#1) := by
    simpa [mulLoopArmWords] using h1_prog.fetch_at 2 (by decide)
  have hsub_val : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have h1 : (rem + 1) % 2 ^ 64 = rem + 1 := Nat.mod_eq_of_lt h_lt
    have h2 : rem % 2 ^ 64 = rem := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
    have h3 : (2 ^ 64 - 1 % 2 ^ 64 + (rem + 1)) % 2 ^ 64 = (rem + 2 ^ 64) % 2 ^ 64 := by
      congr 1; omega
    rw [h3, Nat.add_mod_right, h2]
  have hs2 : stepi s1 =
      w (.GPR 2#5) (BitVec.ofNat 64 rem)
        (write_pstate (AddWithCarry (BitVec.ofNat 64 (rem + 1)) (~~~1#64) 1#1).snd
          (w .PC (base + 12#64) s1)) := by
    rw [stepi_encodeSubsImm64 s1 (base + 8#64) 2#5 2#5 1#12 (by decide) h1_err h1_pc hf2,
        base_add_8_add_4, zero_append_1_12, h1_r2, hsub_val]
  let s2 := stepi s1
  have h2_prog : ProgramLoadedAt s2 base mulLoopArmWords := by
    change ProgramLoadedAt (stepi s1) base mulLoopArmWords
    rw [hs2]; exact programLoadedAt_w (programLoadedAt_write_pstate (programLoadedAt_w h1_prog))
  have h2_err : r .ERR s2 = .None := by
    change r .ERR (stepi s1) = .None
    rw [hs2]; rw [r_of_w_different (by decide), r_err_write_pstate, r_of_w_different (by decide)]; exact h1_err
  have h2_pc : r .PC s2 = base + 12#64 := by
    change r .PC (stepi s1) = _
    rw [hs2]; rw [r_of_w_different (by decide), r_pc_write_pstate, r_of_w_same]
  have h2_z : r (.FLAG .Z) s2 = 1#1 ↔ rem = 0 := by
    change r (.FLAG .Z) (stepi s1) = 1#1 ↔ rem = 0
    rw [hs2, r_of_w_different (by decide), r_z_write_pstate, addWithCarry_sub_z_iff]
    constructor
    · intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at ht
      rw [Nat.mod_eq_of_lt h_lt] at ht
      omega
    · intro hr0; subst hr0; rfl
  have hf3 : fetch_inst (base + 12#64) s2 = some (encodeBcond Cond.ne (BitVec.ofInt 19 (-2))) := by
    simpa [mulLoopArmWords] using h2_prog.fetch_at 3 (by decide)
  have hs3 : stepi s2 =
      w .PC (if rem = 0 then base + 16#64 else base + 4#64) s2 := by
    rw [stepi_encodeBne s2 (base + 12#64) (BitVec.ofInt 19 (-2)) h2_err h2_pc hf3,
        offset_bne_neg2, base_add_12_sub_8, base_add_12_add_4]
    by_cases hr0 : rem = 0
    · have hz1 : r (.FLAG .Z) s2 = 1#1 := h2_z.mpr hr0
      simp [hr0, hz1]
    · have hzn : r (.FLAG .Z) s2 ≠ 1#1 := fun h => hr0 (h2_z.mp h)
      simp [hr0, hzn]
  have hrun3 : run 3 s = stepi s2 := rfl
  rw [hrun3, hs3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r_of_w_different (by decide)]; exact h2_err
  · exact programLoadedAt_w h2_prog
  · rw [r_of_w_different (by decide)]
    change r (.GPR 0#5) (stepi s1) = _
    rw [hs2, r_of_w_different (by decide), r_gpr_write_pstate, r_of_w_different (by decide)]
    exact h1_r0
  · rw [r_of_w_different (by decide)]
    change r (.GPR 1#5) (stepi s1) = _
    rw [hs2, r_of_w_different (by decide), r_gpr_write_pstate, r_of_w_different (by decide)]
    exact h1_r1
  · rw [r_of_w_different (by decide)]
    change r (.GPR 2#5) (stepi s1) = _
    rw [hs2, r_of_w_same]
  · rw [r_of_w_different (by decide)]
    change r (.GPR 30#5) (stepi s1) = _
    rw [hs2, r_of_w_different (by decide), r_gpr_write_pstate, r_of_w_different (by decide)]
    exact h1_r30
  · rw [r_of_w_same]

/-- Inductive multi-iteration loop lemma (`3 * n` steps on unmodified `LNSym` `Arm.run`). -/
private theorem mulLoop_iters_lnsym (n : Nat) :
    ∀ (s : ArmState) (base : BitVec 64) (acc x : BitVec 64),
      0 < n → n < 2 ^ 64 →
      ProgramLoadedAt s base mulLoopArmWords →
      r .ERR s = .None →
      r .PC s = base + 4#64 →
      r (.GPR 0#5) s = acc →
      r (.GPR 1#5) s = x →
      r (.GPR 2#5) s = BitVec.ofNat 64 n →
      let s' := run (3 * n) s
      r .ERR s' = .None ∧
      ProgramLoadedAt s' base mulLoopArmWords ∧
      r (.GPR 0#5) s' = acc + BitVec.ofNat 64 n * x ∧
      r (.GPR 1#5) s' = x ∧
      r (.GPR 2#5) s' = 0#64 ∧
      r (.GPR 30#5) s' = r (.GPR 30#5) s ∧
      r .PC s' = base + 16#64 := by
  induction n with
  | zero => intro _ _ _ _ hpos; omega
  | succ rem ih =>
    intro s base acc x _ hlt hprog herr hpc hr0 hr1 hr2
    have hbody := mulLoop_body_step_lnsym s base rem hprog herr hpc hr2 hlt
    cases rem with
    | zero =>
      simp only [Nat.zero_add, Nat.mul_one, ↓reduceIte] at hbody ⊢
      obtain ⟨he, hp, h0, h1, h2, h30, hpc'⟩ := hbody
      refine ⟨he, hp, ?_, by rw [h1, hr1], h2, h30, hpc'⟩
      rw [h0, hr0, hr1]; simp
    | succ k =>
      have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [hne, ↓reduceIte] at hbody
      obtain ⟨he1, hp1, h01, h11, h21, h301, hpc1⟩ := hbody
      have hsplit : 3 * (k + 1 + 1) = 3 + 3 * (k + 1) := by omega
      dsimp only
      rw [hsplit, run_plus]
      have hrest := ih (run 3 s) base (acc + x) x (by omega) (by omega) hp1 he1 hpc1
        (by rw [h01, hr0, hr1]) (by rw [h11, hr1]) h21
      obtain ⟨he2, hp2, h02, h12, h22, h302, hpc2⟩ := hrest
      refine ⟨he2, hp2, ?_, h12, h22, h302.trans h301, hpc2⟩
      rw [h02]
      have hmul : BitVec.ofNat 64 (k + 1 + 1) * x = x + BitVec.ofNat 64 (k + 1) * x := by
        have hadd1 : BitVec.ofNat 64 (k + 1 + 1) = 1#64 + BitVec.ofNat 64 (k + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]
          have h1m : 1 % 2 ^ 64 = 1 := by decide
          rw [h1m, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hadd1, BitVec.add_mul, BitVec.one_mul]
      rw [hmul, BitVec.add_assoc]

/-- **Universal Closed-Form Multi-Block ARMv8-A Loop Theorem Over Unmodified `LNSym` (`mulLoop_lnsym_closed_form`):**
For ALL `n < 2^64` and ALL `acc x : UInt64`, executing `mulLoopArmWords` (`CBZ`, `ADD`, `SUBS`,
`B.NE -8`, `RET`) for `3 * n + 2` steps directly on unmodified `LNSym` `Arm.run` returns to
`retAddr` with `X0 = (acc + UInt64.ofNat n * x).toBitVec`, `X2 = 0`, and `ERR = .None`! -/
theorem mulLoop_lnsym_closed_form (s : ArmState) (base retAddr : BitVec 64)
    (n : Nat) (hn : n < 2 ^ 64) (acc x : UInt64)
    (h_prog : ProgramLoadedAt s base mulLoopArmWords)
    (h_err : r .ERR s = .None)
    (h_pc : r .PC s = base)
    (h_r0 : r (.GPR 0#5) s = acc.toBitVec)
    (h_r1 : r (.GPR 1#5) s = x.toBitVec)
    (h_r2 : r (.GPR 2#5) s = BitVec.ofNat 64 n)
    (h_r30 : r (.GPR 30#5) s = retAddr) :
    let sFinal := run (3 * n + 2) s
    r .ERR sFinal = .None ∧
    r .PC sFinal = retAddr ∧
    r (.GPR 0#5) sFinal = (acc + UInt64.ofNat n * x).toBitVec ∧
    r (.GPR 2#5) sFinal = 0#64 := by
  have hf0 : fetch_inst base s = some (encodeCbz64 2#5 4#19) := by
    simpa [mulLoopArmWords] using h_prog.fetch_zero
  have hs0 : stepi s =
      w .PC (if BitVec.ofNat 64 n = 0#64 then base + 16#64 else base + 4#64) s := by
    rw [stepi_encodeCbz64 s base 2#5 4#19 (by decide) h_err h_pc hf0, offset_cbz_4, h_r2]
  have hofNat : (UInt64.ofNat n).toBitVec = BitVec.ofNat 64 n := rfl
  cases n with
  | zero =>
    have hstep0 : stepi s = w .PC (base + 16#64) s := by simpa using hs0
    let s1 := stepi s
    have h1_prog : ProgramLoadedAt s1 base mulLoopArmWords := by
      change ProgramLoadedAt (stepi s) base mulLoopArmWords; rw [hstep0]; exact programLoadedAt_w h_prog
    have h1_err : r .ERR s1 = .None := by
      change r .ERR (stepi s) = .None; rw [hstep0, r_of_w_different (by decide)]; exact h_err
    have h1_pc : r .PC s1 = base + 16#64 := by
      change r .PC (stepi s) = _; rw [hstep0, r_of_w_same]
    have hf4 : fetch_inst (base + 16#64) s1 = some (encodeRet 30#5) := by
      simpa [mulLoopArmWords] using h1_prog.fetch_at 4 (by decide)
    have hstep1 : stepi s1 = w .PC retAddr s1 := by
      rw [stepi_encodeRet s1 (base + 16#64) 30#5 h1_err h1_pc hf4]
      have : r (.GPR 30#5) s1 = retAddr := by
        change r (.GPR 30#5) (stepi s) = retAddr
        rw [hstep0, r_of_w_different (by decide)]; exact h_r30
      rw [this]
    have hrun2 : run (3 * 0 + 2) s = stepi s1 := rfl
    dsimp only
    rw [hrun2, hstep1]
    refine ⟨by rw [r_of_w_different (by decide)]; exact h1_err, by rw [r_of_w_same], ?_, ?_⟩
    · rw [r_of_w_different (by decide)]
      change r (.GPR 0#5) (stepi s) = _
      rw [hstep0, r_of_w_different (by decide), h_r0]
      simp [UInt64.toBitVec_add, UInt64.toBitVec_mul, hofNat]
    · rw [r_of_w_different (by decide)]
      change r (.GPR 2#5) (stepi s) = _
      rw [hstep0, r_of_w_different (by decide), h_r2]
  | succ k =>
    have hne0 : BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at ht
      rw [Nat.mod_eq_of_lt hn] at ht
      omega
    have hstep0 : stepi s = w .PC (base + 4#64) s := by
      simpa [hne0] using hs0
    let s1 := stepi s
    have h1_prog : ProgramLoadedAt s1 base mulLoopArmWords := by
      change ProgramLoadedAt (stepi s) base mulLoopArmWords; rw [hstep0]; exact programLoadedAt_w h_prog
    have h1_err : r .ERR s1 = .None := by
      change r .ERR (stepi s) = .None; rw [hstep0, r_of_w_different (by decide)]; exact h_err
    have h1_pc : r .PC s1 = base + 4#64 := by
      change r .PC (stepi s) = _; rw [hstep0, r_of_w_same]
    have h1_r0 : r (.GPR 0#5) s1 = acc.toBitVec := by
      change r (.GPR 0#5) (stepi s) = _; rw [hstep0, r_of_w_different (by decide)]; exact h_r0
    have h1_r1 : r (.GPR 1#5) s1 = x.toBitVec := by
      change r (.GPR 1#5) (stepi s) = _; rw [hstep0, r_of_w_different (by decide)]; exact h_r1
    have h1_r2 : r (.GPR 2#5) s1 = BitVec.ofNat 64 (k + 1) := by
      change r (.GPR 2#5) (stepi s) = _; rw [hstep0, r_of_w_different (by decide)]; exact h_r2
    have h1_r30 : r (.GPR 30#5) s1 = retAddr := by
      change r (.GPR 30#5) (stepi s) = _; rw [hstep0, r_of_w_different (by decide)]; exact h_r30
    have hiters := mulLoop_iters_lnsym (k + 1) s1 base acc.toBitVec x.toBitVec
      (Nat.succ_pos k) hn h1_prog h1_err h1_pc h1_r0 h1_r1 h1_r2
    obtain ⟨he2, hp2, h02, _, h22, h302, hpc2⟩ := hiters
    let s2 := run (3 * (k + 1)) s1
    have hf4 : fetch_inst (base + 16#64) s2 = some (encodeRet 30#5) := by
      simpa [mulLoopArmWords] using hp2.fetch_at 4 (by decide)
    have hstepRet : stepi s2 = w .PC retAddr s2 := by
      rw [stepi_encodeRet s2 (base + 16#64) 30#5 he2 hpc2 hf4, h302, h1_r30]
    have hsplit : 3 * (k + 1) + 2 = (1 + 3 * (k + 1)) + 1 := by omega
    dsimp only
    have hrunFinal : run (3 * (k + 1) + 2) s = stepi s2 := by
      rw [hsplit, run_plus, run_plus]
      rfl
    rw [hrunFinal, hstepRet]
    refine ⟨by rw [r_of_w_different (by decide)]; exact he2, by rw [r_of_w_same], ?_, ?_⟩
    · rw [r_of_w_different (by decide), h02, UInt64.toBitVec_add, UInt64.toBitVec_mul, hofNat]
    · rw [r_of_w_different (by decide)]; exact h22

private theorem mulLoop_insn_0 : mulLoopSbpfProg.insns[0]! = some (.jcc64Imm .eq 2 3 0) := rfl
private theorem mulLoop_insn_1 : mulLoopSbpfProg.insns[1]! = some (.alu64Reg .add 0 1) := rfl
private theorem mulLoop_insn_2 : mulLoopSbpfProg.insns[2]! = some (.alu64Imm .sub 2 1) := rfl
private theorem mulLoop_insn_3 : mulLoopSbpfProg.insns[3]! = some (.jcc64Imm .ne 2 (-3) 0) := rfl
private theorem mulLoop_insn_4 : mulLoopSbpfProg.insns[4]! = some .exit := rfl

/-- Exact remaining Solana CU budget required for `mulLoopSbpfProg` to complete from `(pc, r2)`. -/
def mulLoopRemainingCu (pc rem : Nat) : Int :=
  match pc with
  | 0 => if rem = 0 then 2 else 3 * (rem : Int) + 2
  | 1 => 3 * (rem : Int) + 1
  | 2 => 3 * (rem : Int)
  | 3 => 3 * (rem : Int) + 2
  | _ => 1

/-- Whole-CFG `PcMapSimSpec` witness instantiating our Jitterbug engine (`lnsym_wholeCfg_sound`)
on `mulLoopSbpfProg` ↔ `mulLoopArmWords` directly over unmodified `LNSym` `Arm.run`! -/
def mulLoopPcMapSimSpec (base retAddr : BitVec 64) (sys : SyscallHandler) :
    PcMapSimSpec lnsymHostMachine mulLoopSbpfProg sys :=
  PcMapSimSpec.ofClosedCfg
    (pcMap := fun pc => base + BitVec.ofNat 64 (4 * pc))
    (epilogueAddr := retAddr)
    (simRel := fun vm ms =>
      vm.pc < 5 ∧
      vm.frames = #[] ∧
      11 ≤ vm.regs.size ∧
      r .ERR ms = .None ∧
      ProgramLoadedAt ms base mulLoopArmWords ∧
      r (.GPR 30#5) ms = retAddr ∧
      r (.GPR 0#5) ms = (vm.getReg 0).toBitVec ∧
      r (.GPR 1#5) ms = (vm.getReg 1).toBitVec ∧
      r (.GPR 2#5) ms = (vm.getReg 2).toBitVec ∧
      ((vm.pc = 1 ∨ vm.pc = 2) → 0 < (vm.getReg 2).toNat) ∧
      (vm.pc = 3 → (r (.FLAG .Z) ms = 1#1 ↔ vm.getReg 2 = 0)) ∧
      mulLoopRemainingCu vm.pc (vm.getReg 2).toNat ≤ vm.cu.toInt)
    (haltRel := fun code vm ms =>
      code = .ok ∧
      r .ERR ms = .None ∧
      r .PC ms = retAddr ∧
      r (.GPR 0#5) ms = (vm.getReg 0).toBitVec)
    (hClosed := fun _ _ h => h.1)
    (local_cont := by
      intro vm ms vm' hlt hpc hsim hstep
      have hreg0 : (0 : Reg).toNat = 0 := rfl
      have hreg1 : (1 : Reg).toNat = 1 := rfl
      have hreg2 : (2 : Reg).toNat = 2 := rfl
      cases vm with | mk regs pc cu frames mem =>
      obtain ⟨hpcLt, hfr, hregs, herr, hprog, hr30, hr0, hr1, hr2, hpos12, hz3, hcu⟩ := hsim
      simp only [VmState.getReg, hreg0, hreg1, hreg2] at hpcLt hlt hpc hfr hregs hr0 hr1 hr2 hpos12 hz3 hcu
      have hcuPos : 0 < cu.toInt := by
        have hrem : 1 ≤ mulLoopRemainingCu pc (regs[2]!).toNat := by
          match pc with
          | 0 => simp [mulLoopRemainingCu]; split <;> omega
          | 1 => have := hpos12 (Or.inl rfl); simp [mulLoopRemainingCu]; omega
          | 2 => have := hpos12 (Or.inr rfl); simp [mulLoopRemainingCu]; omega
          | 3 => simp [mulLoopRemainingCu]; omega
          | 4 => simp [mulLoopRemainingCu]
          | n + 5 => omega
        omega
      have hcuNotLe : ¬ (cu ≤ 0) := by
        intro hle
        have : cu.toInt ≤ 0 := by simpa [Int64.le_iff_toInt_le] using hle
        omega
      have hcuSub : (cu - 1).toInt = cu.toInt - 1 := by
        have h1 : (1 : Int64).toInt = 1 := by decide
        rw [Int64.toInt_sub, h1, Int.bmod_def]
        have hlt2 : cu.toInt - 1 < 2 ^ 63 := by have := cu.toInt_lt; omega
        have hnn : 0 ≤ cu.toInt - 1 := by omega
        have hmod : (cu.toInt - 1) % ((2 ^ 64 : Nat) : Int) = cu.toInt - 1 :=
          Int.emod_eq_of_lt hnn (by omega)
        rw [hmod]
        have hdiv : (((2 ^ 64 : Nat) : Int) + 1) / 2 = 2 ^ 63 := by decide
        rw [hdiv]
        split <;> omega
      have hpcCases : pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 := by omega
      rcases hpcCases with rfl | rfl | rfl | rfl | rfl
      · -- PC 0: jcc64Imm .eq 2 3 0  <->  CBZ X2, +16
        have hpc0 : r .PC ms = base := by simpa [lnsymHostMachine] using hpc
        have hf0 : fetch_inst base ms = some (encodeCbz64 2#5 4#19) := by
          simpa [mulLoopArmWords] using hprog.fetch_zero
        have harm := stepi_encodeCbz64 ms base 2#5 4#19 (by decide) herr hpc0 hf0
        rw [offset_cbz_4, hr2] at harm
        have hsext0 : sext32To64 0 = 0 := by decide
        have hjmp0 : jumpTargetPc 0 3 = 4 := by decide
        simp only [stepInsn, hcuNotLe, ↓reduceIte,
                   show ¬ (0 ≥ mulLoopSbpfProg.numSlots) by decide,
                   mulLoop_insn_0, evalJcc64, VmState.getReg, hreg2, hsext0, hjmp0, Insn.slots,
                   StepOutcome.cont.injEq] at hstep
        subst hstep
        refine ⟨1, stepi ms, Nat.le_refl 1, .single rfl, ?_, ?_⟩
        · dsimp only [lnsymHostMachine]
          rw [harm, r_of_w_same]
          by_cases hzr : regs[2]! = 0
          · have hbv0 : (regs[2]!).toBitVec = 0#64 := by rw [hzr]; rfl
            simp [hzr, hbv0]
          · have hbvN : (regs[2]!).toBitVec ≠ 0#64 := fun hb => hzr (UInt64.eq_of_toBitVec_eq hb)
            simp [hzr, hbvN]
        · rw [harm]
          refine ⟨by dsimp only; split <;> omega, hfr, hregs,
            by rw [r_of_w_different (by decide)]; exact herr,
            programLoadedAt_w hprog,
            by rw [r_of_w_different (by decide)]; exact hr30,
            by dsimp only [VmState.getReg]; rw [hreg0, r_of_w_different (by decide)]; exact hr0,
            by dsimp only [VmState.getReg]; rw [hreg1, r_of_w_different (by decide)]; exact hr1,
            by dsimp only [VmState.getReg]; rw [hreg2, r_of_w_different (by decide)]; exact hr2, ?_, ?_, ?_⟩
          · intro hpc12
            dsimp only [VmState.getReg] at hpc12 ⊢
            rw [hreg2]
            by_cases hzr : regs[2]! = 0
            · simp [hzr] at hpc12
            · exact Nat.pos_of_ne_zero (fun hnat => hzr (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)))
          · intro hpc3; dsimp only at hpc3; split at hpc3 <;> omega
          · dsimp only [VmState.getReg]
            rw [hreg2, hcuSub]
            by_cases hzr : regs[2]! = 0
            · have hnat : (regs[2]!).toNat = 0 := by rw [hzr]; rfl
              simp [hzr, mulLoopRemainingCu, hnat] at hcu ⊢; omega
            · have hnat : (regs[2]!).toNat ≠ 0 :=
                fun h => hzr (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
              simp [hzr, mulLoopRemainingCu, hnat] at hcu ⊢; omega
      · -- PC 1: alu64Reg .add 0 1  <->  ADD X0, X0, X1
        have hpc1 : r .PC ms = base + 4#64 := by simpa [lnsymHostMachine] using hpc
        have hf1 : fetch_inst (base + 4#64) ms = some (encodeAddReg64 0#5 0#5 1#5) := by
          simpa [mulLoopArmWords] using hprog.fetch_at 1 (by decide)
        have harm := stepi_encodeAddReg64 ms (base + 4#64) 0#5 0#5 1#5
          (by decide) (by decide) (by decide) herr hpc1 hf1
        rw [base_add_4_add_4, hr0, hr1] at harm
        simp only [stepInsn, hcuNotLe, ↓reduceIte,
                   show ¬ (1 ≥ mulLoopSbpfProg.numSlots) by decide,
                   mulLoop_insn_1, evalAlu64, VmState.getReg, VmState.setReg,
                   hreg0, hreg1, Insn.slots, StepOutcome.cont.injEq] at hstep
        subst hstep
        have hget0 : (regs.set! 0 (regs[0]! + regs[1]!))[0]! = regs[0]! + regs[1]! :=
          getElem_bang_set_bang_self regs 0 _ (by omega)
        have hget1 : (regs.set! 0 (regs[0]! + regs[1]!))[1]! = regs[1]! :=
          getElem_bang_set_bang_ne regs 0 1 _ (by decide)
        have hget2 : (regs.set! 0 (regs[0]! + regs[1]!))[2]! = regs[2]! :=
          getElem_bang_set_bang_ne regs 0 2 _ (by decide)
        refine ⟨1, stepi ms, Nat.le_refl 1, .single rfl, ?_, ?_⟩
        · dsimp only [lnsymHostMachine]
          rw [harm, r_of_w_different (by decide), r_of_w_same]
        · rw [harm]
          refine ⟨by dsimp only; omega, hfr, by simp [array_set_bang_size, hregs],
            by rw [r_of_w_different (by decide), r_of_w_different (by decide)]; exact herr,
            programLoadedAt_w (programLoadedAt_w hprog),
            by rw [r_of_w_different (by decide), r_of_w_different (by decide)]; exact hr30,
            by dsimp only [VmState.getReg]; rw [hreg0, r_of_w_same, hget0, UInt64.toBitVec_add],
            by dsimp only [VmState.getReg]; rw [hreg1, r_of_w_different (by decide), r_of_w_different (by decide), hget1]; exact hr1,
            by dsimp only [VmState.getReg]; rw [hreg2, r_of_w_different (by decide), r_of_w_different (by decide), hget2]; exact hr2,
            fun _ => by dsimp only [VmState.getReg]; rw [hreg2, hget2]; exact hpos12 (Or.inl rfl),
            fun hc => by dsimp only at hc; omega,
            by dsimp only [VmState.getReg]; rw [hreg2, hget2, hcuSub]
               simp only [mulLoopRemainingCu] at hcu ⊢; omega⟩
      · -- PC 2: alu64Imm .sub 2 1  <->  SUBS X2, X2, #1
        have hpc2 : r .PC ms = base + 8#64 := by simpa [lnsymHostMachine] using hpc
        have hf2 : fetch_inst (base + 8#64) ms = some (encodeSubsImm64 2#5 2#5 1#12 0#1) := by
          simpa [mulLoopArmWords] using hprog.fetch_at 2 (by decide)
        have harm := stepi_encodeSubsImm64 ms (base + 8#64) 2#5 2#5 1#12 (by decide) herr hpc2 hf2
        rw [base_add_8_add_4, zero_append_1_12, hr2] at harm
        have hsext1 : sext32To64 1 = 1 := by decide
        have hnswap : mulLoopSbpfProg.version.swapSubImm = false := rfl
        simp only [stepInsn, hcuNotLe, ↓reduceIte,
                   show ¬ (2 ≥ mulLoopSbpfProg.numSlots) by decide,
                   mulLoop_insn_2, evalAlu64, VmState.getReg, VmState.setReg,
                   hreg2, hnswap, Bool.and_false, Bool.false_eq_true, hsext1, Insn.slots,
                   StepOutcome.cont.injEq] at hstep
        subst hstep
        have hget0 : (regs.set! 2 (regs[2]! - 1))[0]! = regs[0]! :=
          getElem_bang_set_bang_ne regs 2 0 _ (by decide)
        have hget1 : (regs.set! 2 (regs[2]! - 1))[1]! = regs[1]! :=
          getElem_bang_set_bang_ne regs 2 1 _ (by decide)
        have hget2 : (regs.set! 2 (regs[2]! - 1))[2]! = regs[2]! - 1 :=
          getElem_bang_set_bang_self regs 2 _ (by omega)
        have hpos2 : 0 < (regs[2]!).toNat := hpos12 (Or.inr rfl)
        have hsubNat : (regs[2]! - 1).toNat = (regs[2]!).toNat - 1 := by
          have h1nat : (1 : UInt64).toNat = 1 := rfl
          rw [UInt64.toNat_sub_of_le (regs[2]!) 1 (UInt64.le_iff_toNat_le.mpr (by rw [h1nat]; omega))]
          rfl
        refine ⟨1, stepi ms, Nat.le_refl 1, .single rfl, ?_, ?_⟩
        · dsimp only [lnsymHostMachine]
          rw [harm, r_of_w_different (by decide), r_pc_write_pstate, r_of_w_same]
        · rw [harm]
          refine ⟨by dsimp only; omega, hfr, by simp [array_set_bang_size, hregs],
            by rw [r_of_w_different (by decide), r_err_write_pstate, r_of_w_different (by decide)]; exact herr,
            programLoadedAt_w (programLoadedAt_write_pstate (programLoadedAt_w hprog)),
            by rw [r_of_w_different (by decide), r_gpr_write_pstate, r_of_w_different (by decide)]; exact hr30,
            by dsimp only [VmState.getReg]; rw [hreg0, r_of_w_different (by decide), r_gpr_write_pstate, r_of_w_different (by decide), hget0]; exact hr0,
            by dsimp only [VmState.getReg]; rw [hreg1, r_of_w_different (by decide), r_gpr_write_pstate, r_of_w_different (by decide), hget1]; exact hr1,
            by dsimp only [VmState.getReg]; rw [hreg2, r_of_w_same, hget2, UInt64.toBitVec_sub]; rfl,
            fun hc => by dsimp only at hc; omega, ?_, ?_⟩
          · intro _
            dsimp only [VmState.getReg]
            rw [hreg2, r_of_w_different (by decide), r_z_write_pstate, addWithCarry_sub_z_iff, hget2]
            constructor
            · intro heq
              apply UInt64.eq_of_toBitVec_eq
              rw [UInt64.toBitVec_sub, heq]; decide
            · intro hsub0
              have hb := congrArg UInt64.toBitVec hsub0
              rw [UInt64.toBitVec_sub] at hb
              have h1bv : (1 : UInt64).toBitVec = 1#64 := rfl
              rw [h1bv] at hb
              have := congrArg (· + 1#64) hb
              simpa [BitVec.sub_add_cancel] using this
          · dsimp only [VmState.getReg]
            rw [hreg2, hget2, hsubNat, hcuSub]
            simp only [mulLoopRemainingCu] at hcu ⊢
            omega
      · -- PC 3: jcc64Imm .ne 2 (-3) 0  <->  B.NE -8 (backward loop edge!)
        have hpc3 : r .PC ms = base + 12#64 := by simpa [lnsymHostMachine] using hpc
        have hf3 : fetch_inst (base + 12#64) ms = some (encodeBcond Cond.ne (BitVec.ofInt 19 (-2))) := by
          simpa [mulLoopArmWords] using hprog.fetch_at 3 (by decide)
        have harm := stepi_encodeBne ms (base + 12#64) (BitVec.ofInt 19 (-2)) herr hpc3 hf3
        rw [offset_bne_neg2, base_add_12_sub_8, base_add_12_add_4] at harm
        have hsext0 : sext32To64 0 = 0 := by decide
        have hjmp3 : jumpTargetPc 3 (-3) = 1 := by decide
        simp only [stepInsn, hcuNotLe, ↓reduceIte,
                   show ¬ (3 ≥ mulLoopSbpfProg.numSlots) by decide,
                   mulLoop_insn_3, evalJcc64, VmState.getReg, hreg2, hsext0, hjmp3, Insn.slots,
                   StepOutcome.cont.injEq] at hstep
        subst hstep
        have hzIff := hz3 rfl
        refine ⟨1, stepi ms, Nat.le_refl 1, .single rfl, ?_, ?_⟩
        · dsimp only [lnsymHostMachine]
          rw [harm, r_of_w_same]
          by_cases hzr : regs[2]! = 0
          · have hz1 : r (.FLAG .Z) ms = 1#1 := hzIff.mpr hzr
            simp [hzr, hz1]
          · have hzn : r (.FLAG .Z) ms ≠ 1#1 := fun h => hzr (hzIff.mp h)
            simp [hzr, hzn]
        · rw [harm]
          refine ⟨by dsimp only; split <;> omega, hfr, hregs,
            by rw [r_of_w_different (by decide)]; exact herr,
            programLoadedAt_w hprog,
            by rw [r_of_w_different (by decide)]; exact hr30,
            by dsimp only [VmState.getReg]; rw [hreg0, r_of_w_different (by decide)]; exact hr0,
            by dsimp only [VmState.getReg]; rw [hreg1, r_of_w_different (by decide)]; exact hr1,
            by dsimp only [VmState.getReg]; rw [hreg2, r_of_w_different (by decide)]; exact hr2, ?_, ?_, ?_⟩
          · intro hpc12
            dsimp only [VmState.getReg] at hpc12 ⊢
            rw [hreg2]
            by_cases hzr : regs[2]! = 0
            · simp [hzr] at hpc12
            · exact Nat.pos_of_ne_zero (fun hnat => hzr (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)))
          · intro hpc3'; dsimp only at hpc3'; split at hpc3' <;> omega
          · dsimp only [VmState.getReg]
            rw [hreg2, hcuSub]
            by_cases hzr : regs[2]! = 0
            · simp [hzr, mulLoopRemainingCu] at hcu ⊢; omega
            · simp [hzr, mulLoopRemainingCu] at hcu ⊢; omega
      · -- PC 4: exit halts, cannot return `.cont`
        simp only [stepInsn, hcuNotLe, ↓reduceIte,
                   show ¬ (4 ≥ mulLoopSbpfProg.numSlots) by decide,
                   mulLoop_insn_4, hfr, Array.size_empty, Nat.lt_irrefl] at hstep
        cases hstep)
    (local_halt := by
      intro vm ms code vm' hlt hpc hsim hstep
      obtain ⟨_, hfr, hregs, herr, hprog, hr30, hr0, hr1, hr2, hpos12, hz3, hcu⟩ := hsim
      have hcuPos : 0 < vm.cu.toInt := by
        have hrem : 1 ≤ mulLoopRemainingCu vm.pc (vm.getReg 2).toNat := by
          match h : vm.pc with
          | 0 => simp [mulLoopRemainingCu]; split <;> omega
          | 1 => have := hpos12 (Or.inl h); simp [mulLoopRemainingCu]; omega
          | 2 => have := hpos12 (Or.inr h); simp [mulLoopRemainingCu]; omega
          | 3 => simp [mulLoopRemainingCu]; omega
          | 4 => simp [mulLoopRemainingCu]
          | n + 5 => omega
        omega
      have hcuNotLe : ¬ (vm.cu ≤ 0) := by
        intro hle
        have : vm.cu.toInt ≤ 0 := by simpa [Int64.le_iff_toInt_le] using hle
        omega
      have hpcCases : vm.pc = 0 ∨ vm.pc = 1 ∨ vm.pc = 2 ∨ vm.pc = 3 ∨ vm.pc = 4 := by omega
      rcases hpcCases with h0 | h1 | h2 | h3 | h4
      · simp [stepInsn, h0, hcuNotLe, show ¬ (0 ≥ mulLoopSbpfProg.numSlots) by decide, mulLoop_insn_0] at hstep
      · simp [stepInsn, h1, hcuNotLe, show ¬ (1 ≥ mulLoopSbpfProg.numSlots) by decide, mulLoop_insn_1, evalAlu64] at hstep
      · simp [stepInsn, h2, hcuNotLe, show ¬ (2 ≥ mulLoopSbpfProg.numSlots) by decide, mulLoop_insn_2, evalAlu64,
              show mulLoopSbpfProg.version.swapSubImm = false from rfl] at hstep
      · simp [stepInsn, h3, hcuNotLe, show ¬ (3 ≥ mulLoopSbpfProg.numSlots) by decide, mulLoop_insn_3] at hstep
      · -- PC 4: exit -> RET X30
        rw [h4] at hpc
        have hpc4 : r .PC ms = base + 16#64 := by simpa [lnsymHostMachine] using hpc
        have hf4 : fetch_inst (base + 16#64) ms = some (encodeRet 30#5) := by
          simpa [mulLoopArmWords] using hprog.fetch_at 4 (by decide)
        have harm := stepi_encodeRet ms (base + 16#64) 30#5 herr hpc4 hf4
        rw [hr30] at harm
        simp only [stepInsn, h4, hcuNotLe, ↓reduceIte,
                   show ¬ (4 ≥ mulLoopSbpfProg.numSlots) by decide,
                   mulLoop_insn_4, hfr, Array.size_empty, Nat.lt_irrefl,
                   StepOutcome.halt.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        refine ⟨1, stepi ms, Nat.le_refl 1, .single rfl, rfl, ?_, ?_, ?_⟩
        · rw [harm, r_of_w_different (by decide)]; exact herr
        · rw [harm, r_of_w_same]
        · rw [harm, r_of_w_different (by decide)]; exact hr0)

/-- **Whole-CFG Simulation Theorem on `mulLoopSbpfProg` (`mulLoop_wholeCfg_lnsym_sound`):**
Directly instantiates `lnsym_wholeCfg_sound` on `mulLoopPcMapSimSpec`: for ALL `fuel`,
ALL loop counts `n`, and ALL `(acc, x : UInt64)` with sufficient Solana CU budget, if sBPF
`Sbpf.runFuel mulLoopSbpfProg` halts cleanly, unmodified `LNSym` `Arm.run k s` halts at `retAddr`
with the EXACT same return value `r0`! -/
theorem mulLoop_wholeCfg_lnsym_sound (base retAddr : BitVec 64) (sys : SyscallHandler)
    (fuel : Nat) (vm : VmState) (s : ArmState) {code : ExitCode} {vmFinal : VmState}
    (hpc_vm : vm.pc = 0)
    (hfr : vm.frames = #[])
    (hregs : 11 ≤ vm.regs.size)
    (hcu : mulLoopRemainingCu 0 (vm.getReg 2).toNat ≤ vm.cu.toInt)
    (h_prog : ProgramLoadedAt s base mulLoopArmWords)
    (h_err : r .ERR s = .None)
    (h_pc : r .PC s = base)
    (h_r30 : r (.GPR 30#5) s = retAddr)
    (h_r0 : r (.GPR 0#5) s = (vm.getReg 0).toBitVec)
    (h_r1 : r (.GPR 1#5) s = (vm.getReg 1).toBitVec)
    (h_r2 : r (.GPR 2#5) s = (vm.getReg 2).toBitVec)
    (hrun : Sbpf.runFuel mulLoopSbpfProg sys fuel vm = .halt code vmFinal)
    (hgenuine : code ≠ .outOfCompute ∨ vmFinal.cu ≤ 0) :
    ∃ k : Nat,
      1 ≤ k ∧
      code = .ok ∧
      r .ERR (run k s) = .None ∧
      r .PC (run k s) = retAddr ∧
      r (.GPR 0#5) (run k s) = (vmFinal.getReg 0).toBitVec := by
  have hpc' : r .PC s = (mulLoopPcMapSimSpec base retAddr sys).pcMap vm.pc := by
    simp [mulLoopPcMapSimSpec, PcMapSimSpec.ofClosedCfg, hpc_vm, h_pc]
  have hsim : (mulLoopPcMapSimSpec base retAddr sys).simRel vm s := by
    refine ⟨by omega, hfr, hregs, h_err, h_prog, h_r30, h_r0, h_r1, h_r2,
      fun hc => by omega, fun hc => by omega, by simpa [hpc_vm] using hcu⟩
  obtain ⟨k, hk, hcode, herr', hpcFinal, hr0Final⟩ :=
    lnsym_wholeCfg_sound (mulLoopPcMapSimSpec base retAddr sys) fuel vm s hpc' hsim hrun hgenuine
  exact ⟨k, hk, hcode, herr', hpcFinal, hr0Final⟩

/-- **Non-Vacuity Witness (`mulLoop_nonVacuous_witness`):**
Proves that EVERY hypothesis of `mulLoop_lnsym_closed_form` and `mulLoop_wholeCfg_lnsym_sound`
is jointly satisfiable by constructing an explicit `ArmState` via `set_program (wordsToProgram ...)`
and checking `3 + 7 * 5 = 38` on unmodified `LNSym` `Arm.run`! -/
theorem mulLoop_nonVacuous_witness :
    ∃ (s : ArmState),
      r .ERR (run 23 s) = .None ∧
      r .PC (run 23 s) = 0x2000#64 ∧
      r (.GPR 0#5) (run 23 s) = (38 : UInt64).toBitVec ∧
      r (.GPR 2#5) (run 23 s) = 0#64 := by
  let base : BitVec 64 := 0x1000#64
  let retAddr : BitVec 64 := 0x2000#64
  let s0 : ArmState :=
    w (.GPR 30#5) retAddr
      (w (.GPR 2#5) (BitVec.ofNat 64 7)
        (w (.GPR 1#5) (5 : UInt64).toBitVec
          (w (.GPR 0#5) (3 : UInt64).toBitVec
            (w .PC base
              (w .ERR .None
                (set_program ArmState.default (wordsToProgram base mulLoopArmWords)))))))
  have hprog0 : ProgramLoadedAt (set_program ArmState.default (wordsToProgram base mulLoopArmWords))
      base mulLoopArmWords :=
    programLoadedAt_set_program ArmState.default base mulLoopArmWords (by decide)
  have hprog : ProgramLoadedAt s0 base mulLoopArmWords :=
    programLoadedAt_w (programLoadedAt_w (programLoadedAt_w (programLoadedAt_w
      (programLoadedAt_w (programLoadedAt_w hprog0)))))
  have hclosed := mulLoop_lnsym_closed_form s0 base retAddr 7 (by decide) 3 5
    hprog
    (by simp [s0, trjitt_arm64_simp])
    (by simp [s0, trjitt_arm64_simp])
    (by simp [s0, trjitt_arm64_simp])
    (by simp [s0, trjitt_arm64_simp])
    (by simp [s0, trjitt_arm64_simp])
    (by simp [s0, trjitt_arm64_simp])
  exact ⟨s0, hclosed⟩

end ConcreteArm64Loop

/-! ## 5. Compile-Time 3-Axiom Allowlist Gates -/

#trjitt_verify_axioms liftLocalStepToWholeCfg_dichotomy
#trjitt_verify_axioms liftLocalStepToWholeCfg_sound
#trjitt_verify_axioms liftBlockStepToWholeCfg_dichotomy
#trjitt_verify_axioms liftBlockStepToWholeCfg_sound
#trjitt_verify_axioms stepIr_contFused2_cu_pos
#trjitt_verify_axioms IrSimSpec.dichotomy
#trjitt_verify_axioms IrSimSpec.sound
#trjitt_verify_axioms liftIrLocalStepToWholeCfg_dichotomy
#trjitt_verify_axioms liftIrLocalStepToWholeCfg_sound
#trjitt_verify_axioms optimizeSbpf_compose_irWholeCfg_sound
#trjitt_verify_axioms lnsym_wholeCfg_sound
#trjitt_verify_axioms lnsym_irWholeCfg_sound
#trjitt_verify_axioms lnsym_blockWholeCfg_sound
#trjitt_verify_axioms arm64_wholeCfg_sound
#trjitt_verify_axioms arm64_irWholeCfg_sound
#trjitt_verify_axioms publishAndFlush?_enables_fetch
#trjitt_verify_axioms publishWithoutFlush?_traps
#trjitt_verify_axioms lnsymCostedIsa_wholeCfg_sound
#trjitt_verify_axioms stepN_zellicX86_iff
#trjitt_verify_axioms zellicX86_wholeCfg_sound
#trjitt_verify_axioms zellicX86_irWholeCfg_sound
#trjitt_verify_axioms mulLoop_body_step_lnsym
#trjitt_verify_axioms mulLoop_lnsym_closed_form
#trjitt_verify_axioms mulLoop_wholeCfg_lnsym_sound
#trjitt_verify_axioms mulLoop_nonVacuous_witness

end Trjitt.Cfg.MultiBlock
