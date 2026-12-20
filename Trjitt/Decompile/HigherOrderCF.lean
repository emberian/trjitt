import Trjitt.Decompile.Components
import Trjitt.Decompile.Summary
import Trjitt.Decompile.Contract
import Trjitt.Decompile.SymPlan

/-!
# Higher-Order Omnisemantics & CPS Characteristic Formulas for sBPF

Replaces monolithic single-path first-order theorems (`StaticPre b → runFuel = .halt .ok out`)
with a monotone higher-order predicate-transformer / continuation-passing semantics:

* `EvalN p sys n s c s'` is the exact operational big-step relation: executing `stepInsn`
  deterministically for `n ≥ 1` steps reaches `.halt c s'`, independent of synthetic
  `runFuel ... 0` exhaustion.
* `WPn p sys k Φ s` and `WP p sys Φ s` are the fuel-bounded and unbounded weakest-precondition
  characteristic transformers over arbitrary exit continuations `Φ : ExitCode → VmState → Prop`.
* **Omnisemantics Forward + Backward Duality**: from a single characteristic-formula theorem
  `∀ Φ, CF s Φ → WP p sys Φ s`, instantiating `Φ` yields both deterministic forward execution
  (`cf_forward`) and backward partial correctness / error characterization (`cf_backward`,
  `cf_backward_runFuel`), plus exact equivalence `wp_iff_forall_evalN`.
* **Two-Continuation CPS (`WPK`) & Compositional Combinators**: `WP.mono`, `WP.conj`,
  `WPK.bind` / `WP.cut` (prove a join continuation once and compose all predecessors),
  `WPK.ite` / `WP.ite`, `WP.call` (lifting `Summary` into higher-order CPS), `WPn.syscall`
  (lifting `Contract.Meets`), `WP.loop_wf` / `WPK.loop_nat` (well-founded and step-indexed
  loops), and `WP.ofSegment` / `WP.ofIterate` (connecting `Components.Segment.iterate_sound`).
-/

namespace Trjitt.Decompile.HigherOrderCF
open Sbpf Summary Contract

/-- Continuation postcondition over an sBPF exit code and halting VM state. -/
abbrev Post := ExitCode → VmState → Prop

/-! ## Exact Operational Termination (`EvalN`) -/

/-- Exact `n`-step operational halting relation: `s` takes `n ≥ 1` `stepInsn` transitions and
terminates with `.halt c s'`. Unlike raw `runFuel p sys 0 s = .halt .outOfCompute s`, `EvalN`
never conflates caller fuel truncation with a real VM halt. -/
inductive EvalN (p : VerifiedProgram) (sys : SyscallHandler) :
    Nat → VmState → ExitCode → VmState → Prop where
  | halt {s : VmState} {c : ExitCode} {s' : VmState} :
      stepInsn p sys s = .halt c s' → EvalN p sys 1 s c s'
  | step {n : Nat} {s t : VmState} {c : ExitCode} {s' : VmState} :
      stepInsn p sys s = .cont t → EvalN p sys n t c s' → EvalN p sys (n + 1) s c s'

variable {p : VerifiedProgram} {sys : SyscallHandler}

theorem EvalN.pos {n : Nat} {s s' : VmState} {c : ExitCode}
    (h : EvalN p sys n s c s') : 1 ≤ n := by
  cases h <;> omega

/-- Exact operational execution is deterministic in step count, exit code, and halting state. -/
theorem EvalN.deterministic {n₁ n₂ : Nat} {s s₁ s₂ : VmState} {c₁ c₂ : ExitCode}
    (h₁ : EvalN p sys n₁ s c₁ s₁) (h₂ : EvalN p sys n₂ s c₂ s₂) :
    n₁ = n₂ ∧ c₁ = c₂ ∧ s₁ = s₂ := by
  induction h₁ generalizing n₂ with
  | halt hs₁ =>
    cases h₂ with
    | halt hs₂ =>
      rw [hs₁] at hs₂
      injection hs₂ with hc hs
      exact ⟨rfl, hc, hs⟩
    | step hs₂ _ =>
      rw [hs₁] at hs₂
      cases hs₂
  | step hs₁ hrest ih =>
    cases h₂ with
    | halt hs₂ =>
      rw [hs₁] at hs₂
      cases hs₂
    | step hs₂ hrest₂ =>
      rw [hs₁] at hs₂
      injection hs₂ with ht
      subst ht
      obtain ⟨hn, hc, hs⟩ := ih hrest₂
      exact ⟨congrArg (· + 1) hn, hc, hs⟩

/-- An `n`-step operational halt fixes `runFuel p sys fuel s` for every `fuel ≥ n`. -/
theorem EvalN.runFuel_eq {n : Nat} {s s' : VmState} {c : ExitCode}
    (h : EvalN p sys n s c s') :
    ∀ fuel, n ≤ fuel → runFuel p sys fuel s = .halt c s' := by
  induction h with
  | halt hs =>
    intro fuel hle
    cases fuel with
    | zero => omega
    | succ m => simp only [runFuel, hs]
  | step hs _ ih =>
    intro fuel hle
    cases fuel with
    | zero => omega
    | succ m =>
      simp only [runFuel, hs]
      exact ih m (by omega)

/-- Any `runFuel` halt that is not a synthetic `fuel = 0` truncation with positive CU comes
from an exact `EvalN` derivation of length `≤ fuel` (or `+ 1` if `fuel = 0` and `cu ≤ 0`). -/
theorem EvalN.of_runFuel {fuel : Nat} {s s' : VmState} {c : ExitCode}
    (h : runFuel p sys fuel s = .halt c s')
    (hreal : c ≠ .outOfCompute ∨ s'.cu ≤ 0) :
    ∃ n, n ≤ fuel + 1 ∧ EvalN p sys n s c s' := by
  induction fuel generalizing s with
  | zero =>
    simp only [runFuel] at h
    injection h with hc hs
    subst hc; subst hs
    rcases hreal with hne | hcu
    · exact absurd rfl hne
    · refine ⟨1, by omega, EvalN.halt ?_⟩
      simp only [stepInsn, hcu, ↓reduceIte]
  | succ m ih =>
    simp only [runFuel] at h
    cases hs : stepInsn p sys s with
    | halt c₀ s₀ =>
      rw [hs] at h
      injection h with hc hs'
      subst hc; subst hs'
      exact ⟨1, by omega, EvalN.halt hs⟩
    | cont t =>
      rw [hs] at h
      obtain ⟨n, hn, hev⟩ := ih h
      exact ⟨n + 1, by omega, EvalN.step hs hev⟩

/-- When `c ≠ .outOfCompute`, `runFuel p sys fuel s = .halt c s'` yields an exact `EvalN`
strictly within `fuel` steps (`n ≤ fuel`). -/
theorem EvalN.of_runFuel_ne_ooc {fuel : Nat} {s s' : VmState} {c : ExitCode}
    (h : runFuel p sys fuel s = .halt c s') (hne : c ≠ .outOfCompute) :
    ∃ n, n ≤ fuel ∧ EvalN p sys n s c s' := by
  induction fuel generalizing s with
  | zero =>
    simp only [runFuel] at h
    injection h with hc _
    exact absurd hc.symm hne
  | succ m ih =>
    simp only [runFuel] at h
    cases hs : stepInsn p sys s with
    | halt c₀ s₀ =>
      rw [hs] at h
      injection h with hc hs'
      subst hc; subst hs'
      exact ⟨1, by omega, EvalN.halt hs⟩
    | cont t =>
      rw [hs] at h
      obtain ⟨n, hn, hev⟩ := ih h
      exact ⟨n + 1, by omega, EvalN.step hs hev⟩

/-- `Summary.Reaches` composes unconditionally with `EvalN`, preserving the step upper bound. -/
theorem EvalN.of_reaches {n m : Nat} {s t s' : VmState} {c : ExitCode}
    (hr : Reaches p sys s n t) (hev : EvalN p sys m t c s') :
    ∃ k, k ≤ n + m ∧ EvalN p sys k s c s' := by
  induction n generalizing s with
  | zero =>
    have h0 := hr 0
    simp only [runFuel] at h0
    injection h0 with _ hst
    subst hst
    exact ⟨m, by omega, hev⟩
  | succ n ih =>
    cases hs : stepInsn p sys s with
    | halt c₀ s₀ =>
      have hm := hr m
      rw [show m + (n + 1) = (m + n) + 1 by omega, runFuel, hs] at hm
      rw [hev.runFuel_eq m (Nat.le_refl m)] at hm
      injection hm with hc hs'
      subst hc; subst hs'
      have hpos := hev.pos
      exact ⟨1, by omega, EvalN.halt hs⟩
    | cont s₁ =>
      have hr₁ : Reaches p sys s₁ n t := by
        intro fuel
        have h := hr fuel
        rw [show fuel + (n + 1) = (fuel + n) + 1 by omega, runFuel, hs] at h
        exact h
      obtain ⟨k, hk, hev₁⟩ := ih hr₁
      exact ⟨k + 1, by omega, EvalN.step hs hev₁⟩

/-! ## Higher-Order CPS Predicate Transformers (`WPn`, `WP`) -/

/-- Fuel-bounded weakest precondition / higher-order characteristic formula: `s` terminates in
at most `k` operational steps in an exit code and state satisfying the continuation `Φ`. -/
def WPn (p : VerifiedProgram) (sys : SyscallHandler) (k : Nat) (Φ : Post) (s : VmState) : Prop :=
  ∃ n c s', n ≤ k ∧ EvalN p sys n s c s' ∧ Φ c s'

/-- Unbounded weakest precondition / higher-order characteristic formula. -/
def WP (p : VerifiedProgram) (sys : SyscallHandler) (Φ : Post) (s : VmState) : Prop :=
  ∃ k, WPn p sys k Φ s

theorem WPn.to_runFuel {k : Nat} {Φ : Post} {s : VmState} (h : WPn p sys k Φ s) :
    ∃ c s', (∀ m, k ≤ m → runFuel p sys m s = .halt c s') ∧ Φ c s' := by
  obtain ⟨n, c, s', hle, hev, hφ⟩ := h
  exact ⟨c, s', fun m hm => hev.runFuel_eq m (Nat.le_trans hle hm), hφ⟩

theorem WP.to_runFuel {Φ : Post} {s : VmState} (h : WP p sys Φ s) :
    ∃ fuel c s', (∀ m, fuel ≤ m → runFuel p sys m s = .halt c s') ∧ Φ c s' := by
  obtain ⟨k, hwp⟩ := h
  obtain ⟨c, s', hrun, hφ⟩ := hwp.to_runFuel
  exact ⟨k, c, s', hrun, hφ⟩

theorem WP.to_runFuel_exists {Φ : Post} {s : VmState} (h : WP p sys Φ s) :
    ∃ fuel c s', runFuel p sys fuel s = .halt c s' ∧ Φ c s' := by
  obtain ⟨fuel, c, s', hrun, hφ⟩ := h.to_runFuel
  exact ⟨fuel, c, s', hrun fuel (Nat.le_refl fuel), hφ⟩

theorem WPn.mono {k : Nat} {Φ₁ Φ₂ : Post} {s : VmState}
    (himp : ∀ c s', Φ₁ c s' → Φ₂ c s') (h : WPn p sys k Φ₁ s) : WPn p sys k Φ₂ s := by
  obtain ⟨n, c, s', hle, hev, hφ⟩ := h
  exact ⟨n, c, s', hle, hev, himp c s' hφ⟩

theorem WPn.mono_bound {k₁ k₂ : Nat} {Φ : Post} {s : VmState}
    (hle : k₁ ≤ k₂) (h : WPn p sys k₁ Φ s) : WPn p sys k₂ Φ s := by
  obtain ⟨n, c, s', hn, hev, hφ⟩ := h
  exact ⟨n, c, s', Nat.le_trans hn hle, hev, hφ⟩

theorem WP.mono {Φ₁ Φ₂ : Post} {s : VmState}
    (himp : ∀ c s', Φ₁ c s' → Φ₂ c s') (h : WP p sys Φ₁ s) : WP p sys Φ₂ s := by
  obtain ⟨k, hwp⟩ := h
  exact ⟨k, hwp.mono himp⟩

/-- Omnisemantics conjunction: determinism allows combining independent postconditions. -/
theorem WPn.conj {k₁ k₂ : Nat} {Φ₁ Φ₂ : Post} {s : VmState}
    (h₁ : WPn p sys k₁ Φ₁ s) (h₂ : WPn p sys k₂ Φ₂ s) :
    WPn p sys (min k₁ k₂) (fun c s' => Φ₁ c s' ∧ Φ₂ c s') s := by
  obtain ⟨n₁, c₁, s₁, hle₁, hev₁, hφ₁⟩ := h₁
  obtain ⟨n₂, c₂, s₂, hle₂, hev₂, hφ₂⟩ := h₂
  obtain ⟨rfl, rfl, rfl⟩ := hev₁.deterministic hev₂
  exact ⟨n₁, c₁, s₁, Nat.le_min.mpr ⟨hle₁, hle₂⟩, hev₁, ⟨hφ₁, hφ₂⟩⟩

theorem WP.conj {Φ₁ Φ₂ : Post} {s : VmState}
    (h₁ : WP p sys Φ₁ s) (h₂ : WP p sys Φ₂ s) :
    WP p sys (fun c s' => Φ₁ c s' ∧ Φ₂ c s') s := by
  obtain ⟨k₁, hwp₁⟩ := h₁
  obtain ⟨k₂, hwp₂⟩ := h₂
  exact ⟨min k₁ k₂, hwp₁.conj hwp₂⟩

theorem WPn.step_halt {k : Nat} {Φ : Post} {s s' : VmState} {c : ExitCode}
    (hs : stepInsn p sys s = .halt c s') (hφ : Φ c s') :
    WPn p sys (k + 1) Φ s :=
  ⟨1, c, s', by omega, EvalN.halt hs, hφ⟩

theorem WPn.step_cont {k : Nat} {Φ : Post} {s t : VmState}
    (hs : stepInsn p sys s = .cont t) (hrest : WPn p sys k Φ t) :
    WPn p sys (k + 1) Φ s := by
  obtain ⟨n, c, s', hle, hev, hφ⟩ := hrest
  exact ⟨n + 1, c, s', by omega, EvalN.step hs hev, hφ⟩

theorem WP.step_halt {Φ : Post} {s s' : VmState} {c : ExitCode}
    (hs : stepInsn p sys s = .halt c s') (hφ : Φ c s') :
    WP p sys Φ s :=
  ⟨1, WPn.step_halt hs hφ⟩

theorem WP.step_cont {Φ : Post} {s t : VmState}
    (hs : stepInsn p sys s = .cont t) (hrest : WP p sys Φ t) :
    WP p sys Φ s := by
  obtain ⟨k, hwp⟩ := hrest
  exact ⟨k + 1, WPn.step_cont hs hwp⟩

theorem WPn.ite {k : Nat} {P : Prop} {Φ : Post} {s : VmState}
    (ht : P → WPn p sys k Φ s) (hf : ¬P → WPn p sys k Φ s) :
    WPn p sys k Φ s := by
  by_cases h : P
  · exact ht h
  · exact hf h

theorem WP.ite {P : Prop} {Φ : Post} {s : VmState}
    (ht : P → WP p sys Φ s) (hf : ¬P → WP p sys Φ s) :
    WP p sys Φ s := by
  by_cases h : P
  · exact ht h
  · exact hf h

/-- Lift any first-order `runFuel p sys fuel s = .halt c s'` certificate (with `c ≠ .outOfCompute`,
e.g. `.ok`) into a higher-order fuel-bounded `WPn` over an arbitrary continuation `Φ`. -/
theorem WPn.of_runFuel_ne_ooc {fuel : Nat} {c : ExitCode} {s s' : VmState} {Φ : Post}
    (hrun : runFuel p sys fuel s = .halt c s') (hne : c ≠ .outOfCompute) (hφ : Φ c s') :
    WPn p sys fuel Φ s := by
  obtain ⟨n, hle, hev⟩ := EvalN.of_runFuel_ne_ooc hrun hne
  exact ⟨n, c, s', hle, hev, hφ⟩

theorem WPn.of_runFuel_ok {fuel : Nat} {s s' : VmState} {Φ : Post}
    (hrun : runFuel p sys fuel s = .halt .ok s') (hφ : Φ .ok s') :
    WPn p sys fuel Φ s :=
  WPn.of_runFuel_ne_ooc hrun (by decide) hφ

theorem WP.of_runFuel_ok {fuel : Nat} {s s' : VmState} {Φ : Post}
    (hrun : runFuel p sys fuel s = .halt .ok s') (hφ : Φ .ok s') :
    WP p sys Φ s :=
  ⟨fuel, WPn.of_runFuel_ok hrun hφ⟩

/-! ## Omnisemantics Forward + Backward Duality -/

/-- **Forward determinism from a higher-order CF**: instantiating `Φ` to the singleton
predicate `fun c s' => c = c₀ ∧ s' = s₀` extracts a concrete halting run. -/
theorem cf_forward {CF : VmState → Post → Prop} {s s₀ : VmState} {c₀ : ExitCode}
    (hsound : ∀ Φ, CF s Φ → WP p sys Φ s)
    (hcf : CF s (fun c s' => c = c₀ ∧ s' = s₀)) :
    ∃ fuel, ∀ m, fuel ≤ m → runFuel p sys m s = .halt c₀ s₀ := by
  obtain ⟨fuel, c, s', hrun, ⟨rfl, rfl⟩⟩ := (hsound _ hcf).to_runFuel
  exact ⟨fuel, hrun⟩

/-- **Backward partial correctness / error characterization from the same CF**: any exact
operational execution from `s` must satisfy every continuation `Φ` proved by `CF s Φ`. -/
theorem cf_backward {CF : VmState → Post → Prop} {s s' : VmState} {c : ExitCode} {n : Nat}
    {Φ : Post}
    (hsound : ∀ Ψ, CF s Ψ → WP p sys Ψ s)
    (hcf : CF s Φ) (hev : EvalN p sys n s c s') :
    Φ c s' := by
  obtain ⟨_, m, c₀, s₀, _, hev₀, hφ⟩ := hsound Φ hcf
  obtain ⟨_, rfl, rfl⟩ := hev.deterministic hev₀
  exact hφ

/-- Backward characterization directly on `runFuel` for every genuine VM halt. -/
theorem cf_backward_runFuel {CF : VmState → Post → Prop} {s s' : VmState} {c : ExitCode}
    {fuel : Nat} {Φ : Post}
    (hsound : ∀ Ψ, CF s Ψ → WP p sys Ψ s)
    (hcf : CF s Φ) (hrun : runFuel p sys fuel s = .halt c s')
    (hreal : c ≠ .outOfCompute ∨ s'.cu ≤ 0) :
    Φ c s' := by
  obtain ⟨n, _, hev⟩ := EvalN.of_runFuel hrun hreal
  exact cf_backward hsound hcf hev

/-- Universal omnisemantics duality: once `s` terminates, `WP` is logically equivalent to
universal quantification over all halting executions from `s`. -/
theorem wp_iff_forall_evalN {s : VmState} (hterm : WP p sys (fun _ _ => True) s) (Φ : Post) :
    WP p sys Φ s ↔ ∀ n c s', EvalN p sys n s c s' → Φ c s' := by
  constructor
  · intro hwp n c s' hev
    obtain ⟨_, _, c₀, s₀, _, hev₀, hφ⟩ := hwp
    obtain ⟨_, rfl, rfl⟩ := hev.deterministic hev₀
    exact hφ
  · intro hall
    obtain ⟨k, n, c, s', hle, hev, _⟩ := hterm
    exact ⟨k, n, c, s', hle, hev, hall n c s' hev⟩

/-! ## Two-Continuation CPS (`WPK`) for Join Points, Segments & Loops -/

/-- Two-continuation bounded CPS transformer: within at most `k` steps from `s`, execution
either reaches a join-point state satisfying `Ψ` (normal exit continuation) or halts early
with an outcome satisfying `Φ` (early/final halt continuation). -/
inductive WPK (p : VerifiedProgram) (sys : SyscallHandler) (Ψ : VmState → Prop) (Φ : Post) :
    Nat → VmState → Prop where
  | pure {k : Nat} {s : VmState} : Ψ s → WPK p sys Ψ Φ k s
  | halt {k : Nat} {s s' : VmState} {c : ExitCode} :
      stepInsn p sys s = .halt c s' → Φ c s' → WPK p sys Ψ Φ (k + 1) s
  | step {k : Nat} {s t : VmState} :
      stepInsn p sys s = .cont t → WPK p sys Ψ Φ k t → WPK p sys Ψ Φ (k + 1) s

theorem WPK.mono_bound {Ψ : VmState → Prop} {Φ : Post} {k₁ k₂ : Nat} {s : VmState}
    (hle : k₁ ≤ k₂) (h : WPK p sys Ψ Φ k₁ s) : WPK p sys Ψ Φ k₂ s := by
  induction h generalizing k₂ with
  | pure hψ => exact .pure hψ
  | halt hs hφ =>
    cases k₂ with
    | zero => omega
    | succ m => exact .halt hs hφ
  | step hs _ ih =>
    cases k₂ with
    | zero => omega
    | succ m => exact .step hs (ih (by omega))

theorem WPK.mono {Ψ₁ Ψ₂ : VmState → Prop} {Φ₁ Φ₂ : Post} {k : Nat} {s : VmState}
    (hψ : ∀ t, Ψ₁ t → Ψ₂ t) (hφ : ∀ c t, Φ₁ c t → Φ₂ c t)
    (h : WPK p sys Ψ₁ Φ₁ k s) : WPK p sys Ψ₂ Φ₂ k s := by
  induction h with
  | pure h => exact .pure (hψ _ h)
  | halt hs h => exact .halt hs (hφ _ _ h)
  | step hs _ ih => exact .step hs ih

/-- **CPS Join-Point / Segment Composition (`WPK.bind`)**: prove the continuation from a
join point `Ψ₁` ONCE, and compose any number of incoming predecessors by function composition. -/
theorem WPK.bind {Ψ₁ Ψ₂ : VmState → Prop} {Φ : Post} {k₁ k₂ : Nat} {s : VmState}
    (hpre : WPK p sys Ψ₁ Φ k₁ s)
    (hcont : ∀ t, Ψ₁ t → WPK p sys Ψ₂ Φ k₂ t) :
    WPK p sys Ψ₂ Φ (k₁ + k₂) s := by
  induction hpre with
  | pure hψ =>
    exact (hcont _ hψ).mono_bound (Nat.le_add_left _ _)
  | halt hs hφ =>
    rw [Nat.add_right_comm]
    exact .halt hs hφ
  | step hs _ ih =>
    rw [Nat.add_right_comm]
    exact .step hs ih

/-- Discharge a two-continuation `WPK` prefix into a full `WPn` by supplying the join
continuation `∀ t, Ψ t → WPn p sys k₂ Φ t`. -/
theorem WPK.toWPn {Ψ : VmState → Prop} {Φ : Post} {k₁ k₂ : Nat} {s : VmState}
    (hpre : WPK p sys Ψ Φ k₁ s)
    (hcont : ∀ t, Ψ t → WPn p sys k₂ Φ t) :
    WPn p sys (k₁ + k₂) Φ s := by
  induction hpre with
  | pure hψ =>
    exact (hcont _ hψ).mono_bound (Nat.le_add_left _ _)
  | halt hs hφ =>
    rw [Nat.add_right_comm]
    exact WPn.step_halt hs hφ
  | step hs _ ih =>
    rw [Nat.add_right_comm]
    exact WPn.step_cont hs ih

theorem WPK.toWP {Ψ : VmState → Prop} {Φ : Post} {k₁ : Nat} {s : VmState}
    (hpre : WPK p sys Ψ Φ k₁ s)
    (hcont : ∀ t, Ψ t → WP p sys Φ t) :
    WP p sys Φ s := by
  induction hpre with
  | pure hψ => exact hcont _ hψ
  | halt hs hφ => exact WP.step_halt hs hφ
  | step hs _ ih => exact WP.step_cont hs ih

/-- `WPn` is equivalent to `WPK` with an uninhabited normal-exit continuation `False`. -/
theorem WPK.iff_WPn {Φ : Post} {k : Nat} {s : VmState} :
    WPK p sys (fun _ => False) Φ k s ↔ WPn p sys k Φ s := by
  constructor
  · intro h
    simpa only [Nat.add_zero] using h.toWPn (k₂ := 0) (fun _ hf => False.elim hf)
  · intro ⟨n, c, s', hle, hev, hφ⟩
    suffices WPK p sys (fun _ => False) Φ n s from this.mono_bound hle
    clear hle
    induction hev with
    | halt hs => exact .halt hs hφ
    | step hs _ ih => exact .step hs (ih hφ)

theorem WPK.ite {Ψ : VmState → Prop} {Φ : Post} {k : Nat} {P : Prop} {s : VmState}
    (ht : P → WPK p sys Ψ Φ k s) (hf : ¬P → WPK p sys Ψ Φ k s) :
    WPK p sys Ψ Φ k s := by
  by_cases h : P
  · exact ht h
  · exact hf h

/-- Cut / join-point rule for `WP`: split execution at a join invariant `Ψ`. -/
theorem WP.cut {Ψ : VmState → Prop} {Φ : Post} {k₁ : Nat} {s : VmState}
    (hpre : WPK p sys Ψ Φ k₁ s) (hjoin : ∀ t, Ψ t → WP p sys Φ t) :
    WP p sys Φ s :=
  hpre.toWP hjoin

/-! ## Lifting `Summary.Reaches`, `Summary.call`, and `Contract.Meets` into Higher-Order CPS -/

theorem WPn.bind_reaches {n k : Nat} {Φ : Post} {s t : VmState}
    (hr : Reaches p sys s n t) (hcont : WPn p sys k Φ t) :
    WPn p sys (n + k) Φ s := by
  obtain ⟨m, c, s', hle, hev, hφ⟩ := hcont
  obtain ⟨r, hrle, hev'⟩ := EvalN.of_reaches hr hev
  exact ⟨r, c, s', by omega, hev', hφ⟩

theorem WP.bind_reaches {n : Nat} {Φ : Post} {s t : VmState}
    (hr : Reaches p sys s n t) (hcont : WP p sys Φ t) :
    WP p sys Φ s := by
  obtain ⟨k, hwp⟩ := hcont
  exact ⟨n + k, hwp.bind_reaches hr⟩

/-- Caller-frame preservation witness after returning from an internal function call. -/
structure CallerFramePreserved (c t : VmState) : Prop where
  frames : t.frames = c.frames
  pc : t.pc = c.pc + 1
  r6 : t.getReg 6 = c.getReg 6
  r7 : t.getReg 7 = c.getReg 7
  r8 : t.getReg 8 = c.getReg 8
  r9 : t.getReg 9 = c.getReg 9
  r10 : t.getReg 10 = c.getReg 10

/-- **Higher-Order CPS Call Rule (fuel-bounded)**: lifts any `Summary p sys` from `Summary.lean`
into a single higher-order CPS call combinator, eliminating caller-frame boilerplate. -/
theorem WPn.call (S : Summary p sys) {c : VmState} {k : Nat} {Φ : Post}
    (hf : Fetch p c.pc (.callImm S.entry)) (ok : CallOk p c S.entry)
    (hpre : S.pre (enterCall p c S.entry)) (hb : Budget c (S.bound + 1))
    (hcont : ∀ n t, n ≤ S.bound + 1 → CallerFramePreserved c t →
      t.cu = c.cu - Int64.ofInt n → S.post (enterCall p c S.entry) t →
      WPn p sys k Φ t) :
    WPn p sys (S.bound + 1 + k) Φ c := by
  obtain ⟨n, t, hn, hr, hfr, hpc, hr6, hr7, hr8, hr9, hr10, hcu, hpost⟩ :=
    S.call hf ok hpre hb
  have hwp := hcont n t hn ⟨hfr, hpc, hr6, hr7, hr8, hr9, hr10⟩ hcu hpost
  exact (hwp.bind_reaches hr).mono_bound (by omega)

/-- **Higher-Order CPS Call Rule (unbounded)**: lifts `Summary p sys` directly into `WP`. -/
theorem WP.call (S : Summary p sys) {c : VmState} {Φ : Post}
    (hf : Fetch p c.pc (.callImm S.entry)) (ok : CallOk p c S.entry)
    (hpre : S.pre (enterCall p c S.entry)) (hb : Budget c (S.bound + 1))
    (hcont : ∀ n t, n ≤ S.bound + 1 → CallerFramePreserved c t →
      t.cu = c.cu - Int64.ofInt n → S.post (enterCall p c S.entry) t →
      WP p sys Φ t) :
    WP p sys Φ c := by
  obtain ⟨n, t, hn, hr, hfr, hpc, hr6, hr7, hr8, hr9, hr10, hcu, hpost⟩ :=
    S.call hf ok hpre hb
  exact (hcont n t hn ⟨hfr, hpc, hr6, hr7, hr8, hr9, hr10⟩ hcu hpost).bind_reaches hr

/-- **Higher-Order CPS Syscall Rule**: lifts any `Contract.Meets` specification into `WPK`,
routing continuing outcomes to `Ψ` (with both `Within` and `ok`) and halting outcomes to `Φ`
(with `Within` and call-site PC). -/
theorem WPK.syscall {hash : UInt32} {pre : VmState → Prop}
    {eff : VmState → Effects} {ok : VmState → VmState → Prop}
    {Ψ : VmState → Prop} {Φ : Post} {s : VmState}
    (hm : Meets sys hash pre eff ok)
    (hf : Fetch p s.pc (.callSyscall hash)) (hcu : ¬s.cu ≤ 0)
    (hpre : pre (Contract.args s))
    (hcont : ∀ t, Within (eff (Contract.args s)) (Contract.args s) t →
      ok (Contract.args s) t → Ψ t)
    (hhalt : ∀ c t, Within (eff (Contract.args s)) (Contract.args s) t →
      Φ c { t with pc := s.pc }) :
    WPK p sys Ψ Φ 1 s := by
  have hstep := Contract.step_syscall (p := p) (sys := sys) hf hcu
  have hwithin := hm.within (Contract.args s) hpre
  cases hout : sys hash (Contract.args s) with
  | cont t =>
    have hstep' : stepInsn p sys s = .cont t := by
      rw [hstep, Contract.invoke]
      change (match sys hash (Contract.args s) with
        | StepOutcome.cont t => StepOutcome.cont t
        | StepOutcome.halt c t => StepOutcome.halt c { t with pc := s.pc }) = _
      rw [hout]
    rw [hout] at hwithin
    exact .step hstep' (.pure (hcont t hwithin (hm.result _ _ hpre hout)))
  | halt c t =>
    have hstep' : stepInsn p sys s = .halt c { t with pc := s.pc } := by
      rw [hstep, Contract.invoke]
      change (match sys hash (Contract.args s) with
        | StepOutcome.cont t => StepOutcome.cont t
        | StepOutcome.halt c t => StepOutcome.halt c { t with pc := s.pc }) = _
      rw [hout]
    rw [hout] at hwithin
    exact .halt hstep' (hhalt c t hwithin)

theorem WPn.syscall {hash : UInt32} {pre : VmState → Prop}
    {eff : VmState → Effects} {ok : VmState → VmState → Prop}
    {k : Nat} {Φ : Post} {s : VmState}
    (hm : Meets sys hash pre eff ok)
    (hf : Fetch p s.pc (.callSyscall hash)) (hcu : ¬s.cu ≤ 0)
    (hpre : pre (Contract.args s))
    (hcont : ∀ t, Within (eff (Contract.args s)) (Contract.args s) t →
      ok (Contract.args s) t → WPn p sys k Φ t)
    (hhalt : ∀ c t, Within (eff (Contract.args s)) (Contract.args s) t →
      Φ c { t with pc := s.pc }) :
    WPn p sys (k + 1) Φ s := by
  have h := WPK.syscall (p := p) (Ψ := fun t => WPn p sys k Φ t) (Φ := Φ)
    hm hf hcu hpre hcont hhalt
  simpa only [Nat.add_comm] using h.toWPn (fun _ hw => hw)

/-! ## Higher-Order Loop Combinators (Step-Indexed, Well-Founded & `Components.Segment`) -/

/-- **Step-indexed higher-order loop combinator**: a loop body of cost `≤ stepK` per iteration
that strictly decrements a natural variant `m` yields a `WPK` of cost `≤ m * stepK`. -/
theorem WPK.loop_nat {Inv : Nat → VmState → Prop} {Ψ : VmState → Prop} {Φ : Post}
    {stepK : Nat}
    (hbase : ∀ s, Inv 0 s → Ψ s)
    (hstep : ∀ m s, Inv (m + 1) s →
      WPK p sys (fun t => Ψ t ∨ ∃ m', m' ≤ m ∧ Inv m' t) Φ stepK s) :
    ∀ m s, Inv m s → WPK p sys Ψ Φ (m * stepK) s := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro s hinv
    cases m with
    | zero => exact .pure (hbase s hinv)
    | succ m =>
      have hbody := hstep m s hinv
      have hcomb : WPK p sys Ψ Φ (stepK + m * stepK) s :=
        hbody.bind fun t ht => by
          rcases ht with hψ | ⟨m', hm', hinv'⟩
          · exact .pure hψ
          · exact (ih m' (by omega) t hinv').mono_bound (Nat.mul_le_mul_right stepK hm')
      simpa only [Nat.succ_mul, Nat.add_comm] using hcomb

/-- **Well-founded higher-order loop combinator**: parameterized over an arbitrary well-founded
order `R : α → α → Prop`, invariant `Inv : α → VmState → Prop`, and arbitrary continuation `Φ`.
Each iteration either exits into `WP p sys Φ`, halts into `Φ`, or reaches a strictly smaller
variant `a'` (`R a' a`) via a bounded `WPK` body. -/
theorem WP.loop_wf {α : Type} {R : α → α → Prop} (hwf : WellFounded R)
    {Inv : α → VmState → Prop} {Φ : Post}
    (hbody : ∀ a s, Inv a s →
      ∃ k, WPK p sys (fun t => WP p sys Φ t ∨ ∃ a', R a' a ∧ Inv a' t) Φ k s) :
    ∀ a s, Inv a s → WP p sys Φ s := by
  intro a
  induction a using hwf.induction with
  | h a ih =>
    intro s hinv
    obtain ⟨k, hwpk⟩ := hbody a s hinv
    exact hwpk.toWP fun t ht => by
      rcases ht with hdone | ⟨a', hr, hinv'⟩
      · exact hdone
      · exact ih a' hr t hinv'

/-- Unbounded well-founded loop combinator for `WPK` (yielding an exit continuation `Ψ`). -/
theorem WPK.loop_wf {α : Type} {R : α → α → Prop} (hwf : WellFounded R)
    {Inv : α → VmState → Prop} {Ψ : VmState → Prop} {Φ : Post}
    (hbody : ∀ a s, Inv a s →
      ∃ k, WPK p sys (fun t => Ψ t ∨ ∃ a', R a' a ∧ Inv a' t) Φ k s) :
    ∀ a s, Inv a s → ∃ k, WPK p sys Ψ Φ k s := by
  intro a
  induction a using hwf.induction with
  | h a ih =>
    intro s hinv
    obtain ⟨k, hwpk⟩ := hbody a s hinv
    clear hinv
    induction hwpk with
    | pure ht =>
      rcases ht with hψ | ⟨a', hr, hinv'⟩
      · exact ⟨0, .pure hψ⟩
      · exact ih a' hr _ hinv'
    | halt hs hφ => exact ⟨1, .halt hs hφ⟩
    | step hs _ ihk =>
      obtain ⟨k', hrest⟩ := ihk
      exact ⟨k' + 1, .step hs hrest⟩

/-! ## Connecting `Components.Segment` & `Segment.iterate_sound` to Higher-Order `WP` -/

/-- A `Components.Segment` that halts with a genuine exit code yields `WPn` directly. -/
theorem WPn.ofSegment_halt (seg : Segment p) {stop : Stop} {fuel : Nat} {s t : VmState}
    {c : ExitCode} {Φ : Post}
    (hrun : seg.run sys stop fuel s = .halt c t)
    (hreal : c ≠ .outOfCompute ∨ t.cu ≤ 0) (hφ : Φ c t) :
    WPn p sys (fuel + 1) Φ s := by
  have heq : runFuel p sys fuel s = .halt c t := Segment.halt hrun
  obtain ⟨n, hle, hev⟩ := EvalN.of_runFuel heq hreal
  exact ⟨n, c, t, hle, hev, hφ⟩

/-- A `Components.Segment` that leaves with residual fuel `rest` composes with any continuation
`WPn p sys k Φ t` (when `rest ≥ k`, or generally by relating `runFuel` across `Segment.leave`). -/
theorem WP.ofSegment_leave (seg : Segment p) {stop : Stop} {fuel rest : Nat} {s t : VmState}
    {Φ : Post}
    (hrun : seg.run sys stop fuel s = .leave rest t)
    (hcont : WPn p sys rest Φ t)
    (hreal : ∀ c s', Φ c s' → c ≠ .outOfCompute ∨ s'.cu ≤ 0) :
    WP p sys Φ s := by
  have hleave : runFuel p sys fuel s = runFuel p sys rest t := Segment.leave hrun
  obtain ⟨c, s', hrun_t, hφ⟩ := hcont.to_runFuel
  have hrun_s : runFuel p sys fuel s = .halt c s' := hleave.trans (hrun_t rest (Nat.le_refl rest))
  obtain ⟨n, hle, hev⟩ := EvalN.of_runFuel hrun_s (hreal c s' hφ)
  exact ⟨fuel + 1, n, c, s', hle, hev, hφ⟩

/-- **Connecting `Components.Segment.iterate_sound` to Higher-Order `WP`**:
running `Segment.iterate inside body.run sys stop n fuel s` either halts inside the loop
satisfying `Φ` or exits with `(rest, t)` into any continuation `WPn p sys rest Φ t`, and in
both cases lifts to `WP p sys Φ s` via `Segment.iterate_sound`. -/
theorem WP.ofIterate (inside : VmState → Bool) (body : Segment p) (stop : Stop)
    (n fuel : Nat) (s : VmState) (Φ : Post)
    (hreal : ∀ c s', Φ c s' → c ≠ .outOfCompute ∨ s'.cu ≤ 0)
    (hcase : match Segment.iterate inside body.run sys stop n fuel s with
      | .halt c t => Φ c t
      | .leave rest t => WPn p sys rest Φ t) :
    WP p sys Φ s := by
  have hsound := Segment.iterate_sound inside body sys stop n fuel s
  cases hres : Segment.iterate inside body.run sys stop n fuel s with
  | halt c t =>
    rw [hres] at hsound hcase
    have hrun : runFuel p sys fuel s = .halt c t := hsound.symm
    obtain ⟨m, hle, hev⟩ := EvalN.of_runFuel hrun (hreal c t hcase)
    exact ⟨fuel + 1, m, c, t, hle, hev, hcase⟩
  | leave rest t =>
    rw [hres] at hsound hcase
    obtain ⟨c, s', hrun_t, hφ⟩ := hcase.to_runFuel
    have hrun : runFuel p sys fuel s = .halt c s' :=
      hsound.symm.trans (hrun_t rest (Nat.le_refl rest))
    obtain ⟨m, hle, hev⟩ := EvalN.of_runFuel hrun (hreal c s' hφ)
    exact ⟨fuel + 1, m, c, s', hle, hev, hφ⟩

/-! ## Concrete Non-Vacuous End-to-End CF Demonstration (Diamond + Join + Countdown Loop) -/

/-- Nine-instruction branch diamond with a shared join and countdown loop.
  PC 0: `jeq r1, 0, +2`    (if r1 == 0 goto PC 3; else PC 1)
  PC 1: `mov r0, 1`        (branch A: r0 := 1)
  PC 2: `ja +1`            (jump to shared join PC 4)
  PC 3: `mov r0, 2`        (branch B: r0 := 2; falls through to join PC 4)
  PC 4: `jeq r2, 0, +3`    (join and loop header, exits at PC 8)
  PC 5: `add r0, 1`        (loop body: r0 := r0 + 1)
  PC 6: `sub r2, 1`        (loop body: r2 := r2 - 1)
  PC 7: `ja -4`            (back-edge to PC 4)
  PC 8: `exit`             (halt `.ok` with `r0 = (if r1 == 0 then 2 else 1) + r2`)
-/
def demoDiamondLoopProg : VerifiedProgram :=
  { version := .v0
    entryPc := 0
    numSlots := 9
    insns := #[
      some (.jcc64Imm .eq 1 2 0),      -- PC 0: if r1 == 0 goto PC 3
      some (.alu64Imm .mov 0 1),       -- PC 1: r0 := 1
      some (.ja 1),                    -- PC 2: goto PC 4
      some (.alu64Imm .mov 0 2),       -- PC 3: r0 := 2
      some (.jcc64Imm .eq 2 3 0),      -- PC 4: if r2 == 0 goto PC 8
      some (.alu64Imm .add 0 1),       -- PC 5: r0 := r0 + 1
      some (.alu64Imm .sub 2 1),       -- PC 6: r2 := r2 - 1
      some (.ja (-4)),                 -- PC 7: goto PC 4
      some .exit                       -- PC 8: exit
    ]
    isLeader := #[true, true, false, true, true, true, false, false, true]
    blocks := #[]
    pcToBlock := #[] }

/-- Higher-order Characteristic Formula for the loop starting at PC 4 (count `m = r2.toNat`,
accumulator `acc = r0`). Parameterized over an arbitrary exit continuation `Φ`. -/
def demoLoopCF (s : VmState) (Φ : Post) : Prop :=
  s.pc = 4 ∧ s.frames = #[] ∧ s.regs.size = 11 ∧
  ((4 * (s.getReg 2).toNat + 2 : Nat) : Int) ≤ s.cu.toInt ∧
  Φ .ok { s with
    pc := 8
    cu := s.cu - Int64.ofInt (4 * (s.getReg 2).toNat + 2 : Nat)
    regs := (s.regs.set! 0 (s.getReg 0 + s.getReg 2)).set! 2 0 }

/-- Higher-order Characteristic Formula for the full diamond+loop program at PC 0:
proves the join continuation at PC 4 ONCE and composes both diamond branches via `WPK.bind`. -/
def demoProgCF (s : VmState) (Φ : Post) : Prop :=
  s.pc = 0 ∧ s.frames = #[] ∧ s.regs.size = 11 ∧
  let baseSteps : Nat := if s.getReg 1 == 0 then 2 else 3
  let initR0 : UInt64 := if s.getReg 1 == 0 then 2 else 1
  let totalSteps : Nat := baseSteps + (4 * (s.getReg 2).toNat + 2)
  (totalSteps : Int) ≤ s.cu.toInt ∧
  Φ .ok { s with
    pc := 8
    cu := s.cu - Int64.ofInt totalSteps
    regs := (s.regs.set! 0 (initR0 + s.getReg 2)).set! 2 0 }

private theorem cu_not_le_zero {cu : Int64} {n : Nat} (h : ((n + 1 : Nat) : Int) ≤ cu.toInt) :
    ¬cu ≤ 0 := by
  intro hle
  have h0 : cu.toInt ≤ 0 := Int64.le_iff_toInt_le.mp hle
  omega

private theorem cu_sub_one_toInt {cu : Int64} {n : Nat} (h : ((n + 1 : Nat) : Int) ≤ cu.toInt) :
    (cu - 1).toInt = cu.toInt - 1 := by
  have hl := cu.toInt_lt
  rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl,
    Int.bmod_eq_of_le (by omega) (by omega)]

private theorem cu_sub_chain (cu : Int64) (a : Nat) :
    cu - 1 - Int64.ofInt a = cu - Int64.ofInt (a + 1 : Nat) := by
  rw [show (1 : Int64) = Int64.ofInt (1 : Nat) from rfl, Summary.sub_ofInt, Nat.add_comm]

private theorem regs_get_set_same (r : Array UInt64) (i : Nat) (v : UInt64) (hi : i < r.size) :
    (r.set! i v)[i]! = v := by
  simp [Array.set!, hi]

private theorem regs_get_set_ne (r : Array UInt64) (i j : Nat) (v : UInt64) (hne : i ≠ j) :
    (r.set! i v)[j]! = r[j]! := by
  simp [Array.set!, getElem!_def, hne]

private theorem regs_set_size (r : Array UInt64) (i : Nat) (v : UInt64) :
    (r.set! i v).size = r.size := by
  simp [Array.set!]

private theorem regs_set_same_twice (r : Array UInt64) (i : Nat) (v₁ v₂ : UInt64) :
    (r.set! i v₁).set! i v₂ = r.set! i v₂ := by
  apply Array.ext
  · simp [Array.set!]
  · intro j hj1 hj2
    by_cases h : i = j
    · subst h; simp [Array.set!]
    · simp [Array.set!]

private theorem regs_set_comm (r : Array UInt64) {i j : Nat} (hne : i ≠ j) (vi vj : UInt64) :
    (r.set! i vi).set! j vj = (r.set! j vj).set! i vi := by
  apply Array.ext
  · simp [Array.set!]
  · intro k hk1 hk2
    have h1 : k < r.size := by simpa [Array.set!] using hk2
    by_cases hjk : j = k
    · subst hjk
      simp [Array.set!, h1, hne]
    · by_cases hik : i = k
      · subst hik
        simp [Array.set!, h1, Ne.symm hne]
      · simp [Array.set!, h1, hjk, hik]

private theorem regs_set_noop (r : Array UInt64) (i : Nat) (hi : i < r.size) :
    r.set! i r[i]! = r := by
  apply Array.ext
  · simp [Array.set!]
  · intro j hj1 hj2
    by_cases h : i = j
    · subst h
      simp [Array.set!, getElem!_pos, hi]
    · simp [Array.set!, hj2, h]

private theorem demo_fetch_0 : Fetch demoDiamondLoopProg 0 (.jcc64Imm .eq 1 2 0) := ⟨by decide, rfl⟩
private theorem demo_fetch_1 : Fetch demoDiamondLoopProg 1 (.alu64Imm .mov 0 1) := ⟨by decide, rfl⟩
private theorem demo_fetch_2 : Fetch demoDiamondLoopProg 2 (.ja 1) := ⟨by decide, rfl⟩
private theorem demo_fetch_3 : Fetch demoDiamondLoopProg 3 (.alu64Imm .mov 0 2) := ⟨by decide, rfl⟩
private theorem demo_fetch_4 : Fetch demoDiamondLoopProg 4 (.jcc64Imm .eq 2 3 0) := ⟨by decide, rfl⟩
private theorem demo_fetch_5 : Fetch demoDiamondLoopProg 5 (.alu64Imm .add 0 1) := ⟨by decide, rfl⟩
private theorem demo_fetch_6 : Fetch demoDiamondLoopProg 6 (.alu64Imm .sub 2 1) := ⟨by decide, rfl⟩
private theorem demo_fetch_7 : Fetch demoDiamondLoopProg 7 (.ja (-4)) := ⟨by decide, rfl⟩
private theorem demo_fetch_8 : Fetch demoDiamondLoopProg 8 .exit := ⟨by decide, rfl⟩

/-- Soundness of the loop CF via `WPK.loop_nat` (step-indexed higher-order loop combinator). -/
theorem demoLoopCF_sound (sys : SyscallHandler) (s : VmState) (Φ : Post)
    (hcf : demoLoopCF s Φ) :
    WPn demoDiamondLoopProg sys (4 * (s.getReg 2).toNat + 2) Φ s := by
  obtain ⟨hpc, hfr, hsz, hcu, hφ⟩ := hcf
  let goalState : VmState := { s with
    pc := 8
    cu := s.cu - Int64.ofInt (4 * (s.getReg 2).toNat + 2 : Nat)
    regs := (s.regs.set! 0 (s.getReg 0 + s.getReg 2)).set! 2 0 }
  let Inv : Nat → VmState → Prop := fun m t =>
    t.pc = 4 ∧ t.frames = #[] ∧ t.regs.size = 11 ∧ (t.getReg 2).toNat = m ∧
    ((4 * m + 2 : Nat) : Int) ≤ t.cu.toInt ∧
    { t with
      pc := 8
      cu := t.cu - Int64.ofInt (4 * m + 2 : Nat)
      regs := (t.regs.set! 0 (t.getReg 0 + t.getReg 2)).set! 2 0 } = goalState
  let ExitAt4 : VmState → Prop := fun t => Inv 0 t
  have hloop : ∀ m t, Inv m t → WPK demoDiamondLoopProg sys ExitAt4 Φ (m * 4) t :=
    WPK.loop_nat (p := demoDiamondLoopProg) (sys := sys) (Inv := Inv) (Ψ := ExitAt4) (Φ := Φ)
      (stepK := 4)
      (fun t ht => ht)
      (fun m t ht => by
        obtain ⟨tpc, tfr, tsz, tm, tcu, tgoal⟩ := ht
        have hne0 : t.getReg 2 ≠ 0 := by
          intro hz
          rw [hz, UInt64.toNat_zero] at tm
          omega
        have hbeq : (t.getReg 2 == 0) = false := beq_false_of_ne hne0
        have hs1 : stepInsn demoDiamondLoopProg sys t =
            .cont { t with cu := t.cu - 1, pc := 5 } := by
          have hpos := cu_not_le_zero (n := 4 * (m + 1) + 1) (by omega)
          rw [stepInsn, ite_eq_right hpos, tpc, ite_eq_right (Nat.not_le.mpr demo_fetch_4.1),
            demo_fetch_4.2]
          dsimp only [Insn.slots, evalJcc64, sext32To64]
          change StepOutcome.cont { t with cu := t.cu - 1, pc := if (t.getReg 2 == 0) then _ else 5 } = _
          rw [hbeq]; rfl
        let t1 : VmState := { t with cu := t.cu - 1, pc := 5 }
        have hcu1 : t1.cu.toInt = t.cu.toInt - 1 :=
          cu_sub_one_toInt (n := 4 * (m + 1) + 1) (by omega)
        have hs2 : stepInsn demoDiamondLoopProg sys t1 =
            .cont { t1.setReg 0 (t1.getReg 0 + 1) with cu := t1.cu - 1, pc := 6 } := by
          have hpos := cu_not_le_zero (cu := t1.cu) (n := 4 * (m + 1)) (by omega)
          rw [stepInsn, ite_eq_right hpos]
          change (if 5 ≥ demoDiamondLoopProg.numSlots then _ else _) = _
          rw [ite_eq_right (Nat.not_le.mpr demo_fetch_5.1), demo_fetch_5.2]
          rfl
        let t2 : VmState := { t1.setReg 0 (t1.getReg 0 + 1) with cu := t1.cu - 1, pc := 6 }
        have hcu2 : t2.cu.toInt = t.cu.toInt - 2 := by
          have := cu_sub_one_toInt (cu := t1.cu) (n := 4 * (m + 1)) (by omega)
          change (t1.cu - 1).toInt = _; omega
        have hs3 : stepInsn demoDiamondLoopProg sys t2 =
            .cont { t2.setReg 2 (t2.getReg 2 - 1) with cu := t2.cu - 1, pc := 7 } := by
          have hpos := cu_not_le_zero (cu := t2.cu) (n := 4 * m + 3) (by omega)
          rw [stepInsn, ite_eq_right hpos]
          change (if 6 ≥ demoDiamondLoopProg.numSlots then _ else _) = _
          rw [ite_eq_right (Nat.not_le.mpr demo_fetch_6.1), demo_fetch_6.2]
          rfl
        let t3 : VmState := { t2.setReg 2 (t2.getReg 2 - 1) with cu := t2.cu - 1, pc := 7 }
        have hcu3 : t3.cu.toInt = t.cu.toInt - 3 := by
          have := cu_sub_one_toInt (cu := t2.cu) (n := 4 * m + 3) (by omega)
          change (t2.cu - 1).toInt = _; omega
        have hs4 : stepInsn demoDiamondLoopProg sys t3 =
            .cont { t3 with cu := t3.cu - 1, pc := 4 } := by
          have hpos := cu_not_le_zero (cu := t3.cu) (n := 4 * m + 2) (by omega)
          rw [stepInsn, ite_eq_right hpos]
          change (if 7 ≥ demoDiamondLoopProg.numSlots then _ else _) = _
          rw [ite_eq_right (Nat.not_le.mpr demo_fetch_7.1), demo_fetch_7.2]
          rfl
        let t4 : VmState := { t3 with cu := t3.cu - 1, pc := 4 }
        have hcu4 : t4.cu.toInt = t.cu.toInt - 4 := by
          have := cu_sub_one_toInt (cu := t3.cu) (n := 4 * m + 2) (by omega)
          change (t3.cu - 1).toInt = _; omega
        refine .step hs1 (.step hs2 (.step hs3 (.step hs4 (.pure (.inr ⟨m, Nat.le_refl m, ?_⟩)))))
        have hr0 : t4.getReg 0 = t.getReg 0 + 1 := by
          change ((t.regs.set! 0 (t.getReg 0 + 1)).set! 2 (t2.getReg 2 - 1))[0]! = _
          rw [regs_get_set_ne _ 2 0 _ (by omega), regs_get_set_same _ 0 _ (by omega)]
        have hr2_t2 : t2.getReg 2 = t.getReg 2 := by
          change (t.regs.set! 0 (t.getReg 0 + 1))[2]! = _
          exact regs_get_set_ne _ 0 2 _ (by omega)
        have hr2 : t4.getReg 2 = t.getReg 2 - 1 := by
          change ((t.regs.set! 0 (t.getReg 0 + 1)).set! 2 (t2.getReg 2 - 1))[2]! = _
          rw [regs_get_set_same _ 2 _ (by rw [regs_set_size]; omega), hr2_t2]
        have hsub : (t.getReg 2 - 1).toNat = m := by
          have h1le : (1 : UInt64) ≤ t.getReg 2 :=
            UInt64.le_iff_toNat_le.mpr (by rw [show (1 : UInt64).toNat = 1 from rfl]; omega)
          rw [UInt64.toNat_sub_of_le _ _ h1le, tm]
          rfl
        have hsz4 : t4.regs.size = 11 := by
          change ((t.regs.set! 0 (t.getReg 0 + 1)).set! 2 (t2.getReg 2 - 1)).size = 11
          rw [regs_set_size, regs_set_size, tsz]
        refine ⟨rfl, tfr, hsz4, by rw [hr2, hsub], by change t4.cu.toInt ≥ _; omega, ?_⟩
        rw [← tgoal]
        have hcu_eq : t4.cu - Int64.ofInt (4 * m + 2 : Nat) =
            t.cu - Int64.ofInt (4 * (m + 1) + 2 : Nat) := by
          change t.cu - 1 - 1 - 1 - 1 - Int64.ofInt (4 * m + 2 : Nat) = _
          rw [cu_sub_chain, cu_sub_chain, cu_sub_chain, cu_sub_chain]
          congr 2
        have hadd_eq : t4.getReg 0 + t4.getReg 2 = t.getReg 0 + t.getReg 2 := by
          rw [hr0, hr2]
          exact (UInt64.add_assoc _ _ _).trans (by rw [UInt64.add_comm 1, UInt64.sub_add_cancel])
        have hregs_eq : (t4.regs.set! 0 (t4.getReg 0 + t4.getReg 2)).set! 2 0 =
            (t.regs.set! 0 (t.getReg 0 + t.getReg 2)).set! 2 0 := by
          rw [hadd_eq]
          change (((t.regs.set! 0 (t.getReg 0 + 1)).set! 2 (t2.getReg 2 - 1)).set! 0
            (t.getReg 0 + t.getReg 2)).set! 2 0 = _
          rw [regs_set_comm _ (i := 0) (j := 2) (by omega),
            regs_set_same_twice, regs_set_comm _ (i := 2) (j := 0) (by omega),
            regs_set_same_twice]
        have heq_st :
            ({ t4 with pc := 8, cu := t4.cu - Int64.ofInt (4 * m + 2 : Nat), regs := (t4.regs.set! 0 (t4.getReg 0 + t4.getReg 2)).set! 2 0 } : VmState) =
            { t with pc := 8, cu := t.cu - Int64.ofInt (4 * (m + 1) + 2 : Nat), regs := (t.regs.set! 0 (t.getReg 0 + t.getReg 2)).set! 2 0 } := by
          change ({ t with pc := 8, cu := t4.cu - Int64.ofInt (4 * m + 2 : Nat), regs := (t4.regs.set! 0 (t4.getReg 0 + t4.getReg 2)).set! 2 0 } : VmState) = _
          rw [hcu_eq, hregs_eq]
        exact heq_st)
  have hstart : Inv (s.getReg 2).toNat s := ⟨hpc, hfr, hsz, rfl, hcu, rfl⟩
  have hpre := hloop (s.getReg 2).toNat s hstart
  have hfinal := hpre.toWPn (k₂ := 2) fun t ht => by
    obtain ⟨tpc, tfr, tsz, tm, tcu, tgoal⟩ := ht
    have hr2_0 : t.getReg 2 = 0 := UInt64.toNat_inj.mp (by rw [tm]; rfl)
    have hbeq : (t.getReg 2 == 0) = true := beq_iff_eq.mpr hr2_0
    have hs1 : stepInsn demoDiamondLoopProg sys t = .cont { t with cu := t.cu - 1, pc := 8 } := by
      have hpos := cu_not_le_zero (n := 1) (by omega)
      rw [stepInsn, ite_eq_right hpos, tpc, ite_eq_right (Nat.not_le.mpr demo_fetch_4.1),
        demo_fetch_4.2]
      dsimp only [Insn.slots, evalJcc64, sext32To64]
      change StepOutcome.cont { t with cu := t.cu - 1, pc := if (t.getReg 2 == 0) then 8 else _ } = _
      rw [hbeq]; rfl
    let t1 : VmState := { t with cu := t.cu - 1, pc := 8 }
    have hcu1 : t1.cu.toInt = t.cu.toInt - 1 := cu_sub_one_toInt (n := 1) (by omega)
    have hs2 : stepInsn demoDiamondLoopProg sys t1 =
        .halt .ok { t1 with cu := t1.cu - 1 } := by
      have hpos := cu_not_le_zero (cu := t1.cu) (n := 0) (by omega)
      rw [stepInsn, ite_eq_right hpos]
      change (if 8 ≥ demoDiamondLoopProg.numSlots then _ else _) = _
      rw [ite_eq_right (Nat.not_le.mpr demo_fetch_8.1), demo_fetch_8.2]
      simp [t1, tfr]
    refine WPn.step_cont hs1 (WPn.step_halt hs2 ?_)
    have heq_goal : { t1 with cu := t1.cu - 1 } = goalState := by
      rw [← tgoal]
      have hcu2 : t1.cu - 1 = t.cu - Int64.ofInt (4 * 0 + 2 : Nat) := by
        change t.cu - 1 - 1 = t.cu - Int64.ofInt (2 : Nat)
        rw [show (2 : Nat) = 1 + 1 from rfl, ← cu_sub_chain]
        rfl
      have hregs_id : (t.regs.set! 0 (t.getReg 0 + t.getReg 2)).set! 2 0 = t.regs := by
        rw [hr2_0, UInt64.add_zero]
        have hr0_id : t.regs.set! 0 (t.getReg 0) = t.regs := regs_set_noop t.regs 0 (by omega)
        rw [hr0_id]
        have : (0 : UInt64) = t.regs[2]! := hr2_0.symm
        rw [this]
        exact regs_set_noop t.regs 2 (by omega)
      change { t with pc := 8, cu := t1.cu - 1 } = _
      rw [hcu2, hregs_id]
    rw [heq_goal]
    exact hφ
  simpa only [Nat.mul_comm] using hfinal

/-- Soundness of the full diamond+loop CF: proves the join continuation `demoLoopCF_sound`
ONCE and composes both incoming diamond branches via `WPK.toWP`. -/
theorem demoProgCF_sound (sys : SyscallHandler) (s : VmState) (Φ : Post)
    (hcf : demoProgCF s Φ) :
    WP demoDiamondLoopProg sys Φ s := by
  obtain ⟨hpc, hfr, hsz, hcu, hφ⟩ := hcf
  have hprefix : WPK demoDiamondLoopProg sys (fun t => demoLoopCF t Φ) Φ 3 s := by
    by_cases h1 : s.getReg 1 == 0
    · simp only [h1, ↓reduceIte] at hcu hφ
      have hs0 : stepInsn demoDiamondLoopProg sys s = .cont { s with cu := s.cu - 1, pc := 3 } := by
        have hpos := cu_not_le_zero (cu := s.cu) (n := 1 + (4 * (s.getReg 2).toNat + 2)) (by omega)
        rw [stepInsn, ite_eq_right hpos, hpc, ite_eq_right (Nat.not_le.mpr demo_fetch_0.1),
          demo_fetch_0.2]
        dsimp only [Insn.slots, evalJcc64, sext32To64]
        change StepOutcome.cont { s with cu := s.cu - 1, pc := if (s.getReg 1 == 0) then 3 else _ } = _
        rw [h1]; rfl
      let s1 : VmState := { s with cu := s.cu - 1, pc := 3 }
      have hcu1 : s1.cu.toInt = s.cu.toInt - 1 :=
        cu_sub_one_toInt (cu := s.cu) (n := 1 + (4 * (s.getReg 2).toNat + 2)) (by omega)
      have hs1 : stepInsn demoDiamondLoopProg sys s1 =
          .cont { s1.setReg 0 2 with cu := s1.cu - 1, pc := 4 } := by
        have hpos := cu_not_le_zero (cu := s1.cu) (n := 4 * (s.getReg 2).toNat + 2) (by omega)
        rw [stepInsn, ite_eq_right hpos]
        change (if 3 ≥ demoDiamondLoopProg.numSlots then _ else _) = _
        rw [ite_eq_right (Nat.not_le.mpr demo_fetch_3.1), demo_fetch_3.2]
        rfl
      let s2 : VmState := { s1.setReg 0 2 with cu := s1.cu - 1, pc := 4 }
      have hcu2 : s2.cu.toInt = s.cu.toInt - 2 := by
        have := cu_sub_one_toInt (cu := s1.cu) (n := 4 * (s.getReg 2).toNat + 2) (by omega)
        change (s1.cu - 1).toInt = _; omega
      refine .step hs0 (.step hs1 (.pure ?_))
      have hr0 : s2.getReg 0 = 2 := regs_get_set_same s.regs 0 2 (by omega)
      have hr2 : s2.getReg 2 = s.getReg 2 := regs_get_set_ne s.regs 0 2 2 (by omega)
      have hsz2 : s2.regs.size = 11 := by change (s.regs.set! 0 2).size = 11; rw [regs_set_size, hsz]
      refine ⟨rfl, hfr, hsz2, by rw [hr2]; change _ ≤ s2.cu.toInt; omega, ?_⟩
      have hcu_eq : s2.cu - Int64.ofInt (4 * (s2.getReg 2).toNat + 2 : Nat) =
          s.cu - Int64.ofInt (2 + (4 * (s.getReg 2).toNat + 2) : Nat) := by
        rw [hr2]
        change s.cu - 1 - 1 - Int64.ofInt (4 * (s.getReg 2).toNat + 2 : Nat) = _
        rw [cu_sub_chain, cu_sub_chain]
        congr 2; omega
      have hregs_eq : (s2.regs.set! 0 (s2.getReg 0 + s2.getReg 2)).set! 2 0 =
          (s.regs.set! 0 (2 + s.getReg 2)).set! 2 0 := by
        rw [hr0, hr2]
        change ((s.regs.set! 0 2).set! 0 (2 + s.getReg 2)).set! 2 0 = _
        rw [regs_set_same_twice]
      have hst_eq :
          ({ s2 with pc := 8, cu := s2.cu - Int64.ofInt (4 * (s2.getReg 2).toNat + 2 : Nat), regs := (s2.regs.set! 0 (s2.getReg 0 + s2.getReg 2)).set! 2 0 } : VmState) =
          { s with pc := 8, cu := s.cu - Int64.ofInt (2 + (4 * (s.getReg 2).toNat + 2) : Nat), regs := (s.regs.set! 0 (2 + s.getReg 2)).set! 2 0 } := by
        change ({ s with pc := 8, cu := s2.cu - Int64.ofInt (4 * (s2.getReg 2).toNat + 2 : Nat), regs := (s2.regs.set! 0 (s2.getReg 0 + s2.getReg 2)).set! 2 0 } : VmState) = _
        rw [hcu_eq, hregs_eq]
      rw [hst_eq]
      exact hφ
    · have h1f : (s.getReg 1 == 0) = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hcu hφ
      have hs0 : stepInsn demoDiamondLoopProg sys s = .cont { s with cu := s.cu - 1, pc := 1 } := by
        have hpos := cu_not_le_zero (cu := s.cu) (n := 2 + (4 * (s.getReg 2).toNat + 2)) (by omega)
        rw [stepInsn, ite_eq_right hpos, hpc, ite_eq_right (Nat.not_le.mpr demo_fetch_0.1),
          demo_fetch_0.2]
        dsimp only [Insn.slots, evalJcc64, sext32To64]
        change StepOutcome.cont { s with cu := s.cu - 1, pc := if (s.getReg 1 == 0) then _ else 1 } = _
        rw [h1f]; rfl
      let s1 : VmState := { s with cu := s.cu - 1, pc := 1 }
      have hcu1 : s1.cu.toInt = s.cu.toInt - 1 :=
        cu_sub_one_toInt (cu := s.cu) (n := 2 + (4 * (s.getReg 2).toNat + 2)) (by omega)
      have hs1 : stepInsn demoDiamondLoopProg sys s1 =
          .cont { s1.setReg 0 1 with cu := s1.cu - 1, pc := 2 } := by
        have hpos := cu_not_le_zero (cu := s1.cu) (n := 1 + (4 * (s.getReg 2).toNat + 2)) (by omega)
        rw [stepInsn, ite_eq_right hpos]
        change (if 1 ≥ demoDiamondLoopProg.numSlots then _ else _) = _
        rw [ite_eq_right (Nat.not_le.mpr demo_fetch_1.1), demo_fetch_1.2]
        rfl
      let s2 : VmState := { s1.setReg 0 1 with cu := s1.cu - 1, pc := 2 }
      have hcu2 : s2.cu.toInt = s.cu.toInt - 2 := by
        have := cu_sub_one_toInt (cu := s1.cu) (n := 1 + (4 * (s.getReg 2).toNat + 2)) (by omega)
        change (s1.cu - 1).toInt = _; omega
      have hs2 : stepInsn demoDiamondLoopProg sys s2 =
          .cont { s2 with cu := s2.cu - 1, pc := 4 } := by
        have hpos := cu_not_le_zero (cu := s2.cu) (n := 4 * (s.getReg 2).toNat + 2) (by omega)
        rw [stepInsn, ite_eq_right hpos]
        change (if 2 ≥ demoDiamondLoopProg.numSlots then _ else _) = _
        rw [ite_eq_right (Nat.not_le.mpr demo_fetch_2.1), demo_fetch_2.2]
        rfl
      let s3 : VmState := { s2 with cu := s2.cu - 1, pc := 4 }
      have hcu3 : s3.cu.toInt = s.cu.toInt - 3 := by
        have := cu_sub_one_toInt (cu := s2.cu) (n := 4 * (s.getReg 2).toNat + 2) (by omega)
        change (s2.cu - 1).toInt = _; omega
      refine .step hs0 (.step hs1 (.step hs2 (.pure ?_)))
      have hr0 : s3.getReg 0 = 1 := regs_get_set_same s.regs 0 1 (by omega)
      have hr2 : s3.getReg 2 = s.getReg 2 := regs_get_set_ne s.regs 0 2 1 (by omega)
      have hsz3 : s3.regs.size = 11 := by change (s.regs.set! 0 1).size = 11; rw [regs_set_size, hsz]
      refine ⟨rfl, hfr, hsz3, by rw [hr2]; change _ ≤ s3.cu.toInt; omega, ?_⟩
      have hcu_eq : s3.cu - Int64.ofInt (4 * (s3.getReg 2).toNat + 2 : Nat) =
          s.cu - Int64.ofInt (3 + (4 * (s.getReg 2).toNat + 2) : Nat) := by
        rw [hr2]
        change s.cu - 1 - 1 - 1 - Int64.ofInt (4 * (s.getReg 2).toNat + 2 : Nat) = _
        rw [cu_sub_chain, cu_sub_chain, cu_sub_chain]
        congr 2; omega
      have hregs_eq : (s3.regs.set! 0 (s3.getReg 0 + s3.getReg 2)).set! 2 0 =
          (s.regs.set! 0 (1 + s.getReg 2)).set! 2 0 := by
        rw [hr0, hr2]
        change ((s.regs.set! 0 1).set! 0 (1 + s.getReg 2)).set! 2 0 = _
        rw [regs_set_same_twice]
      have hst_eq :
          ({ s3 with pc := 8, cu := s3.cu - Int64.ofInt (4 * (s3.getReg 2).toNat + 2 : Nat), regs := (s3.regs.set! 0 (s3.getReg 0 + s3.getReg 2)).set! 2 0 } : VmState) =
          { s with pc := 8, cu := s.cu - Int64.ofInt (3 + (4 * (s.getReg 2).toNat + 2) : Nat), regs := (s.regs.set! 0 (1 + s.getReg 2)).set! 2 0 } := by
        change ({ s with pc := 8, cu := s3.cu - Int64.ofInt (4 * (s3.getReg 2).toNat + 2 : Nat), regs := (s3.regs.set! 0 (s3.getReg 0 + s3.getReg 2)).set! 2 0 } : VmState) = _
        rw [hcu_eq, hregs_eq]
      rw [hst_eq]
      exact hφ
  exact hprefix.toWP fun t ht => ⟨_, demoLoopCF_sound sys t Φ ht⟩

/-- Forward determinism instantiated from `demoProgCF_sound` via `cf_forward`:
every valid initial state deterministically halts `.ok` with `r0 = (if r1 == 0 then 2 else 1) + r2`. -/
theorem demoProg_forward (sys : SyscallHandler) (s : VmState)
    (hpc : s.pc = 0) (hfr : s.frames = #[]) (hsz : s.regs.size = 11)
    (hcu : (((if s.getReg 1 == 0 then 2 else 3) + (4 * (s.getReg 2).toNat + 2) : Nat) : Int) ≤
      s.cu.toInt) :
    ∃ fuel, ∀ m, fuel ≤ m →
      runFuel demoDiamondLoopProg sys m s =
        .halt .ok { s with
          pc := 8
          cu := s.cu - Int64.ofInt ((if s.getReg 1 == 0 then 2 else 3) +
            (4 * (s.getReg 2).toNat + 2) : Nat)
          regs := (s.regs.set! 0 ((if s.getReg 1 == 0 then 2 else 1) + s.getReg 2)).set! 2 0 } :=
  cf_forward (demoProgCF_sound sys s) ⟨hpc, hfr, hsz, hcu, ⟨rfl, rfl⟩⟩

/-- Backward partial correctness & error-exclusion instantiated from the SAME `demoProgCF_sound`
via `cf_backward`: no genuine execution from a valid initial state can fault, and `r0` equals
`(if r1 == 0 then 2 else 1) + r2`. -/
theorem demoProg_backward (sys : SyscallHandler) (s s' : VmState) (c : ExitCode) (fuel : Nat)
    (hpc : s.pc = 0) (hfr : s.frames = #[]) (hsz : s.regs.size = 11)
    (hcu : (((if s.getReg 1 == 0 then 2 else 3) + (4 * (s.getReg 2).toNat + 2) : Nat) : Int) ≤
      s.cu.toInt)
    (hrun : runFuel demoDiamondLoopProg sys fuel s = .halt c s')
    (hreal : c ≠ .outOfCompute ∨ s'.cu ≤ 0) :
    c = .ok ∧ s'.getReg 0 = (if s.getReg 1 == 0 then 2 else 1) + s.getReg 2 := by
  have hres := cf_backward_runFuel (demoProgCF_sound sys s)
    (Φ := fun c t => c = .ok ∧ t.getReg 0 = (if s.getReg 1 == 0 then 2 else 1) + s.getReg 2)
    ⟨hpc, hfr, hsz, hcu, ⟨rfl, by
      show ((s.regs.set! 0 ((if s.getReg 1 == 0 then 2 else 1) + s.getReg 2)).set! 2 0)[0]! = _
      rw [regs_get_set_ne _ 2 0 _ (by omega), regs_get_set_same _ 0 _ (by omega)]⟩⟩
    hrun hreal
  exact hres

/-! ## Katamaran Kripke World Poset, S4 Modalities & `SymPlan` Logical-Relation Bridge

Connects `HigherOrderCF.WP` directly to `Trjitt.Decompile.Sym` (`Sym.St`, `Sym.segRun`,
`Sym.plan_sound`) via the Kripke specification monad architecture of Keuchel et al. (ICFP 2022):
a symbolic world `w = (nvar, conds)` pairs the allocated logical-variable context (`St.nvar`,
growing monotonically across link words and call records) with accumulated path constraints
`conds : List Sym.Cond`. World accessibility `w₁ ⊑ w₂` is a preorder supporting the S4 modal
combinators (`T`, `4`, `K`), the Kripke specification monad `SymSpec`, and a Kripke logical
refinement theorem lifting `Sym.segRun` and `Sym.plan_sound` into `HigherOrderCF.WP` and
omnisemantics backward error-exclusion. -/

/-- A symbolic Kripke world pairing the logical-variable scope `nvar` (`Sym.St.nvar`) with
accumulated path constraints `conds` (Keuchel et al., ICFP 2022, Fig. 11). -/
structure SymWorld where
  nvar : Nat
  conds : List Sym.Cond

/-- A concrete environment `ρ : Sym.Env` validates world `w` iff it satisfies every path
constraint in `w.conds`. -/
def SymWorld.Valid (w : SymWorld) (ρ : Sym.Env) : Prop :=
  ∀ c ∈ w.conds, c.holds ρ

/-- Kripke accessibility preorder `w₁ ⊑ w₂`: future worlds allocate at least as many logical
variables (`w₁.nvar ≤ w₂.nvar`) and entail all earlier path constraints. -/
def SymWorld.Ext (w₁ w₂ : SymWorld) : Prop :=
  w₁.nvar ≤ w₂.nvar ∧ ∀ ρ : Sym.Env, w₂.Valid ρ → w₁.Valid ρ

theorem SymWorld.Ext.refl (w : SymWorld) : SymWorld.Ext w w :=
  ⟨Nat.le_refl _, fun _ h => h⟩

theorem SymWorld.Ext.trans {w₁ w₂ w₃ : SymWorld}
    (h₁₂ : SymWorld.Ext w₁ w₂) (h₂₃ : SymWorld.Ext w₂ w₃) : SymWorld.Ext w₁ w₃ :=
  ⟨Nat.le_trans h₁₂.1 h₂₃.1, fun ρ h => h₁₂.2 ρ (h₂₃.2 ρ h)⟩

/-- Extend a world with new path constraints `cs` and additional logical variables `dn`. -/
def SymWorld.extend (w : SymWorld) (dn : Nat) (cs : List Sym.Cond) : SymWorld :=
  ⟨w.nvar + dn, cs ++ w.conds⟩

theorem SymWorld.Ext.of_extend (w : SymWorld) (dn : Nat) (cs : List Sym.Cond) :
    SymWorld.Ext w (w.extend dn cs) :=
  ⟨Nat.le_add_right _ _, fun _ρ h c hc => h c (List.mem_append_right cs hc)⟩

/-- S4 necessity modality `□ A` on Kripke world-indexed propositions (ICFP 2022, Fig. 11). -/
def Box (A : SymWorld → Prop) (w : SymWorld) : Prop :=
  ∀ w', SymWorld.Ext w w' → A w'

theorem Box.T {A : SymWorld → Prop} {w : SymWorld} (h : Box A w) : A w :=
  h w (SymWorld.Ext.refl w)

theorem Box.four {A : SymWorld → Prop} {w : SymWorld} (h : Box A w) : Box (Box A) w :=
  fun _ h₁ _ h₂ => h _ (SymWorld.Ext.trans h₁ h₂)

theorem Box.K {A B : SymWorld → Prop} {w : SymWorld}
    (hf : Box (fun w' => A w' → B w') w) (ha : Box A w) : Box B w :=
  fun w' h => hf w' h (ha w' h)

/-- Katamaran Kripke Specification Monad `SymSpec A w` (ICFP 2022, Fig. 12):
a backward predicate transformer taking a boxed world-indexed continuation. -/
abbrev SymSpec (A : SymWorld → Type) (w : SymWorld) : Type :=
  (∀ w', SymWorld.Ext w w' → A w' → Prop) → Prop

namespace SymSpec

def ret {A : SymWorld → Type} {w : SymWorld} (a : A w) : SymSpec A w :=
  fun Post => Post w (SymWorld.Ext.refl w) a

/-- L-strong monadic bind using S4 `4` (transitivity of `SymWorld.Ext`). -/
def bind {A B : SymWorld → Type} {w : SymWorld}
    (m : SymSpec A w) (f : ∀ w', SymWorld.Ext w w' → A w' → SymSpec B w') : SymSpec B w :=
  fun Post => m (fun w₁ h₁ a => f w₁ h₁ a (fun w₂ h₂ b => Post w₂ (SymWorld.Ext.trans h₁ h₂) b))

/-- Assume path constraints `cs`, advancing the symbolic Kripke world `w ⊑ w.extend 0 cs`. -/
def assume {w : SymWorld} (cs : List Sym.Cond) : SymSpec (fun _ => Unit) w :=
  fun Post => Post (w.extend 0 cs) (SymWorld.Ext.of_extend w 0 cs) ()

/-- Assert a proposition before continuing in the current world. -/
def assert {w : SymWorld} (P : Prop) : SymSpec (fun _ => Unit) w :=
  fun Post => P ∧ Post w (SymWorld.Ext.refl w) ()

/-- Demonic choice over a fresh logical variable (universally quantified). -/
def demonic {α : Type} {w : SymWorld} : SymSpec (fun _ => α) w :=
  fun Post => ∀ x : α, Post (w.extend 1 []) (SymWorld.Ext.of_extend w 1 []) x

/-- Angelic choice (existentially quantified). -/
def angelic {α : Type} {w : SymWorld} : SymSpec (fun _ => α) w :=
  fun Post => ∃ x : α, Post w (SymWorld.Ext.refl w) x

end SymSpec

/-- Katamaran §5 Kripke Logical Refinement Relation connecting a symbolic execution step
`Sym.segRun` in world `w` to shallow `HigherOrderCF.WP`. -/
theorem segRun_wp_exit {cx : Sym.Ctx} {p : VerifiedProgram} {sys : SyscallHandler}
    {ρ : Sym.Env} {c0 : Int} {stop : Nat → Bool} {budget n : Nat} {sv : SvmSyscalls.SysvarTable}
    (ha : Sym.Agrees cx p) (hv : ρ.ver = cx.ver)
    (hsys : Sym.SysOkOn cx.keys cx.cfg sv cx.height cx.crypto sys) (hsv : Sym.SvRel cx ρ sv)
    (hcr : ρ.crypto = cx.crypto) (hbud : (budget : Int) ≤ c0)
    {w : SymWorld} {σ t : Sym.St} {s : VmState} {hints h' : List Bool} {conds : List Sym.Cond}
    (hR : Sym.Rel cx ρ c0 σ s)
    (hrun : Sym.segRun cx stop budget n σ hints = .ok (.exit t, h', conds))
    (hval : (w.extend (t.nvar - w.nvar) conds).Valid ρ)
    {Φ : Post} (hcont : ∀ s', Sym.Rel cx ρ c0 t s' → Φ .ok s') :
    WP p sys Φ s := by
  have hc : ∀ x ∈ conds, x.holds ρ := fun x hx => hval x (List.mem_append_left w.conds hx)
  obtain ⟨s', hR', k, hk⟩ := Sym.segRun_sound ha hv hsys hsv hcr hbud hR hrun hc
  have hhalt : runFuel p sys k s = .halt .ok s' := by
    have := hk 0
    simpa only [Nat.add_zero, Sym.Out.after] using this
  exact WP.of_runFuel_ok hhalt (hcont s' hR')

/-- Kripke world-transition composition for a continuing symbolic segment `.next t`:
composes `Sym.segRun` with ANY higher-order continuation `WP p sys Φ` at the join state `t`
in the extended world `w' = w.extend _ conds`. -/
theorem segRun_wp_next {cx : Sym.Ctx} {p : VerifiedProgram} {sys : SyscallHandler}
    {ρ : Sym.Env} {c0 : Int} {stop : Nat → Bool} {budget n : Nat} {sv : SvmSyscalls.SysvarTable}
    (ha : Sym.Agrees cx p) (hv : ρ.ver = cx.ver)
    (hsys : Sym.SysOkOn cx.keys cx.cfg sv cx.height cx.crypto sys) (hsv : Sym.SvRel cx ρ sv)
    (hcr : ρ.crypto = cx.crypto) (hbud : (budget : Int) ≤ c0)
    {w : SymWorld} {σ t : Sym.St} {s : VmState} {hints h' : List Bool} {conds : List Sym.Cond}
    (hR : Sym.Rel cx ρ c0 σ s)
    (hrun : Sym.segRun cx stop budget n σ hints = .ok (.next t, h', conds))
    (hval : (w.extend (t.nvar - w.nvar) conds).Valid ρ)
    {Φ : Post} (hcont : ∀ s', Sym.Rel cx ρ c0 t s' → WP p sys Φ s') :
    WP p sys Φ s := by
  have hc : ∀ x ∈ conds, x.holds ρ := fun x hx => hval x (List.mem_append_left w.conds hx)
  obtain ⟨s', hR', k, hk⟩ := Sym.segRun_sound ha hv hsys hsv hcr hbud hR hrun hc
  have hreach : Reaches p sys s k s' := fun fuel => by
    rw [Nat.add_comm]
    exact hk fuel
  exact (hcont s' hR').bind_reaches hreach

/-- **Higher-Order CPS Lift of `Sym.plan_sound`**: any linked symbolic plan induces a
higher-order `WP p sys Φ s` over an arbitrary continuation `Φ : Post`. -/
theorem plan_sound_wp {cx : Sym.Ctx} {p : VerifiedProgram} {sys : SyscallHandler}
    {c0 : Int} {budget : Nat} {sv : SvmSyscalls.SysvarTable}
    (ha : Sym.Agrees cx p) (hsys : Sym.SysOkOn cx.keys cx.cfg sv cx.height cx.crypto sys)
    (hbud : (budget : Int) ≤ c0)
    (rest : List Sym.Inst) (I : Sym.Inst) (s : VmState)
    (hl : Sym.Linked cx (I :: rest))
    (hj : ∀ J ∈ I :: rest, J.Ok cx budget ∧ J.ρ.ver = cx.ver ∧ Sym.SvRel cx J.ρ sv ∧
      J.ρ.crypto = cx.crypto)
    (hR : Sym.Rel cx I.ρ c0 I.σ s)
    {Φ : Post}
    (hcont : ∀ s', Sym.Rel cx ((I :: rest).getLast (List.cons_ne_nil _ _)).ρ c0
      ((I :: rest).getLast (List.cons_ne_nil _ _)).out.st s' → Φ .ok s') :
    WP p sys Φ s := by
  obtain ⟨s', hR', k, hk⟩ := Sym.plan_sound ha hsys hbud rest I s hl hj hR
  have hhalt : runFuel p sys k s = .halt .ok s' := by
    simpa only [Nat.add_zero] using hk 0
  exact WP.of_runFuel_ok hhalt (hcont s' hR')

/-- **Omnisemantics Backward Error-Exclusion for `Sym.plan_sound`**: from the single higher-order
`plan_sound_wp` lift, EVERY exact operational execution `EvalN p sys n s c s'` from a state
related to a valid `SymPlan` MUST terminate cleanly (`c = .ok`) in a state satisfying `Sym.Rel`! -/
theorem plan_sound_backward {cx : Sym.Ctx} {p : VerifiedProgram} {sys : SyscallHandler}
    {c0 : Int} {budget : Nat} {sv : SvmSyscalls.SysvarTable}
    (ha : Sym.Agrees cx p) (hsys : Sym.SysOkOn cx.keys cx.cfg sv cx.height cx.crypto sys)
    (hbud : (budget : Int) ≤ c0)
    (rest : List Sym.Inst) (I : Sym.Inst) (s s' : VmState) (c : ExitCode) (n : Nat)
    (hl : Sym.Linked cx (I :: rest))
    (hj : ∀ J ∈ I :: rest, J.Ok cx budget ∧ J.ρ.ver = cx.ver ∧ Sym.SvRel cx J.ρ sv ∧
      J.ρ.crypto = cx.crypto)
    (hR : Sym.Rel cx I.ρ c0 I.σ s)
    (hev : EvalN p sys n s c s') :
    c = .ok ∧ Sym.Rel cx ((I :: rest).getLast (List.cons_ne_nil _ _)).ρ c0
      ((I :: rest).getLast (List.cons_ne_nil _ _)).out.st s' := by
  have hwp := plan_sound_wp ha hsys hbud rest I s hl hj hR
    (Φ := fun code st => code = .ok ∧ Sym.Rel cx ((I :: rest).getLast (List.cons_ne_nil _ _)).ρ c0
      ((I :: rest).getLast (List.cons_ne_nil _ _)).out.st st)
    (fun st hst => ⟨rfl, hst⟩)
  exact (wp_iff_forall_evalN (hwp.mono fun _ _ _ => trivial) _).mp hwp n c s' hev

#trjitt_verify_axioms EvalN.deterministic
#trjitt_verify_axioms EvalN.runFuel_eq
#trjitt_verify_axioms EvalN.of_runFuel
#trjitt_verify_axioms EvalN.of_reaches
#trjitt_verify_axioms cf_forward
#trjitt_verify_axioms cf_backward
#trjitt_verify_axioms cf_backward_runFuel
#trjitt_verify_axioms wp_iff_forall_evalN
#trjitt_verify_axioms WPK.bind
#trjitt_verify_axioms WPK.toWPn
#trjitt_verify_axioms WP.call
#trjitt_verify_axioms WPn.call
#trjitt_verify_axioms WPK.syscall
#trjitt_verify_axioms WPK.loop_nat
#trjitt_verify_axioms WP.loop_wf
#trjitt_verify_axioms WP.ofIterate
#trjitt_verify_axioms demoProgCF_sound
#trjitt_verify_axioms demoProg_forward
#trjitt_verify_axioms demoProg_backward
#trjitt_verify_axioms SymWorld.Ext.trans
#trjitt_verify_axioms Box.four
#trjitt_verify_axioms segRun_wp_exit
#trjitt_verify_axioms segRun_wp_next
#trjitt_verify_axioms plan_sound_wp
#trjitt_verify_axioms plan_sound_backward


/-- The executor only prepends constraints. Unlike semantic entailment, this
syntactic accessibility relation is antisymmetric even for redundant facts. -/
def SymWorld.Grows (w u : SymWorld) := w.nvar ≤ u.nvar ∧ w.conds <:+ u.conds

scoped infix:50 " ⊑ " => SymWorld.Grows

theorem SymWorld.Grows.refl (w : SymWorld) : w ⊑ w := ⟨Nat.le_refl _, List.suffix_refl _⟩

theorem SymWorld.Grows.trans {w u v : SymWorld} (a : w ⊑ u) (b : u ⊑ v) : w ⊑ v :=
  ⟨Nat.le_trans a.1 b.1, a.2.trans b.2⟩

theorem SymWorld.Grows.antisymm {w u : SymWorld} (a : w ⊑ u) (b : u ⊑ w) : w = u := by
  have hn := Nat.le_antisymm a.1 b.1
  have hc := a.2.eq_of_length_le b.2.length_le
  cases w; cases u; congr

theorem SymWorld.Grows.ext {w u : SymWorld} (h : w ⊑ u) : SymWorld.Ext w u :=
  ⟨h.1, fun _ hv c hc => hv c (h.2.subset hc)⟩

theorem run_suffix {cx : Sym.Ctx} {stop : Nat → Bool} {budget n : Nat}
    {σ : Sym.St} {hs h' : List Bool} {cs ds : List Sym.Cond} {o : Sym.Out}
    (h : Sym.run cx none stop budget n σ hs cs = .ok (o, h', ds)) : cs <:+ ds := by
  induction n generalizing σ hs cs with
  | zero => cases h
  | succ n ih =>
    rw [Sym.run] at h
    split at h
    · cases h; exact List.suffix_refl _
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · cases h
    · split at h
      · exact List.IsSuffix.trans ⟨_, rfl⟩ (ih h)
      · cases h

/-- A symbolic run starts with the caller's accumulated conditions. A boxed
continuation can use both their persistence and the conditions of this run.
The exit case produces a postcondition, the cut case another WP. -/
theorem run_wp {cx : Sym.Ctx} {sys : SyscallHandler} {ρ : Sym.Env}
    {c0 : Int} {stop : Nat → Bool} {budget n : Nat} {sv : SvmSyscalls.SysvarTable}
    (ha : Sym.Agrees cx p) (hv : ρ.ver = cx.ver)
    (hsys : Sym.SysOkOn cx.keys cx.cfg sv cx.height cx.crypto sys) (hsv : Sym.SvRel cx ρ sv)
    (hcr : ρ.crypto = cx.crypto) (hbud : (budget : Int) ≤ c0)
    {w : SymWorld} {σ : Sym.St} {s : VmState} {hs h' : List Bool} {cs : List Sym.Cond}
    {o : Sym.Out} (hr : Sym.Rel cx ρ c0 σ s)
    (h : Sym.run cx none stop budget n σ hs w.conds = .ok (o, h', cs))
    (hval : (SymWorld.mk (max w.nvar o.st.nvar) cs).Valid ρ)
    {Φ : Post} (k : ∀ u, w ⊑ u → u.Valid ρ → ∀ t, Sym.Rel cx ρ c0 o.st t →
      match o with
      | .exit _ => Φ .ok t
      | .next _ => WP p sys Φ t) :
    WP p sys Φ s := by
  obtain ⟨t, ht, m, hm⟩ := Sym.run_sound ha hv hsys hsv hcr hbud n σ s hs w.conds o h' cs hr h hval
  have kt := k _ ⟨Nat.le_max_left _ _, run_suffix h⟩ hval t ht
  cases o with
  | exit => exact WP.of_runFuel_ok (hm 0) kt
  | next =>
    exact WP.bind_reaches (n := m) (t := t) (fun f => by rw [Nat.add_comm]; exact hm f) kt

#trjitt_verify_axioms SymWorld.Grows.antisymm
#trjitt_verify_axioms run_wp

end Trjitt.Decompile.HigherOrderCF
