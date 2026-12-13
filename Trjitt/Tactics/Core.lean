import Lean

/-!
# Metaprogrammed Forward-Simulation & ISA Proof Automation (`Trjitt.Tactics.Core`)

Custom `Lean.Elab.Tactic` infrastructure for universal (`∀ prog`) JIT compiler verification
without `bv_decide`, `native_decide`, or `Lean.ofReduceBool` (strictly `[propext, Classical.choice, Quot.sound]`).
-/

namespace Trjitt.Tactics

open Lean Elab Tactic Meta

/-- `trjitt_ext_reg`: discharges functional register-map update non-interference goals of the form
`(fun r' => if r' == dst then v else regs r') r = ...` by splitting decidable register equalities
and normalizing booleans in the kernel. -/
elab "trjitt_ext_reg" : tactic => do
  evalTactic (← `(tactic|
    repeat (first
      | rfl
      | simp only [beq_self_eq_true, cond_true, ite_true, Bool.true_eq_false, reduceCtorEq]
      | split <;> simp_all)))

/-- `trjitt_sim_step`: single-step symbolic machine-state evaluator hook (extended by `Trjitt.Tactics`
for compositional multi-instruction AArch64 and x86-64 templates). -/
macro "trjitt_sim_step" : tactic =>
  `(tactic| (simp only [bind, Option.bind, pure]; try trjitt_ext_reg))

end Trjitt.Tactics
