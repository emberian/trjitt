import Lean

/-!
# Compile-Time Allowlist Axiom Gate (`Trjitt.AxiomGate`)

Inspects `Lean.collectAxioms` in `MetaM` and fails compilation if a declaration depends on ANY
axiom outside Lean's three standard axioms `{propext, Classical.choice, Quot.sound}`.

Unlike string denylists on `Lean.ofReduceBool`, an explicit 3-axiom allowlist catches `sorryAx`,
`Lean.trustCompiler`, `Lean.ofReduceBool`, AND Lean 4.29+'s per-goal auto-generated
`_native.bv_decide.*` / `_native.native_decide.*` axioms.
-/

namespace Trjitt.AxiomGate

open Lean Elab Command

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

elab "#trjitt_verify_axioms " id:ident : command => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axioms ← collectAxioms declName
  let illegal := axioms.toList.filter fun ax => !allowedAxioms.contains ax
  if !illegal.isEmpty then
    throwError m!"[AxiomGate FAIL] `{declName}` depends on non-standard axioms: {illegal}"
  else
    logInfo m!"[AxiomGate OK] `{declName}` axioms ⊆ [propext, Classical.choice, Quot.sound] (actual: {axioms.toList})"

end Trjitt.AxiomGate
