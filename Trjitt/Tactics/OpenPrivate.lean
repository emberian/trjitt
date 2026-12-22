import Lean

/-!
# Two tools for proofs about compiler drivers

`open_private a b from M` makes the private declarations `a` and `b` of module `M` available under
their names in the current scope. The proofs about a compiler driver need the names of its loop and
table helpers, which are private because no other emitter should call them.

`kernel_rfl` closes `a = b` by `Eq.refl` and leaves the comparison to the kernel, whose cache makes deep
emitter chains cheap where the elaborator's unifier does not finish.
-/

namespace Trjitt.Backend

open Lean Elab Command

/-- `open_private a b from M`: name private declarations of `M`. -/
elab "open_private " ids:ident+ " from " m:ident : command => do
  for id in ids do
    let nm := mkPrivateNameCore m.getId id.getId
    unless (← getEnv).contains nm do throwErrorAt id "no private declaration {id.getId} in {m.getId}"
    modifyScope fun s => { s with openDecls := .explicit id.getId.componentsRev.head! nm :: s.openDecls }

open Meta Tactic in
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, a, _) := t.consumeMData.eq? | throwError "not an equation"
  g.assign (← mkExpectedTypeHint (← mkEqRefl a) t)
  replaceMainGoal []

end Trjitt.Backend
