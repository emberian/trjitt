-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.MacroRules
import Trjitt.Ir.OperandWfPasses
import Trjitt.Ir.OpHeadsRules
import Trjitt.Ir.MacroTails
import Trjitt.Tactics.OpenPrivate

/-!
# When a rule of main fires

`Hit o op n c`: the matcher's answer `o` is a rule that writes `op`, covers `n` slots and clears its inner block starts when `c`.
The tactics walk through a matcher whose conditions are all among the hypotheses.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.Ir.IrOpView

open_private Trjitt.Ir.following Trjitt.Ir.classifyFollowing Trjitt.Ir.following_of from Trjitt.Ir.MacroRules

section
variable {p : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {pc : Nat}

def Hit (o : Option (CertifiedSpanRule p fl m live pc)) (op : IrOpView) (n : Nat) (c : Bool) : Prop :=
  ∃ r, o = some r ∧ r.op2 = op ∧ r.span = n ∧ r.clrInteriorLeaders = c

variable {op : IrOpView} {n : Nat} {c : Bool}

theorem Hit.guard {P : Prop} [Decidable P] {k : PLift P → Option (CertifiedSpanRule p fl m live pc)} (h : P) (t : Hit (k ⟨h⟩) op n c) : Hit (guardP P >>= k) op n c := by
  rw [show (guardP P >>= k) = k ⟨h⟩ by unfold guardP; rw [dite_eq_left h]; rfl]; exact t
theorem Hit.view {α : Type} {v : Option α} {k : α → Option (CertifiedSpanRule p fl m live pc)} {a : α} (h : v = some a) (t : Hit (k a) op n c) : Hit (v >>= k) op n c := by
  rw [h]; exact t
theorem Hit.pure {α : Type} {k : α → Option (CertifiedSpanRule p fl m live pc)} {a : α} (t : Hit (k a) op n c) : Hit (some a >>= k) op n c := t
theorem Hit.first {a : Option (CertifiedSpanRule p fl m live pc)} {b : Unit → Option (CertifiedSpanRule p fl m live pc)} (t : Hit a op n c) : Hit (orElseCert a b) op n c := by
  obtain ⟨r, h, t⟩ := t; exact ⟨r, by rw [h]; rfl, t⟩
theorem Hit.second {a : Option (CertifiedSpanRule p fl m live pc)} {b : Unit → Option (CertifiedSpanRule p fl m live pc)} (h : ∀ r, a = some r → False) (t : Hit (b ()) op n c) :
    Hit (orElseCert a b) op n c := by
  cases a with
  | none => exact t
  | some r => exact (h r rfl).elim

/-- What `following` says. -/
theorem follow {x : IrOpView} (h : p.getSlot (pc + 1) = x) : following p pc = classifyFollowing x :=
  following_of h

theorem view_reg {x : IrOpView} {a : AluOp} {d s : Reg} (h : x = .alu64Reg a d s) : viewAlu64Reg x = some ⟨a, d, s, ⟨h⟩⟩ := by subst h; rfl
theorem view_imm {x : IrOpView} {a : AluOp} {d : Reg} {i : Int32} (h : x = .alu64Imm a d i) : viewAlu64Imm x = some ⟨a, d, i, ⟨h⟩⟩ := by subst h; rfl
theorem view_jcc {x : IrOpView} {a : JmpCond} {d s : Reg} {o : Int16} (h : x = .jcc64Reg a d s o) : viewJcc64Reg x = some ⟨a, d, s, o, ⟨h⟩⟩ := by subst h; rfl
theorem view_load {x : IrOpView} {w : UInt8} {d s : Reg} {o : Int16} {e : UInt16} (h : x = .fastWinLoad w .b8 d s o e) : viewFastWinLoadB8 x = some ⟨w, d, s, o, e, ⟨h⟩⟩ := by subst h; rfl
theorem view_zero {x : IrOpView} {a : JmpCond} {d : Reg} {o : Int16} (h : x = .jcc64Imm a d o 0) : viewJcc64ImmZero x = some ⟨a, d, o, ⟨h⟩⟩ := by subst h; rfl
theorem view_mov {x : IrOpView} {d s : Reg} (h : x = .alu64Reg .mov d s ∨ x = .alu32Reg .mov d s) : viewMov32Or64Reg x d s = some ⟨h⟩ := by
  rcases h with h | h <;> subst h <;> simp [viewMov32Or64Reg]
theorem view_from {x : IrOpView} {d s : Reg} (h : x = .alu64Reg .mov d s ∨ x = .alu32Reg .mov d s) : viewMov32Or64From x d = some ⟨s, ⟨h⟩⟩ := by
  rcases h with h | h <;> subst h <;> simp [viewMov32Or64From]
theorem view_mov0 {x : IrOpView} {d : Reg} (h : x = .alu64Imm .mov d 0 ∨ x = .alu32Imm .mov d 0) : viewMovZero x d = some ⟨h⟩ := by
  rcases h with h | h <;> subst h <;> exact dite_eq_left (rfl : d = d)
theorem view_bool {x : IrOpView} {d : Reg} (b : Bool) (h : x = .alu64Imm .mov d (if b then 1 else 0) ∨ x = .alu32Imm .mov d (if b then 1 else 0)) : viewMovBool x d = some ⟨b, ⟨h⟩⟩ := by
  cases b <;> rcases h with h | h <;> subst h <;> exact dite_eq_left (rfl : d = d)
theorem view_dec {x : IrOpView} {v : Version} {d : Reg} (h : x = .alu64Imm .add d (-1) ∨ (v.swapSubImm = false ∧ x = .alu64Imm .sub d 1)) : viewDec1 v x d = some ⟨h⟩ := by
  rcases h with h | ⟨h1, h⟩ <;> subst h
  · exact dite_eq_left (rfl : d = d)
  · exact dite_eq_left (⟨h1, rfl⟩ : v.swapSubImm = false ∧ d = d)
theorem view_lt {x : IrOpView} {a b : Reg} {o : Int16} (h : x = .jcc64Reg .lt a b o ∨ x = .jcc64Reg .gt b a o) : viewULtBranch x a b o = some ⟨h⟩ := by
  rcases h with h | h <;> subst h <;> simp [viewULtBranch]
theorem view_gt {x : IrOpView} {a b : Reg} {o : Int16} (h : x = .jcc64Reg .gt a b o ∨ x = .jcc64Reg .lt b a o) : viewUGtBranch x a b o = some ⟨h⟩ := by
  rcases h with h | h <;> subst h <;> simp [viewUGtBranch]
end

open Lean Elab Tactic Meta in
/-- Two equations for one slot say that the operations are the same; closes the goal where they are not. -/
elab "same" : tactic => do
  let rec go : Nat → MVarId → TacticM (Option MVarId)
    | 0, g => return some g
    | fuel + 1, g => do
      let found ← g.withContext do
        let mut seen : Array (Expr × Expr × LocalDecl) := #[]
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let ty ← instantiateMVars d.type
          if let some (_, lhs, rhs) := ty.eq? then
            if lhs.isAppOf ``PackedIrProg.getSlot && !rhs.isAppOf ``ite then
              for (l, r, d') in seen do
                if r != rhs then unless ← isDefEq r rhs do if ← withReducible (isDefEq l lhs) then return some (d', d)
              seen := seen.push (lhs, rhs, d)
        return none
      match found with
      | none => return some g
      | some (d', d) =>
        let (fv, g) ← g.withContext do
          let e ← mkEqTrans (← mkEqSymm d'.toExpr) d.toExpr
          let g ← g.assert `e (← inferType e) e
          g.intro `e
        let gs ← g.cases fv
        if h : 0 < gs.size then go fuel gs[0].mvarId else return none
  match ← go 32 (← getMainGoal) with
  | none => replaceMainGoal []
  | some g => replaceMainGoal [g]

open Lean Elab Tactic Meta in
/-- A `match` that did not take the arm the hypotheses name. -/
elab "other" : tactic => withMainContext do
  let g ← (← getMainGoal).exfalso
  replaceMainGoal [g]
  for d in ← g.withContext getLCtx do
    if d.isImplementationDetail then continue
    let ok ← g.withContext do forallTelescope (← instantiateMVars d.type) fun xs b => return xs.size > 0 && b.isConstOf ``False
    if ok then
      let s ← saveState
      try
        let gs ← g.withContext (g.apply d.toExpr)
        for g' in gs do
          unless ← g'.isAssigned do g'.withContext g'.assumption
        replaceMainGoal []
        return
      catch _ => s.restore
  throwError "no arm refutes itself"

open Lean Elab Tactic Meta in
/-- The matcher's answer in weak head normal form: past `let`s and matches on constructors. -/
elab "whnf_hit" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let args := ty.getAppArgs
  unless ty.isAppOf ``Hit do throwError "not a hit"
  let i := 5
  let o := args[i]!
  let o' ← whnfCore o
  if o' == o then throwError "already in weak head normal form"
  replaceMainGoal [← g.change (mkAppN ty.getAppFn (args.set! i o'))]

open Lean Elab Tactic Meta in
/-- Succeeds when the matcher's answer is at hand. -/
elab "at_some" : tactic => withMainContext do
  let ty ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  unless ty.isAppOf ``Hit && (ty.getAppArgs[5]!).isAppOf ``Option.some do throwError "no answer yet"

open Lean Elab Tactic Meta in
/-- Succeeds when the first answer of a chain is at hand. -/
elab "at_pure" : tactic => withMainContext do
  let ty ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  let o := ty.getAppArgs[5]!
  unless ty.isAppOf ``Hit && o.isAppOf ``Bind.bind && (o.getAppArgs[4]!).isAppOf ``Option.some do throwError "no answer yet"

open Lean Elab Tactic Meta in
/-- Succeeds when the matcher looks at a slot next. -/
elab "at_match" : tactic => withMainContext do
  let ty ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  let o := ty.getAppArgs[5]!
  let o := if o.isAppOf ``Bind.bind then o.getAppArgs[4]! else o
  unless ty.isAppOf ``Hit && (← isMatcherApp o) do throwError "no match next"

/-- One conjunct of a guard. -/
syntax "one_side" : tactic
macro_rules | `(tactic| one_side) => `(tactic| first
  | assumption | rfl | (symm; assumption) | (rw [follow (by assumption)]; rfl) | omega | (exact .inl (by assumption)) | (exact .inr (by assumption)) | decide
  | (constructor <;> one_side) | (left; one_side) | (right; one_side))

macro "conds" : tactic => `(tactic| first | assumption | (and_intros <;> one_side) | one_side)

/-- One step into a matcher. -/
macro "hit1" : tactic => `(tactic| first
  | (refine Hit.view (view_reg (by assumption)) ?_)
  | (refine Hit.view (view_imm (by assumption)) ?_)
  | (refine Hit.view (view_jcc (by assumption)) ?_)
  | (refine Hit.view (view_load (by assumption)) ?_)
  | (refine Hit.view (view_zero (by assumption)) ?_)
  | (refine Hit.view (view_mov (by assumption)) ?_)
  | (refine Hit.view (view_from (by assumption)) ?_)
  | (refine Hit.view (view_mov0 (by assumption)) ?_)
  | (refine Hit.view (view_dec (by assumption)) ?_)
  | (refine Hit.view (view_lt (by assumption)) ?_)
  | (refine Hit.view (view_gt (by assumption)) ?_)
  | (refine Hit.guard (by conds) ?_)
  | (at_some; exact ⟨_, rfl, rfl, rfl, rfl⟩)
  | whnf_hit
  | (at_pure; refine Hit.pure ?_)
  | (at_match; split <;> first | (other; done) | same))

/-- An earlier form of the rule, which the operations refute. -/
macro "misses" : tactic => `(tactic| (peel; all_goals first | (same; done) | (rcases slot_ite (by assumption) with h' | h' <;> same)))

macro "hits" : tactic => `(tactic| repeat hit1)

end Trjitt.Ir.FlatOptimizer
