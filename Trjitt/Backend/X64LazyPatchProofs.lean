import Trjitt.Backend.X64LazyAppends
import Trjitt.Decompile.Contract

/-!
# The self-patching runtime helpers only append

The syscall trampoline, the region fast path, the two translation helpers and the two
external-window resolvers fill in their own forward branches after emitting them (`ByteArray.set!`, `patchI32LE`). Every patch lands
inside the code the helper itself emitted, so seen from the buffer it started with each of them
only appends: `patchingHelpersAppend`.
-/

namespace Trjitt.Backend.X64Lazy
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Emit.X64Encoder
open X64IsaLemmas X64Emit X64CodeBuf X64EmitOps
open Trjitt.Backend.TargetCfgSim

/-- `y` is `x` with bytes at or after `n` overwritten. -/
structure Patched (n : Nat) (x y : ByteArray) : Prop where
  size : y.size = x.size
  low : ∀ i, i < n → y.get! i = x.get! i

theorem Patched.refl (n : Nat) (x : ByteArray) : Patched n x x := ⟨rfl, fun _ _ => rfl⟩

theorem Patched.set {n : Nat} {x y : ByteArray} (h : Patched n x y) {i : Nat} (v : UInt8)
    (hi : n ≤ i) : Patched n x (y.set! i v) :=
  ⟨by rw [ByteArray.size_set!]; exact h.size, fun j hj => by
    rw [Trjitt.Decompile.Contract.set!_get!, ite_eq_right (by omega)]; exact h.low j hj⟩

theorem Patched.i32 {n : Nat} {x y : ByteArray} (h : Patched n x y) {i : Nat} (v : Int32)
    (hi : n ≤ i) : Patched n x (CodeBuf.patchI32LE y i v) := by
  unfold CodeBuf.patchI32LE CodeBuf.patchU32LE
  exact (((h.set _ hi).set _ (by omega)).set _ (by omega)).set _ (by omega)

theorem Appends.patched {P : UInt32 → Prop} {b b' : CodeBuf} (h : Appends P b b')
    (f : ByteArray → ByteArray) (hf : Patched b.bytes.size b'.bytes (f b'.bytes)) :
    Appends P b (b'.withBytes f) where
  pre := by
    have h1 := h.pre
    rcases b' with ⟨bytes, pcs, fx⟩
    refine ⟨?_, fun i hi => ?_⟩
    · change b.bytes.size ≤ (f bytes).size
      rw [hf.size]; exact h1.1
    · change (f bytes).get! i = _
      rw [hf.low i hi]; exact h1.2 i hi
  fix := by
    rcases b' with ⟨bytes, pcs, fx⟩
    obtain ⟨t, h1, h2, h3⟩ := h.fix
    refine ⟨t, h1, h2, fun hs => ?_⟩
    have hsz : (f bytes).size = bytes.size := hf.size
    change (f bytes).size < 2 ^ 32 at hs
    rw [hsz] at hs
    obtain ⟨g1, g2⟩ := h3 hs
    refine ⟨fun x hx => ?_, g2⟩
    obtain ⟨g3, g4⟩ := g1 x hx
    exact ⟨g3, by change _ ≤ (f bytes).size; rw [hsz]; exact g4⟩

/-! ## Walking an emitter one `let` at a time -/

open Lean Meta Elab Tactic in
/-- On a goal `R (let x := v; e)`, where the `let` is the last argument: for a buffer `v`, prove
    `Appends AnyId b v` and go on with an arbitrary `x` that has this property; for an offset `v`,
    prove `b.bytes.size ≤ v` and go on with an arbitrary such `x`; otherwise substitute. `b` is the
    buffer the goal `Appends AnyId b _` starts from. -/
elab "let_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let .app r arg := t.consumeMData | throwError "let_step: not an application"
  let arg := arg.consumeMData.headBeta
  let .letE n ty v body _ := arg | throwError "let_step: no let"
  let b := if t.isAppOf ``Appends then t.getArg! 1 else mkConst ``CodeBuf
  let fact (x : Expr) : TacticM (Option Expr) := do
    if !t.isAppOf ``Appends then return none
    else if ty.isConstOf ``CodeBuf then
      return some (← mkAppM ``Appends #[mkConst ``AnyId, b, x])
    else if ty.isConstOf ``Nat && (v.find? (·.isConstOf ``CodeBuf.bytes)).isSome then
      return some (← mkAppM ``LE.le #[← mkAppM ``ByteArray.size #[← mkAppM ``CodeBuf.bytes #[b]], x])
    else return none
  match ← fact v with
  | none =>
    let g' ← g.change (.app r (body.instantiate1 v)) (checkDefEq := false)
    replaceMainGoal [g']
  | some fv =>
    let side ← mkFreshExprSyntheticOpaqueMVar fv
    let rest ← withLocalDeclD n ty fun x => do
      let some fx ← fact x | throwError "unreachable"
      withLocalDeclD `h fx fun h => do mkForallFVars #[x, h] (.app r (body.instantiate1 x))
    let restM ← mkFreshExprSyntheticOpaqueMVar rest
    g.assign (mkApp2 restM v side)
    let (_, restG) ← restM.mvarId!.introNP 2
    replaceMainGoal [side.mvarId!, restG]

/-- A patch offset taken from a buffer the helper had already extended. -/
theorem off_ge {b c : CodeBuf} (h : Appends AnyId b c) (k : Nat) :
    b.bytes.size ≤ c.bytes.size + k := Nat.le_trans h.size_le (Nat.le_add_right _ _)

/-- Raw bytes pushed onto a buffer. -/
theorem Appends.pushed {P : UInt32 → Prop} {b b' : CodeBuf} (h : Appends P b b')
    (f : ByteArray → ByteArray) (hf : ∀ x, CodeBuf.IsPrefix x (f x)) :
    Appends P b (b'.withBytes f) :=
  h.trans (Appends.of_prefix (by rcases b' with ⟨_, _, _⟩; rfl)
    (by rcases b' with ⟨bytes, _, _⟩; exact hf bytes))

/-- A chain of single-byte pushes extends its buffer. -/
macro "pushes" : tactic => `(tactic| (
  intro x
  try dsimp only
  repeat (first | with_reducible exact CodeBuf.IsPrefix.refl _ | with_reducible refine pfx_push _ ?_)))

/-- Both branches of a conditional, whatever the condition says. -/
theorem ite_both {α : Sort _} {c : Prop} [Decidable c] (P : α → Prop) {x y : α} (h1 : P x)
    (h2 : P y) : P (if c then x else y) := by split <;> assumption

open Lean Meta Elab Tactic in
/-- Take the next step of an emitter walk, chosen by the shape of the goal alone. -/
elab "emit_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isApp do throwError "emit_step: no step"
  let r := t.appFn!
  let arg := t.appArg!.consumeMData.headBeta
  -- `R (C[if c then x else y])` to the goals for `x` and `y`
  let both (ctx : Expr → Expr) (e : Expr) : TacticM Unit := do
    let P ← withLocalDeclD `z (← inferType e) fun z => mkLambdaFVars #[z] (.app r (ctx z))
    let pf ← mkAppOptM ``ite_both #[none, e.getArg! 1, e.getArg! 2, P, e.getArg! 3, e.getArg! 4]
    let gs ← g.apply pf
    replaceMainGoal (← gs.mapM fun g' => do g'.change (← g'.getType).headBeta (checkDefEq := false))
  if arg.isLet then evalTactic (← `(tactic| let_step))
  else if arg.isAppOf ``ite then both id arg
  else if let some m ← matchMatcherApp? arg then
    let d := m.discrs[0]!.consumeMData.headBeta
    let ctx (z : Expr) : Expr := { m with discrs := #[z] }.toExpr
    if m.discrs.size != 1 then
      let e ← withConfig (fun c => { c with zeta := false, zetaHave := false }) (whnfCore arg)
      if e == arg then evalTactic (← `(tactic| split))
      else replaceMainGoal [← g.change (.app r e) (checkDefEq := false)]
    else if let .letE n ty v e nd := d then
      let e' := { m with
        discrs := #[e]
        params := m.params.map fun (x : Expr) => x.liftLooseBVars 0 1
        motive := m.motive.liftLooseBVars 0 1
        alts := m.alts.map fun (x : Expr) => x.liftLooseBVars 0 1
        remaining := m.remaining.map fun (x : Expr) => x.liftLooseBVars 0 1 }.toExpr
      replaceMainGoal [← g.change (.app r (.letE n ty v e' nd)) (checkDefEq := false)]
    else if d.isAppOf ``ite then both ctx d
    else if (← isConstructorApp? d).isSome then
      let e ← withConfig (fun c => { c with zeta := false, zetaHave := false }) (whnfCore (ctx d))
      replaceMainGoal [← g.change (.app r e) (checkDefEq := false)]
    else evalTactic (← `(tactic| split))
  else if t.isAppOf ``Patched then
    if arg.isAppOf ``CodeBuf.patchI32LE then
      evalTactic (← `(tactic| refine Patched.i32 ?_ _ ?_))
    else if arg.isAppOf ``ByteArray.set! then evalTactic (← `(tactic| refine Patched.set ?_ _ ?_))
    else if arg.isAppOf ``patchRel32At || arg.isAppOf ``patchRel8At then
      let some e ← unfoldDefinition? arg | throwError "emit_step: no step"
      replaceMainGoal [← g.change (.app r e.headBeta) (checkDefEq := false)]
    else evalTactic (← `(tactic| with_reducible exact Patched.refl _ _))
  else if t.isAppOf ``Appends then
    if arg.isAppOf ``CodeBuf.withBytes then
      let f := arg.appArg!
      if (f.find? (·.isConstOf ``ByteArray.push)).isSome then
        evalTactic (← `(tactic| (refine Appends.pushed ?_ _ ?_; (focus infer_instance); pushes)))
      else evalTactic (← `(tactic| (refine Appends.patched ?_ _ ?_; · infer_instance)))
    else evalTactic (← `(tactic| infer_instance))
  else evalTactic (← `(tactic| first
    | omega
    | exact Appends.size_le (P := AnyId) inferInstance
    | exact off_ge inferInstance _))

macro "emit_walk" : tactic => `(tactic| repeat emit_step)

theorem appends_syscallTramp (b : CodeBuf) (t : FixedTargets) :
    Appends AnyId b (emitX64SyscallTramp b t) := by
  unfold emitX64SyscallTramp
  emit_walk

theorem appends_resolveExt (wr : Bool) (b : CodeBuf) :
    Appends AnyId b (X64ColdStepper.emitX64ResolveWindowExtHelper wr b) := by
  unfold X64ColdStepper.emitX64ResolveWindowExtHelper
  emit_walk

theorem appends_extFast (wr : Bool) (b : CodeBuf) (ctxOff : Int32) :
    Appends AnyId b (emitX64ExtFast wr b ctxOff) := by
  unfold emitX64ExtFast
  emit_walk

theorem appends_translate (ver : Version) (cfg : AgaveConfig) (wr : Bool) (b : CodeBuf)
    (r? : Option UInt32) : Appends AnyId b (emitX64TranslateHelper ver cfg wr b r?) := by
  unfold emitX64TranslateHelper
  emit_walk

/-- **The four self-patching helpers only append**, so nothing about the runtime image is left to
    assume. -/
theorem patchingHelpersAppend : PatchingHelpersAppend :=
  ⟨appends_syscallTramp, appends_translate, appends_extFast, appends_resolveExt⟩

#trjitt_verify_axioms patchingHelpersAppend

end Trjitt.Backend.X64Lazy
