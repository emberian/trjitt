/-
  Trjitt.Tactics.PassSim
  Custom `Lean.Elab.Tactic` + `MetaM` Pass-Simulation Proof Automation.

  Provides:
  - `trjitt_dead_reg`: MetaM solver for `EqExcept deadRegs s1 s2` observational equivalence,
    extracting register non-interference, propagating `EqExcept` across non-reading ops,
    restoring exact equality on dead-register overwrite/kill, and closing `OutcomeObsEq`.
  - `trjitt_mem_window`: MetaM solver for verified live memory/stack window transparency
    (`execFastMemLoad`/`Store`, `execFastStackLoad`/`Store`, `WinValid`, `StackWinValid`,
    `MemLayoutEq`, and 64-bit `memRegion_window_subsumes` goals).
  - `trjitt_ir_sim`: MetaM post-order step-simulation & `Option`/`StepOutcome`/`ite`
    case-splitting engine for universal (`∀ prog`) pass-soundness proofs.
  - Reusable simulation combinators (`SameVmStep`, `runIrFuel_eq_of_sameVmStep`,
    `stepIr_same_op_eq`, `eqExcept_exit_callee_saved_restore`).

  Strictly standard Lean kernel axioms (`[propext, Classical.choice, Quot.sound]`);
  ZERO `sorry`, ZERO `bv_decide`, ZERO `native_decide`.
-/

import Lean
import Trjitt.Tactics.Core
import Trjitt.Pass.Ir

register_simp_attr trjitt_pass_simp

namespace Trjitt.Tactics.PassSim

open Lean Elab Tactic Meta
open Trjitt.Sbpf
open Trjitt.Pass.Ir

/-! ### 1. Reusable Pure-Kernel Simulation Combinators -/

/-- Exact VM-state step bisimulation between two `IrProg`s (transparent to cached windows). -/
def SameVmStep (prog1 prog2 : IrProg) (sys : SyscallHandler) : Prop :=
  ∀ st1 st2 : IrState, IrStateValid st1 → IrStateValid st2 → st1.vm = st2.vm →
    match stepIr prog1 sys st1, stepIr prog2 sys st2 with
    | .halt c1 vm1,     .halt c2 vm2     => c1 = c2 ∧ vm1 = vm2
    | .cont st1',       .cont st2'       => st1'.vm = st2'.vm
    | .contFused2 st1', .contFused2 st2' => st1'.vm = st2'.vm
    | _,                _                => False

/-- Universal lifting of `SameVmStep` to arbitrary fuel `runIrState`! -/
theorem runIrState_eq_of_sameVmStep {prog1 prog2 : IrProg} {sys : SyscallHandler}
    (hsim : SameVmStep prog1 prog2 sys) :
    ∀ (fuel : Nat) (st1 st2 : IrState),
      IrStateValid st1 → IrStateValid st2 → st1.vm = st2.vm →
      runIrState prog1 sys fuel st1 = runIrState prog2 sys fuel st2 := by
  intro fuel
  suffices hstrong : ∀ (bound fuel : Nat) (st1 st2 : IrState),
      fuel ≤ bound → IrStateValid st1 → IrStateValid st2 → st1.vm = st2.vm →
      runIrState prog1 sys fuel st1 = runIrState prog2 sys fuel st2 from
    fun st1 st2 hv1 hv2 hvm => hstrong fuel fuel st1 st2 (Nat.le_refl _) hv1 hv2 hvm
  intro bound
  induction bound with
  | zero =>
    intro fuel st1 st2 hle _ _ hvm
    have h0 : fuel = 0 := by omega
    subst h0; simp [runIrState, hvm]
  | succ b ih =>
    intro fuel st1 st2 hle hv1 hv2 hvm
    cases fuel with
    | zero => simp [runIrState, hvm]
    | succ n =>
      simp only [runIrState]
      have hstep := hsim st1 st2 hv1 hv2 hvm
      cases h1 : stepIr prog1 sys st1 with
      | halt c1 vm1 =>
        cases h2 : stepIr prog2 sys st2 with
        | halt c2 vm2 =>
          simp only [h1, h2] at hstep
          rcases hstep with ⟨rfl, rfl⟩; rfl
        | cont _ | contFused2 _ => simp only [h1, h2] at hstep
      | cont st1' =>
        cases h2 : stepIr prog2 sys st2 with
        | cont st2' =>
          simp only [h1, h2] at hstep
          have hv1' := (stepIr_preserves_valid prog1 sys hv1).1 h1
          have hv2' := (stepIr_preserves_valid prog2 sys hv2).1 h2
          exact ih n st1' st2' (by omega) hv1' hv2' hstep
        | halt _ _ | contFused2 _ => simp only [h1, h2] at hstep
      | contFused2 st1' =>
        cases h2 : stepIr prog2 sys st2 with
        | contFused2 st2' =>
          simp only [h1, h2] at hstep
          cases n with
          | zero => simp [hvm]
          | succ m =>
            have hv1' := (stepIr_preserves_valid prog1 sys hv1).2 h1
            have hv2' := (stepIr_preserves_valid prog2 sys hv2).2 h2
            exact ih m st1' st2' (by omega) hv1' hv2' hstep
        | halt _ _ | cont _ => simp only [h1, h2] at hstep

/-- Top-level exact `runIrFuel` equivalence from `SameVmStep`. -/
theorem runIrFuel_eq_of_sameVmStep {prog1 prog2 : IrProg} {sys : SyscallHandler}
    (hsim : SameVmStep prog1 prog2 sys) (fuel : Nat) (st : VmState) :
    runIrFuel prog1 sys fuel st = runIrFuel prog2 sys fuel st :=
  runIrState_eq_of_sameVmStep hsim fuel { vm := st } { vm := st }
    (irStateValid_init st) (irStateValid_init st) rfl

/-! ### 2. Additional `EqExcept` Dead-Register Propagation Lemmas -/

theorem eqExcept_getReg_ne {d r : Reg} {s1 s2 : VmState}
    (h : EqExcept (· == d) s1 s2) (hne : r ≠ d) :
    s1.getReg r = s2.getReg r :=
  EqExcept.getReg_eq h r (beq_eq_false_iff_ne.mpr hne)

theorem eqExcept_setReg_same_pc {dead : Reg → Bool} {s1 s2 : VmState}
    (h : EqExcept dead s1 s2) (dst : Reg) (v : UInt64) (pc' : Nat) :
    EqExcept dead { s1.setReg dst v with pc := pc' } { s2.setReg dst v with pc := pc' } :=
  EqExcept.with_pc (EqExcept.setReg_same h dst v) pc'

theorem eqExcept_with_cu_pc {dead : Reg → Bool} {s1 s2 : VmState}
    (h : EqExcept dead s1 s2) (cu' : Int64) (pc' : Nat) :
    EqExcept dead { s1 with cu := cu', pc := pc' } { s2 with cu := cu', pc := pc' } :=
  EqExcept.with_pc (EqExcept.with_cu h cu') pc'

/-- Restoring callee-saved registers `r6..r10` on internal function `exit` kills any dead
    difference in `r6`, `r7`, `r8`, or `r9`, restoring exact `VmState` equality! -/
theorem eqExcept_exit_callee_saved_restore {d : Reg} {s1 s2 : VmState}
    (h : EqExcept (· == d) s1 s2)
    (hcs : d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9)
    (f6 f7 f8 f9 f10 : UInt64) (frames' : Array CallFrame) (retPc : Nat) :
    let r1 := s1.setReg 6 f6 |>.setReg 7 f7 |>.setReg 8 f8 |>.setReg 9 f9 |>.setReg 10 f10
    let r2 := s2.setReg 6 f6 |>.setReg 7 f7 |>.setReg 8 f8 |>.setReg 9 f9 |>.setReg 10 f10
    { r1 with frames := frames', pc := retPc } = { r2 with frames := frames', pc := retPc } := by
  dsimp only
  have hregs : (s1.setReg 6 f6 |>.setReg 7 f7 |>.setReg 8 f8 |>.setReg 9 f9 |>.setReg 10 f10) =
      (s2.setReg 6 f6 |>.setReg 7 f7 |>.setReg 8 f8 |>.setReg 9 f9 |>.setReg 10 f10) := by
    rcases hcs with rfl | rfl | rfl | rfl
    · rw [EqExcept.setReg_kill h f6]
    · have h1 := EqExcept.setReg_same h 6 f6
      rw [EqExcept.setReg_kill h1 f7]
    · have h1 := EqExcept.setReg_same (EqExcept.setReg_same h 6 f6) 7 f7
      rw [EqExcept.setReg_kill h1 f8]
    · have h1 := EqExcept.setReg_same (EqExcept.setReg_same (EqExcept.setReg_same h 6 f6) 7 f7) 8 f8
      rw [EqExcept.setReg_kill h1 f9]
  rw [hregs]

/-! ### 3. `MetaM` Dead-Register & Observational-Equivalence Tactic (`trjitt_dead_reg`) -/

section DeadRegTactic

/-- Find all `EqExcept dead s1 s2` hypotheses in the local context, returning `(fvarExpr, dead, s1, s2)`. -/
private def findEqExceptHyps : MetaM (Array (Expr × Expr × Expr × Expr)) := do
  let mut out := #[]
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity ``EqExcept 3 then
      let args := ty.getAppArgs
      out := out.push (ldecl.toExpr, args[0]!, args[1]!, args[2]!)
  return out

/-- Collect all `VmState.getReg s r` register arguments `r` appearing in `e`. -/
private partial def collectGetRegs (e : Expr) (acc : Array (Expr × Expr)) :
    MetaM (Array (Expr × Expr)) := do
  let mut out := acc
  match e with
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``VmState.getReg && args.size == 2 then
      out := out.push (args[0]!, args[1]!)
    for a in args do
      out ← collectGetRegs a out
  | .lam _ t b _ =>
    out ← collectGetRegs t out
    out ← collectGetRegs b out
  | .forallE _ t b _ =>
    out ← collectGetRegs t out
    out ← collectGetRegs b out
  | .letE _ t v b _ =>
    out ← collectGetRegs t out
    out ← collectGetRegs v out
    out ← collectGetRegs b out
  | .mdata _ b => out ← collectGetRegs b out
  | .proj _ _ b => out ← collectGetRegs b out
  | _ => pure ()
  return out

/-- Try to synthesize a pure-kernel proof of `dead r = false` from local context hypotheses
    or concrete decidable evaluation (zero `native_decide`). -/
private def tryProveDeadFalse (dead r : Expr) : MetaM (Option Expr) := do
  let app ← mkAppM' dead #[r]
  let target ← mkEq app (mkConst ``Bool.false)
  if ← isDefEq app (mkConst ``Bool.false) then
    return some (← mkEqRefl (mkConst ``Bool.false))
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let hty ← instantiateMVars ldecl.type
    if ← isDefEq hty target then
      return some ldecl.toExpr
    if let some neg := hty.not? then
      if let some (_, a, b) := neg.eq? then
        let appW ← whnf app
        if appW.isAppOfArity ``BEq.beq 4 then
          let bArgs := appW.getAppArgs
          let lhs := bArgs[2]!
          let rhs := bArgs[3]!
          if (← isDefEq a lhs) && (← isDefEq b rhs) then
            try
              let pf ← mkAppM ``beq_false_of_ne #[ldecl.toExpr]
              if ← isDefEq (← inferType pf) target then return some pf
            catch _ => pure ()
          if (← isDefEq a rhs) && (← isDefEq b lhs) then
            try
              let pfSym ← mkAppM ``Ne.symm #[ldecl.toExpr]
              let pf ← mkAppM ``beq_false_of_ne #[pfSym]
              if ← isDefEq (← inferType pf) target then return some pf
            catch _ => pure ()
  let app' ← instantiateMVars app
  if !app'.hasFVar && !app'.hasMVar then
    let red ← whnf app'
    if red.isConstOf ``Bool.false then
      return some (← mkEqRefl (mkConst ``Bool.false))
  return none

/-- Run `trjitt_dead_reg`: MetaM solver for `EqExcept` register non-interference, propagation,
    dead-register kill, and `OutcomeObsEq` closure. -/
def runTrjittDeadReg : TacticM Unit := do
  let mvarId ← getMainGoal
  let hyps ← mvarId.withContext findEqExceptHyps
  if hyps.isEmpty then
    evalTactic (← `(tactic| try (first | exact EqExcept.refl _ _ | exact OutcomeObsEq.refl _ | rfl)))
    return
  let mut curMVar := mvarId
  let mut idx : Nat := 0
  let target ← curMVar.withContext do instantiateMVars (← curMVar.getType)
  let reads ← curMVar.withContext (collectGetRegs target #[])
  for (hEq, dead, _, _) in hyps do
    for (_, r) in reads do
      let optPf ← curMVar.withContext do
        if let some hlive ← tryProveDeadFalse dead r then
          try
            let pf ← mkAppM ``EqExcept.getReg_eq #[hEq, r, hlive]
            return some pf
          catch _ => return none
        else return none
      if let some pf := optPf then
        let nm := Name.mkSimple s!"_trjitt_dr_{idx}"
        idx := idx + 1
        let (_, nextMVar) ← curMVar.withContext do
          let ty ← inferType pf
          let m1 ← curMVar.assert nm ty pf
          m1.intro1P
        curMVar := nextMVar
  replaceMainGoal [curMVar]
  evalTactic (← `(tactic|
    first
    | exact EqExcept.refl _ _
    | exact OutcomeObsEq.refl _
    | exact EqExcept.setReg_same ‹_› _ _
    | exact eqExcept_setReg_same_pc ‹_› _ _ _
    | exact eqExcept_with_cu_pc ‹_› _ _
    | exact EqExcept.with_mem_pc ‹_› _ _
    | exact EqExcept.with_pc ‹_› _
    | exact EqExcept.with_cu ‹_› _
    | exact EqExcept.setReg_kill ‹_› _
    | exact EqExcept.setReg_kill_pc ‹_› _ _
    | exact OutcomeObsEq.of_halt_ne_ok (by decide) ‹_›
    | exact OutcomeObsEq.of_halt_ok ‹_› (by first | assumption | decide)
    | (simp only [eqExcept_getReg_ne, trjitt_reg_simp, *]; try rfl)
    | assumption))

/-- `trjitt_dead_reg`: `Lean.Elab.Tactic` dead-register observational equivalence automation. -/
elab "trjitt_dead_reg" : tactic => runTrjittDeadReg

end DeadRegTactic

/-! ### 4. `MetaM` Memory-Window & Layout Tactic (`trjitt_mem_window`) -/

section MemWindowTactic

/-- Run `trjitt_mem_window`: inspects local context for `IrStateValid` hypotheses,
    materializes their `WinValid`/`StackWinValid` projections (deduplicated), rewrites
    `execFastMem*` and `execFastStack*` to canonical slow-path `GuestMem.load`/`store`,
    and closes window-subsumption / layout-preservation goals. -/
def runTrjittMemWindow : TacticM Unit := do
  let mvarId ← getMainGoal
  let (curMVar, winFVars) ← mvarId.withContext do
    let lctx ← getLCtx
    let mut existingTypes : Array Expr := #[]
    let mut validFVars : Array Expr := #[]
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      let ty ← instantiateMVars ldecl.type
      existingTypes := existingTypes.push ty
      if ty.isAppOfArity ``IrStateValid 1 then
        validFVars := validFVars.push ldecl.toExpr
    let mut cur := mvarId
    let mut added : Array FVarId := #[]
    let mut idx : Nat := 0
    for hvExpr in validFVars do
      let (p1, p2) ← cur.withContext do
        pure (← mkAppM ``And.left #[hvExpr], ← mkAppM ``And.right #[hvExpr])
      for pf in #[p1, p2] do
        let (shouldAdd, ty) ← cur.withContext do
          let t0 ← instantiateMVars (← inferType pf)
          let t ← Meta.transform t0 (post := fun e => do
            if e.isProj then
              if let some e' ← reduceProj? e then return .done e'
            return .continue)
          let mut found := false
          for et in existingTypes do
            if et == t then
              found := true; break
          pure (!found, t)
        if shouldAdd then
          let (fv, nextM) ← cur.withContext do
            let m ← cur.assert (Name.mkSimple s!"_trjitt_mw_{idx}") ty pf
            m.intro1P
          idx := idx + 1
          existingTypes := existingTypes.push ty
          added := added.push fv
          cur := nextM
    pure (cur, added)
  replaceMainGoal [curMVar]
  -- Build a targeted simp context with ONLY the window transparency lemmas + valid projections
  -- (never `simp [*]`, preventing quadratic blowup on large proof states).
  let gNow ← getMainGoal
  let (stxIds : Array Ident) ← gNow.withContext do
    let lctx ← getLCtx
    let mut ids : Array Ident := #[]
    for fv in winFVars do
      let decl := lctx.get! fv
      ids := ids.push (mkIdent decl.userName)
    -- Also include any existing `∀ lw, ... → WinValid ...` or `∀ sw, ... → StackWinValid ...`
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      if winFVars.contains ldecl.fvarId then continue
      let ty ← instantiateMVars ldecl.type
      if ty.isForall then
        let body := ty.bindingBody!
        if body.isForall then
          let ret := body.bindingBody!
          if ret.isAppOf ``WinValid || ret.isAppOf ``StackWinValid then
            ids := ids.push (mkIdent ldecl.userName)
    pure ids
  for id in stxIds do
    try evalTactic (← `(tactic| dsimp only at $id:ident)) catch _ => pure ()
    try evalTactic (← `(tactic| repeat (rw [fastMemLoad_eq_slow _ _ $id]))) catch _ => pure ()
    try evalTactic (← `(tactic| repeat (rw [fastMemStore_eq_slow _ _ $id]))) catch _ => pure ()
    try evalTactic (← `(tactic| repeat (rw [fastStackLoad_eq_slow _ _ $id]))) catch _ => pure ()
    try evalTactic (← `(tactic| repeat (rw [fastStackStore_eq_slow _ _ $id]))) catch _ => pure ()
  evalTactic (← `(tactic|
    try simp only [
      writeBytesLE_size, memLayoutEq_writeRegionBytes,
      trjitt_reg_simp]))
  if (← getUnsolvedGoals).isEmpty then return
  evalTactic (← `(tactic|
    try (first
      | rfl
      | exact memRegion_window_subsumes _ _ _ _ _ _ _ (by omega) (by omega) ‹_› (by omega) (by omega)
      | exact memRegion_disjoint_offsetOf_none _ _ _ _ _ _ (by omega) ‹_› (by omega) (by omega)
      | omega)))

/-- `trjitt_mem_window`: `Lean.Elab.Tactic` live memory/stack window transparency & bounds solver. -/
elab "trjitt_mem_window" : tactic => runTrjittMemWindow

end MemWindowTactic

/-! ### 5. `MetaM` IR Step-Simulation & Case-Splitting Engine (`trjitt_ir_sim`) -/

section IrSimTactic

/-- Kind of scrutinee found by `findInnerScrutinee?`. -/
private inductive ScrutKind where
  | casesExpr (scrut : Expr)
  | iteCond (cond decInst : Expr)

/-- Search for the next splittable `Option` / `StepOutcome` scrutinee (post-order, handling both
    `casesOn` and Lean 4 compiled `match_*` matcher apps via `Meta.matchMatcherApp?`), or
    outermost step-level `ite` (pre-order, so chained guards split linearly in `O(k)`!). -/
private partial def findInnerScrutinee? (e : Expr) : MetaM (Option ScrutKind) := do
  match e with
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``ite && args.size ≥ 3 then
      let branchTy := args[0]!
      let cond := args[1]!
      let decInst := args[2]!
      if (branchTy.isConstOf ``IrStepOutcome || branchTy.isConstOf ``StepOutcome) &&
         !cond.hasLooseBVars && !decInst.hasLooseBVars then
        return some (.iteCond cond decInst)
    for a in args do
      if let some s ← findInnerScrutinee? a then
        return some s
    -- Check Lean 4 compiled `match_*` applications AND `Option.casesOn` / `StepOutcome.casesOn`
    if let some ma ← matchMatcherApp? e then
      for d in ma.discrs do
        if !d.hasLooseBVars &&
           !d.isAppOf ``Option.some && !d.isAppOf ``Option.none &&
           !d.isAppOf ``StepOutcome.cont && !d.isAppOf ``StepOutcome.halt then
          let dTy ← whnf (← inferType d)
          if dTy.isAppOf ``Option || dTy.isConstOf ``StepOutcome then
            return some (.casesExpr d)
    if fn.isConstOf ``Option.casesOn && args.size ≥ 3 then
      let scrut := args[2]!
      if !scrut.isAppOf ``Option.some && !scrut.isAppOf ``Option.none && !scrut.hasLooseBVars then
        return some (.casesExpr scrut)
    if fn.isConstOf ``StepOutcome.casesOn && args.size ≥ 2 then
      let scrut := args[1]!
      if !scrut.isAppOf ``StepOutcome.cont && !scrut.isAppOf ``StepOutcome.halt && !scrut.hasLooseBVars then
        return some (.casesExpr scrut)
    return none
  | .letE _ _ v b _ =>
    if let some s ← findInnerScrutinee? v then return some s
    if !b.hasLooseBVars then findInnerScrutinee? b else return none
  | .mdata _ b => findInnerScrutinee? b
  | _ => return none

/-- Run `trjitt_ir_sim`: simplifies IR step transitions, rewrites transparent windowed
    memory ops ONCE via `trjitt_mem_window`, then iteratively splits exposed `Option` /
    `StepOutcome` / step-level `ite` scrutinees directly via pure `MetaM`
    (`Meta.matchMatcherApp?` + `MVarId.generalize` + `MVarId.cases` + `Decidable.em`,
    immune to inaccessible `✝` names!) and discharges branches via `rfl` / `trjitt_dead_reg`. -/
def runTrjittIrSim (maxRounds : Nat := 8) : TacticM Unit := do
  evalTactic (← `(tactic|
    try simp only [stepIr, stepSbpfIr, stepFastMemOp, IrState.setReg, IrState.clearWins,
      trjitt_reg_simp]))
  evalTactic (← `(tactic| try dsimp only))
  if (← getUnsolvedGoals).isEmpty then return
  try evalTactic (← `(tactic| trjitt_mem_window)) catch _ => pure ()
  evalTactic (← `(tactic| try dsimp only))
  for _ in [0:maxRounds] do
    let goals ← getUnsolvedGoals
    if goals.isEmpty then return
    let mut nextGoals : List MVarId := []
    let mut madeProgress := false
    for g in goals do
      setGoals [g]
      try evalTactic (← `(tactic| dsimp only)) catch _ => pure ()
      try evalTactic (← `(tactic| first | rfl | trivial | exact ⟨rfl, rfl⟩ | (simp only [and_self, true_and, and_true]; try trivial) | trjitt_dead_reg)) catch _ => pure ()
      if (← getUnsolvedGoals).isEmpty then
        madeProgress := true; continue
      let gCur ← getMainGoal
      let optScrut ← gCur.withContext do
        let tgt ← instantiateMVars (← gCur.getType)
        findInnerScrutinee? tgt
      match optScrut with
      | some (.iteCond cond decInst) =>
        madeProgress := true
        let subGoals ← gCur.withContext do
          let emPf ← mkAppOptM ``Decidable.em #[cond, decInst]
          let emTy ← inferType emPf
          let m1 ← gCur.assert `_trjitt_em emTy emPf
          let (emFv, m2) ← m1.intro1P
          let subs ← m2.cases emFv #[{ varNames := [`_trjitt_hpos] }, { varNames := [`_trjitt_hneg] }]
          pure (subs.toList.map fun s => (s.mvarId, s.fields))
        for (sg, fields) in subGoals do
          setGoals [sg]
          if let some fld := fields[0]? then
            if let .fvar fv := fld then
              let nm ← sg.withContext do pure (← fv.getDecl).userName
              let id := mkIdent nm
              try evalTactic (← `(tactic| simp only [$id:ident, Bool.false_eq_true, ↓reduceIte, IrState.setReg, IrState.clearWins, trjitt_reg_simp])) catch _ => pure ()
          try evalTactic (← `(tactic| dsimp only)) catch _ => pure ()
          try evalTactic (← `(tactic| first | rfl | trivial | exact ⟨rfl, rfl⟩ | (simp only [and_self, true_and, and_true]; try trivial) | trjitt_dead_reg)) catch _ => pure ()
          nextGoals := nextGoals ++ (← getUnsolvedGoals)
      | some (.casesExpr scrut) =>
        madeProgress := true
        let subGoals ← gCur.withContext do
          let (fvars, mGen) ← gCur.generalize #[{ expr := scrut, xName? := some `_trjitt_v }]
          let subs ← mGen.cases fvars[0]!
          pure (subs.toList.map fun s => s.mvarId)
        for sg in subGoals do
          setGoals [sg]
          try evalTactic (← `(tactic| simp only [IrState.setReg, IrState.clearWins, trjitt_reg_simp])) catch _ => pure ()
          try evalTactic (← `(tactic| dsimp only)) catch _ => pure ()
          try evalTactic (← `(tactic| first | rfl | trivial | exact ⟨rfl, rfl⟩ | (simp only [and_self, true_and, and_true]; try trivial) | trjitt_dead_reg)) catch _ => pure ()
          nextGoals := nextGoals ++ (← getUnsolvedGoals)
      | none =>
        nextGoals := nextGoals.concat gCur
    setGoals nextGoals
    if nextGoals.isEmpty || !madeProgress then return

/-- `trjitt_ir_sim`: `Lean.Elab.Tactic` automated IR pass-simulation & case-splitting engine. -/
elab "trjitt_ir_sim" : tactic => runTrjittIrSim 8

end IrSimTactic

/-! ### 6. Dogfooding `trjitt_ir_sim` & `trjitt_mem_window`: Universal Same-Op Step Equivalence -/

/-- Unchanged `IrOp`s at the same PC always step identically on valid states with equal `VmState`,
    discharged automatically by `trjitt_ir_sim` + `trjitt_mem_window`! -/
theorem stepIr_same_op_eq {prog1 prog2 : IrProg} (sys : SyscallHandler)
    (hver : prog1.version = prog2.version)
    (hslots : prog1.numSlots = prog2.numSlots)
    (hnone : ∀ pc : Nat, prog1.ops[pc]!.isNone = prog2.ops[pc]!.isNone)
    {st1 st2 : IrState} (hv1 : IrStateValid st1) (hv2 : IrStateValid st2)
    (hvm : st1.vm = st2.vm)
    (hop : prog1.ops[st1.vm.pc]! = prog2.ops[st2.vm.pc]!) :
    match stepIr prog1 sys st1, stepIr prog2 sys st2 with
    | .halt c1 vm1,     .halt c2 vm2     => c1 = c2 ∧ vm1 = vm2
    | .cont st1',       .cont st2'       => st1'.vm = st2'.vm
    | .contFused2 st1', .contFused2 st2' => st1'.vm = st2'.vm
    | _,                _                => False := by
  cases st1 with | mk vm1 win1 swin1 =>
  cases st2 with | mk vm2 win2 swin2 =>
  simp only at hvm hop
  subst hvm
  unfold stepIr
  rw [← hslots, ← hop]
  by_cases hcu : vm1.cu ≤ 0
  · simp [hcu]
  · simp only [hcu, ↓reduceIte]
    by_cases hpc : vm1.pc ≥ prog1.numSlots
    · simp [hpc]
    · simp only [hpc, ↓reduceIte]
      cases hcur : prog1.ops[vm1.pc]! with
      | none => simp
      | some op =>
        have hv1' : IrStateValid { vm := { vm1 with cu := vm1.cu - 1 }, win := win1, stackWin := swin1 } :=
          irStateValid_with_cu_pc hv1 (vm1.cu - 1) vm1.pc
        have hv2' : IrStateValid { vm := { vm1 with cu := vm1.cu - 1 }, win := win2, stackWin := swin2 } :=
          irStateValid_with_cu_pc hv2 (vm1.cu - 1) vm1.pc
        cases op with
        | sbpf insn =>
          simp only [stepSbpfIr, hver, hslots]
          cases insn with
          | callReg r =>
            dsimp only [VmState.getReg]
            have hnm := hnone ((vm1.regs[r.toNat]! - 0x100000000).toNat / 8)
            simp only [hnm]
            trjitt_ir_sim
          | _ => trjitt_ir_sim
        | fusedCmpBranch fb _ =>
          simp only [hver]
          trjitt_ir_sim
        | checkedWindow base minOff span writable body =>
          have hvw : ∀ lw, checkWindow vm1.mem base (({ vm1 with cu := vm1.cu - 1 } : VmState).getReg base) minOff span writable = some lw →
              WinValid { vm1 with cu := vm1.cu - 1 } lw :=
            fun lw hlw => checkWindow_valid { vm1 with cu := vm1.cu - 1 } base minOff span writable hlw
          cases body <;> trjitt_ir_sim
        | _ => trjitt_ir_sim

end Trjitt.Tactics.PassSim
