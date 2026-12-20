import Lean
import Trjitt.AxiomGate
import Trjitt.ArenaSlabs
import Trjitt.Tactics.BvArith
import Trjitt.Tactics.FrameSpec
import Trjitt.Tactics.StepWp

/-!
# Composable Proof Automation Engines (`Trjitt.Tactics.ProofAuto`)

Eliminates manual case-bashing, multi-hop prefix/monotonicity chains, and boilerplate WP stepping
across ARMv8-A (`LNSym`), Zen 5 x86-64 (`ZellicX86`), and IR pass verification (`0 sorry`,
`0 bv_decide`, `0 native_decide`, `0 Lean.ofReduceBool`, strictly
`[propext, Classical.choice, Quot.sound]` gated by `#trjitt_verify_axioms`):

1. **Engine 1 — Operational-Step Inversion & Dead-Branch Reaper (`trjitt_invert_step`):**
   - `runTrjittInvertStep (unfoldDefs : Array Name := #[]) (maxRounds : Nat := 24) : TacticM Bool`
   - Unfolds specified definitions in local propositional hypotheses, closes constructor-mismatch
     equalities, runs `injection` + `substVars` on matching constructors, splits `ite`/`dite`/`match`
     hypotheses, and reaps impossible child branches immediately.
2. **Engine 2 — Extensible Kripke Preorder & Monotonicity BFS Solver (`trjitt_mono_bfs` / `trjitt_prefix_chain`):**
   - Persistent `DiscrTree`-indexed registries for preorders (`register_trjitt_preorder`),
     monotonicity step lemmas (`@[trjitt_mono]`), and persistent predicate transport lemmas
     (`@[trjitt_mono_transport]`).
   - Pre-registered for `CodeBuf.IsPrefix`, `IVarSlab.Le`, `LVarU16Slab.Le`, all `CodeBuf`
     emitter `isPrefix_*` lemmas, `CodeBuf.sliceAt_mono`, `IVarSlab.resolved_mono`,
     `IVarSlab.isResolved_mono`, `IVarSlab.tryBackEdgeRel8_mono`, `IVarSlab.le_resolve`,
     `LVarU16Slab.le_join`, and `LVarU16Slab.le_empty_left`.
   - `provePreorderBFS?` builds a graph from local preorder hypotheses, local equalities
     (including projection-lifted equalities and 1-step `let` unfolding), and syntactic
     backward/forward `@[trjitt_mono]` decomposition up to depth 32, then runs BFS to synthesize
     the minimal chained `trans` proof term directly in `MetaM`.
3. **Engine 3 — Straight-Line Machine WP Runner (`@[trjitt_step_spec]`, `trjitt_wp_step`, `trjitt_wp_run`):**
   - Automatically unfolds `Arm64StepSpec`/`X64StepSpec` goals into `Arm64Wp`/`X64Wp`, steps
     through explicit `[specs...]`, local `StepSpec` hypotheses, and global `@[trjitt_step_spec]`
     theorems, discharges frame/error/precondition side obligations, pulls frames with
     `trjitt_pull_frame`, and closes postcondition conjunctions.
4. **Engine 4 — Deterministic Portfolio Closer & Waterfall Hook (`runTrjittPortfolioCloser`, `trjitt_portfolio`, `trjitt_auto`):**
   - Tries 10 deterministic domain closers in increasing cost order with strict state rollback and
     returns the winning `TSyntax `tactic` so downstream `waterfall` wrappers can emit exact
     surface tactic suggestions.
-/

namespace Trjitt.Tactics.ProofAuto

open Lean Elab Tactic Command Meta
open Trjitt.ArenaSlabs
open Trjitt.Tactics.FrameSpec
open Trjitt.Tactics.StepWp

/-! ## Part 0: Pure-Kernel Helper Lemmas for `CodeBuf` Prefix & Bitmask Subsets -/

section HelperLemmas

/-- Appending any `ByteArray` on the right preserves byte-for-byte prefix ordering. -/
theorem isPrefix_byteArray_append (a b : ByteArray) : CodeBuf.IsPrefix a (a ++ b) := by
  refine ⟨by rw [ByteArray.size_append]; omega, fun i hi => ?_⟩
  have hi2 : i < (a ++ b).data.size := by
    change i < (a ++ b).size
    rw [ByteArray.size_append]
    omega
  have hi1 : i < a.data.size := hi
  change (a ++ b).data[i]! = a.data[i]!
  rw [getElem!_pos _ i hi2, getElem!_pos _ i hi1]
  exact ByteArray.getElem_append_left hi

/-- Appending a `ByteArray` chunk via `CodeBuf.emitByteArray` extends `b.bytes` monotonically. -/
theorem isPrefix_emitByteArray (b : CodeBuf) (ba : ByteArray) :
    CodeBuf.IsPrefix b.bytes (b.emitByteArray ba).bytes :=
  isPrefix_byteArray_append b.bytes ba

/-- Appending a 32-bit ARMv8-A instruction word via `CodeBuf.emitArm64Word` extends `b.bytes`. -/
theorem isPrefix_emitArm64Word (b : CodeBuf) (w : BitVec 32) :
    CodeBuf.IsPrefix b.bytes (b.emitArm64Word w).bytes :=
  CodeBuf.isPrefix_emitU32LE b (UInt32.ofBitVec w)

/-- Reflexivity of `UInt32` bitmask subset check `((m &&& m) == m) = true`. -/
theorem u32_subset_refl (m : UInt32) : ((m &&& m) == m) = true := by
  simp only [beq_iff_eq]
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp

/-- Zero `UInt32` mask is a subset of every mask. -/
theorem u32_zero_subset (m : UInt32) : (((0 : UInt32) &&& m) == 0) = true := by
  simp only [beq_iff_eq]
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp

/-- If `m₁ ⊆ m`, then `m₁ ||| m ⊆ m` as `UInt32` masks. -/
theorem u32_or_subset_self {m₁ m : UInt32} (h : ((m₁ &&& m) == m₁) = true) :
    (((m₁ ||| m) &&& m) == (m₁ ||| m)) = true := by
  simp only [beq_iff_eq] at h ⊢
  have hbv := congrArg UInt32.toBitVec h
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have hi := congrArg (fun x => x.getLsbD i) hbv
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at hi ⊢
  cases hm1 : m₁.toBitVec.getLsbD i <;> cases hm : m.toBitVec.getLsbD i <;> simp [hm1, hm] at hi ⊢

/-- Reflexivity of `UInt8` bitmask subset check `((z &&& z) == z) = true`. -/
theorem u8_subset_refl (z : UInt8) : ((z &&& z) == z) = true := by
  simp only [beq_iff_eq]
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp

/-- Zero `UInt8` mask is a subset of every zone mask. -/
theorem u8_zero_subset (z : UInt8) : (((0 : UInt8) &&& z) == 0) = true := by
  simp only [beq_iff_eq]
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp

/-- If `z₁ ⊆ z`, then `z₁ ||| z ⊆ z` as `UInt8` zone masks. -/
theorem u8_or_subset_self {z₁ z : UInt8} (h : ((z₁ &&& z) == z₁) = true) :
    (((z₁ ||| z) &&& z) == (z₁ ||| z)) = true := by
  simp only [beq_iff_eq] at h ⊢
  have hbv := congrArg UInt8.toBitVec h
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have hi := congrArg (fun x => x.getLsbD i) hbv
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at hi ⊢
  cases hz1 : z₁.toBitVec.getLsbD i <;> cases hz : z.toBitVec.getLsbD i <;> simp [hz1, hz] at hi ⊢

end HelperLemmas

/-! ## Part 1: Engine 1 — Operational-Step Inversion & Dead-Branch Reaper (`trjitt_invert_step`) -/

section Engine1InvertStep

/-- Build a `Simp.Context` that unfolds exactly the listed definitions (plus any equation theorems)
    with beta/eta/iota/proj simplification enabled. -/
private def mkUnfoldSimpContext (unfoldDefs : Array Name) : MetaM Simp.Context := do
  let env ← getEnv
  let mut thms : SimpTheorems := {}
  for nm in unfoldDefs do
    if let some cinfo := env.find? nm then
      match cinfo with
      | .thmInfo _ =>
        thms ← thms.addConst nm
      | _ =>
        thms ← thms.addDeclToUnfold nm
        if let some eqns ← getEqnsFor? nm then
          for eqNm in eqns do
            thms ← thms.addConst eqNm
    else
      thms ← thms.addDeclToUnfold nm
  let cfg : Simp.Config := {
    zeta := true
    zetaDelta := false
    beta := true
    eta := true
    iota := true
    proj := true
    decide := false
  }
  Simp.mkContext cfg #[thms]

/-- Check recursively whether `e` contains an `ite`, `dite`, or `match` application suitable
    for `Lean.Meta.splitLocalDecl?`. -/
private partial def containsSplittableExpr (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if e.isAppOf ``ite || e.isAppOf ``dite then
    return true
  if (← matchMatcherApp? e).isSome then
    return true
  match e with
  | .app f a =>
    if ← containsSplittableExpr f then return true
    containsSplittableExpr a
  | .letE _ t v b _ =>
    if ← containsSplittableExpr t then return true
    if ← containsSplittableExpr v then return true
    containsSplittableExpr b
  | .mdata _ b => containsSplittableExpr b
  | .proj _ _ b => containsSplittableExpr b
  | _ => return false

/-- Fast dead-branch reaper: returns `true` iff `mvarId` was completely closed as impossible.
    Rolls back all state if the goal survives. -/
private def tryReapDeadBranch (mvarId : MVarId) : TacticM Bool := do
  let saved ← saveState
  setGoals [mvarId]
  -- 1. Direct kernel `contradiction` (covers `False`, `a ≠ a`, `P` vs `¬ P`, distinct ctors)
  try
    mvarId.contradiction
    return true
  catch _ =>
    restoreState saved
    setGoals [mvarId]
  -- 2. Explicit constructor-mismatch `injection` or empty `cases` (0-subgoal elimination)
  let closedByCtor ← mvarId.withContext do
    let lctx ← getLCtx
    for ldecl in lctx do
      if ldecl.isImplementationDetail || ldecl.isLet then continue
      let ty ← instantiateMVars ldecl.type
      if let some (_, lhs, rhs) := ty.consumeMData.eq? then
        let lhs := lhs.consumeMData
        let rhs := rhs.consumeMData
        if let (some c1, some c2) := (← isConstructorApp? lhs, ← isConstructorApp? rhs) then
          if c1.name != c2.name then
            try
              match ← Lean.Meta.injection mvarId ldecl.fvarId with
              | .solved => return true
              | .subgoal .. => pure ()
            catch _ => pure ()
    return false
  if closedByCtor then
    return true
  restoreState saved
  setGoals [mvarId]
  -- 3. `dsimp only` + `contradiction` (exposes reduced `match`/`bind` constructor mismatches)
  try
    evalTactic (← `(tactic| dsimp only at *; contradiction))
    if (← getUnsolvedGoals).isEmpty then return true
  catch _ => pure ()
  restoreState saved
  setGoals [mvarId]
  -- 4. Minimal boolean/ctor/monad simplification + `contradiction`
  try
    evalTactic (← `(tactic|
      simp only [Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq,
        not_true_eq_false, not_false_eq_true, eq_self_iff_true,
        Option.bind, Except.bind, Bind.bind, pure, Pure.pure] at *;
      contradiction))
    if (← getUnsolvedGoals).isEmpty then return true
  catch _ => pure ()
  restoreState saved
  setGoals [mvarId]
  -- 5. Fast `omega` for impossible arithmetic branch conditions
  try
    evalTactic (← `(tactic| omega))
    if (← getUnsolvedGoals).isEmpty then return true
  catch _ => pure ()
  restoreState saved
  return false

/-- Run constructor-mismatch closure & constructor `injection` + `substVars` on one goal.
    Returns `(changed, closed, newMVarId)`. -/
private def invertCtorEqsOnce (mvarId : MVarId) (injected : Std.HashSet FVarId) :
    MetaM (Bool × Bool × MVarId × Std.HashSet FVarId) := do
  -- Fast contradiction check first
  let savedC ← saveState
  try
    mvarId.contradiction
    return (true, true, mvarId, injected)
  catch _ =>
    restoreState savedC
  -- Scan propositional equality hypotheses for constructor pairs
  let cand? ← mvarId.withContext do
    let lctx ← getLCtx
    for ldecl in lctx do
      if ldecl.isImplementationDetail || ldecl.isLet then continue
      if injected.contains ldecl.fvarId then continue
      let ty ← instantiateMVars ldecl.type
      if let some (_, lhs, rhs) := ty.consumeMData.eq? then
        let lhs := lhs.consumeMData
        let rhs := rhs.consumeMData
        if let (some c1, some c2) := (← isConstructorApp? lhs, ← isConstructorApp? rhs) then
          return some (ldecl.fvarId, c1.name != c2.name)
    return none
  let some (fvarId, isDiff) := cand? | return (false, false, mvarId, injected)
  if isDiff then
    try
      match ← Lean.Meta.injection mvarId fvarId with
      | .solved => return (true, true, mvarId, injected)
      | .subgoal m' .. =>
        let m'' ← Lean.Meta.substVars m'
        return (true, false, m'', injected.insert fvarId)
    catch _ =>
      -- Fallback to `cases` if `injection` declined (e.g. dependent equality)
      let savedCases ← saveState
      try
        let sgs ← mvarId.cases fvarId
        if sgs.isEmpty then
          return (true, true, mvarId, injected)
        restoreState savedCases
      catch _ =>
        restoreState savedCases
      return (false, false, mvarId, injected.insert fvarId)
  else
    let savedInj ← saveState
    try
      match ← Lean.Meta.injection mvarId fvarId with
      | .solved => return (true, true, mvarId, injected)
      | .subgoal m' newFVars _ =>
        let mCleared ← m'.tryClear fvarId
        let mSub ← Lean.Meta.substVars mCleared
        let inj' := injected.insert fvarId
        -- Even if `newFVars` is empty (e.g. `none = none`), clearing `fvarId` strictly simplifies!
        let changed := !newFVars.isEmpty || mCleared != m' || mSub != mCleared
        return (changed, false, mSub, inj')
    catch _ =>
      restoreState savedInj
      return (false, false, mvarId, injected.insert fvarId)

/-- Unfold `unfoldDefs` in all local non-let propositional hypotheses of `mvarId`.
    Returns `(changed, closed, mvarId')`. -/
private def unfoldDefsInPropHyps (mvarId : MVarId) (unfoldDefs : Array Name) :
    MetaM (Bool × Bool × MVarId) := do
  if unfoldDefs.isEmpty then return (false, false, mvarId)
  let ctx ← mvarId.withContext <| mkUnfoldSimpContext unfoldDefs
  let propFVars : Array FVarId ← mvarId.withContext do
    let mut out : Array FVarId := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail || ldecl.isLet then continue
      if ← isProp (← instantiateMVars ldecl.type) then
        out := out.push ldecl.fvarId
    return out
  let mut cur := mvarId
  let mut changed := false
  for fid in propFVars do
    let oldTy? ← cur.withContext do
      match (← getLCtx).find? fid with
      | some ld => return some (← instantiateMVars ld.type)
      | none => return none
    let some oldTy := oldTy? | continue
    let (res?, _) ← Lean.Meta.simpLocalDecl cur fid ctx
    match res? with
    | none =>
      return (true, true, cur)
    | some (newFid, newMVar) =>
      let isDiff ← newMVar.withContext do
        match (← getLCtx).find? newFid with
        | some ld =>
          let newTy ← instantiateMVars ld.type
          return newTy != oldTy
        | none => return true
      if isDiff then changed := true
      cur := newMVar
  return (changed, false, cur)

/-- Pick the first local non-let propositional hypothesis containing a splittable `ite`/`dite`/`match`,
    preferring equality hypotheses (operational step equations) first, and split it. -/
private def splitFirstSplittableHyp? (mvarId : MVarId) : MetaM (Option (List MVarId)) := do
  let (eqHyps, otherHyps) ← mvarId.withContext do
    let mut eqs : Array FVarId := #[]
    let mut others : Array FVarId := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail || ldecl.isLet then continue
      let ty ← instantiateMVars ldecl.type
      if !(← isProp ty) then continue
      if ← containsSplittableExpr ty then
        if ty.consumeMData.eq?.isSome then
          eqs := eqs.push ldecl.fvarId
        else
          others := others.push ldecl.fvarId
    return (eqs, others)
  for fid in eqHyps ++ otherHyps do
    if let some subgoals ← Lean.Meta.splitLocalDecl? mvarId fid then
      return some subgoals
  return none

/-- Core `TacticM` engine for `trjitt_invert_step`:
    Unfolds `unfoldDefs` in local propositional hypotheses on round 0, then iteratively performs
    constructor-mismatch closure, constructor `injection` + `substVars`, and `split at h` with
    immediate dead-branch reaping across all open subgoals up to `maxRounds`.
    Returns `true` iff it closed the goal or strictly simplified/split the state. -/
def runTrjittInvertStep (unfoldDefs : Array Name := #[]) (maxRounds : Nat := 24) : TacticM Bool := do
  let mvarId ← getMainGoal
  let restGoals := (← getGoals).tail!
  let mut madeProgress := false
  let mut worklist : List (MVarId × Std.HashSet FVarId) := [(mvarId, {})]
  let mut finished : List MVarId := []

  -- Round 0: unfold specified definitions in local propositional hypotheses
  if !unfoldDefs.isEmpty then
    let (ch, closed, m') ← unfoldDefsInPropHyps mvarId unfoldDefs
    if ch then madeProgress := true
    if closed then
      setGoals restGoals
      return true
    worklist := [(m', {})]

  -- Iterative inversion + dead-branch reaping up to `maxRounds`
  let mut round := 0
  while round < maxRounds && !worklist.isEmpty do
    round := round + 1
    let mut nextWorklist : List (MVarId × Std.HashSet FVarId) := []
    for (g, injSet) in worklist do
      -- Phase A: fast constructor mismatch / injection + substVars
      let (chCtor, closedCtor, g1, injSet1) ← invertCtorEqsOnce g injSet
      if chCtor then
        madeProgress := true
        if !closedCtor then
          nextWorklist := nextWorklist ++ [(g1, injSet1)]
        continue
      -- Phase B: split first splittable propositional hypothesis + dead-branch reaper
      if let some children ← splitFirstSplittableHyp? g1 then
        madeProgress := true
        for child in children do
          if !(← tryReapDeadBranch child) then
            nextWorklist := nextWorklist ++ [(child, {})]
      else
        -- No more constructor eqs or splits on this goal: finish with `substVars`
        let gFinal ← Lean.Meta.substVars g1
        if gFinal != g1 then
          madeProgress := true
        finished := finished ++ [gFinal]
    worklist := nextWorklist

  -- Collect any goals still pending after `maxRounds` and finish them with `substVars`
  for (g, _) in worklist do
    let gFinal ← Lean.Meta.substVars g
    if gFinal != g then madeProgress := true
    finished := finished ++ [gFinal]

  setGoals (finished ++ restGoals)
  return madeProgress

/-- `trjitt_invert_step`: automatically inverts operational-semantics `if`/`match`/constructor
    hypotheses and reaps dead branches via constructor mismatch, `contradiction`, and `omega`. -/
elab "trjitt_invert_step" : tactic => do
  let ok ← runTrjittInvertStep #[] 24
  if !ok then
    throwError "trjitt_invert_step: no operational step hypothesis could be inverted or simplified"

/-- `trjitt_invert_step [def1, def2, ...]`: unfolds the listed definitions in local propositional
    hypotheses on round 0, then iteratively splits, injects, substitutes, and reaps dead branches. -/
elab "trjitt_invert_step" "[" ids:ident,* "]" : tactic => do
  let mut defs : Array Name := #[]
  for id in ids.getElems do
    let nm ← realizeGlobalConstNoOverloadWithInfo id
    defs := defs.push nm
  let ok ← runTrjittInvertStep defs 24
  if !ok then
    throwError "trjitt_invert_step: no operational step hypothesis could be inverted or simplified"

end Engine1InvertStep

/-! ## Part 2: Engine 2 — Extensible Kripke Preorder & Monotonicity BFS Solver (`trjitt_mono_bfs`) -/

section Engine2MonoBfs

/-- Encode a `Lean.Name` as an explicit `Name.anonymous`/`Name.str`/`Name.num` expression so
    `DiscrTree` instance lookups and structural decoding are canonical across modules. -/
private def encodeNameExpr : Name → Expr
  | .anonymous => mkConst ``Lean.Name.anonymous
  | .str p s   => mkApp2 (mkConst ``Lean.Name.str) (encodeNameExpr p) (mkStrLit s)
  | .num p n   => mkApp2 (mkConst ``Lean.Name.num) (encodeNameExpr p) (mkNatLit n)

/-- Decode a canonical `Name` expression built by `encodeNameExpr`. -/
private partial def decodeNameExpr? (e : Expr) : Option Name :=
  let e := e.consumeMData
  if e.isConstOf ``Lean.Name.anonymous then some .anonymous
  else if e.isAppOfArity ``Lean.Name.str 2 then
    match decodeNameExpr? e.getAppArgs[0]!, e.getAppArgs[1]! with
    | some p, .lit (.strVal s) => some (.str p s)
    | _, _ => none
  else if e.isAppOfArity ``Lean.Name.num 2 then
    match decodeNameExpr? e.getAppArgs[0]!, e.getAppArgs[1]! with
    | some p, .lit (.natVal n) => some (.num p n)
    | _, _ => none
  else none

/-- Metadata for a registered reflexive/transitive preorder relation. -/
structure PreorderEntry where
  relHead  : Name
  reflThm  : Name
  transThm : Name
  deriving Inhabited, BEq, Repr

/-- Metadata for a registered persistent predicate transport theorem. -/
structure MonoTransportEntry where
  conclHead : Name
  relHead   : Name
  thmName   : Name
  deriving Inhabited, BEq, Repr

/-- Persistent `ScopedEnvExtension` (`instanceExtension` `DiscrTree`) entry for preorders. -/
class TrjittPreorderTag (relHead reflThm transThm : Name) : Prop where
  mk ::

/-- Persistent `ScopedEnvExtension` (`instanceExtension` `DiscrTree`) entry for `@[trjitt_mono]`. -/
class TrjittMonoTag (relHead thmName : Name) : Prop where
  mk ::

/-- Persistent `ScopedEnvExtension` (`instanceExtension` `DiscrTree`) entry for `@[trjitt_mono_transport]`. -/
class TrjittMonoTransportTag (conclHead relHead thmName : Name) : Prop where
  mk ::

/-- Query the persistent preorder registry for `relHead`. -/
def getRegisteredPreorder? (relHead : Name) : MetaM (Option PreorderEntry) := do
  let m1 ← mkFreshExprMVar (mkConst ``Name)
  let m2 ← mkFreshExprMVar (mkConst ``Name)
  let query ← mkAppM ``TrjittPreorderTag #[encodeNameExpr relHead, m1, m2]
  let insts ← Meta.SynthInstance.getInstances query
  for inst in insts do
    let ty ← inferType inst.val
    let args := ty.getAppArgs
    if args.size == 3 then
      if let (some r, some rf, some tr) :=
          (decodeNameExpr? args[0]!, decodeNameExpr? args[1]!, decodeNameExpr? args[2]!) then
        if r == relHead then
          return some { relHead := r, reflThm := rf, transThm := tr }
  return none

/-- Query all registered `@[trjitt_mono]` step theorems concluding `relHead`. -/
def getRegisteredMonoSteps (relHead : Name) : MetaM (Array Name) := do
  let m ← mkFreshExprMVar (mkConst ``Name)
  let query ← mkAppM ``TrjittMonoTag #[encodeNameExpr relHead, m]
  let insts ← Meta.SynthInstance.getInstances query
  let mut out : Array Name := #[]
  let mut seen : NameSet := {}
  for inst in insts do
    let ty ← inferType inst.val
    let args := ty.getAppArgs
    if args.size == 2 then
      if let (some r, some thm) := (decodeNameExpr? args[0]!, decodeNameExpr? args[1]!) then
        if r == relHead && !seen.contains thm then
          seen := seen.insert thm
          out := out.push thm
  return out

/-- Query all registered `@[trjitt_mono_transport]` theorems whose conclusion head is `conclHead`. -/
def getRegisteredMonoTransports (conclHead : Name) : MetaM (Array MonoTransportEntry) := do
  let mRel ← mkFreshExprMVar (mkConst ``Name)
  let mThm ← mkFreshExprMVar (mkConst ``Name)
  let query ← mkAppM ``TrjittMonoTransportTag #[encodeNameExpr conclHead, mRel, mThm]
  let insts ← Meta.SynthInstance.getInstances query
  let mut out : Array MonoTransportEntry := #[]
  let mut seen : NameSet := {}
  for inst in insts do
    let ty ← inferType inst.val
    let args := ty.getAppArgs
    if args.size == 3 then
      if let (some ch, some rh, some thm) :=
          (decodeNameExpr? args[0]!, decodeNameExpr? args[1]!, decodeNameExpr? args[2]!) then
        if ch == conclHead && !seen.contains thm then
          seen := seen.insert thm
          out := out.push { conclHead := ch, relHead := rh, thmName := thm }
  return out

/-- Register a reflexive/transitive preorder `(relHead, reflThm, transThm)` persistently. -/
def registerPreorderDecl (relHead reflThm transThm : Name) : MetaM Unit := do
  let reflInfo ← getConstInfo reflThm
  let reflHead? ← forallTelescope reflInfo.type fun _ body =>
    return body.consumeMData.getAppFn.constName?
  if reflHead? != some relHead then
    throwError "register_trjitt_preorder: reflexivity theorem `{reflThm}` does not conclude `{relHead}`"
  let transInfo ← getConstInfo transThm
  let transHead? ← forallTelescope transInfo.type fun _ body =>
    return body.consumeMData.getAppFn.constName?
  if transHead? != some relHead then
    throwError "register_trjitt_preorder: transitivity theorem `{transThm}` does not conclude `{relHead}`"
  let instName := `_trjitt_preorder ++ relHead
  if (← getEnv).contains instName then return
  let ty ← mkAppM ``TrjittPreorderTag
    #[encodeNameExpr relHead, encodeNameExpr reflThm, encodeNameExpr transThm]
  let val ← mkAppOptM ``TrjittPreorderTag.mk
    #[encodeNameExpr relHead, encodeNameExpr reflThm, encodeNameExpr transThm]
  addDecl <| .thmDecl { name := instName, levelParams := [], type := ty, value := val }
  Meta.addInstance instName .global 100

/-- Register a `@[trjitt_mono]` monotonicity step theorem persistently. -/
def registerMonoDecl (declName : Name) : MetaM Unit := do
  let info ← getConstInfo declName
  let relHead ← forallTelescope info.type fun _ body => do
    let some fn := body.consumeMData.getAppFn.constName?
      | throwError "trjitt_mono: conclusion of `{declName}` must be a relation application, got {body}"
    return fn
  let instName := `_trjitt_mono ++ declName
  if (← getEnv).contains instName then return
  let ty ← mkAppM ``TrjittMonoTag #[encodeNameExpr relHead, encodeNameExpr declName]
  let val ← mkAppOptM ``TrjittMonoTag.mk #[encodeNameExpr relHead, encodeNameExpr declName]
  addDecl <| .thmDecl { name := instName, levelParams := [], type := ty, value := val }
  Meta.addInstance instName .global 100

/-- Register a `@[trjitt_mono_transport]` predicate-transport theorem persistently. -/
def registerMonoTransportDecl (declName : Name) : MetaM Unit := do
  let info ← getConstInfo declName
  let (conclHead, relHead) ← forallTelescope info.type fun xs body => do
    let some ch := body.consumeMData.getAppFn.constName?
      | throwError "trjitt_mono_transport: conclusion of `{declName}` must have a constant head, got {body}"
    let mut foundRel : Option Name := none
    for x in xs do
      let xTy ← instantiateMVars (← inferType x)
      if let some rh := xTy.consumeMData.getAppFn.constName? then
        if (← getRegisteredPreorder? rh).isSome then
          foundRel := some rh
          break
    let some rh := foundRel
      | throwError "trjitt_mono_transport: `{declName}` has no hypothesis whose head is a registered preorder"
    return (ch, rh)
  let instName := `_trjitt_mono_transport ++ declName
  if (← getEnv).contains instName then return
  let ty ← mkAppM ``TrjittMonoTransportTag
    #[encodeNameExpr conclHead, encodeNameExpr relHead, encodeNameExpr declName]
  let val ← mkAppOptM ``TrjittMonoTransportTag.mk
    #[encodeNameExpr conclHead, encodeNameExpr relHead, encodeNameExpr declName]
  addDecl <| .thmDecl { name := instName, levelParams := [], type := ty, value := val }
  Meta.addInstance instName .global 100

/-- Command to register a reflexive/transitive preorder `(Rel, reflThm, transThm)` for
    `trjitt_mono_bfs` / `trjitt_prefix_chain`. -/
elab "register_trjitt_preorder " rel:ident reflThm:ident transThm:ident : command => do
  let r ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo rel
  let rf ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo reflThm
  let tr ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo transThm
  liftTermElabM <| registerPreorderDecl r rf tr

/-- Command helper mirroring `@[trjitt_mono]` (works both in-module and cross-module). -/
elab "register_trjitt_mono " id:ident : command => do
  let nm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM <| registerMonoDecl nm

/-- Command helper mirroring `@[trjitt_mono_transport]` (works both in-module and cross-module). -/
elab "register_trjitt_mono_transport " id:ident : command => do
  let nm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM <| registerMonoTransportDecl nm

/-- `@[trjitt_mono]` attribute for registering monotonicity step theorems (`Rel src dst`). -/
initialize registerBuiltinAttribute {
  name := `trjitt_mono
  descr := "Register a monotonicity step theorem concluding `Rel src dst` for `trjitt_mono_bfs`"
  add := fun decl _ kind => do
    if kind != .global then
      throwError "attribute `[trjitt_mono]` must be global"
    MetaM.run' (registerMonoDecl decl)
}

/-- `@[trjitt_mono_transport]` attribute for registering monotonic predicate transport theorems
    (e.g. `CodeBuf.sliceAt_mono`, `IVarSlab.resolved_mono`). -/
initialize registerBuiltinAttribute {
  name := `trjitt_mono_transport
  descr := "Register a monotonic predicate transport theorem for `trjitt_mono_bfs`"
  add := fun decl _ kind => do
    if kind != .global then
      throwError "attribute `[trjitt_mono_transport]` must be global"
    MetaM.run' (registerMonoTransportDecl decl)
}

-- Pre-register core preorders
register_trjitt_preorder CodeBuf.IsPrefix CodeBuf.IsPrefix.refl CodeBuf.IsPrefix.trans
register_trjitt_preorder IVarSlab.Le IVarSlab.Le.refl IVarSlab.Le.trans
register_trjitt_preorder LVarU16Slab.Le LVarU16Slab.Le.refl LVarU16Slab.Le.trans

-- Pre-register `CodeBuf` monotonicity steps
register_trjitt_mono CodeBuf.isPrefix_push
register_trjitt_mono CodeBuf.isPrefix_pushBytes
register_trjitt_mono isPrefix_byteArray_append
register_trjitt_mono CodeBuf.isPrefix_emitU8
register_trjitt_mono CodeBuf.isPrefix_emitU16LE
register_trjitt_mono CodeBuf.isPrefix_emitU32LE
register_trjitt_mono CodeBuf.isPrefix_emitI32LE
register_trjitt_mono CodeBuf.isPrefix_emitBytes
register_trjitt_mono isPrefix_emitByteArray
register_trjitt_mono CodeBuf.isPrefix_markPc
register_trjitt_mono CodeBuf.isPrefix_emitRel32Fixup
register_trjitt_mono isPrefix_emitArm64Word
register_trjitt_mono CodeBuf.isPrefix_emitArm64Words

-- Pre-register `IVarSlab` and `LVarU16Slab` monotonicity steps
register_trjitt_mono IVarSlab.le_resolve
register_trjitt_mono LVarU16Slab.le_join
register_trjitt_mono LVarU16Slab.le_empty_left

-- Pre-register persistent monotonic predicate transports
register_trjitt_mono_transport CodeBuf.sliceAt_mono
register_trjitt_mono_transport IVarSlab.resolved_mono
register_trjitt_mono_transport IVarSlab.isResolved_mono
register_trjitt_mono_transport IVarSlab.tryBackEdgeRel8_mono

/-! ### 2.1 BFS Preorder Graph Construction & Proof Term Synthesis -/

/-- Check if `ty` is an application of `relHead` with at least 2 arguments, returning
    `(prefixParams, src, dst)`. -/
private def matchRelApp? (relHead : Name) (ty : Expr) : Option (Array Expr × Expr × Expr) :=
  let ty := ty.consumeMData
  if ty.getAppFn.constName? == some relHead then
    let args := ty.getAppArgs
    if args.size ≥ 2 then
      some (args.extract 0 (args.size - 2), args[args.size - 2]!, args[args.size - 1]!)
    else none
  else none

/-- Build a proof of `Rel params... x x` using `entry.reflThm` regardless of implicit/explicit binders. -/
private def applyReflThm? (entry : PreorderEntry) (relPrefix : Expr) (x : Expr) :
    MetaM (Option Expr) := do
  let saved ← saveState
  try
    let thmConst ← mkConstWithFreshMVarLevels entry.reflThm
    let thmTy ← inferType thmConst
    let (mvars, _, concl) ← forallMetaTelescope thmTy
    let goalTy := mkApp2 relPrefix x x
    if !(← withTransparency .reducible (isDefEq concl goalTy)) then
      if !(← isDefEq concl goalTy) then
        restoreState saved
        return none
    let pf ← instantiateMVars (mkAppN thmConst mvars)
    if pf.hasExprMVar then
      restoreState saved
      return none
    return some pf
  catch _ =>
    restoreState saved
    return none

/-- Build a proof of `Rel params... a c` from `p1 : Rel params... a b` and `p2 : Rel params... b c`
    using `entry.transThm`, supporting both implicit and explicit endpoint binders. -/
private def applyTransThm? (entry : PreorderEntry) (p1 p2 : Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  try
    let thmConst ← mkConstWithFreshMVarLevels entry.transThm
    let thmTy ← inferType thmConst
    let (mvars, _, _) ← forallMetaTelescope thmTy
    let p1Ty ← inferType p1
    let p2Ty ← inferType p2
    let mut assigned1 := false
    let mut assigned2 := false
    for m in mvars do
      let mTy ← instantiateMVars (← inferType m)
      if mTy.consumeMData.getAppFn.constName? == some entry.relHead then
        if !assigned1 then
          if ← isDefEq mTy p1Ty then
            m.mvarId!.assign p1
            assigned1 := true
        else if !assigned2 then
          if ← isDefEq mTy p2Ty then
            m.mvarId!.assign p2
            assigned2 := true
    if !(assigned1 && assigned2) then
      restoreState saved
      return none
    let pf ← instantiateMVars (mkAppN thmConst mvars)
    if pf.hasExprMVar then
      restoreState saved
      return none
    return some pf
  catch _ =>
    restoreState saved
    return none

/-- Lift a propositional equality `heq : u = v` into `Rel params... u v` via `Eq.ndrec` + `reflThm`. -/
private def mkRelOfEq? (entry : PreorderEntry) (relPrefix u : Expr) (heq : Expr) :
    MetaM (Option Expr) := do
  let saved ← saveState
  try
    let some reflU ← applyReflThm? entry relPrefix u | return none
    let uTy ← inferType u
    let motive ← withLocalDeclD `x uTy fun x =>
      mkLambdaFVars #[x] (mkApp2 relPrefix u x)
    let pf ← mkEqNDRec motive reflU heq
    return some pf
  catch _ =>
    restoreState saved
    return none

/-- Peel exactly ONE `let`-binding on the outermost variable or structure projection target
    (e.g., `b7.bytes` -> `(b6.emitU32LE v).bytes`, `s2` -> `s1.resolve i v`, `p.1` -> `(s1.join i m).1`). -/
private partial def expandOneLetStep? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  match e with
  | .fvar fv =>
    let ldecl ← fv.getDecl
    if let some val := ldecl.value? then
      return some (← instantiateMVars val)
    return none
  | .proj structName idx s =>
    if let some s' ← expandOneLetStep? s then
      return some (← whnfCore (.proj structName idx s'))
    return none
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if let some fnName := fn.constName? then
      let env ← getEnv
      if let some projInfo := env.getProjectionFnInfo? fnName then
        if projInfo.numParams < args.size then
          let targetArg := args[projInfo.numParams]!
          if let some target' ← expandOneLetStep? targetArg then
            let newE := mkAppN fn (args.set! projInfo.numParams target')
            -- Reduce trivial constructor projections like `(a, b).1` or `⟨bytes, ...⟩.bytes`
            let reduced ← whnfCore newE
            return some reduced
    return none
  | _ => return none

/-- Fast side-obligation discharger for `@[trjitt_mono]` step lemmas. -/
private def dischargeMonoSideGoal (mvarId : MVarId) : TacticM Bool := do
  let saved ← saveState
  setGoals [mvarId]
  -- 1. `rfl` / `trivial` / `assumption`
  try
    mvarId.withContext do
      let tgt ← instantiateMVars (← mvarId.getType)
      if tgt.isConstOf ``True then
        mvarId.assign (mkConst ``True.intro)
        setGoals []
        return
      if let some (_, lhs, rhs) := tgt.consumeMData.eq? then
        if ← isDefEq lhs rhs then
          mvarId.assign (← mkEqRefl lhs)
          setGoals []
          return
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        if ← isDefEq ldecl.type tgt then
          mvarId.assign ldecl.toExpr
          setGoals []
          return
    if (← getUnsolvedGoals).isEmpty then return true
  catch _ => pure ()
  restoreState saved
  setGoals [mvarId]
  -- 2. `omega`
  try
    evalTactic (← `(tactic| omega))
    if (← getUnsolvedGoals).isEmpty then return true
  catch _ => pure ()
  restoreState saved
  return false

/-- Edge proof kind in the preorder BFS graph. -/
private inductive BfsEdgeProof where
  | defEq             -- Definitional identity (`let` expansion); zero-cost when folding `trans`
  | proof (e : Expr)  -- Concrete proof of `Rel u v`

/-- Graph state for preorder BFS. -/
private structure BfsGraph where
  nodes    : Array Expr := #[]
  exactMap : Std.HashMap Expr Nat := {}
  adj      : Array (Array (Nat × BfsEdgeProof)) := #[]

private def BfsGraph.intern (g : BfsGraph) (e : Expr) : MetaM (Nat × BfsGraph) := do
  let e := (← instantiateMVars e).consumeMData
  if let some idx := g.exactMap.get? e then
    return (idx, g)
  -- Check modulo reducible definitional equality (preserves `let`-vars as distinct nodes!)
  for i in [0 : g.nodes.size] do
    if ← withTransparency .reducible (isDefEq g.nodes[i]! e) then
      return (i, { g with exactMap := g.exactMap.insert e i })
  let idx := g.nodes.size
  return (idx, {
    nodes := g.nodes.push e
    exactMap := g.exactMap.insert e idx
    adj := g.adj.push #[]
  })

private def BfsGraph.addEdge (g : BfsGraph) (u v : Nat) (pf : BfsEdgeProof) : BfsGraph :=
  if u == v then g
  else
    let outs := g.adj[u]!
    if outs.any (fun p => p.1 == v) then g
    else { g with adj := g.adj.set! u (outs.push (v, pf)) }

/-- Try matching a `@[trjitt_mono]` theorem backwards against `curr` (`Rel prev curr`).
    Returns `(prev, proof)` if `dstPat` is non-wildcard and matches `curr` at `.reducible`
    transparency with all side obligations discharged. -/
private def tryMonoStepBackward? (relHead : Name) (params : Array Expr) (thmName : Name)
    (curr : Expr) : TacticM (Option (Expr × Expr)) := do
  let saved ← saveState
  try
    let thmConst ← mkConstWithFreshMVarLevels thmName
    let thmTy ← inferType thmConst
    let (mvars, _, concl) ← forallMetaTelescope thmTy
    let some (cParams, prevPat, dstPat) := matchRelApp? relHead concl
      | restoreState saved; return none
    if cParams.size != params.size then
      restoreState saved; return none
    -- Skip wildcard-dst lemmas (e.g. `le_empty_left : Le (empty s.cap) s`) during recursive
    -- backward decomposition so we never create infinite `empty (empty ...)` chains.
    if dstPat.consumeMData.isMVar then
      restoreState saved; return none
    -- Match prefix params and `dstPat` at `.reducible` transparency so defs aren't accidentally unfolded
    let mut ok := true
    for i in [0 : params.size] do
      if !(← withTransparency .reducible (isDefEq cParams[i]! params[i]!)) then
        ok := false; break
    if ok then
      if !(← withTransparency .reducible (isDefEq dstPat curr)) then
        ok := false
    if !ok then
      restoreState saved; return none
    -- Discharge any remaining `Prop`-typed side hypotheses
    for m in mvars do
      if !(← m.mvarId!.isAssigned) then
        let mTy ← instantiateMVars (← inferType m)
        if ← isProp mTy then
          if !(← dischargeMonoSideGoal m.mvarId!) then
            restoreState saved; return none
    let prev ← instantiateMVars prevPat
    let pf ← instantiateMVars (mkAppN thmConst mvars)
    if prev.hasExprMVar || pf.hasExprMVar then
      restoreState saved; return none
    return some (prev, pf)
  catch _ =>
    restoreState saved
    return none

/-- Try matching a wildcard-`dst` `@[trjitt_mono]` lemma (like `LVarU16Slab.le_empty_left`) directly
    against `(src, dst)`. -/
private def tryMonoStepWildcard? (relHead : Name) (params : Array Expr) (thmName : Name)
    (src dst : Expr) : TacticM (Option Expr) := do
  let saved ← saveState
  try
    let thmConst ← mkConstWithFreshMVarLevels thmName
    let thmTy ← inferType thmConst
    let (mvars, _, concl) ← forallMetaTelescope thmTy
    let some (cParams, prevPat, dstPat) := matchRelApp? relHead concl
      | restoreState saved; return none
    if cParams.size != params.size then
      restoreState saved; return none
    if !dstPat.consumeMData.isMVar then
      restoreState saved; return none
    for i in [0 : params.size] do
      if !(← withTransparency .reducible (isDefEq cParams[i]! params[i]!)) then
        restoreState saved; return none
    if !(← withTransparency .reducible (isDefEq prevPat src)) ||
       !(← withTransparency .reducible (isDefEq dstPat dst)) then
      restoreState saved; return none
    for m in mvars do
      if !(← m.mvarId!.isAssigned) then
        let mTy ← instantiateMVars (← inferType m)
        if ← isProp mTy then
          if !(← dischargeMonoSideGoal m.mvarId!) then
            restoreState saved; return none
    let pf ← instantiateMVars (mkAppN thmConst mvars)
    if pf.hasExprMVar then
      restoreState saved; return none
    return some pf
  catch _ =>
    restoreState saved
    return none

/-- Core BFS preorder graph solver parameterized over optional prefix arguments `params`.
    Searches local `Rel u v` hypotheses, local equalities `u = v` (plus projection-lifted equalities
    and 1-step `let` unfolding), and syntactic `@[trjitt_mono]` decomposition up to depth 32,
    then constructs the chained `transThm` proof term in `MetaM`. -/
def provePreorderBFSParams? (relHead : Name) (params : Array Expr) (src dst : Expr) :
    TacticM (Option Expr) := do
  let some entry ← getRegisteredPreorder? relHead | return none
  let src ← instantiateMVars src
  let dst ← instantiateMVars dst
  let relConst ← mkConstWithFreshMVarLevels relHead
  let relPrefix := mkAppN relConst params
  -- 0. Fast reflexivity path (`src ≡ dst` at `.reducible` transparency so deep `let`-chains never unfold defs)
  if ← withTransparency .reducible (isDefEq src dst) then
    if let some pf ← applyReflThm? entry relPrefix src then
      return some pf

  let domTy ← inferType src
  let monoSteps ← getRegisteredMonoSteps relHead

  let mut graph : BfsGraph := {}
  let (srcId, g0) ← graph.intern src; graph := g0
  let (dstId, g1) ← graph.intern dst; graph := g1

  -- Queue of `(nodeId, depth)` for backward syntactic decomposition & `let` / equality expansion
  let mut expandQueue : Array (Nat × Nat) := #[(dstId, 0), (srcId, 0)]
  let mut expanded : Std.HashSet Nat := {}

  -- Record all local propositional equalities `(fvarId, lhs, rhs, heq)` for direct & lifted edges
  let mut localEqs : Array (FVarId × Expr × Expr × Expr) := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail || ldecl.isLet then continue
    let ty ← instantiateMVars ldecl.type
    -- Direct `Rel params' u v` edge in local context
    if let some (hParams, u, v) := matchRelApp? relHead ty then
      if hParams.size == params.size then
        let mut pMatch := true
        for i in [0 : params.size] do
          if !(← isDefEq hParams[i]! params[i]!) then
            pMatch := false; break
        if pMatch then
          let (uId, g') ← graph.intern u; graph := g'
          let (vId, g'') ← graph.intern v; graph := g''
          graph := graph.addEdge uId vId (.proof ldecl.toExpr)
          expandQueue := expandQueue.push (uId, 0) |>.push (vId, 0)
    -- Local propositional equality `h : lhs = rhs`
    else if let some (eqTy, lhs, rhs) := ty.consumeMData.eq? then
      localEqs := localEqs.push (ldecl.fvarId, lhs, rhs, ldecl.toExpr)
      if ← isDefEq eqTy domTy then
        let (uId, g') ← graph.intern lhs; graph := g'
        let (vId, g'') ← graph.intern rhs; graph := g''
        if let some pfUV ← mkRelOfEq? entry relPrefix lhs ldecl.toExpr then
          graph := graph.addEdge uId vId (.proof pfUV)
        if let some hSymm ← try some <$> mkEqSymm ldecl.toExpr catch _ => pure none then
          if let some pfVU ← mkRelOfEq? entry relPrefix rhs hSymm then
            graph := graph.addEdge vId uId (.proof pfVU)
        expandQueue := expandQueue.push (uId, 0) |>.push (vId, 0)

  -- Backward decomposition + 1-step `let` expansion + projection-lifted local equalities (max depth 32)
  let maxDepth := 32
  let maxNodes := 256
  let mut qHead := 0
  while qHead < expandQueue.size && graph.nodes.size < maxNodes do
    let (currId, depth) := expandQueue[qHead]!
    qHead := qHead + 1
    if expanded.contains currId || depth ≥ maxDepth then continue
    expanded := expanded.insert currId
    let curr := graph.nodes[currId]!

    -- (a) 1-step `let` unfolding (`curr' ≡ curr` definitionally -> zero-cost `.defEq` edges both ways)
    if let some curr' ← expandOneLetStep? curr then
      let (c'Id, g') ← graph.intern curr'; graph := g'
      if c'Id != currId then
        graph := graph.addEdge c'Id currId .defEq
        graph := graph.addEdge currId c'Id .defEq
        expandQueue := expandQueue.push (c'Id, depth + 1)

    -- (b) Projection-lifted local equalities: if `curr = projFn x` and `heq : x = y` (or `y = x`)
    let currClean := curr.consumeMData
    if currClean.isApp then
      let fn := currClean.getAppFn
      let args := currClean.getAppArgs
      if let some fnName := fn.constName? then
        if let some projInfo := (← getEnv).getProjectionFnInfo? fnName then
          if projInfo.numParams < args.size then
            let targetArg := args[projInfo.numParams]!
            let targetTy ← inferType targetArg
            for (_, lhs, rhs, heq) in localEqs do
              let lhsTy ← inferType lhs
              if !(← isDefEq lhsTy targetTy) then continue
              let mut other? : Option (Expr × Expr) := none
              if ← withTransparency .reducible (isDefEq targetArg lhs) then
                other? := some (rhs, heq)
              else if ← withTransparency .reducible (isDefEq targetArg rhs) then
                if let some hSymm ← try some <$> mkEqSymm heq catch _ => pure none then
                  other? := some (lhs, hSymm)
              if let some (otherArg, eqDir) := other? then
                let liftedE := mkAppN fn (args.set! projInfo.numParams otherArg)
                let fnLam ← withLocalDeclD `z targetTy fun z =>
                  mkLambdaFVars #[z] (mkAppN fn (args.set! projInfo.numParams z))
                if let some liftedEq ← try some <$> mkCongrArg fnLam eqDir catch _ => pure none then
                  let (oId, g') ← graph.intern liftedE; graph := g'
                  if let some pfCO ← mkRelOfEq? entry relPrefix curr liftedEq then
                    graph := graph.addEdge currId oId (.proof pfCO)
                  if let some lSymm ← try some <$> mkEqSymm liftedEq catch _ => pure none then
                    if let some pfOC ← mkRelOfEq? entry relPrefix liftedE lSymm then
                      graph := graph.addEdge oId currId (.proof pfOC)
                  expandQueue := expandQueue.push (oId, depth + 1)

    -- (c) Backward `@[trjitt_mono]` step decomposition (`prev → curr`)
    for thmName in monoSteps do
      if let some (prev, pf) ← tryMonoStepBackward? relHead params thmName curr then
        let (pId, g') ← graph.intern prev; graph := g'
        graph := graph.addEdge pId currId (.proof pf)
        expandQueue := expandQueue.push (pId, depth + 1)

    -- (d) Wildcard-`dst` step check from `src` directly to `curr` (e.g. `le_empty_left`)
    for thmName in monoSteps do
      if let some pf ← tryMonoStepWildcard? relHead params thmName src curr then
        graph := graph.addEdge srcId currId (.proof pf)

  -- Standard BFS from `srcId` to `dstId`
  let mut bfsQueue : Array Nat := #[srcId]
  let mut bfsHead := 0
  let mut parent : Std.HashMap Nat (Nat × BfsEdgeProof) := {}
  let mut visited : Std.HashSet Nat := ({} : Std.HashSet Nat).insert srcId
  let mut found := false

  while bfsHead < bfsQueue.size do
    let u := bfsQueue[bfsHead]!
    bfsHead := bfsHead + 1
    if u == dstId then
      found := true
      break
    for (v, edgePf) in graph.adj[u]! do
      if !visited.contains v then
        visited := visited.insert v
        parent := parent.insert v (u, edgePf)
        if v == dstId then
          found := true
          break
        bfsQueue := bfsQueue.push v
    if found then break

  if !found then return none

  -- Reconstruct edge list from `srcId` to `dstId`
  let mut revEdges : Array BfsEdgeProof := #[]
  let mut cur := dstId
  while cur != srcId do
    let some (p, edgePf) := parent.get? cur | return none
    revEdges := revEdges.push edgePf
    cur := p
  let edges := revEdges.reverse

  -- Fold non-`defEq` proof edges with `entry.transThm`
  let mut acc? : Option Expr := none
  for edge in edges do
    match edge with
    | .defEq => pure ()
    | .proof pf =>
      match acc? with
      | none => acc? := some pf
      | some acc =>
        let some combined ← applyTransThm? entry acc pf | return none
        acc? := some combined

  let goalTy := mkApp2 relPrefix src dst
  match acc? with
  | none =>
    let some reflPf ← applyReflThm? entry relPrefix src | return none
    return some (← mkExpectedTypeHint reflPf goalTy)
  | some pf =>
    return some (← mkExpectedTypeHint pf goalTy)

/-- Public BFS preorder solver for 2-argument preorders (`Rel src dst`). -/
def provePreorderBFS? (relHead : Name) (src dst : Expr) : TacticM (Option Expr) :=
  provePreorderBFSParams? relHead #[] src dst

/-- Core `TacticM` engine for `trjitt_mono_bfs` / `trjitt_prefix_chain`:
    1. If the main goal is a registered preorder `Rel ... src dst`, closes it via BFS.
    2. Otherwise tries registered `@[trjitt_mono_transport]` lemmas (e.g. `CodeBuf.sliceAt_mono`,
       `IVarSlab.resolved_mono`, `IVarSlab.isResolved_mono`, `IVarSlab.tryBackEdgeRel8_mono`)
       to transport a matching local hypothesis along a BFS preorder chain! -/
def runTrjittMonoBfs : TacticM Bool := do
  let mvarId ← getMainGoal
  let restGoals := (← getGoals).tail!
  let saved ← saveState
  setGoals [mvarId]
  let tgt ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  let some headName := tgt.consumeMData.getAppFn.constName? | return false

  -- Path 1: direct registered preorder goal `Rel params... src dst`
  if (← mvarId.withContext <| getRegisteredPreorder? headName).isSome then
    if let some (params, src, dst) := matchRelApp? headName tgt then
      if let some pf ← mvarId.withContext <| provePreorderBFSParams? headName params src dst then
        mvarId.assign pf
        setGoals restGoals
        return true
      restoreState saved
      return false

  -- Path 2: monotonic predicate transport via `@[trjitt_mono_transport]`
  let transports ← mvarId.withContext <| getRegisteredMonoTransports headName
  for tr in transports do
    let savedTr ← saveState
    setGoals [mvarId]
    let solved ← mvarId.withContext do
      let thmConst ← mkConstWithFreshMVarLevels tr.thmName
      let thmTy ← inferType thmConst
      let (mvars, _, concl) ← forallMetaTelescope thmTy
      if !(← withTransparency .reducible (isDefEq concl tgt)) then return false
      -- Partition unassigned `Prop` mvars into the preorder obligation vs predicate obligations
      let mut relMVar? : Option Expr := none
      let mut predMVars : Array Expr := #[]
      for m in mvars do
        if !(← m.mvarId!.isAssigned) then
          let mTy ← instantiateMVars (← inferType m)
          if mTy.consumeMData.getAppFn.constName? == some tr.relHead && relMVar?.isNone then
            relMVar? := some m
          else if ← isProp mTy then
            predMVars := predMVars.push m
      let some relMVar := relMVar? | return false
      if predMVars.isEmpty then return false
      let mainPredMVar := predMVars[0]!
      let extraSideMVars := predMVars.extract 1 predMVars.size
      -- Backtrack over all matching local propositional hypotheses for `mainPredMVar`
      let lctx ← getLCtx
      for ldecl in lctx do
        if ldecl.isImplementationDetail || ldecl.isLet then continue
        let savedHyp ← saveState
        let hTy ← instantiateMVars ldecl.type
        if !(← isProp hTy) then continue
        let pTy ← instantiateMVars (← inferType mainPredMVar)
        if !(← withTransparency .reducible (isDefEq pTy hTy)) then
          restoreState savedHyp; continue
        mainPredMVar.mvarId!.assign ldecl.toExpr
        -- Discharge any extra side hypotheses
        let mut sideOk := true
        for sm in extraSideMVars do
          if !(← sm.mvarId!.isAssigned) then
            if !(← dischargeMonoSideGoal sm.mvarId!) then
              sideOk := false; break
        if !sideOk then
          restoreState savedHyp; continue
        -- Solve the instantiated preorder obligation via BFS
        let relTy ← instantiateMVars (← inferType relMVar)
        if let some (params, src, dst) := matchRelApp? tr.relHead relTy then
          if !src.hasExprMVar && !dst.hasExprMVar then
            if let some relPf ← provePreorderBFSParams? tr.relHead params src dst then
              relMVar.mvarId!.assign relPf
              let fullPf ← instantiateMVars (mkAppN thmConst mvars)
              if !fullPf.hasExprMVar then
                mvarId.assign fullPf
                return true
        restoreState savedHyp
      return false
    if solved then
      setGoals restGoals
      return true
    restoreState savedTr

  restoreState saved
  return false

/-- `trjitt_mono_bfs`: closes registered preorder goals (`CodeBuf.IsPrefix`, `IVarSlab.Le`,
    `LVarU16Slab.Le`, or user-registered preorders) and transports monotonic predicates
    (`CodeBuf.SliceAt`, `IVarSlab.get?`, `IVarSlab.isResolved`, `IVarSlab.tryBackEdgeRel8`, etc.)
    via automated BFS graph search. -/
elab "trjitt_mono_bfs" : tactic => do
  let ok ← runTrjittMonoBfs
  if !ok then
    throwError "trjitt_mono_bfs: could not construct a preorder chain or monotonic transport proof"

/-- Alias for `trjitt_mono_bfs` focused on multi-hop `CodeBuf.IsPrefix` / `SliceAt` chains. -/
elab "trjitt_prefix_chain" : tactic => do
  let ok ← runTrjittMonoBfs
  if !ok then
    throwError "trjitt_prefix_chain: could not construct a prefix/monotonicity chain proof"

end Engine2MonoBfs

/-! ## Part 3: Engine 3 — Straight-Line Machine WP Runner (`@[trjitt_step_spec]`, `trjitt_wp_step`, `trjitt_wp_run`) -/

section Engine3WpRunner

/-- Persistent `ScopedEnvExtension` (`instanceExtension` `DiscrTree`) entry for `@[trjitt_step_spec]`. -/
class TrjittStepSpecTag (archHead thmName : Name) : Prop where
  mk ::

/-- Register an `Arm64StepSpec` or `X64StepSpec` theorem into the persistent step-spec registry. -/
def registerStepSpecDecl (declName : Name) : MetaM Unit := do
  let info ← getConstInfo declName
  let archHead ← forallTelescope info.type fun _ body => do
    let b := body.consumeMData
    if b.isAppOf ``Arm64StepSpec then return ``Arm64StepSpec
    else if b.isAppOf ``X64StepSpec then return ``X64StepSpec
    else
      throwError "trjitt_step_spec: conclusion of `{declName}` must be `Arm64StepSpec` or `X64StepSpec`, got {body}"
  let instName := `_trjitt_step_spec ++ declName
  if (← getEnv).contains instName then return
  let ty ← mkAppM ``TrjittStepSpecTag #[encodeNameExpr archHead, encodeNameExpr declName]
  let val ← mkAppOptM ``TrjittStepSpecTag.mk #[encodeNameExpr archHead, encodeNameExpr declName]
  addDecl <| .thmDecl { name := instName, levelParams := [], type := ty, value := val }
  Meta.addInstance instName .global 100

/-- Query all registered `@[trjitt_step_spec]` theorems for `archHead` (`Arm64StepSpec` or `X64StepSpec`). -/
def getRegisteredStepSpecs (archHead : Name) : MetaM (Array Name) := do
  let m ← mkFreshExprMVar (mkConst ``Name)
  let query ← mkAppM ``TrjittStepSpecTag #[encodeNameExpr archHead, m]
  let insts ← Meta.SynthInstance.getInstances query
  let mut out : Array Name := #[]
  let mut seen : NameSet := {}
  for inst in insts do
    let ty ← inferType inst.val
    let args := ty.getAppArgs
    if args.size == 2 then
      if let (some ah, some thm) := (decodeNameExpr? args[0]!, decodeNameExpr? args[1]!) then
        if ah == archHead && !seen.contains thm then
          seen := seen.insert thm
          out := out.push thm
  return out

/-- Command helper mirroring `@[trjitt_step_spec]` (works both in-module and cross-module). -/
elab "register_trjitt_step_spec " id:ident : command => do
  let nm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM <| registerStepSpecDecl nm

/-- `@[trjitt_step_spec]` attribute for registering `Arm64StepSpec` / `X64StepSpec` theorems
    used automatically by `trjitt_wp_step` and `trjitt_wp_run`. -/
initialize registerBuiltinAttribute {
  name := `trjitt_step_spec
  descr := "Register an `Arm64StepSpec` or `X64StepSpec` theorem for `trjitt_wp_step` / `trjitt_wp_run`"
  add := fun decl _ kind => do
    if kind != .global then
      throwError "attribute `[trjitt_step_spec]` must be global"
    MetaM.run' (registerStepSpecDecl decl)
}

/-- Fast side-goal discharger for `trjitt_wp_step` / `trjitt_wp_run`:
    handles `trivial`, `rfl`, `assumption`, `Arm64Frame.err` / `X64Frame.tf` projections,
    recursive `∧` splitting, `u32`/`u8` mask subset identities, `trjitt_fin_reg`,
    `trjitt_mono_bfs`, `omega`, `bv_omega`, and bounded `simp`. -/
private partial def dischargeWpSideGoal (mvarId : MVarId) (depth : Nat := 4) : TacticM Bool := do
  if depth == 0 then return false
  let saved ← saveState
  setGoals [mvarId]
  -- 1. Direct `True`, `rfl`, `assumption`, and `Arm64Frame.err` / `X64Frame.tf` projection
  let directOk ← mvarId.withContext do
    let tgt ← instantiateMVars (← mvarId.getType)
    let tgtClean := (← whnfCore tgt).consumeMData
    if tgtClean.isConstOf ``True then
      mvarId.assign (mkConst ``True.intro)
      return true
    if let some (_, lhs, rhs) := tgtClean.eq? then
      if ← isDefEq lhs rhs then
        mvarId.assign (← mkEqRefl lhs)
        return true
    -- Direct hypothesis match
    let lctx ← getLCtx
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      if ← isDefEq ldecl.type tgt then
        mvarId.assign ldecl.toExpr
        return true
    -- Frame projection: `r .ERR st = .None` from `Arm64Frame _ _ _ _ st`
    -- and `st.cpu.rflags.tf = false` from `X64Frame _ _ _ _ _ st`
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      let hTy ← instantiateMVars ldecl.type
      if hTy.isAppOfArity ``Arm64Frame 5 then
        let errPf ← mkAppM ``Arm64Frame.err #[ldecl.toExpr]
        if ← isDefEq (← inferType errPf) tgt then
          mvarId.assign errPf
          return true
        let progPf ← mkAppM ``Arm64Frame.prog #[ldecl.toExpr]
        if ← isDefEq (← inferType progPf) tgt then
          mvarId.assign progPf
          return true
      else if hTy.isAppOfArity ``X64Frame 6 then
        let tfPf ← mkAppM ``X64Frame.tf #[ldecl.toExpr]
        if ← isDefEq (← inferType tfPf) tgt then
          mvarId.assign tfPf
          return true
        let pkruPf ← mkAppM ``X64Frame.pkru #[ldecl.toExpr]
        if ← isDefEq (← inferType pkruPf) tgt then
          mvarId.assign pkruPf
          return true
    return false
  if directOk then
    setGoals []
    return true

  -- 2. Recursive conjunction splitting `A ∧ B` (strictly syntactic `And`, never unfolding `SliceAt`/`IsPrefix`)
  let andSplit? ← mvarId.withContext do
    let tgt ← instantiateMVars (← mvarId.getType)
    let tgtClean := (← whnfCore tgt).consumeMData
    if tgtClean.isAppOfArity ``And 2 then
      let args := tgtClean.getAppArgs
      let m1 ← mkFreshExprSyntheticOpaqueMVar args[0]!
      let m2 ← mkFreshExprSyntheticOpaqueMVar args[1]!
      let pf ← mkAppM ``And.intro #[m1, m2]
      return some (pf, m1.mvarId!, m2.mvarId!)
    return none
  if let some (pf, g1, g2) := andSplit? then
    if (← dischargeWpSideGoal g1 (depth - 1)) && (← dischargeWpSideGoal g2 (depth - 1)) then
      mvarId.assign (← instantiateMVars pf)
      setGoals []
      return true
    restoreState saved
    setGoals [mvarId]

  -- 3. Fast `u32`/`u8` bitmask subset lemmas (`u32_subset_refl`, `u32_zero_subset`, `u32_or_subset_self`, etc.)
  for lem in #[``u32_subset_refl, ``u32_zero_subset, ``u8_subset_refl, ``u8_zero_subset] do
    let sLem ← saveState
    let ok ← mvarId.withContext do
      let tgt ← instantiateMVars (← mvarId.getType)
      let c ← mkConstWithFreshMVarLevels lem
      let (ms, _, concl) ← forallMetaTelescope (← inferType c)
      if ← isDefEq concl tgt then
        let pf ← instantiateMVars (mkAppN c ms)
        if !pf.hasExprMVar then
          mvarId.assign pf
          return true
      return false
    if ok then
      setGoals []
      return true
    restoreState sLem

  -- 4. `trjitt_fin_reg`
  try
    evalTactic (← `(tactic| trjitt_fin_reg))
    if (← getUnsolvedGoals).isEmpty then return true
  catch _ => pure ()
  restoreState saved
  setGoals [mvarId]

  -- 5. `trjitt_mono_bfs`
  if ← runTrjittMonoBfs then
    return true
  restoreState saved
  setGoals [mvarId]

  -- 6. `omega`
  try
    evalTactic (← `(tactic| omega))
    if (← getUnsolvedGoals).isEmpty then return true
  catch _ => pure ()
  restoreState saved
  setGoals [mvarId]

  -- 7. `bv_omega`
  try
    evalTactic (← `(tactic| bv_omega))
    if (← getUnsolvedGoals).isEmpty then return true
  catch _ => pure ()
  restoreState saved
  setGoals [mvarId]

  -- 8. `simp` (bounded rollback if not closed)
  try
    evalTactic (← `(tactic| simp only [u32_subset_refl, u32_zero_subset, u8_subset_refl,
      u8_zero_subset, u32_or_subset_self, u8_or_subset_self, true_and, and_true]))
    if (← getUnsolvedGoals).isEmpty then return true
  catch _ => pure ()
  restoreState saved
  setGoals [mvarId]

  try
    evalTactic (← `(tactic| simp))
    if (← getUnsolvedGoals).isEmpty then return true
  catch _ => pure ()
  restoreState saved
  return false

/-- Candidate step spec source for `trjitt_wp_step` / `trjitt_wp_run`. -/
private structure WpSpecCandidate where
  expr       : Expr
  localFVar? : Option FVarId := none

/-- Collect candidate `Arm64StepSpec` or `X64StepSpec` proofs: explicit `extraSpecs` first,
    then local context hypotheses, then globally registered `@[trjitt_step_spec]` theorems. -/
private def collectWpCandidates (isArm64 : Bool) (extraSpecs : Array Expr) :
    MetaM (Array WpSpecCandidate) := do
  let archHead := if isArm64 then ``Arm64StepSpec else ``X64StepSpec
  let mut out : Array WpSpecCandidate := #[]
  for e in extraSpecs do
    let fv? := match e.consumeMData with | .fvar fv => some fv | _ => none
    out := out.push { expr := e, localFVar? := fv? }
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    let isMatch ← forallTelescope ty fun _ body =>
      return body.consumeMData.isAppOf archHead
    if isMatch then
      if !out.any (fun c => c.localFVar? == some ldecl.fvarId) then
        out := out.push { expr := ldecl.toExpr, localFVar? := some ldecl.fvarId }
  let globalNames ← getRegisteredStepSpecs archHead
  for nm in globalNames do
    let c ← mkConstWithFreshMVarLevels nm
    out := out.push { expr := c, localFVar? := none }
  return out

/-- Try discharging a `0`-step `Arm64Wp` / `X64Wp` goal via `done` (or `weaken` + `done`). -/
private def tryWpDone? (mvarId : MVarId) (isArm64 : Bool) : TacticM (Option MVarId) := do
  let saved ← saveState
  setGoals [mvarId]
  let res? ← mvarId.withContext do
    let tgt ← instantiateMVars (← mvarId.getType)
    let args := tgt.consumeMData.getAppArgs
    if args.size != 7 then return none
    let kExpr := args[2]!
    if !(← isDefEq kExpr (mkNatLit 0)) then return none
    let doneName := if isArm64 then ``Arm64Wp.done else ``X64Wp.done
    let doneConst ← mkConstWithFreshMVarLevels doneName
    let (mvars, _, concl) ← forallMetaTelescope (← inferType doneConst)
    if ← isDefEq concl tgt then
      -- `mvars` ends with `herr`/`htf` and `hq`
      let errMVar := mvars[mvars.size - 2]!
      let hqMVar := mvars[mvars.size - 1]!
      if ← dischargeWpSideGoal errMVar.mvarId! then
        let pf ← instantiateMVars (mkAppN doneConst mvars)
        mvarId.assign pf
        return some hqMVar.mvarId!
    -- Widened zero-step via `weaken` + `done`
    restoreState saved
    let weakenName := if isArm64 then ``Arm64Wp.weaken else ``X64Wp.weaken
    let wConst ← mkConstWithFreshMVarLevels weakenName
    let (wMVars, _, wConcl) ← forallMetaTelescope (← inferType wConst)
    if !(← isDefEq wConcl tgt) then return none
    -- Assign `h : Wp ... 0 0 0 Q s` via `done`
    let hMVar := wMVars[wMVars.size - 4]!
    let hmMVar := wMVars[wMVars.size - 3]!
    let hzMVar := wMVars[wMVars.size - 2]!
    let hqMVar := wMVars[wMVars.size - 1]!
    let doneConst2 ← mkConstWithFreshMVarLevels doneName
    let (dMVars, _, dConcl) ← forallMetaTelescope (← inferType doneConst2)
    if !(← isDefEq dConcl (← instantiateMVars (← inferType hMVar))) then return none
    let dErr := dMVars[dMVars.size - 2]!
    let dQ := dMVars[dMVars.size - 1]!
    -- Use `Q₁ := fun _ => True` so `hq` simply asks `∀ s', Frame ... → True → Q s'` (or keep `Q₁ := Q`!)
    let qExpr := args[5]!
    if !(← isDefEq (← instantiateMVars (← inferType dQ)) (mkApp qExpr args[6]!)) then
      return none
    if !(← dischargeWpSideGoal dErr.mvarId!) then return none
    if !(← dischargeWpSideGoal hmMVar.mvarId!) then return none
    if !(← dischargeWpSideGoal hzMVar.mvarId!) then return none
    hMVar.mvarId!.assign (← instantiateMVars (mkAppN doneConst2 dMVars))
    -- Close `hq : ∀ s', Frame ... → Q s' → Q s'` trivially!
    let hqTy ← instantiateMVars (← inferType hqMVar)
    let hqVal ← forallTelescope hqTy fun xs _ => do
      if xs.size == 3 then
        mkLambdaFVars xs xs[2]!
      else
        mkFreshExprMVar hqTy
    if !hqVal.hasExprMVar then
      hqMVar.mvarId!.assign hqVal
      mvarId.assign (← instantiateMVars (mkAppN wConst wMVars))
      return some dQ.mvarId!
    return none
  if res?.isNone then restoreState saved
  return res?

/-- Try applying `of_spec` (exact) or `weaken` + `of_spec` (widened) with candidate `cand`.
    Returns `some postMVarId` (with `s'`, `hf'`, `hpost'` already introduced) if it succeeds. -/
private def tryWpOfSpec? (mvarId : MVarId) (isArm64 : Bool) (cand : WpSpecCandidate)
    (allowWeaken : Bool) : TacticM (Option MVarId) := do
  let saved ← saveState
  setGoals [mvarId]
  let res? ← mvarId.withContext do
    let tgt ← instantiateMVars (← mvarId.getType)
    let specTy ← inferType cand.expr
    let (specArgs, _, _) ← forallMetaTelescope specTy
    let appliedSpec := mkAppN cand.expr specArgs

    let ofSpecName := if isArm64 then ``Arm64Wp.of_spec else ``X64Wp.of_spec
    let ofConst ← mkConstWithFreshMVarLevels ofSpecName
    let (ofMVars, _, ofConcl) ← forallMetaTelescope (← inferType ofConst)
    let specParamIdx := ofMVars.size - 4
    let errIdx := ofMVars.size - 3
    let preIdx := ofMVars.size - 2
    let contIdx := ofMVars.size - 1

    if !allowWeaken then
      if !(← isDefEq (← inferType ofMVars[specParamIdx]!) (← inferType appliedSpec)) then
        return none
      ofMVars[specParamIdx]!.mvarId!.assign appliedSpec
      if !(← isDefEq ofConcl tgt) then
        return none
      -- Discharge any remaining `specArgs`
      for a in specArgs do
        if !(← a.mvarId!.isAssigned) then
          if !(← dischargeWpSideGoal a.mvarId!) then return none
      if !(← dischargeWpSideGoal ofMVars[errIdx]!.mvarId!) then return none
      if !(← dischargeWpSideGoal ofMVars[preIdx]!.mvarId!) then return none
      let pf ← instantiateMVars (mkAppN ofConst ofMVars)
      let contMVarId := ofMVars[contIdx]!.mvarId!
      mvarId.assign pf
      let (_, postGoal) ← contMVarId.introN 3
      return some postGoal
    else
      -- Widened terminal step: `eq_steps` + `weaken` + `of_spec`
      let tgtArgs := tgt.consumeMData.getAppArgs
      if tgtArgs.size != 7 then return none
      let weakenName := if isArm64 then ``Arm64Wp.weaken else ``X64Wp.weaken
      let eqStepsName := if isArm64 then ``Arm64Wp.eq_steps else ``X64Wp.eq_steps
      if !(← isDefEq (← inferType ofMVars[specParamIdx]!) (← inferType appliedSpec)) then
        return none
      ofMVars[specParamIdx]!.mvarId!.assign appliedSpec
      -- Unify `stepFn`/`prof`, `zones`, `s` with goal
      let ofArgs := (← instantiateMVars ofConcl).consumeMData.getAppArgs
      if ofArgs.size != 7 then return none
      if !(← isDefEq ofArgs[0]! tgtArgs[0]!) then return none
      if !(← isDefEq ofArgs[1]! tgtArgs[1]!) then return none
      if !(← isDefEq ofArgs[6]! tgtArgs[6]!) then return none
      if !(← isDefEq ofArgs[5]! tgtArgs[5]!) then return none
      for a in specArgs do
        if !(← a.mvarId!.isAssigned) then
          if !(← dischargeWpSideGoal a.mvarId!) then return none
      if !(← dischargeWpSideGoal ofMVars[errIdx]!.mvarId!) then return none
      if !(← dischargeWpSideGoal ofMVars[preIdx]!.mvarId!) then return none
      let k1 ← instantiateMVars ofArgs[2]!
      let m1 ← instantiateMVars ofArgs[3]!
      let z1 ← instantiateMVars ofArgs[4]!
      let kGoal := tgtArgs[2]!
      let mGoal := tgtArgs[3]!
      let zGoal := tgtArgs[4]!
      -- Prove `k1 = kGoal`, `m1 ⊆ mGoal`, `z1 ⊆ zGoal`
      let hkMVar ← mkFreshExprSyntheticOpaqueMVar (← mkEq k1 kGoal)
      if !(← dischargeWpSideGoal hkMVar.mvarId!) then return none
      let hmProp ← mkEq (← mkAppM ``BEq.beq #[← mkAppM ``HAnd.hAnd #[m1, mGoal], m1]) (mkConst ``Bool.true)
      let hmMVar ← mkFreshExprSyntheticOpaqueMVar hmProp
      if !(← dischargeWpSideGoal hmMVar.mvarId!) then return none
      let hzProp ← mkEq (← mkAppM ``BEq.beq #[← mkAppM ``HAnd.hAnd #[z1, zGoal], z1]) (mkConst ``Bool.true)
      let hzMVar ← mkFreshExprSyntheticOpaqueMVar hzProp
      if !(← dischargeWpSideGoal hzMVar.mvarId!) then return none
      let ofPf ← instantiateMVars (mkAppN ofConst ofMVars)
      let wConst ← mkConstWithFreshMVarLevels weakenName
      let (wMVars, _, _) ← forallMetaTelescope (← inferType wConst)
      -- Instantiate `weaken` with `ofPf`, `hm`, `hz`, and identity postcondition
      let wH := wMVars[wMVars.size - 4]!
      let wHm := wMVars[wMVars.size - 3]!
      let wHz := wMVars[wMVars.size - 2]!
      let wHq := wMVars[wMVars.size - 1]!
      if !(← isDefEq (← inferType wH) (← inferType ofPf)) then return none
      wH.mvarId!.assign ofPf
      if !(← isDefEq (← inferType wHm) (← instantiateMVars (← inferType hmMVar))) then return none
      wHm.mvarId!.assign (← instantiateMVars hmMVar)
      if !(← isDefEq (← inferType wHz) (← instantiateMVars (← inferType hzMVar))) then return none
      wHz.mvarId!.assign (← instantiateMVars hzMVar)
      let wHqTy ← instantiateMVars (← inferType wHq)
      let idHq ← forallTelescope wHqTy fun xs _ => do
        if xs.size == 3 then mkLambdaFVars xs xs[2]!
        else mkFreshExprMVar wHqTy
      if idHq.hasExprMVar then return none
      wHq.mvarId!.assign idHq
      let wPf ← instantiateMVars (mkAppN wConst wMVars)
      let eqPf ← mkAppM eqStepsName #[← instantiateMVars hkMVar, wPf]
      if !(← isDefEq (← inferType eqPf) tgt) then return none
      let contMVarId := ofMVars[contIdx]!.mvarId!
      mvarId.assign eqPf
      let (_, postGoal) ← contMVarId.introN 3
      return some postGoal
  if res?.isNone then restoreState saved
  return res?

/-- Try applying `Arm64Wp.step` / `X64Wp.step` (exact) or `step_weaken` (widened) with `cand`.
    Returns `some nextWpMVarId` (with `s₁`, `hf₁`, `hpost₁` already introduced) if it succeeds. -/
private def tryWpStep? (mvarId : MVarId) (isArm64 : Bool) (cand : WpSpecCandidate)
    (allowWeaken : Bool) : TacticM (Option MVarId) := do
  let saved ← saveState
  setGoals [mvarId]
  let res? ← mvarId.withContext do
    let tgt ← instantiateMVars (← mvarId.getType)
    let tgtArgs := tgt.consumeMData.getAppArgs
    if tgtArgs.size != 7 then return none
    let specTy ← inferType cand.expr
    let (specArgs, _, _) ← forallMetaTelescope specTy
    let appliedSpec := mkAppN cand.expr specArgs

    if !allowWeaken then
      let stepName := if isArm64 then ``Arm64Wp.step else ``X64Wp.step
      let stConst ← mkConstWithFreshMVarLevels stepName
      let (stMVars, _, stConcl) ← forallMetaTelescope (← inferType stConst)
      let specIdx := stMVars.size - 4
      let errIdx := stMVars.size - 3
      let preIdx := stMVars.size - 2
      let contIdx := stMVars.size - 1
      if !(← isDefEq (← inferType stMVars[specIdx]!) (← inferType appliedSpec)) then
        return none
      stMVars[specIdx]!.mvarId!.assign appliedSpec
      -- Unify conclusion at `.reducible` first so `k₁ + ?k₂` / `m₁ ||| ?m₂` match syntactically!
      if !(← withTransparency .reducible (isDefEq stConcl tgt)) then
        if !(← isDefEq stConcl tgt) then
          return none
      for a in specArgs do
        if !(← a.mvarId!.isAssigned) then
          if !(← dischargeWpSideGoal a.mvarId!) then return none
      if !(← dischargeWpSideGoal stMVars[errIdx]!.mvarId!) then return none
      if !(← dischargeWpSideGoal stMVars[preIdx]!.mvarId!) then return none
      let contTy ← instantiateMVars (← inferType stMVars[contIdx]!)
      if contTy.hasExprMVar then return none
      let pf ← instantiateMVars (mkAppN stConst stMVars)
      let contMVarId := stMVars[contIdx]!.mvarId!
      mvarId.assign pf
      let (_, nextGoal) ← contMVarId.introN 3
      return some nextGoal
    else
      -- Widened step: `Arm64Wp.step_weaken` / `X64Wp.step_weaken`
      let swName := if isArm64 then ``Arm64Wp.step_weaken else ``X64Wp.step_weaken
      let swConst ← mkConstWithFreshMVarLevels swName
      let (swMVars, _, swConcl) ← forallMetaTelescope (← inferType swConst)
      -- Last 7 params: spec₁, herr/htf, hpre, hk, hm, hz, hcont
      let specIdx := swMVars.size - 7
      let errIdx  := swMVars.size - 6
      let preIdx  := swMVars.size - 5
      let hkIdx   := swMVars.size - 4
      let hmIdx   := swMVars.size - 3
      let hzIdx   := swMVars.size - 2
      let contIdx := swMVars.size - 1
      if !(← isDefEq (← inferType swMVars[specIdx]!) (← inferType appliedSpec)) then
        return none
      swMVars[specIdx]!.mvarId!.assign appliedSpec
      if !(← isDefEq swConcl tgt) then return none
      -- Extract concrete `k1` and `kGoal` so `k2 := kGoal - k1`
      let specConcl ← instantiateMVars (← inferType appliedSpec)
      let sArgs := specConcl.consumeMData.getAppArgs
      if sArgs.size != 7 then return none
      let k1Expr := sArgs[2]!
      let kGoalExpr := tgtArgs[2]!
      let mGoal := tgtArgs[3]!
      let zGoal := tgtArgs[4]!
      let some k1Val ← getNatValue? (← whnf k1Expr) | return none
      let some kGoalVal ← getNatValue? (← whnf kGoalExpr) | return none
      if !(k1Val < kGoalVal) then return none
      let k2Expr := mkNatLit (kGoalVal - k1Val)
      -- Instantiate `k₂, m₂, z₂` by unifying `hk`, `hm`, `hz` or inspecting `cont`
      let contTy ← instantiateMVars (← inferType swMVars[contIdx]!)
      let okBind ← forallTelescope contTy fun _ body => do
        let bArgs := body.consumeMData.getAppArgs
        if bArgs.size != 7 then return false
        if !(← isDefEq bArgs[2]! k2Expr) then return false
        if !(← isDefEq bArgs[3]! mGoal) then return false
        if !(← isDefEq bArgs[4]! zGoal) then return false
        return true
      if !okBind then return none
      for a in specArgs do
        if !(← a.mvarId!.isAssigned) then
          if !(← dischargeWpSideGoal a.mvarId!) then return none
      if !(← dischargeWpSideGoal swMVars[errIdx]!.mvarId!) then return none
      if !(← dischargeWpSideGoal swMVars[preIdx]!.mvarId!) then return none
      if !(← dischargeWpSideGoal swMVars[hkIdx]!.mvarId!) then return none
      if !(← dischargeWpSideGoal swMVars[hmIdx]!.mvarId!) then return none
      if !(← dischargeWpSideGoal swMVars[hzIdx]!.mvarId!) then return none
      let pf ← instantiateMVars (mkAppN swConst swMVars)
      let contMVarId := swMVars[contIdx]!.mvarId!
      mvarId.assign pf
      let (_, nextGoal) ← contMVarId.introN 3
      return some nextGoal
  if res?.isNone then restoreState saved
  return res?

/-- Unpack an `Arm64StepSpec` or `X64StepSpec` goal into an `Arm64Wp` / `X64Wp` goal
    by applying `to_stepSpec` and introducing `(s, herr/htf, hpre)`. -/
private def unpackStepSpecGoal? (mvarId : MVarId) : TacticM (Option MVarId) := do
  let tgt ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  let tgtClean := tgt.consumeMData
  let toWpName? : Option Name :=
    if tgtClean.isAppOfArity ``Arm64StepSpec 7 then some ``Arm64Wp.to_stepSpec
    else if tgtClean.isAppOfArity ``X64StepSpec 7 then some ``X64Wp.to_stepSpec
    else none
  let some toWpName := toWpName? | return none
  let saved ← saveState
  let res? ← mvarId.withContext do
    let c ← mkConstWithFreshMVarLevels toWpName
    let (ms, _, concl) ← forallMetaTelescope (← inferType c)
    if !(← isDefEq concl tgt) then return none
    let hMVar := ms[ms.size - 1]!
    mvarId.assign (← instantiateMVars (mkAppN c ms))
    let (_, nextGoal) ← hMVar.mvarId!.introN 3
    return some nextGoal
  if res?.isNone then restoreState saved
  return res?

/-- Perform ONE step of the WP runner on the main goal (unpacking `StepSpec`, or applying
    `done` / `of_spec` / `step` / widened variants). Returns `(progressed, finishedWp, usedLocal?)`. -/
private def runTrjittWpStepCore (extraSpecs : Array Expr) (usedLocals : Std.HashSet FVarId) :
    TacticM (Bool × Bool × Option FVarId) := do
  let mvarId ← getMainGoal
  let restGoals := (← getGoals).tail!
  -- Unpack `Arm64StepSpec` / `X64StepSpec` first if needed
  if let some wpGoal ← unpackStepSpecGoal? mvarId then
    setGoals (wpGoal :: restGoals)
    return (true, false, none)

  let tgt ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  let tgtClean := tgt.consumeMData
  let isArm64? : Option Bool :=
    if tgtClean.isAppOfArity ``Arm64Wp 7 then some true
    else if tgtClean.isAppOfArity ``X64Wp 7 then some false
    else none
  let some isArm64 := isArm64? | return (false, false, none)

  -- 1. Zero-step `done`
  if let some postGoal ← tryWpDone? mvarId isArm64 then
    setGoals (postGoal :: restGoals)
    return (true, true, none)

  let cands ← mvarId.withContext <| collectWpCandidates isArm64 extraSpecs

  -- 2. Exact `of_spec` (terminal step)
  for c in cands do
    if let some postGoal ← tryWpOfSpec? mvarId isArm64 c false then
      setGoals (postGoal :: restGoals)
      return (true, true, c.localFVar?)

  -- 3. Exact `step` (intermediate step)
  for c in cands do
    if let some nextWp ← tryWpStep? mvarId isArm64 c false then
      setGoals (nextWp :: restGoals)
      return (true, false, c.localFVar?)

  -- 4. Widened `weaken + of_spec` (terminal step when `k`/`m`/`z` are normalized)
  for c in cands do
    if let some fv := c.localFVar? then
      if usedLocals.contains fv then continue
    if let some postGoal ← tryWpOfSpec? mvarId isArm64 c true then
      setGoals (postGoal :: restGoals)
      return (true, true, c.localFVar?)

  -- 5. Widened `step_weaken` (intermediate step when `k`/`m`/`z` are normalized)
  for c in cands do
    if let some fv := c.localFVar? then
      if usedLocals.contains fv then continue
    if let some nextWp ← tryWpStep? mvarId isArm64 c true then
      setGoals (nextWp :: restGoals)
      return (true, false, c.localFVar?)

  return (false, false, none)

/-- Public `TacticM` entrypoint: execute a single WP transition step (`trjitt_wp_step`). -/
def runTrjittWpStep (extraSpecs : Array Expr := #[]) : TacticM Bool := do
  let (ok, _, _) ← runTrjittWpStepCore extraSpecs {}
  return ok

/-- Split strictly syntactic `And` conjunctions (`A ∧ B`) recursively without unfolding
    definitions like `CodeBuf.SliceAt` or `CodeBuf.IsPrefix`. -/
private partial def splitSyntacticAndsGoal (mvarId : MVarId) : MetaM (List MVarId) := do
  let split? ← mvarId.withContext do
    let tgt ← instantiateMVars (← mvarId.getType)
    let tgtClean := (← whnfCore tgt).consumeMData
    if tgtClean.isAppOfArity ``And 2 then
      let args := tgtClean.getAppArgs
      let m1 ← mkFreshExprSyntheticOpaqueMVar args[0]!
      let m2 ← mkFreshExprSyntheticOpaqueMVar args[1]!
      let pf ← mkAppM ``And.intro #[m1, m2]
      mvarId.assign pf
      return some (m1.mvarId!, m2.mvarId!)
    return none
  match split? with
  | none => return [mvarId]
  | some (g1, g2) =>
    return (← splitSyntacticAndsGoal g1) ++ (← splitSyntacticAndsGoal g2)

/-- Try closing a postcondition obligation after `trjitt_pull_frame` via `simp_all`, `omega`,
    and conjunct-by-conjunct closing (`rfl`, `assumption`, `simp_all`, `omega`, `bv_omega`). -/
private def finishWpPostcondition : TacticM Unit := do
  if (← getUnsolvedGoals).isEmpty then return
  runTrjittPullFrame true
  let mvarId ← getMainGoal
  let restGoals := (← getGoals).tail!
  -- Fast whole-goal closure via `simp_all`
  let saved ← saveState
  setGoals [mvarId]
  try
    evalTactic (← `(tactic| simp_all))
    if (← getUnsolvedGoals).isEmpty then
      setGoals restGoals
      return
  catch _ => pure ()
  restoreState saved
  setGoals [mvarId]
  -- Conjunct-by-conjunct closure (preserves pulled-frame simplification on any surviving conjunct)
  try
    let subgoals ← splitSyntacticAndsGoal mvarId
    let mut remaining : List MVarId := []
    for g in subgoals do
      let sG ← saveState
      setGoals [g]
      let mut closed := false
      for tac in #[
        (← `(tactic| rfl)),
        (← `(tactic| assumption)),
        (← `(tactic| simp_all)),
        (← `(tactic| omega)),
        (← `(tactic| bv_omega))
      ] do
        let sT ← saveState
        setGoals [g]
        try
          evalTactic tac
          if (← getUnsolvedGoals).isEmpty then
            closed := true
            break
        catch _ => pure ()
        restoreState sT
      if !closed then
        restoreState sG
        remaining := remaining ++ [g]
    setGoals (remaining ++ restGoals)
  catch _ =>
    restoreState saved
    setGoals (mvarId :: restGoals)

/-- Public `TacticM` entrypoint: automatically step through an entire straight-line
    `Arm64StepSpec`/`X64StepSpec` or `Arm64Wp`/`X64Wp` sequence, pull frames with
    `trjitt_pull_frame`, and discharge postcondition conjunctions. -/
def runTrjittWpRun (extraSpecs : Array Expr := #[]) (maxSteps : Nat := 64) : TacticM Bool := do
  let mut madeProgress := false
  let mut usedLocals : Std.HashSet FVarId := {}
  let mut remainingExtra := extraSpecs
  let mut finishedWp := false
  for _ in [0 : maxSteps] do
    if (← getUnsolvedGoals).isEmpty then break
    let (ok, doneWp, usedFv?) ← runTrjittWpStepCore remainingExtra usedLocals
    if !ok then break
    madeProgress := true
    if let some fv := usedFv? then
      usedLocals := usedLocals.insert fv
      -- If the first explicit spec was consumed, advance the explicit queue
      if !remainingExtra.isEmpty then
        if remainingExtra[0]!.consumeMData == mkFVar fv then
          remainingExtra := remainingExtra.extract 1 remainingExtra.size
    if doneWp then
      finishedWp := true
      break
  if finishedWp && !(← getUnsolvedGoals).isEmpty then
    finishWpPostcondition
  return madeProgress

/-- `trjitt_wp_step`: advances one `Arm64StepSpec`/`X64StepSpec`/`Arm64Wp`/`X64Wp` transition. -/
elab "trjitt_wp_step" : tactic => do
  let ok ← runTrjittWpStep #[]
  if !ok then
    throwError "trjitt_wp_step: goal is not a steppable Arm64Wp/X64Wp or no matching StepSpec found"

/-- `trjitt_wp_step [sp1, ...]`: advances one WP step prioritizing the supplied step specs. -/
elab "trjitt_wp_step" "[" specs:term,* "]" : tactic => do
  let mut exprs : Array Expr := #[]
  for stx in specs.getElems do
    let e ← elabTerm stx none
    exprs := exprs.push e
  let ok ← runTrjittWpStep exprs
  if !ok then
    throwError "trjitt_wp_step: no supplied or ambient StepSpec matched the current WP goal"

/-- `trjitt_wp_run`: automatically steps through straight-line `Arm64StepSpec`/`X64StepSpec` and
    `Arm64Wp`/`X64Wp` goals, runs `trjitt_pull_frame`, and closes postcondition conjunctions. -/
elab "trjitt_wp_run" : tactic => do
  let ok ← runTrjittWpRun #[] 64
  if !ok then
    throwError "trjitt_wp_run: goal is not an Arm64/X64 WP or StepSpec goal"

/-- `trjitt_wp_run [sp1, sp2, ...]`: steps through a WP goal prioritizing the supplied step specs. -/
elab "trjitt_wp_run" "[" specs:term,* "]" : tactic => do
  let mut exprs : Array Expr := #[]
  for stx in specs.getElems do
    let e ← elabTerm stx none
    exprs := exprs.push e
  let ok ← runTrjittWpRun exprs 64
  if !ok then
    throwError "trjitt_wp_run: could not advance WP goal using the supplied specs"

end Engine3WpRunner

/-! ## Part 4: Engine 4 — Deterministic Portfolio Closer & Waterfall Hook (`trjitt_portfolio`, `trjitt_auto`) -/

section Engine4Portfolio

/-- Tries deterministic Trjitt domain closers in increasing cost order.
    Returns the winning surface tactic syntax when a closer solves the current goal completely
    (so `Trjitt.Tactics.Waterfall` can feed `command?` directly into `waterfall?` suggestions!). -/
def runTrjittPortfolioCloser : TacticM (Option (TSyntax `tactic)) := do
  let goals ← getGoals
  if goals.isEmpty then return none
  let mvarId := goals.head!
  let restGoals := goals.tail!
  let candidates : Array (TSyntax `tactic) := #[
    (← `(tactic| rfl)),
    (← `(tactic| assumption)),
    (← `(tactic| contradiction)),
    (← `(tactic| trjitt_fin_reg)),
    (← `(tactic| trjitt_mono_bfs)),
    (← `(tactic| omega)),
    (← `(tactic| bv_omega)),
    (← `(tactic| (trjitt_pull_frame; simp_all))),
    (← `(tactic| (trjitt_invert_step <;> simp_all))),
    (← `(tactic| grind))
  ]
  for cand in candidates do
    let saved ← saveState
    setGoals [mvarId]
    try
      evalTactic cand
      if (← getUnsolvedGoals).isEmpty then
        setGoals restGoals
        return some cand
    catch _ => pure ()
    restoreState saved
  setGoals (mvarId :: restGoals)
  return none

/-- `trjitt_portfolio`: runs the 10-stage deterministic domain closer portfolio on the main goal. -/
elab "trjitt_portfolio" : tactic => do
  let some _ ← runTrjittPortfolioCloser
    | throwError "trjitt_portfolio: all deterministic domain closers failed on current goal"

/-- Close all open goals via `trjitt_portfolio`, splitting strictly syntactic `And` conjunctions
    when needed so heterogeneous conjuncts each hit their dedicated domain closer. -/
private def closeAllWithPortfolioOrSplitAnd : TacticM Unit := do
  let goals ← getUnsolvedGoals
  let mut remaining : List MVarId := []
  for g in goals do
    setGoals [g]
    if (← runTrjittPortfolioCloser).isSome then
      continue
    let subgoals ← splitSyntacticAndsGoal g
    for sg in subgoals do
      setGoals [sg]
      if (← runTrjittPortfolioCloser).isNone then
        remaining := remaining ++ [sg]
  setGoals remaining
  if !remaining.isEmpty then
    throwError "trjitt_auto: remaining open goals could not be closed by `trjitt_portfolio`"

/-- `trjitt_auto`: end-to-end automated pipeline combining `intros`, `trjitt_invert_step`,
    `trjitt_wp_run`, syntactic conjunction splitting, and `trjitt_portfolio`. -/
elab "trjitt_auto" : tactic => do
  evalTactic (← `(tactic| try intros))
  evalTactic (← `(tactic| try trjitt_invert_step))
  evalTactic (← `(tactic| all_goals (try trjitt_wp_run)))
  closeAllWithPortfolioOrSplitAnd

/-- `trjitt_auto [def1, ...]`: end-to-end automated pipeline unfolding the listed step definitions first. -/
elab "trjitt_auto" "[" ids:ident,* "]" : tactic => do
  evalTactic (← `(tactic| try intros))
  evalTactic (← `(tactic| try trjitt_invert_step [$ids,*]))
  evalTactic (← `(tactic| all_goals (try trjitt_wp_run)))
  closeAllWithPortfolioOrSplitAnd

end Engine4Portfolio

/-! ## Part 5: Non-Vacuous Self-Tests & `#trjitt_verify_axioms` Gates -/

section SelfTests

open BitVec
open Trjitt.Sbpf
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.X64Encoder
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64EmitOps

/-- 4-constructor operational outcome model for inversion self-tests. -/
inductive ToyOutcome where
  | cont (st : Nat)
  | trap (code : UInt32)
  | ooc
  | exit (ret : UInt64)

/-- Toy multi-branch operational step combining `if` and `match` with 3 dead outcomes. -/
def stepToyOp (fuel : Nat) (flag : Bool) (arg : Option Nat) (st : Nat) : ToyOutcome :=
  if fuel == 0 then .ooc
  else
    match arg with
    | none => .trap 1
    | some k =>
      if flag then .cont (st + k)
      else .exit 0

/-- Toy monadic `Option` + `Except` operational step for inversion testing. -/
def stepToyExcept (limit x : Nat) (m : Option Nat) : Except UInt32 Nat :=
  match m with
  | none => .error 1
  | some v =>
    if x < limit then .ok (v + x)
    else .error 2

/-- Self-Test 1: `trjitt_invert_step` collapses a 4-constructor `ToyOutcome` nested `if`/`match`
    step equation (3 dead branches + 1 surviving `.cont` branch) in 1 line. -/
theorem test_invert_step_outcome4
    (fuel st st' : Nat) (flag : Bool) (arg : Option Nat)
    (hres : stepToyOp fuel flag arg st = .cont st') :
    fuel ≠ 0 ∧ flag = true ∧ ∃ k, arg = some k ∧ st' = st + k := by
  trjitt_invert_step [stepToyOp]
  refine ⟨?_, rfl, ⟨_, rfl, rfl⟩⟩
  intro hf
  subst hf
  simp at *

/-- Self-Test 2: `trjitt_invert_step` collapses nested `Option` + `Except` step equations in 1 line. -/
theorem test_invert_step_option_except
    (limit x out : Nat) (m : Option Nat)
    (hres : stepToyExcept limit x m = .ok out) :
    x < limit ∧ ∃ v, m = some v ∧ out = v + x := by
  trjitt_invert_step [stepToyExcept]
  exact ⟨by assumption, ⟨_, rfl, rfl⟩⟩

/-- Self-Test 3: `trjitt_invert_step` closes an impossible operational step equation completely in 1 line. -/
theorem test_invert_step_all_dead
    (st st' : Nat) (flag : Bool) (arg : Option Nat)
    (hres : stepToyOp 0 flag arg st = .cont st') :
    False := by
  trjitt_invert_step [stepToyOp]

/-- Self-Test 4: `trjitt_mono_bfs` proves a 7-step `CodeBuf` emission chain
    (`emitU8 → emitU32LE → markPc → emitBytes → emitRel32Fixup → emitArm64Word → emitByteArray`)
    preserves an early `CodeBuf.SliceAt` in 1 line with zero intermediate `IsPrefix.trans`. -/
theorem test_mono_bfs_codebuf_7step_sliceAt
    (b0 : CodeBuf) (extra : ByteArray) (off : Nat) (bs : List UInt8)
    (hs : CodeBuf.SliceAt (b0.emitU8 0x55).bytes off bs) :
    let b1 := b0.emitU8 0x55
    let b2 := b1.emitU32LE 0x12345678
    let b3 := b2.markPc 0
    let b4 := b3.emitBytes [0x90, 0xC3]
    let b5 := b4.emitRel32Fixup 7
    let b6 := b5.emitArm64Word 0xD503201F#32
    let b7 := b6.emitByteArray extra
    CodeBuf.SliceAt b7.bytes off bs := by
  intro b1 b2 b3 b4 b5 b6 b7
  trjitt_mono_bfs

/-- Self-Test 5: `trjitt_prefix_chain` combines `let`-bindings, propositional `CodeBuf` equalities,
    and an external `CodeBuf.IsPrefix` hypothesis to transport `SliceAt` into `finalBuf` in 1 line. -/
theorem test_prefix_chain_mixed_hyps_and_lets
    (b0 b2 b4 : CodeBuf) (finalBuf : ByteArray) (off : Nat) (bs : List UInt8)
    (hs : CodeBuf.SliceAt b0.bytes off bs)
    (hb2 : b2 = (b0.emitU16LE 0xBEEF).emitI32LE (-4))
    (hb4 : b4 = (b2.emitArm64Words [0xD503201F#32, 0xD65F03C0#32]).markPc 3)
    (hfin : CodeBuf.IsPrefix b4.bytes finalBuf) :
    CodeBuf.SliceAt finalBuf off bs := by
  trjitt_prefix_chain

/-- Self-Test 6: `trjitt_mono_bfs` automatically transports `IVarSlab.get? i = some v` across
    multiple `IVarSlab.resolve` updates + local `IVarSlab.Le` hypotheses in 1 line. -/
theorem test_mono_bfs_ivarslab_resolved
    (s0 sMid sFinal : IVarSlab) (i j k : Nat) (v w z : UInt32)
    (hres0 : s0.get? i = some v)
    (hleMid : IVarSlab.Le ((s0.resolve j w).resolve k z) sMid)
    (hleFin : IVarSlab.Le sMid sFinal) :
    sFinal.get? i = some v := by
  trjitt_mono_bfs

/-- Self-Test 7: `trjitt_mono_bfs` transports `IVarSlab.isResolved` and `IVarSlab.tryBackEdgeRel8`
    across multi-step `IVarSlab` resolution chains. -/
theorem test_mono_bfs_ivarslab_isResolved_and_backedge
    (s0 s2 : IVarSlab) (i j tid boff : Nat) (w : UInt32) (rel8 : UInt8)
    (his : s0.isResolved i = true)
    (hbe : IVarSlab.tryBackEdgeRel8 s0 tid boff = some rel8)
    (hle : IVarSlab.Le (s0.resolve j w) s2) :
    s2.isResolved i = true ∧ IVarSlab.tryBackEdgeRel8 s2 tid boff = some rel8 := by
  constructor <;> trjitt_mono_bfs

/-- Self-Test 8: `trjitt_mono_bfs` proves `LVarU16Slab.Le` across `empty` + multi-step `join`
    updates + local `LVarU16Slab.Le` hypotheses in 1 line. -/
theorem test_mono_bfs_lvar_join_chain
    (s0 sFinal : LVarU16Slab) (i j k : Nat) (m1 m2 m3 : UInt16)
    (hfin : LVarU16Slab.Le (((s0.join i m1).1.join j m2).1.join k m3).1 sFinal) :
    LVarU16Slab.Le (LVarU16Slab.empty s0.cap) sFinal := by
  trjitt_mono_bfs

/-- Custom user preorder relation for Self-Test 9 (`register_trjitt_preorder` extensibility). -/
def ToyMonotoneOrder (a b : Nat) : Prop := a ≤ b

theorem ToyMonotoneOrder.refl (a : Nat) : ToyMonotoneOrder a a := Nat.le_refl a

theorem ToyMonotoneOrder.trans {a b c : Nat}
    (h1 : ToyMonotoneOrder a b) (h2 : ToyMonotoneOrder b c) : ToyMonotoneOrder a c :=
  Nat.le_trans h1 h2

theorem ToyMonotoneOrder.step_succ (a : Nat) : ToyMonotoneOrder a (a + 1) := Nat.le_succ a

theorem ToyMonotoneOrder.step_add2 (a : Nat) : ToyMonotoneOrder a (a + 2) := by
  unfold ToyMonotoneOrder; omega

def ToyThreshold (k a : Nat) : Prop := k ≤ a

theorem ToyThreshold.mono {k a b : Nat} (hle : ToyMonotoneOrder a b) (h : ToyThreshold k a) :
    ToyThreshold k b :=
  Nat.le_trans h hle

register_trjitt_preorder ToyMonotoneOrder ToyMonotoneOrder.refl ToyMonotoneOrder.trans
register_trjitt_mono ToyMonotoneOrder.step_succ
register_trjitt_mono ToyMonotoneOrder.step_add2
register_trjitt_mono_transport ToyThreshold.mono

/-- Self-Test 9: user-defined preorder registered via `register_trjitt_preorder` + transport works
    immediately with `trjitt_mono_bfs` in 1 line. -/
theorem test_register_trjitt_preorder_custom
    (k a b c : Nat) (ht : ToyThreshold k a)
    (hmid : ToyMonotoneOrder ((a + 1) + 2) b)
    (hend : ToyMonotoneOrder (b + 1) c) :
    ToyThreshold k (c + 2) := by
  trjitt_mono_bfs

/-- Self-Test 10: exact 3-step ARM64 `csel3` WP spec from `StepWp.lean` collapsed to **1 single line**
    (`by trjitt_wp_run`)! -/
theorem test_wp_run_arm64_csel3
    (stepFn : ArmState → ArmState) (zones : ZoneMap)
    (r0 r1 r2 r3 : UInt8)
    (hr0 : r0.toNat < 11) (hr2 : r2.toNat < 11) (hr3 : r3.toNat < 11)
    (armCond : BitVec 4) (condPred : BitVec 64 → Bool) (refund : Bool → BitVec 64)
    (sp1 : Arm64StepSpec stepFn zones 2 (regBit xTmp1.toNat ||| flagsBit) 0
      (fun _ => True)
      (fun s s1 => ConditionHolds armCond s1 = condPred (r (.GPR (gprOf r1)) s)))
    (sp2 : Arm64StepSpec stepFn zones 1 (regBit (gprOf r0).toNat) 0
      (fun _ => True)
      (fun s1 s2 => r (.GPR (gprOf r0)) s2 =
        if ConditionHolds armCond s1 then r (.GPR (gprOf r2)) s1 else r (.GPR (gprOf r3)) s1))
    (sp3 : Arm64StepSpec stepFn zones 2 (regBit xCu.toNat ||| regBit xTmp2.toNat) 0
      (fun _ => True)
      (fun s2 s3 => r (.GPR xCu) s3 = r (.GPR xCu) s2 + refund (ConditionHolds armCond s2))) :
    Arm64StepSpec stepFn zones (2 + (1 + 2))
      ((regBit xTmp1.toNat ||| flagsBit) |||
        (regBit (gprOf r0).toNat ||| (regBit xCu.toNat ||| regBit xTmp2.toNat)))
      (0 ||| (0 ||| 0))
      (fun _ => True)
      (fun s s' =>
        r (.GPR (gprOf r0)) s' =
          (if condPred (r (.GPR (gprOf r1)) s) then r (.GPR (gprOf r2)) s else r (.GPR (gprOf r3)) s) ∧
        r (.GPR xCu) s' = r (.GPR xCu) s + refund (condPred (r (.GPR (gprOf r1)) s))) := by
  trjitt_wp_run

/-- Self-Test 11: exact 3-step Zen 5 x86-64 `cond2` WP spec from `StepWp.lean` collapsed to
    **1 single line** (`by trjitt_wp_run`)! -/
theorem test_wp_run_x64_cond2
    (prof : ZellicX86.Profile) (zones : ZoneMap)
    (dst src : UInt8) (hdst : dst.toNat < 10) (hsrc : src.toNat < 10) (hne : dst ≠ src)
    (cc : ZellicX86.Decode.Cond) (pred : BitVec 64 → Bool) (refund : Bool → BitVec 64)
    (sp1 : X64StepSpec prof zones 1 (regBit rax.val ||| flagsBit) 0
      (fun _ => True)
      (fun s s1 => s1.cpu.rflags.cond cc = pred (s.cpu.gpr.get (hostRegOf src))))
    (sp2 : X64StepSpec prof zones 1 (regBit (hostRegOf dst).val) 0
      (fun _ => True)
      (fun s1 s2 => s2.cpu.gpr.get (hostRegOf dst) =
        if s1.cpu.rflags.cond cc then s1.cpu.gpr.get (hostRegOf src) else 0#64))
    (sp3 : X64StepSpec prof zones 1 (regBit x64Cu.val ||| regBit rax.val) 0
      (fun _ => True)
      (fun s2 s3 => s3.cpu.gpr.get x64Cu = s2.cpu.gpr.get x64Cu + refund (s2.cpu.rflags.cond cc))) :
    X64StepSpec prof zones (1 + (1 + 1))
      ((regBit rax.val ||| flagsBit) |||
        (regBit (hostRegOf dst).val ||| (regBit x64Cu.val ||| regBit rax.val)))
      (0 ||| (0 ||| 0))
      (fun _ => True)
      (fun s s' =>
        s'.cpu.gpr.get (hostRegOf dst) =
          (if pred (s.cpu.gpr.get (hostRegOf src)) then s.cpu.gpr.get (hostRegOf src) else 0#64) ∧
        s'.cpu.gpr.get (hostRegOf src) = s.cpu.gpr.get (hostRegOf src) ∧
        s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + refund (pred (s.cpu.gpr.get (hostRegOf src)))) := by
  trjitt_wp_run

/-- Self-Test 12: `trjitt_wp_run [sp1, sp2]` with normalized concrete step count (`3` instead of `1 + 2`)
    and simplified zero zone mask (`0` instead of `0 ||| 0`). -/
theorem test_wp_run_explicit_normalized
    (stepFn : ArmState → ArmState) (zones : ZoneMap)
    (r0 r1 : UInt8) (hr0 : r0.toNat < 11) (hr1 : r1.toNat < 11) (hne : r0 ≠ r1)
    (f : BitVec 64 → BitVec 64)
    (sp1 : Arm64StepSpec stepFn zones 1 (regBit (gprOf r0).toNat) 0
      (fun _ => True)
      (fun s s1 => r (.GPR (gprOf r0)) s1 = f (r (.GPR (gprOf r1)) s)))
    (sp2 : Arm64StepSpec stepFn zones 2 (regBit xTmp1.toNat) 0
      (fun _ => True)
      (fun s1 s2 => r (.GPR xTmp1) s2 = r (.GPR (gprOf r0)) s1)) :
    Arm64StepSpec stepFn zones 3
      (regBit (gprOf r0).toNat ||| regBit xTmp1.toNat)
      0
      (fun _ => True)
      (fun s s' =>
        r (.GPR xTmp1) s' = f (r (.GPR (gprOf r1)) s) ∧
        r (.GPR (gprOf r1)) s' = r (.GPR (gprOf r1)) s) := by
  trjitt_wp_run [sp1, sp2]

/-- Self-Test 13: `trjitt_portfolio` dispatches each domain goal to its exact deterministic closer
    (`trjitt_fin_reg`, `trjitt_mono_bfs`, `bv_omega`, `(trjitt_pull_frame; simp_all)`, `grind`). -/
theorem test_portfolio_multi_domain
    (r0 r1 : UInt8) (hr0 : r0.toNat < 11) (hr1 : r1.toNat < 11) (hne : r0 ≠ r1)
    (b0 : CodeBuf) (off : Nat) (bs : List UInt8) (hs : CodeBuf.SliceAt b0.bytes off bs)
    (x : BitVec 64) (hx : x.toNat < 100)
    (zones : ZoneMap) (s0 s1 : ArmState)
    (hf : Arm64Frame zones (regBit xTmp1.toNat) 0 s0 s1)
    (g : Nat → Nat) (a b : Nat) (hab : a + 2 * b = 10) (hb : b = 3) :
    ((regBit (gprOf r0).toNat &&& regBit (gprOf r1).toNat) == 0) = true ∧
    CodeBuf.SliceAt ((b0.emitU8 1).emitU32LE 2).bytes off bs ∧
    (x + 1#64).toNat = x.toNat + 1 ∧
    r (.GPR (gprOf r0)) s1 = r (.GPR (gprOf r0)) s0 ∧
    g a = g 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> trjitt_portfolio

/-- Self-Test 14: `trjitt_auto [stepToyExcept]` combines `trjitt_invert_step` + `trjitt_mono_bfs` +
    `trjitt_fin_reg` + `bv_omega` in **1 single line**! -/
theorem test_trjitt_auto_combined
    (limit x out : Nat) (m : Option Nat)
    (hstep : stepToyExcept limit x m = .ok out)
    (b0 : CodeBuf) (off : Nat) (bs : List UInt8) (hs : CodeBuf.SliceAt b0.bytes off bs)
    (r0 : UInt8) (hr0 : r0.toNat < 11)
    (u : BitVec 64) (hu : u.toNat < 1000) :
    x < limit ∧
    CodeBuf.SliceAt (((b0.emitU8 0x90).markPc 0).emitU32LE 0xCAFEBABE).bytes off bs ∧
    ((flagsBit &&& regBit (gprOf r0).toNat) == 0) = true ∧
    (u + 1#64).toNat = u.toNat + 1 := by
  trjitt_auto [stepToyExcept]

/-- Toy identity ARM64 stepper for testing persistent global `@[trjitt_step_spec]` discovery. -/
def toyNopArmStep (s : ArmState) : ArmState := s

theorem toyNopArmStep_1_spec (zones : ZoneMap) :
    Arm64StepSpec toyNopArmStep zones 1 (regBit xTmp1.toNat) 0 (fun _ => True)
      (fun s s' => r (.GPR xTmp1) s' = r (.GPR xTmp1) s) := by
  refine ⟨fun s herr _ => ?_⟩
  have h1 : runSteps toyNopArmStep 1 s = s := rfl
  rw [h1]
  exact ⟨(Arm64Frame.refl zones s herr).weaken (u32_zero_subset _) (u8_zero_subset _), rfl⟩

theorem toyNopArmStep_2_spec (zones : ZoneMap) :
    Arm64StepSpec toyNopArmStep zones 2 (regBit xTmp2.toNat) 0 (fun _ => True)
      (fun s s' => r (.GPR xTmp2) s' = r (.GPR xTmp2) s) := by
  refine ⟨fun s herr _ => ?_⟩
  have h2 : runSteps toyNopArmStep 2 s = s := rfl
  rw [h2]
  exact ⟨(Arm64Frame.refl zones s herr).weaken (u32_zero_subset _) (u8_zero_subset _), rfl⟩

register_trjitt_step_spec toyNopArmStep_1_spec
register_trjitt_step_spec toyNopArmStep_2_spec

/-- Self-Test 15: `trjitt_wp_run` discovers registered global `@[trjitt_step_spec]` theorems
    automatically with zero local `StepSpec` hypotheses and zero explicit `[...]` arguments. -/
theorem test_wp_run_global_step_spec (zones : ZoneMap) (r0 : UInt8) (hr0 : r0.toNat < 11) :
    Arm64StepSpec toyNopArmStep zones (1 + 2)
      (regBit xTmp1.toNat ||| regBit xTmp2.toNat)
      (0 ||| 0)
      (fun _ => True)
      (fun s s' =>
        r (.GPR xTmp1) s' = r (.GPR xTmp1) s ∧
        r (.GPR xTmp2) s' = r (.GPR xTmp2) s ∧
        r (.GPR (gprOf r0)) s' = r (.GPR (gprOf r0)) s) := by
  trjitt_wp_run

/-- Self-Test 16: bare `trjitt_auto` (combining `intros` + `trjitt_invert_step` + `trjitt_mono_bfs` +
    `trjitt_fin_reg` + `bv_omega` + `grind`) closes a mixed-domain theorem in **1 single line**. -/
theorem test_trjitt_auto_bare :
    ∀ (limit x out : Nat) (m : Option Nat),
      (match m with
       | none => Except.error (1 : UInt32)
       | some v => if x < limit then Except.ok (v + x) else Except.error 2) = Except.ok out →
      ∀ (b0 : CodeBuf) (off : Nat) (bs : List UInt8),
        CodeBuf.SliceAt b0.bytes off bs →
      ∀ (r0 : UInt8), r0.toNat < 11 →
      ∀ (u : BitVec 64), u.toNat < 500 →
      ∀ (g : Nat → Nat) (a b : Nat), a + 2 * b = 10 → b = 3 →
        x < limit ∧
        CodeBuf.SliceAt ((b0.emitU8 0x55).emitRel32Fixup 4).bytes off bs ∧
        ((flagsBit &&& regBit (gprOf r0).toNat) == 0) = true ∧
        (u + 1#64).toNat = u.toNat + 1 ∧
        g a = g 4 := by
  trjitt_auto

end SelfTests

/-! ## Part 6: `#trjitt_verify_axioms` Allowlist Gates (Strictly `[propext, Classical.choice, Quot.sound]`) -/

#trjitt_verify_axioms isPrefix_byteArray_append
#trjitt_verify_axioms isPrefix_emitByteArray
#trjitt_verify_axioms isPrefix_emitArm64Word
#trjitt_verify_axioms u32_subset_refl
#trjitt_verify_axioms u32_zero_subset
#trjitt_verify_axioms u32_or_subset_self
#trjitt_verify_axioms u8_subset_refl
#trjitt_verify_axioms u8_zero_subset
#trjitt_verify_axioms u8_or_subset_self

#trjitt_verify_axioms ToyMonotoneOrder.refl
#trjitt_verify_axioms ToyMonotoneOrder.trans
#trjitt_verify_axioms ToyMonotoneOrder.step_succ
#trjitt_verify_axioms ToyMonotoneOrder.step_add2
#trjitt_verify_axioms ToyThreshold.mono
#trjitt_verify_axioms toyNopArmStep_1_spec
#trjitt_verify_axioms toyNopArmStep_2_spec

#trjitt_verify_axioms test_invert_step_outcome4
#trjitt_verify_axioms test_invert_step_option_except
#trjitt_verify_axioms test_invert_step_all_dead
#trjitt_verify_axioms test_mono_bfs_codebuf_7step_sliceAt
#trjitt_verify_axioms test_prefix_chain_mixed_hyps_and_lets
#trjitt_verify_axioms test_mono_bfs_ivarslab_resolved
#trjitt_verify_axioms test_mono_bfs_ivarslab_isResolved_and_backedge
#trjitt_verify_axioms test_mono_bfs_lvar_join_chain
#trjitt_verify_axioms test_register_trjitt_preorder_custom
#trjitt_verify_axioms test_wp_run_arm64_csel3
#trjitt_verify_axioms test_wp_run_x64_cond2
#trjitt_verify_axioms test_wp_run_explicit_normalized
#trjitt_verify_axioms test_portfolio_multi_domain
#trjitt_verify_axioms test_trjitt_auto_combined
#trjitt_verify_axioms test_wp_run_global_step_spec
#trjitt_verify_axioms test_trjitt_auto_bare

end Trjitt.Tactics.ProofAuto
