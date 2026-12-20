import Lean
import Trjitt.AxiomGate
import Trjitt.Tactics.ProofAuto

/-!
# Lightweight Footprint Congruence, `@[trjitt_autocong]`, & Loop `@[congr]` (`Trjitt.Tactics.AutoCong`)

Eliminates manual `have hcongr := ...; rw [hcongr]` boilerplate on wide compiler/machine state
structures (`PackedIrProg`, `PackedIrState`, `VmState`, `CodeBuf`, `IVarSlab`, `LVarU16Slab`,
`GenTable`, `PotentialArena11`, `ArmState`, `ZellicX86.State`) and enables domain-injecting
loop simplification (`0 sorry`, `0` custom `axiom`, `0 bv_decide`, `0 native_decide`,
`0 Lean.ofReduceBool`, strictly `[propext, Classical.choice, Quot.sound]` gated by
`#trjitt_verify_axioms`):

1. **Extensible Footprint-Congruence Registry & Tactic (`@[trjitt_cong]`, `register_trjitt_cong`, `trjitt_congr`):**
   - Persistent `DiscrTree`-indexed (`instanceExtension`) registry of congruence rules concluding
     `f a₁..aₙ = f b₁..bₙ` or `P a₁..aₙ ↔ P b₁..bₙ` (working both in-module and across `.olean`
     imports without `[init]` failures).
   - `runTrjittCongr (maxDepth : Nat := 8) : TacticM Bool` and `elab "trjitt_congr" : tactic`:
     applies registered footprint congruence rules first (never demanding whole-struct `s₁ = s₂`!),
     falls back to smart argument-wise `congr` when no rule is registered, and discharges projection
     subgoals via `rfl`, `assumption`, `trjitt_fin_reg`, `trjitt_mono_bfs`, `trjitt_pull_frame`,
     `omega`, `bv_omega`, recursive `trjitt_congr`, and contextual simplification.
   - `runTrjittPortfolioWithCongr : TacticM (Option (TSyntax `tactic))` and `trjitt_crush_core`:
     combines `ProofAuto.runTrjittPortfolioCloser` with `trjitt_congr`, returning checked surface
     `TSyntax `tactic` suggestions ready for `waterfall?` integration.
2. **Lightweight Auto-Congruence Generator (`#trjitt_autocong foo` & `@[trjitt_autocong]`):**
   - Inspects `foo`'s `ConstantInfo.defnInfo` value in `MetaM`, normalizing structure projection
     constants (`S.field x`), single-constructor structure matchers (`match s with | ⟨...⟩ => ...`),
     constructor projection reductions (`(S.mk ...).field`), and bounded non-recursive helper calls.
   - Computes the exact subset of non-`Prop`, non-dependent fields projected from each structure
     parameter (`0` hypotheses for unused/phantom parameters, exact projected fields when only
     projected, conservative `s₁ = s₂` if the whole struct escapes to an opaque/recursive callee).
   - Synthesizes and proves `foo.autocong` directly in `MetaM`, installs it in the kernel via
     `addDecl (.thmDecl ...)`, and registers it in `@[trjitt_cong]`.
3. **Domain-Injecting Higher-Order Loop `@[congr]` Rules:**
   - `list_foldl_mem_congr`, `list_map_mem_congr`, `array_foldl_mem_congr` (`@[congr high]`),
     `array_map_mem_congr`, `nat_fold_lt_congr`, and `nat_foldRev_lt_congr`, tagged with both
     `@[congr]` and `@[trjitt_cong]`, injecting `x ∈ xs` / `i < n` into `simp` and `trjitt_congr`.
4. **Pre-Derived `#trjitt_autocong` Library & Axiom-Gated Self-Tests:**
   - Pre-derived `.autocong` theorems across `PackedIrProg`, `PackedIrState`, `VmState`,
     `IVarSlab`, `LVarU16Slab`, `GenTable`, `PotentialArena11`, and `CodeBuf`, plus 16 self-tests
     all gated by `#trjitt_verify_axioms`.
-/

namespace Trjitt.Tactics.AutoCong

open Lean Elab Tactic Command Meta
open Trjitt.Ir
open Trjitt.Sbpf
open Trjitt.ArenaSlabs
open Trjitt.Tactics.FrameSpec
open Trjitt.Tactics.StepWp
open Trjitt.Tactics.ProofAuto

/-! ## Part 1: Persistent `DiscrTree`-Indexed Footprint-Congruence Registry (`@[trjitt_cong]`) -/

section CongRegistry

/-- Canonical `Expr` encoding of a `Lean.Name` for `DiscrTree`-indexed instance queries. -/
private def encodeNameExpr : Name → Expr
  | .anonymous => mkConst ``Lean.Name.anonymous
  | .str p s   => mkApp2 (mkConst ``Lean.Name.str) (encodeNameExpr p) (mkStrLit s)
  | .num p n   => mkApp2 (mkConst ``Lean.Name.num) (encodeNameExpr p) (mkNatLit n)

/-- Inverse decoder for `encodeNameExpr`. -/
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

/-- Persistent `ScopedEnvExtension` (`instanceExtension` `DiscrTree`) entry for `@[trjitt_cong]`. -/
class TrjittCongTag (fnHead thmName : Name) : Prop where
  mk ::

/-- Extract the head constant name of an expression (supporting both constant applications
    and `.proj structName idx _` projections via the structure's projection function name). -/
private def extractExprHead? (e : Expr) : MetaM (Option Name) := do
  let e := e.consumeMData
  match e with
  | .proj structName idx _ =>
    let env ← getEnv
    if isStructure env structName then
      let sInfo := getStructureInfo env structName
      if idx < sInfo.fieldNames.size then
        if let some fi := getFieldInfo? env structName sInfo.fieldNames[idx]! then
          return some fi.projFn
        return some (structName ++ sInfo.fieldNames[idx]!)
    return none
  | _ =>
    return e.getAppFn.constName?

/-- Extract the matching head constant `f` from an `Eq` (`f a₁.. = f b₁..`) or
    `Iff` (`P a₁.. ↔ P b₁..`) conclusion. -/
private def extractCongConclusionHead? (concl : Expr) : MetaM (Option Name) := do
  let c := concl.consumeMData
  let pair? : Option (Expr × Expr) :=
    if let some (_, lhs, rhs) := c.eq? then some (lhs, rhs)
    else if let some (lhs, rhs) := c.iff? then some (lhs, rhs)
    else none
  let some (lhs, rhs) := pair? | return none
  let some h1 ← extractExprHead? lhs | return none
  let some h2 ← extractExprHead? rhs | return none
  if h1 == h2 then return some h1 else return none

/-- Query all registered `@[trjitt_cong]` congruence theorems indexed under `fnHead`. -/
def getRegisteredCongRules (fnHead : Name) : MetaM (Array Name) := do
  let m ← mkFreshExprMVar (mkConst ``Name)
  let query ← mkAppM ``TrjittCongTag #[encodeNameExpr fnHead, m]
  let insts ← Meta.SynthInstance.getInstances query
  let mut out : Array Name := #[]
  let mut seen : NameSet := {}
  for inst in insts do
    let ty ← inferType inst.val
    let args := ty.getAppArgs
    if args.size == 2 then
      if let (some fh, some thm) := (decodeNameExpr? args[0]!, decodeNameExpr? args[1]!) then
        if fh == fnHead && !seen.contains thm then
          seen := seen.insert thm
          out := out.push thm
  return out

/-- Register a congruence theorem concluding `f a₁..aₙ = f b₁..bₙ` or `P a₁..aₙ ↔ P b₁..bₙ`
    persistently in the `@[trjitt_cong]` `DiscrTree` registry. -/
def registerCongDecl (declName : Name) : MetaM Unit := do
  let info ← getConstInfo declName
  let fnHead ← forallTelescope info.type fun _ body => do
    let some h ← extractCongConclusionHead? body
      | throwError "trjitt_cong: conclusion of `{declName}` must be `f a₁.. = f b₁..` or `P a₁.. ↔ P b₁..`, got {body}"
    return h
  let instName := `_trjitt_cong ++ declName
  if (← getEnv).contains instName then return
  let ty ← mkAppM ``TrjittCongTag #[encodeNameExpr fnHead, encodeNameExpr declName]
  let val ← mkAppOptM ``TrjittCongTag.mk #[encodeNameExpr fnHead, encodeNameExpr declName]
  addDecl <| .thmDecl { name := instName, levelParams := [], type := ty, value := val }
  Meta.addInstance instName .global 100

/-- Command helper mirroring `@[trjitt_cong]` (works both in-module and cross-module). -/
elab "register_trjitt_cong " id:ident : command => do
  let nm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM <| registerCongDecl nm

/-- `@[trjitt_cong]` attribute registering a footprint congruence theorem for `trjitt_congr`. -/
initialize registerBuiltinAttribute {
  name := `trjitt_cong
  descr := "Register a footprint congruence rule (`f a.. = f b..` or `P a.. ↔ P b..`) for `trjitt_congr`"
  add := fun decl _ kind => do
    if kind != .global then
      throwError "attribute `[trjitt_cong]` must be global"
    MetaM.run' (registerCongDecl decl)
}

end CongRegistry

/-! ## Part 2: Lightweight Auto-Congruence Generator (`#trjitt_autocong` & `@[trjitt_autocong]`) -/

section AutoCongGenerator

/-- Detected footprint of a single value parameter of a definition. -/
inductive ParamFootprint where
  /-- Parameter does not occur in the reduced body (0 hypotheses needed). -/
  | unused
  /-- Structure parameter accessed exclusively via the listed non-`Prop`, non-dependent field indices. -/
  | fields (structName : Name) (fieldIdxs : Array Nat)
  /-- Non-structure parameter or structure parameter used whole / escaping to an opaque callee. -/
  | whole
  deriving Repr, Inhabited, BEq

/-- Classification of each parameter binder in `foo`'s type. -/
private inductive ParamKind where
  /-- Shared parameter (`Sort`, `instImplicit`, non-dependent `Prop`, or type-referenced by a later non-`Prop` param / return type). -/
  | shared
  /-- `Prop` parameter whose type mentions an earlier duplicated parameter (`h₁`, `h₂`, 0 eq hyps). -/
  | depProp
  /-- Duplicated value parameter (`x₁`, `x₂`) with analyzed footprint. -/
  | value (fp : ParamFootprint)
  deriving Repr, Inhabited

/-- Fast syntactic check whether `e` contains any free variable from `targets`. -/
private def containsAnyFVar (e : Expr) (targets : Std.HashSet FVarId) : Bool :=
  if !e.hasFVar then false
  else Option.isSome <| e.find? fun sub =>
    match sub with
    | .fvar fv => targets.contains fv
    | _ => false

/-- Check whether `fnName` is a safe, non-recursive `defnInfo` suitable for targeted unfolding
    during footprint analysis when a candidate struct parameter is passed bare as an argument. -/
private def isUnfoldableHelper (env : Environment) (fnName : Name) (callStack : NameSet) : Bool :=
  if callStack.contains fnName then false
  else if fnName == ``ite || fnName == ``dite || fnName == ``cond then false
  else
    match env.find? fnName with
    | some (.defnInfo dval) =>
      if dval.all.length > 1 then false
      else
        let used := dval.value.getUsedConstants
        let isRec := used.any fun c =>
          c == fnName || dval.all.contains c ||
          c == ``WellFounded.fix || c == ``Nat.brecOn || c == ``Nat.rec
        !isRec
    | _ => false

/-- Reduce a constructor projection `.proj structName idx s` when `s` is `S.mk ...`. -/
private def tryReduceStructCtorProj (env : Environment) (structName : Name) (idx : Nat)
    (s : Expr) : Option Expr :=
  let s := s.consumeMData
  let fn := s.getAppFn
  match fn.constName? with
  | none => none
  | some ctorName =>
    match env.find? ctorName with
    | some (.ctorInfo cval) =>
      if cval.induct == structName then
        let args := s.getAppArgs
        let pos := cval.numParams + idx
        if pos < args.size then some args[pos]! else none
      else none
    | _ => none

/-- Check whether `e` is a direct structure constructor application `S.mk ...`. -/
private def isStructCtorApp (env : Environment) (e : Expr) : Bool :=
  let e := e.consumeMData
  match e.getAppFn.constName? with
  | some ctorName =>
    match env.find? ctorName with
    | some (.ctorInfo cval) => isStructure env cval.induct
    | _ => false
  | none => false

/-- Targeted normalization of `foo`'s body with respect to candidate structure parameters:
    - Converts projection function constants (`S.field s`) to `.proj S idx s` and reduces
      constructor projections `(S.mk ...).field_i ↦ a_i`.
    - Expands single-alternative structure matchers (`match s with | ⟨...⟩ => ...`) and
      `S.casesOn` / `S.rec` on target structure FVars or constructor apps into field projections.
    - Zeta-reduces `let` bindings of target FVar aliases or structure constructor literals.
    - Boundedly unfolds non-recursive helper definitions ONLY when a target structure FVar
      appears bare as an argument, recording unfolded helpers for the proof step. -/
private partial def normalizeForFootprint
    (e : Expr)
    (targetFVars : Std.HashSet FVarId)
    (structParams : Std.HashMap FVarId (Name × StructureInfo))
    (callStack : NameSet)
    (depth : Nat)
    (unfolded : NameSet) : MetaM (Expr × NameSet) := do
  if !containsAnyFVar e targetFVars then
    return (e, unfolded)
  let env ← getEnv
  let e := e.consumeMData
  match e with
  | .fvar _ | .bvar _ | .sort _ | .const _ _ | .lit _ | .mvar _ =>
    return (e, unfolded)
  | .mdata _ b =>
    normalizeForFootprint b targetFVars structParams callStack depth unfolded
  | .proj structName idx s =>
    let (s', unf) ← normalizeForFootprint s targetFVars structParams callStack depth unfolded
    if let some reduced := tryReduceStructCtorProj env structName idx s' then
      return (reduced, unf)
    return (.proj structName idx s', unf)
  | .letE n t v b nonDep =>
    let (v', unf1) ← normalizeForFootprint v targetFVars structParams callStack depth unfolded
    -- Zeta-reduce `let` when `v'` is a bare target FVar alias or a struct constructor literal
    let vClean := v'.consumeMData
    let shouldZeta :=
      (match vClean with | .fvar fv => targetFVars.contains fv | _ => false) ||
      isStructCtorApp env vClean
    if shouldZeta then
      normalizeForFootprint (b.instantiate1 v') targetFVars structParams callStack depth unf1
    else
      let (t', unf2) ← normalizeForFootprint t targetFVars structParams callStack depth unf1
      let (b', unf3) ← withLocalDecl n .default t' fun fv => do
        let (bodyNorm, u) ←
          normalizeForFootprint (b.instantiate1 fv) targetFVars structParams callStack depth unf2
        return (bodyNorm.abstract #[fv], u)
      return (.letE n t' v' b' nonDep, unf3)
  | .lam n t b bi =>
    let (t', unf1) ← normalizeForFootprint t targetFVars structParams callStack depth unfolded
    let (b', unf2) ← withLocalDecl n bi t' fun fv => do
      let (bodyNorm, u) ←
        normalizeForFootprint (b.instantiate1 fv) targetFVars structParams callStack depth unf1
      return (bodyNorm.abstract #[fv], u)
    return (.lam n t' b' bi, unf2)
  | .forallE n t b bi =>
    let (t', unf1) ← normalizeForFootprint t targetFVars structParams callStack depth unfolded
    let (b', unf2) ← withLocalDecl n bi t' fun fv => do
      let (bodyNorm, u) ←
        normalizeForFootprint (b.instantiate1 fv) targetFVars structParams callStack depth unf1
      return (bodyNorm.abstract #[fv], u)
    return (.forallE n t' b' bi, unf2)
  | .app .. =>
    -- Head beta reduction first
    if e.isHeadBetaTarget then
      return ← normalizeForFootprint e.headBeta targetFVars structParams callStack depth unfolded
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs

    -- Case A: Structure projection function constant `S.fieldName params... s extra...`
    if let some fnName := fn.constName? then
      if let some projInfo := env.getProjectionFnInfo? fnName then
        if projInfo.numParams < args.size then
          if let some (.ctorInfo cval) := env.find? projInfo.ctorName then
            let structName := cval.induct
            let targetArg := args[projInfo.numParams]!
            let (target', unf1) ←
              normalizeForFootprint targetArg targetFVars structParams callStack depth unfolded
            let baseExpr :=
              match tryReduceStructCtorProj env structName projInfo.i target' with
              | some red => red
              | none => .proj structName projInfo.i target'
            let mut unfAcc := unf1
            let mut extraNorm : Array Expr := #[]
            for i in [projInfo.numParams + 1 : args.size] do
              let (ai', u) ←
                normalizeForFootprint args[i]! targetFVars structParams callStack depth unfAcc
              unfAcc := u
              extraNorm := extraNorm.push ai'
            let res := mkAppN baseExpr extraNorm
            if res.isHeadBetaTarget then
              return ← normalizeForFootprint res.headBeta targetFVars structParams callStack depth unfAcc
            return (res, unfAcc)

    -- Case B: Single-alternative structure matcher (`match s with | ⟨f₀, ...⟩ => ...`)
    if let some mApp ← matchMatcherApp? e then
      if mApp.discrs.size == 1 && mApp.alts.size == 1 then
        let (discr', unf1) ←
          normalizeForFootprint mApp.discrs[0]! targetFVars structParams callStack depth unfolded
        let dClean := discr'.consumeMData
        -- Subcase B1: Discriminee is a bare target structure FVar
        if let .fvar fv := dClean then
          if let some (structName, sInfo) := structParams.get? fv then
            if mApp.altNumParams[0]! == sInfo.fieldNames.size then
              let projs : Array Expr := (List.range sInfo.fieldNames.size).toArray.map fun i =>
                .proj structName i dClean
              let instAlt := (mkAppN mApp.alts[0]! projs).headBeta
              let res := mkAppN instAlt mApp.remaining
              let unf2 := unf1.insert mApp.matcherName
              return ← normalizeForFootprint res targetFVars structParams callStack depth unf2
        -- Subcase B2: Discriminee is a direct structure constructor application `S.mk ...`
        if let some ctorName := dClean.getAppFn.constName? then
          if let some (.ctorInfo cval) := env.find? ctorName then
            if isStructure env cval.induct && mApp.altNumParams[0]! == cval.numFields then
              let cArgs := dClean.getAppArgs
              if cArgs.size == cval.numParams + cval.numFields then
                let fieldArgs := cArgs.extract cval.numParams cArgs.size
                let instAlt := (mkAppN mApp.alts[0]! fieldArgs).headBeta
                let res := mkAppN instAlt mApp.remaining
                let unf2 := unf1.insert mApp.matcherName
                return ← normalizeForFootprint res targetFVars structParams callStack depth unf2

    -- Case C: Direct `S.casesOn` / `S.rec` on a target structure FVar or constructor app
    if let some fnName := fn.constName? then
      let baseStruct := fnName.getPrefix
      if (fnName == baseStruct ++ `casesOn || fnName == baseStruct ++ `rec) &&
          isStructure env baseStruct then
        let sInfo := getStructureInfo env baseStruct
        let ctorVal := getStructureCtor env baseStruct
        -- Layout of `S.casesOn` / `S.rec`: `[params..., motive, major, minor, remaining...]`
        let majorPos := ctorVal.numParams + 1
        let minorPos := ctorVal.numParams + 2
        if minorPos < args.size then
          let (major', unf1) ←
            normalizeForFootprint args[majorPos]! targetFVars structParams callStack depth unfolded
          let mClean := major'.consumeMData
          let rem := args.extract (minorPos + 1) args.size
          if let .fvar fv := mClean then
            if let some (sName, _) := structParams.get? fv then
              if sName == baseStruct then
                let projs : Array Expr := (List.range sInfo.fieldNames.size).toArray.map fun i =>
                  .proj baseStruct i mClean
                let res := mkAppN ((mkAppN args[minorPos]! projs).headBeta) rem
                return ← normalizeForFootprint res targetFVars structParams callStack depth unf1
          if let some ctorName := mClean.getAppFn.constName? then
            if ctorName == ctorVal.name then
              let cArgs := mClean.getAppArgs
              if cArgs.size == ctorVal.numParams + ctorVal.numFields then
                let fieldArgs := cArgs.extract ctorVal.numParams cArgs.size
                let res := mkAppN ((mkAppN args[minorPos]! fieldArgs).headBeta) rem
                return ← normalizeForFootprint res targetFVars structParams callStack depth unf1

    -- Case D: Bounded unfolding of non-recursive helper when a target struct FVar is passed bare
    if depth > 0 then
      if let .const fnName lvls := fn then
        let hasBareStructArg := args.any fun a =>
          match a.consumeMData with
          | .fvar fv => structParams.contains fv
          | _ => false
        if hasBareStructArg && isUnfoldableHelper env fnName callStack then
          if let some (.defnInfo dval) := env.find? fnName then
            if dval.levelParams.length == lvls.length then
              let bodyVal := dval.value.instantiateLevelParams dval.levelParams lvls
              let appExpanded := (mkAppN bodyVal args).headBeta
              let unf2 := unfolded.insert fnName
              return ← normalizeForFootprint appExpanded targetFVars structParams
                (callStack.insert fnName) (depth - 1) unf2

    -- Case E: Generic application — normalize function and each argument
    let (fn', unf0) ← normalizeForFootprint fn targetFVars structParams callStack depth unfolded
    let mut unfAcc := unf0
    let mut args' : Array Expr := Array.mkEmpty args.size
    for a in args do
      let (a', u) ← normalizeForFootprint a targetFVars structParams callStack depth unfAcc
      unfAcc := u
      args' := args'.push a'
    let res := mkAppN fn' args'
    if res.isHeadBetaTarget then
      return ← normalizeForFootprint res.headBeta targetFVars structParams callStack depth unfAcc
    return (res, unfAcc)

/-- Mutable accumulator for walking normalized expression footprints. -/
private structure FootprintScanState where
  projected : Std.HashMap FVarId (Array Nat) := {}
  escaped   : Std.HashSet FVarId := {}

/-- Walk normalized `body` and collect exact `.proj S idx (.fvar fv)` indices vs bare `.fvar fv` escapes. -/
private partial def scanFootprints
    (e : Expr)
    (targetFVars : Std.HashSet FVarId)
    (structParams : Std.HashMap FVarId (Name × StructureInfo))
    (st : FootprintScanState) : FootprintScanState :=
  if !containsAnyFVar e targetFVars then st
  else
    let e := e.consumeMData
    match e with
    | .proj structName idx (.fvar fv) =>
      match structParams.get? fv with
      | some (sName, _) =>
        if sName == structName then
          let cur := st.projected.getD fv #[]
          let cur' := if cur.contains idx then cur else cur.push idx
          { st with projected := st.projected.insert fv cur' }
        else
          { st with escaped := st.escaped.insert fv }
      | none =>
        if targetFVars.contains fv then { st with escaped := st.escaped.insert fv }
        else st
    | .proj _ _ s =>
      scanFootprints s targetFVars structParams st
    | .fvar fv =>
      if targetFVars.contains fv then { st with escaped := st.escaped.insert fv }
      else st
    | .app f a =>
      let st1 := scanFootprints f targetFVars structParams st
      scanFootprints a targetFVars structParams st1
    | .lam _ t b _ =>
      let st1 := scanFootprints t targetFVars structParams st
      scanFootprints b targetFVars structParams st1
    | .forallE _ t b _ =>
      let st1 := scanFootprints t targetFVars structParams st
      scanFootprints b targetFVars structParams st1
    | .letE _ t v b _ =>
      let st1 := scanFootprints t targetFVars structParams st
      let st2 := scanFootprints v targetFVars structParams st1
      scanFootprints b targetFVars structParams st2
    | .mdata _ b =>
      scanFootprints b targetFVars structParams st
    | _ => st

/-- Count how many non-`Prop` direct fields a structure has (used to keep 1-data-field wrappers
    like `UInt64`, `ByteArray`, `Array`, `BitVec`, `Fin`, `String` as whole-value equalities
    whenever their sole data field is read). -/
private def countNonPropFields (sExpr : Expr) (_structName : Name) (sInfo : StructureInfo) :
    MetaM Nat := do
  let mut cnt := 0
  for fieldName in sInfo.fieldNames do
    try
      let p ← mkProjection sExpr fieldName
      let pTy ← inferType p
      if !(← isProp pTy) then
        cnt := cnt + 1
    catch _ =>
      cnt := cnt + 1
  return cnt

/-- Filter projected field indices for `sExpr : structName` to strictly non-`Prop`, non-dependent
    fields. Returns `none` if any projected non-`Prop` field has a type depending on `sExpr`
    (in which case we conservatively fall back to whole-struct `s₁ = s₂`). -/
private def filterProjectableFields (sExpr : Expr) (sFVar : FVarId)
    (_structName : Name) (sInfo : StructureInfo) (rawIdxs : Array Nat) :
    MetaM (Option (Array Nat)) := do
  let mut kept : Array Nat := #[]
  for idx in rawIdxs do
    if idx ≥ sInfo.fieldNames.size then
      return none
    let fieldName := sInfo.fieldNames[idx]!
    let proj ← try mkProjection sExpr fieldName catch _ => return none
    let projTy ← instantiateMVars (← inferType proj)
    if ← isProp projTy then
      -- Proof-irrelevant `Prop` invariant fields never need equality hypotheses
      continue
    if containsAnyFVar projTy (({} : Std.HashSet FVarId).insert sFVar) then
      -- Dependent non-`Prop` field: homogeneous `s₁.f = s₂.f` would not typecheck
      return none
    kept := kept.push idx
  return some (kept.qsort (· < ·))

/-- Analyze parameter classifications and exact footprints for `declName`. -/
private def analyzeDeclFootprints (declName : Name) :
    MetaM (List Name × Array ParamKind × NameSet × Bool) := do
  let info ← getConstInfo declName
  let some defnVal := info.value?
    | throwError "trjitt_autocong: `{declName}` has no defining body (must be a `def`/`abbrev`)"
  let env ← getEnv
  forallTelescope info.type fun params retTy => do
    let isPropRet := (← whnf retTy).isProp
    let n := params.size
    -- Backward dependency pass: determine `shared` vs `depProp` vs duplicated `value` params
    let mut isShared : Array Bool := Array.replicate n false
    let mut isPropParam : Array Bool := Array.replicate n false
    for i in [0 : n] do
      let ty ← instantiateMVars (← inferType params[i]!)
      isPropParam := isPropParam.set! i (← isProp ty)
      if containsAnyFVar retTy (({} : Std.HashSet FVarId).insert params[i]!.fvarId!) then
        isShared := isShared.set! i true
    for k in [0 : n] do
      let i := n - 1 - k
      let x := params[i]!
      let ty ← instantiateMVars (← inferType x)
      let bi ← x.fvarId!.getBinderInfo
      let tyWhnf ← whnf ty
      if tyWhnf.isSort || bi == .instImplicit then
        isShared := isShared.set! i true
      -- If param `i` is not a `Prop` (or is already shared), any earlier param occurring in its
      -- type must also be shared so that duplicated parameters share identical types.
      if isShared[i]! || !isPropParam[i]! then
        for j in [0 : i] do
          if containsAnyFVar ty (({} : Std.HashSet FVarId).insert params[j]!.fvarId!) then
            isShared := isShared.set! j true
    -- Non-dependent `Prop` params can remain shared; dependent `Prop` params duplicate into `h₁, h₂`
    let mut isDepProp : Array Bool := Array.replicate n false
    for i in [0 : n] do
      if isPropParam[i]! && !isShared[i]! then
        let ty ← instantiateMVars (← inferType params[i]!)
        let mut dependsOnDup := false
        for j in [0 : i] do
          if !isShared[j]! && !isPropParam[j]! then
            if containsAnyFVar ty (({} : Std.HashSet FVarId).insert params[j]!.fvarId!) then
              dependsOnDup := true
              break
        if dependsOnDup then
          isDepProp := isDepProp.set! i true
        else
          isShared := isShared.set! i true

    -- Collect candidate value parameters and identify structure parameters
    let mut targetFVars : Std.HashSet FVarId := {}
    let mut structParams : Std.HashMap FVarId (Name × StructureInfo) := {}
    for i in [0 : n] do
      if !isShared[i]! && !isDepProp[i]! then
        let x := params[i]!
        targetFVars := targetFVars.insert x.fvarId!
        let tyWhnf ← whnf (← inferType x)
        if let some sName := tyWhnf.getAppFn.constName? then
          if isStructure env sName then
            structParams := structParams.insert x.fvarId! (sName, getStructureInfo env sName)

    -- Apply definition value to `params` and normalize wrt candidate structure parameters
    let appliedBody := (mkAppN defnVal params).headBeta
    let (normBody, unfoldedHelpers) ←
      normalizeForFootprint appliedBody targetFVars structParams (({} : NameSet).insert declName) 4 {}
    let scan := scanFootprints normBody targetFVars structParams {}

    -- Assemble per-parameter `ParamKind`
    let mut kinds : Array ParamKind := Array.mkEmpty n
    for i in [0 : n] do
      if isShared[i]! then
        kinds := kinds.push .shared
      else if isDepProp[i]! then
        kinds := kinds.push .depProp
      else
        let x := params[i]!
        let fv := x.fvarId!
        if scan.escaped.contains fv then
          kinds := kinds.push (.value .whole)
        else
          match structParams.get? fv with
          | some (sName, sInfo) =>
            let rawIdxs := scan.projected.getD fv #[]
            if rawIdxs.isEmpty then
              kinds := kinds.push (.value .unused)
            else
              match ← filterProjectableFields x fv sName sInfo rawIdxs with
              | none =>
                kinds := kinds.push (.value .whole)
              | some cleanIdxs =>
                if cleanIdxs.isEmpty then
                  -- Only `Prop` fields were projected
                  kinds := kinds.push (.value .unused)
                else
                  let nonPropCnt ← countNonPropFields x sName sInfo
                  if nonPropCnt ≤ 1 then
                    -- Single-data-field wrapper (`UInt64`, `ByteArray`, `Array`, `Fin`, etc.)
                    kinds := kinds.push (.value .whole)
                  else
                    kinds := kinds.push (.value (.fields sName cleanIdxs))
          | none =>
            -- Non-structure parameter: if never seen in normalized body, 0 hypotheses needed!
            kinds := kinds.push (.value .unused)
    return (info.levelParams, kinds, unfoldedHelpers, isPropRet)

/-- Replace every `.fields` footprint in `kinds` with `.whole` (used as a safe fallback if a
    field-wise proof fails on an exotic dependent definition). -/
private def widenKindsToWhole (kinds : Array ParamKind) : Array ParamKind :=
  kinds.map fun
    | .value (.fields _ _) => .value .whole
    | k => k

/-- CPS helper adding explicit congruence equality hypotheses and finalizing the `∀` type. -/
private partial def buildAutoCongAddHyps (fnConst : Expr) (isPropRet : Bool)
    (lhsArgs rhsArgs : Array Expr) (fieldPairs : Array (Nat × Nat))
    (eqSpecs : Array (Name × Expr × Expr))
    (k : Nat) (curFVars : Array Expr) (hypPos : Array Nat) :
    MetaM (Expr × Nat × Array (Nat × Nat) × Array Nat) := do
  if k ≥ eqSpecs.size then
    let lhsCall := mkAppN fnConst lhsArgs
    let rhsCall := mkAppN fnConst rhsArgs
    let concl ←
      if isPropRet then
        pure (mkApp2 (mkConst ``Iff) lhsCall rhsCall)
      else
        mkEq lhsCall rhsCall
    let fullTy ← mkForallFVars curFVars concl
    return (fullTy, curFVars.size, fieldPairs, hypPos)
  else
    let (hName, lExpr, rExpr) := eqSpecs[k]!
    let hTy ← mkEq lExpr rExpr
    withLocalDecl hName .default hTy fun hFv =>
      buildAutoCongAddHyps fnConst isPropRet lhsArgs rhsArgs fieldPairs eqSpecs
        (k + 1) (curFVars.push hFv) (hypPos.push curFVars.size)

/-- CPS helper duplicating parameters into the congruence telescope according to `kinds`. -/
private partial def buildAutoCongParams (env : Environment) (fnConst : Expr)
    (origParams : Array Expr) (kinds : Array ParamKind) (isPropRet : Bool)
    (i : Nat) (allFVars lhsArgs rhsArgs : Array Expr)
    (pairSubstLhs pairSubstRhs : Array (FVarId × Expr))
    (fieldPairs : Array (Nat × Nat))
    (eqSpecs : Array (Name × Expr × Expr)) :
    MetaM (Expr × Nat × Array (Nat × Nat) × Array Nat) := do
  if i ≥ origParams.size then
    buildAutoCongAddHyps fnConst isPropRet lhsArgs rhsArgs fieldPairs eqSpecs 0 allFVars #[]
  else
    let orig := origParams[i]!
    let origDecl ← orig.fvarId!.getDecl
    let origName := origDecl.userName
    let origBi := origDecl.binderInfo
    let substExpr (pairs : Array (FVarId × Expr)) (e : Expr) : Expr :=
      pairs.foldl (fun acc (fv, repl) => acc.replaceFVarId fv repl) e
    let tyLhs := substExpr pairSubstLhs origDecl.type
    let tyRhs := substExpr pairSubstRhs origDecl.type
    match kinds[i]! with
    | .shared =>
      let newBi := if origBi == .instImplicit then .instImplicit else .implicit
      withLocalDecl origName newBi tyLhs fun fv =>
        buildAutoCongParams env fnConst origParams kinds isPropRet
          (i + 1) (allFVars.push fv) (lhsArgs.push fv) (rhsArgs.push fv)
          (pairSubstLhs.push (orig.fvarId!, fv))
          (pairSubstRhs.push (orig.fvarId!, fv))
          fieldPairs eqSpecs
    | .depProp =>
      let n1 := Name.mkSimple s!"{origName}₁"
      let n2 := Name.mkSimple s!"{origName}₂"
      withLocalDecl n1 .implicit tyLhs fun fv1 =>
        withLocalDecl n2 .implicit tyRhs fun fv2 =>
          buildAutoCongParams env fnConst origParams kinds isPropRet
            (i + 1) (allFVars.push fv1 |>.push fv2) (lhsArgs.push fv1) (rhsArgs.push fv2)
            (pairSubstLhs.push (orig.fvarId!, fv1))
            (pairSubstRhs.push (orig.fvarId!, fv2))
            fieldPairs eqSpecs
    | .value fp =>
      let n1 := Name.mkSimple s!"{origName}₁"
      let n2 := Name.mkSimple s!"{origName}₂"
      withLocalDecl n1 .implicit tyLhs fun fv1 =>
        withLocalDecl n2 .implicit tyRhs fun fv2 => do
          let pos1 := allFVars.size
          let pos2 := allFVars.size + 1
          let allFVars' := allFVars.push fv1 |>.push fv2
          let lhsArgs' := lhsArgs.push fv1
          let rhsArgs' := rhsArgs.push fv2
          let subL' := pairSubstLhs.push (orig.fvarId!, fv1)
          let subR' := pairSubstRhs.push (orig.fvarId!, fv2)
          match fp with
          | .unused =>
            buildAutoCongParams env fnConst origParams kinds isPropRet
              (i + 1) allFVars' lhsArgs' rhsArgs' subL' subR' fieldPairs eqSpecs
          | .whole =>
            let hName := Name.mkSimple s!"h_{origName}"
            buildAutoCongParams env fnConst origParams kinds isPropRet
              (i + 1) allFVars' lhsArgs' rhsArgs' subL' subR' fieldPairs
              (eqSpecs.push (hName, fv1, fv2))
          | .fields sName idxs =>
            let sInfo := getStructureInfo env sName
            let mut eqSpecs' := eqSpecs
            for idx in idxs do
              let fName := sInfo.fieldNames[idx]!
              let p1 ← mkProjection fv1 fName
              let p2 ← mkProjection fv2 fName
              let hName := Name.mkSimple s!"h_{origName}_{fName}"
              eqSpecs' := eqSpecs'.push (hName, p1, p2)
            buildAutoCongParams env fnConst origParams kinds isPropRet
              (i + 1) allFVars' lhsArgs' rhsArgs' subL' subR'
              (fieldPairs.push (pos1, pos2)) eqSpecs'

private def buildAutoCongType (declName : Name) (levelParams : List Name)
    (kinds : Array ParamKind) (isPropRet : Bool) :
    MetaM (Expr × Nat × Array (Nat × Nat) × Array Nat) := do
  let info ← getConstInfo declName
  let env ← getEnv
  let fnConst := mkConst declName (levelParams.map Level.param)
  forallTelescope info.type fun origParams _ =>
    buildAutoCongParams env fnConst origParams kinds isPropRet 0 #[] #[] #[] #[] #[] #[] #[]

/-- Reduce `(S.mk f₀ f₁ ...).field` projection apps in a local hypothesis's LHS and RHS so
    `substVars` sees direct `f₁ᵢ = f₂ᵢ` variable equalities. -/
private def reduceProjEqHyp (mvarId : MVarId) (fv : FVarId) : MetaM MVarId := do
  let newTy? ← mvarId.withContext do
    let some ldecl := (← getLCtx).find? fv | return none
    let ty ← instantiateMVars ldecl.type
    let some (α, lhs, rhs) := ty.consumeMData.eq? | return none
    let redProj (e : Expr) : MetaM Expr := do
      let e := e.consumeMData
      -- First try kernel projection reduction on `.proj`
      if let some r ← reduceProj? e then return r
      -- Otherwise handle projection function app `S.field (S.mk ...)` via `whnfCore` / `env.getProjectionFnInfo?`
      let env ← getEnv
      if let some fnName := e.getAppFn.constName? then
        if let some projInfo := env.getProjectionFnInfo? fnName then
          let args := e.getAppArgs
          if projInfo.numParams < args.size then
            if let some (.ctorInfo cval) := env.find? projInfo.ctorName then
              if let some red := tryReduceStructCtorProj env cval.induct projInfo.i args[projInfo.numParams]! then
                return (mkAppN red (args.extract (projInfo.numParams + 1) args.size)).headBeta
      return e
    let lhs' ← redProj lhs
    let rhs' ← redProj rhs
    if lhs' != lhs || rhs' != rhs then
      return some (mkApp3 (mkConst ``Eq [(← getLevel α)]) α lhs' rhs')
    return none
  match newTy? with
  | some newTy => mvarId.replaceLocalDeclDefEq fv newTy
  | none => return mvarId

/-- Pure-`MetaM` prover for synthesized `foo.autocong` theorems:
    1. `introN` all binders and footprint hypotheses.
    2. `cases` every `.fields` structure pair `(s₁, s₂)` while threading `FVarSubst`.
    3. Reduce `(S.mk ...).field_i = (S.mk ...).field_i` to `f₁ᵢ = f₂ᵢ` via `replaceLocalDeclDefEq`.
    4. `substVars` to unify all projected fields and equal arguments.
    5. Close via `rfl` / `Iff.rfl` (with fallback unfolding `[declName, helpers...]` + `congrCore`). -/
private def proveAutoCongGoal (declName : Name) (unfoldedHelpers : NameSet)
    (thmType : Expr) (totalIntros : Nat) (fieldPairs : Array (Nat × Nat))
    (hypPositions : Array Nat) (isPropRet : Bool) : MetaM (Option Expr) := do
  let saved ← saveState
  try
    let mvar ← mkFreshExprSyntheticOpaqueMVar thmType
    let (introFVars, g0) ← mvar.mvarId!.introN totalIntros
    -- Track FVars to `cases` and equality hypothesis FVars through `FVarSubst`
    let mut toCases : Array Expr := #[]
    for (p1, p2) in fieldPairs do
      toCases := toCases.push (mkFVar introFVars[p1]!)
      toCases := toCases.push (mkFVar introFVars[p2]!)
    let mut eqHyps : Array Expr := hypPositions.map fun pos => mkFVar introFVars[pos]!
    let mut curG := g0
    for idx in [0 : toCases.size] do
      let e := toCases[idx]!
      if let .fvar fv := e.consumeMData then
        let sgs ← curG.cases fv
        if hsz : sgs.size = 1 then
          let sg := sgs[0]'(by omega)
          curG := sg.mvarId
          for j in [idx + 1 : toCases.size] do
            toCases := toCases.set! j (sg.subst.apply toCases[j]!)
          for j in [0 : eqHyps.size] do
            eqHyps := eqHyps.set! j (sg.subst.apply eqHyps[j]!)
        else
          restoreState saved
          return none

    -- Reduce constructor projections in equality hypotheses so `substVars` fires cleanly
    for hExpr in eqHyps do
      if let .fvar hfv := hExpr.consumeMData then
        curG ← reduceProjEqHyp curG hfv

    -- Substitute all equal variables (`f₁ᵢ = f₂ᵢ`, `x₁ = x₂`, etc.)
    curG ← Lean.Meta.substVars curG

    -- Direct kernel reflexivity check (`rfl` / `Iff.rfl`)
    let tryCloseRefl (g : MVarId) : MetaM Bool := g.withContext do
      let tgt ← instantiateMVars (← g.getType)
      if isPropRet then
        if let some (lhs, rhs) := tgt.consumeMData.iff? then
          if ← isDefEq lhs rhs then
            g.assign (← mkAppOptM ``Iff.rfl #[some lhs])
            return true
      else
        if let some (_, lhs, rhs) := tgt.consumeMData.eq? then
          if ← isDefEq lhs rhs then
            g.assign (← mkEqRefl lhs)
            return true
      return false

    if ← tryCloseRefl curG then
      let pf ← instantiateMVars mvar
      if !pf.hasExprMVar then return some pf

    -- Fallback: `dsimp` unfolding `declName` + helpers, then `rfl` / `Iff.rfl` or `congrCore`
    let mut defsToUnfold : Array Name := #[declName]
    for h in unfoldedHelpers do
      defsToUnfold := defsToUnfold.push h
    let ctx ← curG.withContext do
      let env ← getEnv
      let mut thms : SimpTheorems := {}
      for nm in defsToUnfold do
        if let some cinfo := env.find? nm then
          match cinfo with
          | .thmInfo _ => thms ← thms.addConst nm
          | _ =>
            thms ← thms.addDeclToUnfold nm
            if let some eqns ← getEqnsFor? nm then
              for eqNm in eqns do
                thms ← thms.addConst eqNm
      Simp.mkContext {
        zeta := true, zetaDelta := false, beta := true, eta := true,
        iota := true, proj := true, decide := false
      } #[thms]
    let (res?, _) ← Lean.Meta.simpTarget curG ctx
    match res? with
    | none =>
      let pf ← instantiateMVars mvar
      if !pf.hasExprMVar then return some pf
    | some gSimp =>
      if ← tryCloseRefl gSimp then
        let pf ← instantiateMVars mvar
        if !pf.hasExprMVar then return some pf
      -- Bounded `congrCore` fallback for nested equalities
      let mut work : List MVarId := [gSimp]
      let mut fuel := 12
      let mut allClosed := true
      while !work.isEmpty do
        match work with
        | [] => break
        | g :: rest =>
          if ← tryCloseRefl g then
            work := rest
          else if fuel == 0 then
            allClosed := false
            break
          else
            fuel := fuel - 1
            let kids ← try g.congrCore catch _ => pure [g]
            if kids == [g] then
              allClosed := false
              break
            work := kids ++ rest
      if allClosed then
        let pf ← instantiateMVars mvar
        if !pf.hasExprMVar then return some pf

    restoreState saved
    return none
  catch _ =>
    restoreState saved
    return none

/-- Synthesize, kernel-verify, add `declName.autocong` to the environment, and register it in
    `@[trjitt_cong]`. Returns `(thmName, summaryMsg)`. -/
def deriveAutoCong (declName : Name) : MetaM (Name × String) := do
  let thmName := declName ++ `autocong
  if (← getEnv).contains thmName then
    registerCongDecl thmName
    return (thmName, s!"reused existing `{thmName}`")
  let (levelParams, kinds, unfoldedHelpers, isPropRet) ← analyzeDeclFootprints declName
  let (thmType, totalIntros, fieldPairs, hypPos) ←
    buildAutoCongType declName levelParams kinds isPropRet
  let proof? ←
    proveAutoCongGoal declName unfoldedHelpers thmType totalIntros fieldPairs hypPos isPropRet
  let (finalType, finalProof, usedFallback) ←
    match proof? with
    | some pf => pure (thmType, pf, false)
    | none =>
      -- Safe conservative fallback: widen `.fields` to `.whole` and re-prove
      let wideKinds := widenKindsToWhole kinds
      let (wType, wIntros, wPairs, wHyps) ←
        buildAutoCongType declName levelParams wideKinds isPropRet
      match ← proveAutoCongGoal declName unfoldedHelpers wType wIntros wPairs wHyps isPropRet with
      | some wPf => pure (wType, wPf, true)
      | none =>
        throwError "trjitt_autocong: failed to automatically prove congruence theorem `{thmName}`"
  let finalType ← instantiateMVars finalType
  let finalProof ← instantiateMVars finalProof
  addDecl <| .thmDecl {
    name := thmName
    levelParams := levelParams
    type := finalType
    value := finalProof
  }
  registerCongDecl thmName
  let note := if usedFallback then " (whole-struct fallback)" else ""
  return (thmName, s!"derived `{thmName}`{note}")

/-- `#trjitt_autocong foo`: derives `foo.autocong` for any already-defined (including imported)
    function `foo`, proves it in the kernel, and registers it in `@[trjitt_cong]`. -/
elab "#trjitt_autocong " id:ident : command => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let (thmName, summary) ← liftTermElabM <| deriveAutoCong declName
  let thmInfo ← liftCoreM <| getConstInfo thmName
  let tyStr ← liftTermElabM <| ppExpr thmInfo.type
  logInfo m!"[AutoCong] {summary} : {tyStr}"

/-- `@[trjitt_autocong]` attribute: automatically derives and registers `foo.autocong` right
    after defining `foo`. -/
initialize registerBuiltinAttribute {
  name := `trjitt_autocong
  descr := "Automatically derive footprint congruence theorem `foo.autocong` and register it in `@[trjitt_cong]`"
  add := fun decl _ kind => do
    if kind != .global then
      throwError "attribute `[trjitt_autocong]` must be global"
    let _ ← MetaM.run' (deriveAutoCong decl)
}

end AutoCongGenerator

/-! ## Part 3: Domain-Injecting Higher-Order Loop `@[congr]` Rules -/

section LoopCongrRules

/-- Domain-injecting congruence for `List.foldl`: injects `x ∈ xs₁` into both `simp` and `trjitt_congr`. -/
@[congr]
theorem list_foldl_mem_congr {α β : Type _}
    {xs₁ xs₂ : List β} (hxs : xs₁ = xs₂)
    {init₁ init₂ : α} (hinit : init₁ = init₂)
    {f₁ f₂ : α → β → α} (hf : ∀ a x, x ∈ xs₁ → f₁ a x = f₂ a x) :
    List.foldl f₁ init₁ xs₁ = List.foldl f₂ init₂ xs₂ := by
  subst hxs; subst hinit
  induction xs₁ generalizing init₁ with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [hf init₁ hd List.mem_cons_self]
    exact @ih (f₂ init₁ hd) (fun a x hx => hf a x (List.mem_cons_of_mem hd hx))

/-- Domain-injecting congruence for `List.map`: injects `x ∈ xs₁` into both `simp` and `trjitt_congr`. -/
@[congr]
theorem list_map_mem_congr {α β : Type _}
    {xs₁ xs₂ : List α} (hxs : xs₁ = xs₂)
    {f₁ f₂ : α → β} (hf : ∀ x, x ∈ xs₁ → f₁ x = f₂ x) :
    List.map f₁ xs₁ = List.map f₂ xs₂ := by
  subst hxs
  induction xs₁ with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons]
    rw [hf hd List.mem_cons_self, ih (fun x hx => hf x (List.mem_cons_of_mem hd hx))]

private theorem array_foldlM_loop_mem_congr {α β : Type _}
    (as : Array α) (stop : Nat) (hstop : stop ≤ as.size)
    (f₁ f₂ : β → α → β) (hf : ∀ a x, x ∈ as → f₁ a x = f₂ a x)
    (i j : Nat) (b : β) :
    Array.foldlM.loop (m := Id) (fun x1 x2 => pure (f₁ x1 x2)) as stop hstop i j b =
    Array.foldlM.loop (m := Id) (fun x1 x2 => pure (f₂ x1 x2)) as stop hstop i j b := by
  induction i generalizing j b with
  | zero => rfl
  | succ k ih =>
    unfold Array.foldlM.loop
    split
    · rename_i hlt
      change Array.foldlM.loop (m := Id) (fun x1 x2 => pure (f₁ x1 x2)) as stop hstop k (j + 1) (f₁ b as[j]) =
             Array.foldlM.loop (m := Id) (fun x1 x2 => pure (f₂ x1 x2)) as stop hstop k (j + 1) (f₂ b as[j])
      rw [hf b as[j] (Array.getElem_mem (Nat.lt_of_lt_of_le hlt hstop))]
      exact ih (j + 1) (f₂ b as[j])
    · rfl

/-- Domain-injecting congruence for `Array.foldl` (prioritized above core `Array.foldl_congr`):
    injects `x ∈ as₂` into `simp` and `trjitt_congr`. -/
@[congr high]
theorem array_foldl_mem_congr {α β : Type _}
    {as₁ as₂ : Array α} (has : as₁ = as₂)
    {init₁ init₂ : β} (hinit : init₁ = init₂)
    {start₁ start₂ : Nat} (hstart : start₁ = start₂)
    {stop₁ stop₂ : Nat} (hstop : stop₁ = stop₂)
    {f₁ f₂ : β → α → β} (hf : ∀ a x, x ∈ as₂ → f₁ a x = f₂ a x) :
    Array.foldl f₁ init₁ as₁ start₁ stop₁ = Array.foldl f₂ init₂ as₂ start₂ stop₂ := by
  subst has; subst hinit; subst hstart; subst hstop
  unfold Array.foldl Array.foldlM
  split
  · rename_i hle
    exact array_foldlM_loop_mem_congr as₁ stop₁ hle f₁ f₂ hf (stop₁ - start₁) start₁ init₁
  · exact array_foldlM_loop_mem_congr as₁ as₁.size (Nat.le_refl _) f₁ f₂ hf (as₁.size - start₁) start₁ init₁

/-- Domain-injecting congruence for `Array.map`: injects `x ∈ as₁` into `simp` and `trjitt_congr`. -/
@[congr]
theorem array_map_mem_congr {α β : Type _}
    {as₁ as₂ : Array α} (has : as₁ = as₂)
    {f₁ f₂ : α → β} (hf : ∀ x, x ∈ as₁ → f₁ x = f₂ x) :
    Array.map f₁ as₁ = Array.map f₂ as₂ := by
  subst has
  rw [← Array.toList_inj, Array.toList_map, Array.toList_map]
  exact list_map_mem_congr rfl fun x hx => hf x (Array.mem_def.mpr hx)

/-- Domain-injecting congruence for `Nat.fold`: injects `hi : i < n₂` into `simp` and `trjitt_congr`. -/
@[congr]
theorem nat_fold_lt_congr {α : Type _}
    {n₁ n₂ : Nat} (hn : n₁ = n₂)
    {init₁ init₂ : α} (hinit : init₁ = init₂)
    {f₁ : (i : Nat) → i < n₁ → α → α}
    {f₂ : (i : Nat) → i < n₂ → α → α}
    (hf : ∀ (i : Nat) (hi : i < n₂) (a : α), f₁ i (hn ▸ hi) a = f₂ i hi a) :
    Nat.fold n₁ f₁ init₁ = Nat.fold n₂ f₂ init₂ := by
  subst hn; subst hinit
  induction n₁ with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.fold_succ]
    rw [ih (f₁ := fun i hi a => f₁ i (Nat.lt_succ_of_lt hi) a)
           (f₂ := fun i hi a => f₂ i (Nat.lt_succ_of_lt hi) a)
           (fun i hi a => hf i (Nat.lt_succ_of_lt hi) a)]
    exact hf k (Nat.lt_succ_self k) _

/-- Domain-injecting congruence for `Nat.foldRev`: injects `hi : i < n₂` into `simp` and `trjitt_congr`. -/
@[congr]
theorem nat_foldRev_lt_congr {α : Type _}
    {n₁ n₂ : Nat} (hn : n₁ = n₂)
    {init₁ init₂ : α} (hinit : init₁ = init₂)
    {f₁ : (i : Nat) → i < n₁ → α → α}
    {f₂ : (i : Nat) → i < n₂ → α → α}
    (hf : ∀ (i : Nat) (hi : i < n₂) (a : α), f₁ i (hn ▸ hi) a = f₂ i hi a) :
    Nat.foldRev n₁ f₁ init₁ = Nat.foldRev n₂ f₂ init₂ := by
  subst hn; subst hinit
  induction n₁ generalizing init₁ with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.foldRev_succ]
    rw [hf k (Nat.lt_succ_self k) init₁]
    exact ih (f₁ := fun i hi a => f₁ i (Nat.lt_succ_of_lt hi) a)
             (f₂ := fun i hi a => f₂ i (Nat.lt_succ_of_lt hi) a)
             (fun i hi a => hf i (Nat.lt_succ_of_lt hi) a)

register_trjitt_cong list_foldl_mem_congr
register_trjitt_cong list_map_mem_congr
register_trjitt_cong array_foldl_mem_congr
register_trjitt_cong array_map_mem_congr
register_trjitt_cong nat_fold_lt_congr
register_trjitt_cong nat_foldRev_lt_congr

end LoopCongrRules

/-! ## Part 4: `trjitt_congr` Solver Engine, Portfolio Integration & `trjitt_crush_core` -/

section CongrEngine

/-- Lightweight head-beta and constructor-projection reducer that NEVER unfolds user definitions. -/
private partial def betaAndProjReduce (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if e.isHeadBetaTarget then
    return ← betaAndProjReduce e.headBeta
  match e with
  | .proj structName idx s =>
    let s' ← betaAndProjReduce s
    if let some red := tryReduceStructCtorProj (← getEnv) structName idx s' then
      return ← betaAndProjReduce red
    return .proj structName idx s'
  | .app .. =>
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if let some fnName := fn.constName? then
      let env ← getEnv
      if let some projInfo := env.getProjectionFnInfo? fnName then
        if projInfo.numParams < args.size then
          if let some (.ctorInfo cval) := env.find? projInfo.ctorName then
            let target' ← betaAndProjReduce args[projInfo.numParams]!
            if let some red := tryReduceStructCtorProj env cval.induct projInfo.i target' then
              let res := mkAppN red (args.extract (projInfo.numParams + 1) args.size)
              return ← betaAndProjReduce res
    return e
  | _ => return e

/-- Check whether the local context contains an `Arm64Frame`/`X64Frame`/`BranchFrame`
    hypothesis so `trjitt_pull_frame` is only invoked when frame hypotheses are present. -/
private def hasFrameHyp : MetaM Bool := do
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    let head? := ty.consumeMData.getAppFn.constName?
    if head? == some ``Arm64Frame || head? == some ``X64Frame ||
       head? == some ``Trjitt.Emit.Arm64BranchFrames.BranchFrame then
      return true
  return false

/-- Fast direct closer for `True`, `rfl`/`Iff.rfl` (modulo `betaAndProjReduce`), local `assumption`
    (both forward and `.symm`), and 1-step projection lift `s₁ = s₂ ⊢ s₁.f = s₂.f`. -/
private def tryFastDirectClose (mvarId : MVarId) : MetaM Bool := mvarId.withContext do
  let tgt ← instantiateMVars (← mvarId.getType)
  let tgtClean := (← whnfCore tgt).consumeMData
  if tgtClean.isConstOf ``True then
    mvarId.assign (mkConst ``True.intro)
    return true
  -- 1. Reflexivity (`Eq` or `Iff`, strictly `.reducible` so user defs use `@[trjitt_cong]` rules first)
  if let some (_, lhs, rhs) := tgtClean.eq? then
    let lhsR ← betaAndProjReduce lhs
    let rhsR ← betaAndProjReduce rhs
    if ← withTransparency .reducible (isDefEq lhsR rhsR) then
      mvarId.assign (← mkEqRefl lhs)
      return true
  else if let some (lhs, rhs) := tgtClean.iff? then
    let lhsR ← betaAndProjReduce lhs
    let rhsR ← betaAndProjReduce rhs
    if ← withTransparency .reducible (isDefEq lhsR rhsR) then
      mvarId.assign (← mkAppOptM ``Iff.rfl #[some lhs])
      return true
  -- 2. Local `assumption` (forward + `.symm`)
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let hTy ← instantiateMVars ldecl.type
    if ← isDefEq hTy tgt then
      mvarId.assign ldecl.toExpr
      return true
    if let some (_, lhs, rhs) := tgtClean.eq? then
      if let some (_, hl, hr) := hTy.consumeMData.eq? then
        if (← withTransparency .reducible (isDefEq hl rhs)) &&
           (← withTransparency .reducible (isDefEq hr lhs)) then
          if let some pf ← try some <$> mkEqSymm ldecl.toExpr catch _ => pure none then
            if ← isDefEq (← inferType pf) tgt then
              mvarId.assign pf
              return true
    else if let some (lhs, rhs) := tgtClean.iff? then
      if let some (hl, hr) := hTy.consumeMData.iff? then
        if (← withTransparency .reducible (isDefEq hl rhs)) &&
           (← withTransparency .reducible (isDefEq hr lhs)) then
          if let some pf ← try some <$> mkAppM ``Iff.symm #[ldecl.toExpr] catch _ => pure none then
            if ← isDefEq (← inferType pf) tgt then
              mvarId.assign pf
              return true
  -- 3. 1-step projection lift: `s₁.f = s₂.f` from `h : s₁ = s₂` or `h : s₂ = s₁`
  if let some (_, lhs, rhs) := tgtClean.eq? then
    let lhsR ← betaAndProjReduce lhs
    let rhsR ← betaAndProjReduce rhs
    let projMatch? : Option (Expr → Expr × Expr × Expr) :=
      match lhsR, rhsR with
      | .proj s1 i1 a, .proj s2 i2 b =>
        if s1 == s2 && i1 == i2 then some (fun z => (.proj s1 i1 z, a, b)) else none
      | _, _ =>
        let fn1 := lhsR.getAppFn
        let fn2 := rhsR.getAppFn
        if fn1 == fn2 then
          match fn1.constName? with
          | some _fnName =>
            let args1 := lhsR.getAppArgs
            let args2 := rhsR.getAppArgs
            if args1.size == args2.size && args1.size ≥ 1 then
              let a := args1[args1.size - 1]!
              let b := args2[args2.size - 1]!
              let pfx := mkAppN fn1 (args1.extract 0 (args1.size - 1))
              let pfx2 := mkAppN fn2 (args2.extract 0 (args2.size - 1))
              if pfx == pfx2 then some (fun z => (mkApp pfx z, a, b)) else none
            else none
          | none => none
        else none
    if let some mkProj := projMatch? then
      let (_, a, b) := mkProj a_dummy
      let aTy ← inferType a
      for ldecl in lctx do
        if ldecl.isImplementationDetail || ldecl.isLet then continue
        let hTy ← instantiateMVars ldecl.type
        if let some (eqTy, hl, hr) := hTy.consumeMData.eq? then
          if !(← isDefEq eqTy aTy) then continue
          let mut dir? : Option Expr := none
          if (← withTransparency .reducible (isDefEq hl a)) &&
             (← withTransparency .reducible (isDefEq hr b)) then
            dir? := some ldecl.toExpr
          else if (← withTransparency .reducible (isDefEq hl b)) &&
                  (← withTransparency .reducible (isDefEq hr a)) then
            dir? := ← try some <$> mkEqSymm ldecl.toExpr catch _ => pure none
          if let some heq := dir? then
            let lam ← withLocalDeclD `z aTy fun z =>
              mkLambdaFVars #[z] (mkProj z).1
            if let some pf ← try some <$> mkCongrArg lam heq catch _ => pure none then
              if ← isDefEq (← inferType pf) tgt then
                mvarId.assign pf
                return true
  return false
where
  a_dummy : Expr := mkConst ``Unit.unit

mutual

/-- Attempt to completely discharge a congruence side subgoal `mvarId` using the Trjitt domain
    closer cascade: `rfl`/`assumption`, registered `@[trjitt_cong]`, `trjitt_fin_reg`,
    `trjitt_mono_bfs`, `trjitt_pull_frame`, `omega`, `bv_omega`, recursive `trjitt_congr`,
    and bounded contextual `simp`. -/
private partial def dischargeCongrSubgoal (mvarId : MVarId) (depth : Nat) : TacticM Bool := do
  let saved ← saveState
  setGoals [mvarId]
  -- 1. Direct `True`, `rfl`/`Iff.rfl`, `assumption` (+ `.symm`), 1-step projection lift
  if ← tryFastDirectClose mvarId then
    setGoals []
    return true
  restoreState saved
  setGoals [mvarId]

  -- 2. Fast registered-only `@[trjitt_cong]` recursion (zero blind arg-splitting)
  if depth > 0 then
    if ← runTrjittCongrGoal mvarId (depth - 1) (requireClose := true) (registeredOnly := true) then
      if (← getUnsolvedGoals).isEmpty then return true
    restoreState saved
    setGoals [mvarId]

  -- 2b. Default-transparency reflexivity fallback (after registered footprint rules)
  let defReflOk ← mvarId.withContext do
    let tgt ← instantiateMVars (← mvarId.getType)
    let tgtClean := (← whnfCore tgt).consumeMData
    if let some (_, lhs, rhs) := tgtClean.eq? then
      if ← isDefEq lhs rhs then
        mvarId.assign (← mkEqRefl lhs)
        return true
    else if let some (lhs, rhs) := tgtClean.iff? then
      if ← isDefEq lhs rhs then
        mvarId.assign (← mkAppOptM ``Iff.rfl #[some lhs])
        return true
    return false
  if defReflOk then
    setGoals []
    return true
  restoreState saved
  setGoals [mvarId]

  -- 3. `trjitt_fin_reg`
  try
    evalTactic (← `(tactic| trjitt_fin_reg))
    if (← getUnsolvedGoals).isEmpty then return true
  catch _ => pure ()
  restoreState saved
  setGoals [mvarId]

  -- 4. `trjitt_mono_bfs`
  if ← runTrjittMonoBfs then
    if (← getUnsolvedGoals).isEmpty then return true
  restoreState saved
  setGoals [mvarId]

  -- 5. `trjitt_pull_frame` (only when a Frame hyp is present in context)
  if ← mvarId.withContext hasFrameHyp then
    try
      runTrjittPullFrame true
      if (← getUnsolvedGoals).isEmpty then return true
      let gNow ← getMainGoal
      if ← tryFastDirectClose gNow then
        setGoals []
        return true
      evalTactic (← `(tactic| simp_all))
      if (← getUnsolvedGoals).isEmpty then return true
    catch _ => pure ()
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

  -- 8. Full recursive `trjitt_congr` (including `∀`/implication intros & smart argument-wise `congr`)
  if depth > 0 then
    if ← runTrjittCongrGoal mvarId (depth - 1) (requireClose := true) (registeredOnly := false) then
      if (← getUnsolvedGoals).isEmpty then return true
    restoreState saved
    setGoals [mvarId]

  -- 9. Contextual `simp_all` / `simp +contextual` (discharges loop-body goals using injected `x ∈ xs` / `i < n`)
  try
    evalTactic (← `(tactic| simp_all))
    if (← getUnsolvedGoals).isEmpty then return true
  catch _ => pure ()
  restoreState saved
  setGoals [mvarId]

  try
    evalTactic (← `(tactic| simp +contextual))
    if (← getUnsolvedGoals).isEmpty then return true
  catch _ => pure ()
  restoreState saved
  return false

/-- Try applying a single registered `@[trjitt_cong]` theorem `thmName` to `mvarId`
    (bridging `Eq` ↔ `Iff` via `propext` / `Eq.to_iff` as needed), discharging side subgoals
    via `dischargeCongrSubgoal`. Returns `some remainingSubgoals` if the theorem matched. -/
private partial def tryApplyCongRule? (mvarId : MVarId) (thmName : Name) (depth : Nat) :
    TacticM (Option (List MVarId)) := do
  let saved ← saveState
  setGoals [mvarId]
  let res? ← mvarId.withContext do
    let tgt ← instantiateMVars (← mvarId.getType)
    let tgtClean := (← whnfCore tgt).consumeMData
    let thmConst ← mkConstWithFreshMVarLevels thmName
    let thmTy ← inferType thmConst
    let (mvars, bis, concl) ← forallMetaTelescope thmTy
    let conclClean := concl.consumeMData

    -- Match conclusion directly or bridge `Eq` ↔ `Iff`
    let mut bridgeMode : Nat := 0 -- 0 = direct, 1 = propext (goal Eq, rule Iff), 2 = Eq.to_iff (goal Iff, rule Eq)
    let matched ←
      if (← withTransparency .reducible (isDefEq conclClean tgtClean)) then
        pure true
      else if let (some (_, lhs, rhs), some (_, _)) := (tgtClean.eq?, conclClean.iff?) then
        let iffGoal := mkApp2 (mkConst ``Iff) lhs rhs
        if ← withTransparency .reducible (isDefEq conclClean iffGoal) then
          bridgeMode := 1
          pure true
        else pure false
      else if let (some (lhs, rhs), some (_, _, _)) := (tgtClean.iff?, conclClean.eq?) then
        let eqGoal ← mkEq lhs rhs
        if ← withTransparency .reducible (isDefEq conclClean eqGoal) then
          bridgeMode := 2
          pure true
        else pure false
      else if ← isDefEq conclClean tgtClean then
        pure true
      else
        pure false
    if !matched then return none

    -- Synthesize any unassigned typeclass instance metavariables
    for i in [0 : mvars.size] do
      let m := mvars[i]!
      if !(← m.mvarId!.isAssigned) && bis[i]! == .instImplicit then
        let mTy ← instantiateMVars (← inferType m)
        if let some inst ← toOption? (trySynthInstance mTy) then
          m.mvarId!.assign inst

    -- Collect all remaining unassigned `Prop` subgoals and attempt to discharge each
    let mut openSubgoals : List MVarId := []
    let mut nonPropUnassigned := false
    for m in mvars do
      if !(← m.mvarId!.isAssigned) then
        let mTy ← instantiateMVars (← inferType m)
        if ← isProp mTy then
          if !(← dischargeCongrSubgoal m.mvarId! depth) then
            openSubgoals := openSubgoals ++ [m.mvarId!]
        else
          nonPropUnassigned := true

    if nonPropUnassigned then return none
    let rawPf ← instantiateMVars (mkAppN thmConst mvars)
    let finalPf ←
      if bridgeMode == 1 then
        mkAppM ``propext #[rawPf]
      else if bridgeMode == 2 then
        mkAppM ``Eq.to_iff #[rawPf]
      else
        pure rawPf
    mvarId.assign finalPf
    return some openSubgoals
  match res? with
  | none =>
    restoreState saved
    return none
  | some rem =>
    setGoals rem
    return some rem
where
  toOption? {α : Type} (x : MetaM (LOption α)) : MetaM (Option α) := do
    match ← x with
    | .some v => return some v
    | _ => return none

/-- Smart argument-wise fallback congruence (when no `@[trjitt_cong]` theorem is registered for the
    head symbol): handles `And`/`Or`/`Not`, `.proj`, and general `f a₁..aₙ = f b₁..bₙ` via
    `MVarId.congrCore` / `propext`, discharging each child argument via `dischargeCongrSubgoal`. -/
private partial def trySmartArgCongr? (mvarId : MVarId) (depth : Nat) (requireClose : Bool) :
    TacticM (Option (List MVarId)) := do
  let saved ← saveState
  setGoals [mvarId]
  let tgt ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  let tgtClean := (← whnfCore tgt).consumeMData

  -- Special propositional connectives under `Iff`: `And`, `Or`, `Not`
  if let some (lhs, rhs) := tgtClean.iff? then
    let lC ← mvarId.withContext <| betaAndProjReduce lhs
    let rC ← mvarId.withContext <| betaAndProjReduce rhs
    let connThm? : Option Name :=
      if lC.isAppOfArity ``And 2 && rC.isAppOfArity ``And 2 then some ``and_congr
      else if lC.isAppOfArity ``Or 2 && rC.isAppOfArity ``Or 2 then some ``or_congr
      else if lC.isAppOfArity ``Not 1 && rC.isAppOfArity ``Not 1 then some ``not_congr
      else none
    if let some cThm := connThm? then
      if let some rem ← tryApplyCongRule? mvarId cThm depth then
        if !requireClose || rem.isEmpty then
          return some rem
      restoreState saved
      setGoals [mvarId]
    -- Lift `Iff` to `Eq` via `Eq.to_iff` so `congrCore` can peel matching predicate arguments
    let lifted? ← mvarId.withContext do
      let eqGoal ← mkEq lhs rhs
      let eqMVar ← mkFreshExprSyntheticOpaqueMVar eqGoal
      let pf ← mkAppM ``Eq.to_iff #[eqMVar]
      mvarId.assign pf
      return some eqMVar.mvarId!
    if let some eqG := lifted? then
      if let some rem ← trySmartArgCongr? eqG depth requireClose then
        return some rem
    restoreState saved
    return none

  -- Equality case: `lhs = rhs`
  let some (_, lhs, rhs) := tgtClean.eq? | restoreState saved; return none
  let (lhsR, rhsR) ← mvarId.withContext do
    return (← betaAndProjReduce lhs, ← betaAndProjReduce rhs)

  -- Handle matching `.proj structName idx a = .proj structName idx b` via `mkCongrArg`
  match lhsR, rhsR with
  | .proj s1 i1 a, .proj s2 i2 b =>
    if s1 == s2 && i1 == i2 then
      let sub? ← mvarId.withContext do
        let aTy ← inferType a
        let bTy ← inferType b
        if !(← isDefEq aTy bTy) then return none
        let argGoal ← mkEq a b
        let argMVar ← mkFreshExprSyntheticOpaqueMVar argGoal
        let lam ← withLocalDeclD `z aTy fun z => mkLambdaFVars #[z] (.proj s1 i1 z)
        let pf ← mkCongrArg lam argMVar
        if !(← isDefEq (← inferType pf) tgt) then return none
        mvarId.assign pf
        return some argMVar.mvarId!
      if let some subG := sub? then
        if ← dischargeCongrSubgoal subG depth then
          setGoals []
          return some []
        else if !requireClose then
          setGoals [subG]
          return some [subG]
      restoreState saved
      return none
  | _, _ => pure ()

  -- Require matching head constant (avoid blindly decomposing unrelated terms)
  let h1? ← mvarId.withContext <| extractExprHead? lhsR
  let h2? ← mvarId.withContext <| extractExprHead? rhsR
  if h1?.isNone || h1? != h2? then
    restoreState saved
    return none

  -- Normalize goal target to `lhsR = rhsR` if `betaAndProjReduce` simplified head redexes
  let workG ←
    if lhsR != lhs || rhsR != rhs then
      mvarId.withContext do
        let newTgt ← mkEq lhsR rhsR
        mvarId.replaceTargetDefEq newTgt
    else
      pure mvarId

  -- Peel matching application spine via `MVarId.congrCore` (skipping defEq args)
  let rawKids ← try workG.congrCore catch _ => pure [workG]
  if rawKids == [workG] then
    restoreState saved
    return none

  let mut remaining : List MVarId := []
  for kid in rawKids do
    if !(← dischargeCongrSubgoal kid depth) then
      remaining := remaining ++ [kid]
  if requireClose && !remaining.isEmpty then
    restoreState saved
    return none
  setGoals remaining
  return some remaining

/-- Core recursive `trjitt_congr` engine on a single goal `mvarId`.
    - Handles `∀`/implication goals (introducing binders and recursing, e.g. loop bodies).
    - Checks registered `@[trjitt_cong]` theorems BEFORE any fallback argument-wise `congr`
      so wide structures are NEVER forced into whole-struct equality `s₁ = s₂`. -/
private partial def runTrjittCongrGoal (mvarId : MVarId) (depth : Nat)
    (requireClose : Bool) (registeredOnly : Bool) : TacticM Bool := do
  let saved ← saveState
  setGoals [mvarId]

  -- 0. Fast direct closure (`rfl`, `assumption`, projection lift)
  if ← tryFastDirectClose mvarId then
    setGoals []
    return true

  if depth == 0 then
    restoreState saved
    return false

  let tgt ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  let tgtClean := (← whnfCore tgt).consumeMData

  -- 1. Universally quantified / implication goal (e.g. `∀ a x, x ∈ xs → f₁ a x = f₂ a x`)
  if tgtClean.isForall && !registeredOnly then
    let (_, bodyGoal) ← mvarId.intros
    if ← runTrjittCongrGoal bodyGoal (depth - 1) requireClose false then
      return true
    restoreState saved
    return false

  -- 2. Extract LHS/RHS and head symbol (reducing head beta & ctor projections without unfolding defs)
  let pair? : Option (Expr × Expr) :=
    if let some (_, l, r) := tgtClean.eq? then some (l, r)
    else if let some (l, r) := tgtClean.iff? then some (l, r)
    else none
  let some (lhs, rhs) := pair? | restoreState saved; return false
  let (lhsR, rhsR) ← mvarId.withContext do
    return (← betaAndProjReduce lhs, ← betaAndProjReduce rhs)
  let h1? ← mvarId.withContext <| extractExprHead? lhsR
  let h2? ← mvarId.withContext <| extractExprHead? rhsR

  -- Normalize target defEq if beta/proj reduction exposed the head constant
  let workG ←
    if lhsR != lhs || rhsR != rhs then
      mvarId.withContext do
        let newTgt ←
          if tgtClean.iff?.isSome then pure (mkApp2 (mkConst ``Iff) lhsR rhsR)
          else mkEq lhsR rhsR
        mvarId.replaceTargetDefEq newTgt
    else
      pure mvarId

  -- 3. Registered `@[trjitt_cong]` rules first (prefer complete closure; fall back to best partial)
  if let (some fnHead, some fnHead2) := (h1?, h2?) then
    if fnHead == fnHead2 then
      let rules ← workG.withContext <| getRegisteredCongRules fnHead
      if !rules.isEmpty then
        let mut bestPartial? : Option (Tactic.SavedState × List MVarId) := none
        for ruleName in rules do
          let sRule ← saveState
          if let some rem ← tryApplyCongRule? workG ruleName (depth - 1) then
            if rem.isEmpty then
              setGoals []
              return true
            if !requireClose then
              match bestPartial? with
              | none =>
                bestPartial? := some (← saveState, rem)
              | some (_, prevRem) =>
                if rem.length < prevRem.length then
                  bestPartial? := some (← saveState, rem)
          restoreState sRule
        if let some (bestState, bestRem) := bestPartial? then
          restoreState bestState
          setGoals bestRem
          return true
        -- A registered footprint rule exists for `fnHead` and none closed the goal under
        -- `requireClose := true`: do NOT fall back to blind whole-struct `congr`!
        restoreState saved
        return false

  if registeredOnly then
    restoreState saved
    return false

  -- 4. Smart argument-wise fallback `congr` when no `@[trjitt_cong]` rule is registered
  if let some rem ← trySmartArgCongr? workG (depth - 1) requireClose then
    setGoals rem
    return true

  restoreState saved
  return false

end

/-- Public `TacticM` entrypoint for `trjitt_congr`:
    first attempts full automated closure (up to `maxDepth`), then falls back to partial
    footprint reduction leaving only the unproved projected-field subgoals. -/
def runTrjittCongr (maxDepth : Nat := 8) : TacticM Bool := do
  let goals ← getGoals
  if goals.isEmpty then return false
  let mvarId := goals.head!
  let restGoals := goals.tail!
  -- Pass 1: attempt complete closure
  let saved ← saveState
  if ← runTrjittCongrGoal mvarId maxDepth (requireClose := true) (registeredOnly := false) then
    let rem ← getUnsolvedGoals
    setGoals (rem ++ restGoals)
    return true
  restoreState saved
  -- Pass 2: attempt partial footprint reduction (exposing only read-field subgoals)
  if ← runTrjittCongrGoal mvarId maxDepth (requireClose := false) (registeredOnly := false) then
    let rem ← getUnsolvedGoals
    setGoals (rem ++ restGoals)
    return true
  restoreState saved
  setGoals (mvarId :: restGoals)
  return false

/-- `trjitt_congr`: applies registered `@[trjitt_cong]` footprint congruence rules (or smart
    argument-wise fallback `congr`) and automatically discharges projection subgoals via
    `rfl`, `assumption`, `trjitt_fin_reg`, `trjitt_mono_bfs`, `trjitt_pull_frame`, `omega`,
    `bv_omega`, recursive `trjitt_congr`, and contextual simplification. -/
elab "trjitt_congr" : tactic => do
  let ok ← runTrjittCongr 8
  if !ok then
    throwError "trjitt_congr: no matching footprint congruence rule or structural congruence step applied"

/-- Portfolio closer combining `ProofAuto.runTrjittPortfolioCloser` with `trjitt_congr` and
    contextual loop simplification. Returns the exact winning surface `TSyntax `tactic`
    (verified to close the current goal completely) for `waterfall?` integration. -/
def runTrjittPortfolioWithCongr : TacticM (Option (TSyntax `tactic)) := do
  let goals ← getGoals
  if goals.isEmpty then return none
  let mvarId := goals.head!
  let restGoals := goals.tail!

  -- Fast Stage 1: zero-cost direct closers + `trjitt_congr` before expensive `grind`
  let fastCandidates : Array (TSyntax `tactic) := #[
    (← `(tactic| rfl)),
    (← `(tactic| assumption)),
    (← `(tactic| contradiction)),
    (← `(tactic| trjitt_congr))
  ]
  for cand in fastCandidates do
    let saved ← saveState
    setGoals [mvarId]
    try
      evalTactic cand
      if (← getUnsolvedGoals).isEmpty then
        setGoals restGoals
        return some cand
    catch _ => pure ()
    restoreState saved

  -- Stage 2: full `ProofAuto.runTrjittPortfolioCloser` (`trjitt_fin_reg`, `trjitt_mono_bfs`,
  -- `omega`, `bv_omega`, `trjitt_pull_frame`, `trjitt_invert_step`, `grind`)
  setGoals (mvarId :: restGoals)
  if let some tac ← ProofAuto.runTrjittPortfolioCloser then
    return some tac

  -- Stage 3: contextual loop `simp` closers leveraging domain-injecting `@[congr]` rules
  let extraCandidates : Array (TSyntax `tactic) := #[
    (← `(tactic| simp_all)),
    (← `(tactic| simp +contextual))
  ]
  for cand in extraCandidates do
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

/-- Split strictly syntactic `And` conjunctions (`A ∧ B`) recursively without unfolding
    definitions like `CodeBuf.SliceAt`, `CodeBuf.IsPrefix`, or `PackedIrStateValid`. -/
private partial def splitSyntacticAnds (mvarId : MVarId) : MetaM (List MVarId) := do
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
    return (← splitSyntacticAnds g1) ++ (← splitSyntacticAnds g2)

/-- Close every remaining goal using `runTrjittPortfolioWithCongr`, splitting syntactic `And`
    conjunctions when heterogeneous conjuncts require distinct domain closers. -/
private def closeAllWithCrushCore : TacticM Unit := do
  let goals ← getUnsolvedGoals
  let mut remaining : List MVarId := []
  for g in goals do
    setGoals [g]
    if (← runTrjittPortfolioWithCongr).isSome then
      continue
    let subgoals ← splitSyntacticAnds g
    for sg in subgoals do
      setGoals [sg]
      if (← runTrjittPortfolioWithCongr).isNone then
        remaining := remaining ++ [sg]
  setGoals remaining
  if !remaining.isEmpty then
    throwError "trjitt_crush_core: remaining open goals could not be closed"

/-- `trjitt_crush_core`: unified end-to-end automation combining `intros`, `trjitt_invert_step`,
    `trjitt_wp_run`, syntactic conjunction splitting, `trjitt_congr`, `trjitt_mono_bfs`,
    `trjitt_fin_reg`, `trjitt_pull_frame`, `omega`, `bv_omega`, contextual loop `simp`, and `grind`. -/
elab "trjitt_crush_core" : tactic => do
  evalTactic (← `(tactic| try intros))
  evalTactic (← `(tactic| try trjitt_invert_step))
  evalTactic (← `(tactic| all_goals (try trjitt_wp_run)))
  closeAllWithCrushCore

/-- `trjitt_crush_core [def1, ...]`: unified pipeline unfolding listed step definitions first. -/
elab "trjitt_crush_core" "[" ids:ident,* "]" : tactic => do
  evalTactic (← `(tactic| try intros))
  evalTactic (← `(tactic| try trjitt_invert_step [$ids,*]))
  evalTactic (← `(tactic| all_goals (try trjitt_wp_run)))
  closeAllWithCrushCore

end CongrEngine

/-! ## Part 5: Pre-Derived `#trjitt_autocong` on Real Imported `Trjitt` Functions -/

section PreDerivedAutoCong

-- `PackedIrProg` & `PackedIrState` (`Trjitt.Ir.PackedIr`)
#trjitt_autocong Trjitt.Ir.PackedIrProg.isLeader
#trjitt_autocong Trjitt.Ir.PackedIrProg.getSlotRaw
#trjitt_autocong Trjitt.Ir.PackedIrProg.getSlot
#trjitt_autocong Trjitt.Ir.PackedIrProg.getSlotRawFast
#trjitt_autocong Trjitt.Ir.PackedIrStateValid

-- `VmState` (`Trjitt.SbpfSem`)
#trjitt_autocong Trjitt.Sbpf.VmState.getReg
#trjitt_autocong Trjitt.Sbpf.RegsWf
#trjitt_autocong Trjitt.Sbpf.WinValid

-- `ArenaSlabs` (`IVarSlab`, `LVarU16Slab`, `GenTable`, `PotentialArena11`)
#trjitt_autocong Trjitt.ArenaSlabs.IVarSlab.getRaw
#trjitt_autocong Trjitt.ArenaSlabs.IVarSlab.get?
#trjitt_autocong Trjitt.ArenaSlabs.IVarSlab.isResolved
#trjitt_autocong Trjitt.ArenaSlabs.LVarU16Slab.getRaw
#trjitt_autocong Trjitt.ArenaSlabs.LVarU16Slab.get
#trjitt_autocong Trjitt.ArenaSlabs.GenTable.lookup
#trjitt_autocong Trjitt.ArenaSlabs.PotentialArena11.get?
#trjitt_autocong Trjitt.ArenaSlabs.PotentialArena11.canonicalize

-- `FrameSpec` (`CodeBuf` emitters & `HostSpan`)
#trjitt_autocong Trjitt.Tactics.FrameSpec.CodeBuf.emitU8
#trjitt_autocong Trjitt.Tactics.FrameSpec.CodeBuf.emitU16LE
#trjitt_autocong Trjitt.Tactics.FrameSpec.CodeBuf.emitU32LE
#trjitt_autocong Trjitt.Tactics.FrameSpec.CodeBuf.emitI32LE
#trjitt_autocong Trjitt.Tactics.FrameSpec.CodeBuf.emitArm64Word
#trjitt_autocong Trjitt.Tactics.FrameSpec.CodeBuf.markPc
#trjitt_autocong Trjitt.Tactics.FrameSpec.spanContains

end PreDerivedAutoCong

/-! ## Part 6: Non-Vacuous Self-Tests (16 Tests) & `#trjitt_verify_axioms` Gates -/

section SelfTests

open BitVec
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit

/-- Helper reading only `cb.bytes` through `CodeBuf.emitU8` (exercises transitive unfolding +
    structure matcher + constructor projection reduction in `#trjitt_autocong`). -/
def codeBufEmitBytesOnly (cb : CodeBuf) (v : UInt8) : ByteArray :=
  (cb.emitU8 v).bytes

/-- Helper reading only `cb.bytes.size` (drops `pcOffs` and `fixups`). -/
def codeBufByteLen (cb : CodeBuf) : Nat :=
  match cb with
  | ⟨bytes, _, _⟩ => bytes.size

/-- Multi-field compiler state modeling nested cross-struct calls (`foo (bar s₁) s₁`). -/
structure ToyJitState where
  progTag   : Nat
  regMask   : UInt32
  codeBytes : ByteArray
  debugLog  : List String
  metrics   : Nat
  deriving Inhabited

/-- Auxiliary struct modeling a target machine view. -/
structure ToyMachView where
  pc    : BitVec 64
  flags : UInt8
  trace : Nat
  deriving Inhabited

/-- Reads ONLY `s.progTag` (1 of 5 fields). -/
def toyExtractTag (s : ToyJitState) : Nat :=
  s.progTag * 2 + 1

/-- Multi-struct function reading `tag`, `s.codeBytes`, and `m.pc` (dropping `regMask`, `debugLog`,
    `metrics`, `m.flags`, `m.trace`). -/
def toyCombineState (tag : Nat) (s : ToyJitState) (m : ToyMachView) : Nat :=
  tag + s.codeBytes.size + m.pc.toNat

/-- Unused / phantom structure parameter (`0` projected fields → `0` hypotheses on `s₁, s₂`!). -/
def toyIgnoreState (_s : ToyJitState) (k : Nat) : Nat :=
  k + 7

/-- Opaque-escape function passing `s` whole to an unknown function parameter `obs`
    (conservatively requires `s₁ = s₂`). -/
def toyOpaqueObserve (obs : ToyJitState → Nat) (s : ToyJitState) : Nat :=
  obs s + 1

#trjitt_autocong codeBufEmitBytesOnly
#trjitt_autocong codeBufByteLen
#trjitt_autocong toyExtractTag
#trjitt_autocong toyCombineState
#trjitt_autocong toyIgnoreState
#trjitt_autocong toyOpaqueObserve

/-- Multi-branch operational step for combined `trjitt_crush_core` testing. -/
def toyStepDecode (limit pc : Nat) (opt : Option Nat) : Except UInt32 Nat :=
  match opt with
  | none => .error 1
  | some delta =>
    if pc < limit then .ok (pc + delta)
    else .error 2

/-- Self-Test 1: Mutating unprojected fields (`slots`, `numSlots`, `rawText`) of real `PackedIrProg`
    discharges `isLeader` equality in **1 single line (`by trjitt_congr`)**! -/
theorem test_autocong_packedIrProg_isLeader_update
    (prog : PackedIrProg) (newSlots newRaw : ByteArray) (pc : Nat) :
    PackedIrProg.isLeader { prog with slots := newSlots, numSlots := 999, rawText := newRaw } pc =
    PackedIrProg.isLeader prog pc := by
  trjitt_congr

/-- Self-Test 2: Transitive helper unfolding (`PackedIrProg.getSlot → getSlotRaw → p.slots`):
    mutating `leaders` and `entryPc` discharges `getSlot` equality in **1 single line**! -/
theorem test_autocong_packedIrProg_getSlot_transitive
    (prog : PackedIrProg) (newLeaders : BitSet) (pc : Nat) :
    PackedIrProg.getSlot { prog with leaders := newLeaders, entryPc := 77 } pc =
    PackedIrProg.getSlot prog pc := by
  trjitt_congr

/-- Self-Test 3: Real `CodeBuf` unprojected-field mutation (`fixups`, `pcOffs`) on both
    `codeBufEmitBytesOnly` (through `emitU8`) and `codeBufByteLen` (`match` destructuring)! -/
theorem test_autocong_codeBuf_unprojected_fixups
    (cb : CodeBuf) (newPcs : Array UInt32) (newFixups : Trjitt.Tactics.FrameSpec.FixupSlab) (v : UInt8) :
    codeBufEmitBytesOnly { cb with pcOffs := newPcs, fixupData := newFixups } v =
      codeBufEmitBytesOnly cb v ∧
    codeBufByteLen { cb with fixupData := newFixups } = codeBufByteLen cb := by
  constructor <;> trjitt_congr

/-- Self-Test 4: Real `VmState` (10 fields): mutating `pc`, `cu`, `faultVaddr`, `faultKind`,
    `returnData` discharges `VmState.getReg`, `RegsWf` (`↔`), and `WinValid` (`↔`) in 1 line! -/
theorem test_autocong_vmState_getReg_regsWf_winValid
    (vm : VmState) (r : Reg) (w : LiveWindow) :
    VmState.getReg { vm with pc := 42, cu := 0, faultKind := 3 } r = VmState.getReg vm r ∧
    (RegsWf { vm with pc := 42, cu := 0 } ↔ RegsWf vm) ∧
    (WinValid { vm with pc := 42, cu := 0, faultVaddr := 0xDEAD, faultKind := 5 } w ↔ WinValid vm w) := by
  refine ⟨?_, ?_, ?_⟩ <;> trjitt_congr

/-- Self-Test 5: Real `Prop`-valued `PackedIrStateValid` drops `coldMidBlock` (`↔` congruence). -/
theorem test_autocong_packedIrStateValid_iff
    (st : PackedIrState) (cold : Bool) :
    PackedIrStateValid { st with coldMidBlock := cold } ↔ PackedIrStateValid st := by
  trjitt_congr

/-- Self-Test 6: Dependent-invariant structures (`IVarSlab`, `GenTable`, `PotentialArena11`)
    skip their `Prop` proof fields automatically and discharge via field equalities. -/
theorem test_autocong_arena_slabs_dependent_props
    (s₁ s₂ : IVarSlab) (hcap : s₁.cap = s₂.cap) (hbuf : s₁.buf = s₂.buf)
    (a₁ a₂ : PotentialArena11) (habuf : a₁.buf = a₂.buf) (hagen : a₁.curGen = a₂.curGen)
    (i : Nat) (r : Reg) :
    s₁.get? i = s₂.get? i ∧
    s₁.isResolved i = s₂.isResolved i ∧
    a₁.canonicalize r = a₂.canonicalize r := by
  refine ⟨?_, ?_, ?_⟩ <;> trjitt_congr

/-- Self-Test 7: Multi-struct & nested-call `foo (bar s₁) s₁ m₁ = foo (bar s₂) s₂ m₂` solved
    recursively by **1 single line (`by trjitt_congr`)**! -/
theorem test_autocong_multi_struct_nested_recursive
    (s₁ s₂ : ToyJitState) (m₁ m₂ : ToyMachView)
    (htag : s₁.progTag = s₂.progTag)
    (hbytes : s₁.codeBytes = s₂.codeBytes)
    (hpc : m₁.pc = m₂.pc) :
    toyCombineState (toyExtractTag s₁) s₁ m₁ = toyCombineState (toyExtractTag s₂) s₂ m₂ := by
  trjitt_congr

/-- Self-Test 8: Unused/phantom structure parameter (`0` projected fields) requires **ZERO**
    hypotheses on `s₁, s₂` (verified both via `trjitt_congr` and direct `.autocong` invocation!). -/
theorem test_autocong_unused_struct_zero_hyps
    (s₁ s₂ : ToyJitState) (k : Nat) :
    toyIgnoreState s₁ k = toyIgnoreState s₂ k :=
  toyIgnoreState.autocong rfl

theorem test_autocong_unused_struct_tactic
    (s₁ s₂ : ToyJitState) (k : Nat) :
    toyIgnoreState s₁ (k + 0) = toyIgnoreState s₂ k := by
  trjitt_congr

/-- Self-Test 9: Opaque-escape parameter conservatively requires `s₁ = s₂` and closes via `trjitt_congr`. -/
theorem test_autocong_opaque_escape_conservative
    (obs : ToyJitState → Nat) (s₁ s₂ : ToyJitState) (hs : s₁ = s₂) :
    toyOpaqueObserve obs s₁ = toyOpaqueObserve obs s₂ := by
  trjitt_congr

/-- Self-Test 10: Domain-injecting `@[congr]` on `List.foldl` & `List.map` lets `simp` simplify
    inside bounded list loop bodies using the injected `x ∈ xs` hypothesis! -/
theorem test_loop_congr_list_foldl_and_map
    (xs : List Nat) (h : ∀ x ∈ xs, x < 16) :
    xs.foldl (fun acc x => acc + if x < 16 then x else 999) 0 =
      xs.foldl (fun acc x => acc + x) 0 ∧
    xs.map (fun x => if x < 16 then x + 1 else 0) =
      xs.map (fun x => x + 1) := by
  constructor <;> simp +contextual [h]

/-- Self-Test 11: Domain-injecting `@[congr]` on `Nat.fold` & `Array.foldl` lets `simp` discharge
    in-bounds array indexing (`a[i]!` → `a[i]`, `(a.push v)[i]!` → `a[i]!`) using injected `i < n` / `x ∈ as`! -/
theorem test_loop_congr_nat_fold_and_array_foldl
    (a : Array Nat) (h : ∀ x ∈ a, x < 64) :
    Nat.fold a.size (fun i _ acc => acc + (if i < a.size then a[i]! else 99)) 0 =
      Nat.fold a.size (fun i hi acc => acc + a[i]) 0 ∧
    a.foldl (fun acc x => acc + if x < 64 then x else 0) 0 =
      a.foldl (fun acc x => acc + x) 0 := by
  constructor
  · simp +contextual [getElem!_pos]
  · simp +contextual [h]

/-- Self-Test 12: Composition of loop `@[congr]` (`List.foldl`) + footprint `@[trjitt_autocong]`
    (`PackedIrProg.isLeader`) solved in **1 single line (`by trjitt_congr`)**! -/
theorem test_congr_loop_plus_autocong_composition
    (prog : PackedIrProg) (newSlots : ByteArray) (pcs : List Nat) :
    pcs.foldl (fun acc pc => acc + if PackedIrProg.isLeader { prog with slots := newSlots } pc then 1 else 0) 0 =
    pcs.foldl (fun acc pc => acc + if PackedIrProg.isLeader prog pc then 1 else 0) 0 := by
  trjitt_congr

/-- Self-Test 13: `trjitt_congr` discharging projection subgoals via `trjitt_pull_frame`
    (ARM64 `Arm64Frame`), `trjitt_mono_bfs` (`IVarSlab.Le`), `omega`, and `bv_omega`! -/
theorem test_congr_subgoal_dischargers_frame_mono_bv
    (zones : ZoneMap) (s0 s1 : ArmState)
    (r0 : UInt8) (hr0 : r0.toNat < 11)
    (hf : Arm64Frame zones (regBit xTmp1.toNat) 0 s0 s1)
    (sl0 sl1 : IVarSlab) (i j : Nat) (v w : UInt32)
    (hres : sl0.get? i = some v) (hle : IVarSlab.Le (sl0.resolve j w) sl1)
    (u : BitVec 64) (hu : u.toNat < 200)
    (s : ToyJitState) (m : ToyMachView) :
    toyCombineState (toyExtractTag { s with debugLog := ["log"] }) { s with metrics := 7 }
      { m with pc := r (.GPR (gprOf r0)) s1, flags := 1 } =
    toyCombineState (toyExtractTag s) s
      { m with pc := r (.GPR (gprOf r0)) s0, trace := 99 } ∧
    (sl1.get? i = some v) ∧
    toyIgnoreState s (u + 1#64).toNat = toyIgnoreState { s with metrics := 1 } (u.toNat + 1) := by
  refine ⟨by trjitt_congr, by trjitt_mono_bfs, by trjitt_congr⟩

/-- Self-Test 14: Partial interactive `trjitt_congr` reduces `isLeader p₁ pc = isLeader p₂ pc`
    strictly to the 1 footprint subgoal `p₁.leaders = p₂.leaders` (never demanding `p₁ = p₂`!). -/
theorem test_congr_partial_exposes_only_footprint
    (p₁ p₂ : PackedIrProg) (pc : Nat)
    (hnb : p₁.leaders.numBits = p₂.leaders.numBits)
    (hbs : p₁.leaders.bytes = p₂.leaders.bytes) :
    p₁.isLeader pc = p₂.isLeader pc := by
  trjitt_congr
  cases h1 : p₁.leaders
  cases h2 : p₂.leaders
  simp_all

/-- Self-Test 15: `trjitt_crush_core [toyStepDecode]` combines `trjitt_invert_step` + `trjitt_congr`
    + `trjitt_mono_bfs` + `trjitt_fin_reg` + `bv_omega` in **1 single line**! -/
theorem test_trjitt_crush_core_unified
    (limit pc out : Nat) (opt : Option Nat)
    (hstep : toyStepDecode limit pc opt = .ok out)
    (prog : PackedIrProg) (newSlots : ByteArray)
    (b0 : CodeBuf) (off : Nat) (bs : List UInt8) (hs : CodeBuf.SliceAt b0.bytes off bs)
    (r0 : UInt8) (hr0 : r0.toNat < 11)
    (u : BitVec 64) (hu : u.toNat < 500) :
    pc < limit ∧
    PackedIrProg.isLeader { prog with slots := newSlots } pc = PackedIrProg.isLeader prog pc ∧
    CodeBuf.SliceAt (((b0.emitU8 0x90).markPc 0).emitU32LE 0x12345678).bytes off bs ∧
    ((flagsBit &&& regBit (gprOf r0).toNat) == 0) = true ∧
    (u + 1#64).toNat = u.toNat + 1 := by
  trjitt_crush_core [toyStepDecode]

/-- Self-Test 16: Verify `runTrjittPortfolioWithCongr` returns a checked `TSyntax `tactic`
    (`trjitt_congr`) ready for `waterfall?` integration on a non-`rfl` footprint equality. -/
theorem test_portfolio_with_congr_returns_syntax
    (p₁ p₂ : PackedIrProg) (h : p₁.leaders = p₂.leaders) (pc : Nat) :
    PackedIrProg.isLeader p₁ pc = PackedIrProg.isLeader p₂ pc := by
  run_tac do
    let some tac ← runTrjittPortfolioWithCongr
      | throwError "expected `runTrjittPortfolioWithCongr` to close goal and return `TSyntax`"
    let s := toString tac.raw.prettyPrint
    if (s.splitOn "trjitt_congr").length ≤ 1 then
      throwError "expected `trjitt_congr` suggestion, got `{s}`"

end SelfTests

/-! ## Part 7: `#trjitt_verify_axioms` Allowlist Gates (Strictly `[propext, Classical.choice, Quot.sound]`) -/

-- Loop `@[congr]` theorems
#trjitt_verify_axioms list_foldl_mem_congr
#trjitt_verify_axioms list_map_mem_congr
#trjitt_verify_axioms array_foldl_mem_congr
#trjitt_verify_axioms array_map_mem_congr
#trjitt_verify_axioms nat_fold_lt_congr
#trjitt_verify_axioms nat_foldRev_lt_congr

-- Pre-derived `.autocong` theorems on real imported `Trjitt` functions
#trjitt_verify_axioms Trjitt.Ir.PackedIrProg.isLeader.autocong
#trjitt_verify_axioms Trjitt.Ir.PackedIrProg.getSlotRaw.autocong
#trjitt_verify_axioms Trjitt.Ir.PackedIrProg.getSlot.autocong
#trjitt_verify_axioms Trjitt.Ir.PackedIrProg.getSlotRawFast.autocong
#trjitt_verify_axioms Trjitt.Ir.PackedIrStateValid.autocong
#trjitt_verify_axioms Trjitt.Sbpf.VmState.getReg.autocong
#trjitt_verify_axioms Trjitt.Sbpf.RegsWf.autocong
#trjitt_verify_axioms Trjitt.Sbpf.WinValid.autocong
#trjitt_verify_axioms Trjitt.ArenaSlabs.IVarSlab.getRaw.autocong
#trjitt_verify_axioms Trjitt.ArenaSlabs.IVarSlab.get?.autocong
#trjitt_verify_axioms Trjitt.ArenaSlabs.IVarSlab.isResolved.autocong
#trjitt_verify_axioms Trjitt.ArenaSlabs.LVarU16Slab.getRaw.autocong
#trjitt_verify_axioms Trjitt.ArenaSlabs.LVarU16Slab.get.autocong
#trjitt_verify_axioms Trjitt.ArenaSlabs.GenTable.lookup.autocong
#trjitt_verify_axioms Trjitt.ArenaSlabs.PotentialArena11.get?.autocong
#trjitt_verify_axioms Trjitt.ArenaSlabs.PotentialArena11.canonicalize.autocong
#trjitt_verify_axioms Trjitt.Tactics.FrameSpec.CodeBuf.emitU8.autocong
#trjitt_verify_axioms Trjitt.Tactics.FrameSpec.CodeBuf.emitU16LE.autocong
#trjitt_verify_axioms Trjitt.Tactics.FrameSpec.CodeBuf.emitU32LE.autocong
#trjitt_verify_axioms Trjitt.Tactics.FrameSpec.CodeBuf.emitI32LE.autocong
#trjitt_verify_axioms Trjitt.Tactics.FrameSpec.CodeBuf.emitArm64Word.autocong
#trjitt_verify_axioms Trjitt.Tactics.FrameSpec.CodeBuf.markPc.autocong
#trjitt_verify_axioms Trjitt.Tactics.FrameSpec.spanContains.autocong

-- `@[trjitt_autocong]` attribute-derived self-test theorems
#trjitt_verify_axioms codeBufEmitBytesOnly.autocong
#trjitt_verify_axioms codeBufByteLen.autocong
#trjitt_verify_axioms toyExtractTag.autocong
#trjitt_verify_axioms toyCombineState.autocong
#trjitt_verify_axioms toyIgnoreState.autocong
#trjitt_verify_axioms toyOpaqueObserve.autocong

-- All 16 self-tests
#trjitt_verify_axioms test_autocong_packedIrProg_isLeader_update
#trjitt_verify_axioms test_autocong_packedIrProg_getSlot_transitive
#trjitt_verify_axioms test_autocong_codeBuf_unprojected_fixups
#trjitt_verify_axioms test_autocong_vmState_getReg_regsWf_winValid
#trjitt_verify_axioms test_autocong_packedIrStateValid_iff
#trjitt_verify_axioms test_autocong_arena_slabs_dependent_props
#trjitt_verify_axioms test_autocong_multi_struct_nested_recursive
#trjitt_verify_axioms test_autocong_unused_struct_zero_hyps
#trjitt_verify_axioms test_autocong_unused_struct_tactic
#trjitt_verify_axioms test_autocong_opaque_escape_conservative
#trjitt_verify_axioms test_loop_congr_list_foldl_and_map
#trjitt_verify_axioms test_loop_congr_nat_fold_and_array_foldl
#trjitt_verify_axioms test_congr_loop_plus_autocong_composition
#trjitt_verify_axioms test_congr_subgoal_dischargers_frame_mono_bv
#trjitt_verify_axioms test_congr_partial_exposes_only_footprint
#trjitt_verify_axioms test_trjitt_crush_core_unified
#trjitt_verify_axioms test_portfolio_with_congr_returns_syntax

end Trjitt.Tactics.AutoCong
