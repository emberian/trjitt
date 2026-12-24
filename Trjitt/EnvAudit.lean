import Trjitt.AxiomGate

/-!
Audit the compiled environment, including generated and private declarations. Ownership
comes from the defining module, even for declarations in the root namespace. The default
scope is all built Trjitt modules. Pass module names to check a smaller import closure.

Foreign axioms are looked for behind every declaration, and opaque loops in the statement of every theorem. Whether a premise is
false on its face, repeats the conclusion or is never used is asked of the results: the theorems that README or paper name, and
those called `*_sound`, `*_spec` or `*_e2e`. That no premise is `False` does not say that the premises hold together somewhere;
for that a theorem needs a witness.
Only import trusted build products, since Lean runs their initializers to load extensions.
-/

open Lean Meta

namespace Trjitt.EnvAudit

structure Finding where
  severity : String
  rule : String
  moduleName : Name
  declaration : Name
  detail : String
  deriving ToJson

structure Report where
  modules : Array Name := #[]
  declarations : Nat := 0
  theorems : Nat := 0
  /-- Theorems whose premises were looked at. -/
  results : Nat := 0
  safeDefinitions : Nat := 0
  findings : Array Finding := #[]
  deriving ToJson

private def barrier (env : Environment) (n : Name) : Bool :=
  [`Lean.Loop.forIn, `Lean.Loop.forIn.loop, `Lean.instForInLoopUnitOfMonad,
    `repeatM, `repeatM.impl].contains (privateToUserName n) ||
  match env.find? n with
  | some (.opaqueInfo _) =>
    isExtern env n || (env.find? (Compiler.mkUnsafeRecName n)).any (·.isPartial)
  | some ci => ci.isPartial
  | none => false

/-- What a text for readers names: every word between backticks, and every `\decl{...}` of the paper. -/
def namedIn (text : String) : Array String := Id.run do
  let mut out := #[]
  let mut code := false
  for part in text.splitOn "`" do
    if code && !part.isEmpty && !part.any Char.isWhitespace then out := out.push part
    code := !code
  for part in (text.splitOn "\\decl{").drop 1 do
    out := out.push (((part.splitOn "}").headD "").replace "\\_" "_")
  return out

/-- The files whose words `named` collects. -/
def papers : List System.FilePath := ["README.md", "docs/paper/main.tex", "docs/paper/appendix.tex"]

/-- The premises of a theorem are looked at if its name says that it is a result, or if README or paper name it, in full or by its last parts. -/
private def isResult (named : Std.HashSet String) (n : Name) : Bool :=
  let user := privateToUserName n
  let parts := user.components
  (!isPrivateName n && ["_sound", "_spec", "_e2e"].any (n.toString.endsWith ·)) ||
    (List.range parts.length).any fun i => named.contains (".".intercalate ((parts.drop i).map toString))

/-- Open both terms with the same locals. A later dependent binder counts as a use.
Check instance registration at the class head, independently of the local context. -/
private def statements (env : Environment) (named : Std.HashSet String) (mod : Name) (d : TheoremVal) :
    MetaM (Array Finding) := do
  let mut issues := #[]
  for n in d.type.getUsedConstants do
    if barrier env n then
      issues := issues.push ⟨"P1", "proof.opaque_loop_in_spec", mod, d.name, s!"references {n}"⟩
  let spec := isResult named d.name
  if !spec && (d.type.find? fun e => e.isForall && e.binderInfo.isInstImplicit).isNone then
    return issues
  forallTelescope d.type fun xs target => do
    let mut issues := issues
    let proof := d.value.beta xs
    for i in [:xs.size] do
      let x := xs[i]!
      let decl ← x.fvarId!.getDecl
      let t := decl.type.consumeMData
      if decl.binderInfo.isInstImplicit then
        let cls ← whnfR t
        let some c := cls.getAppFn.constName? | continue
        if isClass env c then
          let (entries, _) ← (← getGlobalInstancesIndex).getMatchLiberal cls
          let erased ← getErasedInstances
          unless entries.any (fun e => e.globalName?.any (!erased.contains ·)) do
            issues := issues.push ⟨"P0", "spec.uninhabited_class", mod, d.name,
              s!"no global instances of {c}"⟩
        continue
      unless spec && (← isProp t) do continue
      let label := s!"premise {i+1} ({decl.userName})"
      let rest := xs.extract (i+1) xs.size
      if (← whnfR t).isConstOf `False then
        issues := issues.push ⟨"P1", "spec.vacuous_trivial", mod, d.name, label ++ " is False"⟩
      else if (← withReducible <| isDefEq t target) ||
          (t.isForall && t == (← mkForallFVars rest target).consumeMData) then
        issues := issues.push ⟨"P1", "spec.vacuous_trivial", mod, d.name,
          label ++ " repeats the conclusion"⟩
      unless proof.containsFVar x.fvarId! || target.containsFVar x.fvarId! ||
          (← rest.anyM fun y => return (← inferType y).containsFVar x.fvarId!) do
        issues := issues.push ⟨"P2", "spec.unused", mod, d.name,
          label ++ " absent from proof and remaining signature"⟩
    return issues

private def audit (named : Std.HashSet String) (report : Report) : MetaM Report := do
  let env ← getEnv
  let modules := env.header.moduleNames.filter fun m =>
    (`Trjitt).isPrefixOf m && !report.modules.contains m
  let mut r := { report with modules := report.modules ++ modules }
  let selected := env.header.moduleNames.map (modules.contains ·)
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless selected[idx.toNat]! do
      -- A foreign module can contribute declarations to our namespace.
      unless (`Trjitt).isPrefixOf (privateToUserName name) && !report.modules.contains mod do
        continue
      unless r.modules.contains mod do r := { r with modules := r.modules.push mod }
    r := { r with declarations := r.declarations + 1 }
    match ci with
    | .thmInfo d =>
      r := { r with theorems := r.theorems + 1,
                    results := r.results + (if isResult named d.name then 1 else 0),
                    findings := r.findings ++ (← statements env named mod d) }
    | .defnInfo d =>
      if d.safety != .safe then continue
      r := { r with safeDefinitions := r.safeDefinitions + 1 }
    | .axiomInfo _ | .opaqueInfo _ => pure ()
    | _ => continue
    for ax in ← collectAxioms name do
      unless AxiomGate.allowedAxioms.contains ax do
        r := { r with findings := r.findings.push ⟨"P0", "axiom.illegal", mod, name, s!"depends on {ax}"⟩ }
  return r

private def discover : IO (Array Name) := do
  let root : System.FilePath := ".lake/build/lib/lean"
  let mut modules := #[]
  if ← (root / "Trjitt.olean").pathExists then modules := modules.push `Trjitt
  for file in ← (root / "Trjitt").walkDir do
    if file.extension == some "olean" then
      let parts := (file.withExtension "").components.drop root.components.length
      -- A tree that was built before keeps the compiled form of a module whose source is gone.
      if ← ((System.mkFilePath parts).withExtension "lean").pathExists then
        modules := modules.push (parts.foldl Name.str .anonymous)
  if modules.all (· == `Trjitt.EnvAudit) then
    throw <| IO.userError "No compiled project modules found. Build Trjitt first."
  return modules.qsort Name.lt

/-- Whether a compiled module defines a top-level `main`, as the root of an executable does. Two such modules cannot be
imported together. -/
private def definesMain (m : Name) : IO Bool := do
  return (← readModuleData (← findOLean m)).1.constNames.contains `main

/-- Executable roots each define a separate top-level main. Import those roots in
separate environments and count each defining module only on its first visit. -/
unsafe def run (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let json := args.contains "--json"
  let targets := args.filter (· != "--json")
  let mods ← if targets.isEmpty then discover else pure (targets.toArray.map String.toName)
  let exes ← mods.filterM definesMain
  let lib := mods.filter (!exes.contains ·)
  let mut named : Std.HashSet String := {}
  for file in papers do
    if ← file.pathExists then named := named.insertMany (namedIn (← IO.FS.readFile file))
  let mut r : Report := {}
  for batch in #[lib] ++ exes.map (fun m => #[m]) do
    if batch.isEmpty then continue
    enableInitializersExecution
    let env ← importModules (batch.map fun m => { module := m }) {} (loadExts := true)
    let (result, _, _) ← (audit named r).toIO
      { fileName := "<audit>", fileMap := default, maxHeartbeats := 0 } { env }
    r := result
  if r.modules.isEmpty then throw <| IO.userError "No Trjitt modules in import closure"
  let key := fun (f : Finding) => s!"{f.severity} {f.moduleName} {f.declaration} {f.rule} {f.detail}"
  r := { r with modules := r.modules.qsort Name.lt,
                findings := r.findings.qsort fun a b => key a < key b }
  let p0 := (r.findings.filter (·.severity == "P0")).size
  if json then
    IO.println (toJson r).compress
  else
    for issue in r.findings do
      IO.println s!"{issue.severity} {issue.rule} {issue.moduleName} {issue.declaration}: {issue.detail}"
    IO.println s!"Checked {r.declarations} declarations across {r.modules.size} Trjitt modules: \
      {r.theorems} theorems ({r.results} of them results whose premises were checked), {r.safeDefinitions} safe definitions, {p0} P0, {r.findings.size - p0} warnings."
  return if p0 == 0 then 0 else 1

end Trjitt.EnvAudit

unsafe def main (args : List String) : IO UInt32 := Trjitt.EnvAudit.run args
