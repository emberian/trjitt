import Trjitt.AxiomGate

/-!
Audit all built Trjitt modules (or the specified import closure), including private, generated
and root-namespace declarations. Only import trusted builds: loading extensions runs initializers.

Inspect compiler substitutions independently of kernel axiom dependencies. Check result premises
on public *_sound, *_spec and *_e2e theorems, reader-facing names, and AxiomGate targets.
The contradiction checks look for incompatible bare premises and types with no constructors. Consistency still needs a witness.
Report a pass or an emitter that has theorems and that no exported function and no `main` reaches (`unused.component`).
Use --json for the complete inventory or --self-test for synthetic positive and negative controls.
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

structure Binding where
  moduleName : Name
  declaration : Name
  detail : String
  deriving ToJson

structure Report where
  modules : Array Name := #[]
  declarations : Nat := 0
  theorems : Nat := 0
  results : Nat := 0
  verifiedTheorems : Nat := 0
  safeDefinitions : Nat := 0
  externs : Array Binding := #[]
  implementedBy : Array Binding := #[]
  generatedCtorIdx : Array Binding := #[]
  csimp : Array Binding := #[]
  findings : Array Finding := #[]
  deriving ToJson

/-- Match the defining module, exact kernel name (including privacy), backend and complete
entry list. In particular, a new inline expression under an old name is a new trust decision. -/
private def externManifest : Array (Name × Name × ExternEntry) :=
  let c (m n : Name) (symbol : String) := (m, n, ExternEntry.standard `all symbol)
  let priv (m n : Name) := c m (mkPrivateNameCore m n)
  #[
    c `Trjitt.Backend.X64CodeBuf `Trjitt.Backend.X64CodeBuf.pushLe64Fast "trjitt_ba_push_u64_le",
    c `Trjitt.ElfReloc `Trjitt.ElfReloc.zeroByteArray "trjitt_zero_byte_array",
    priv `Trjitt.ExecSemHost `Trjitt.ExecSemHost.rawSemHostSyscall "trjitt_sem_host_syscall",
    priv `Trjitt.ExecSemHost `Trjitt.ExecSemHost.rawSemLoadCtx "trjitt_sem_load_ctx",
    priv `Trjitt.ExecSemHost `Trjitt.ExecSemHost.rawSemStoreCtx "trjitt_sem_store_ctx",
    c `Trjitt.ByteBounds `Trjitt.FastByteSlab.baGetU32LE "trjitt_ba_get_u32_le",
    c `Trjitt.ByteBounds `Trjitt.FastByteSlab.baGetU64LE "trjitt_ba_get_u64_le",
    c `Trjitt.ByteBounds `Trjitt.FastByteSlab.baSetU32LE "trjitt_ba_set_u32_le",
    c `Trjitt.ByteBounds `Trjitt.FastByteSlab.baSetU64LE "trjitt_ba_set_u64_le",
    c `Trjitt.FastByteSlab `Trjitt.FastByteSlab.baReadU16LE "trjitt_ba_read_u16_le",
    c `Trjitt.FastByteSlab `Trjitt.FastByteSlab.baReadU32LE "trjitt_ba_read_u32_le",
    c `Trjitt.FastByteSlab `Trjitt.FastByteSlab.baReadU64LE "trjitt_ba_read_u64_le",
    c `Trjitt.FastByteSlab `Trjitt.FastByteSlab.baWriteU16LE "trjitt_ba_write_u16_le",
    c `Trjitt.FastByteSlab `Trjitt.FastByteSlab.baWriteU32LE "trjitt_ba_write_u32_le",
    c `Trjitt.FastByteSlab `Trjitt.FastByteSlab.baWriteU64LE "trjitt_ba_write_u64_le",
    priv `Trjitt.NativeExec `Trjitt.NativeExec.allocZeroSlab "trjitt_zero_byte_array",
    priv `Trjitt.NativeExec `Trjitt.NativeExec.rawArenaCreate "trjitt_arena_create",
    priv `Trjitt.NativeExec `Trjitt.NativeExec.rawArenaExecSlot "trjitt_arena_exec_slot",
    priv `Trjitt.NativeExec `Trjitt.NativeExec.rawArenaExecSlotFull "trjitt_arena_exec_slot_full",
    priv `Trjitt.NativeExec `Trjitt.NativeExec.rawArenaExecSlotMasked "trjitt_arena_exec_slot_masked",
    priv `Trjitt.NativeExec `Trjitt.NativeExec.rawArenaExecSlotRawBuf "trjitt_arena_exec_slot_raw_buf",
    priv `Trjitt.NativeExec `Trjitt.NativeExec.rawArenaExecSlotSvm "trjitt_arena_exec_slot_svm",
    priv `Trjitt.NativeExec `Trjitt.NativeExec.rawArenaExecSlotSvmFull "trjitt_arena_exec_slot_svm_full",
    priv `Trjitt.NativeExec `Trjitt.NativeExec.rawArenaInstallCode "trjitt_arena_install_code",
    priv `Trjitt.NativeExec `Trjitt.NativeExec.rawArenaReset "trjitt_arena_reset",
    priv `Trjitt.NativeExec `Trjitt.NativeExec.rawArenaStats "trjitt_arena_stats",
    priv `Trjitt.NativeExec `Trjitt.NativeExec.rawExecNative "trjitt_exec_native",
    priv `Trjitt.NativeExec `Trjitt.NativeExec.rawExecNativeFull "trjitt_exec_native_full",
    priv `Trjitt.NativeExec `Trjitt.NativeExec.rawExecNativeMasked "trjitt_exec_native_masked",
    priv `Trjitt.NativeExec `Trjitt.NativeExec.rawExecNativeSvm "trjitt_exec_native_svm",
    priv `Trjitt.NativeExec `Trjitt.NativeExec.rawExecNativeSvmFull "trjitt_exec_native_svm_full",
    priv `Trjitt.NativeExec `Trjitt.NativeExec.rawHostArch "trjitt_host_arch",
    priv `Trjitt.NativeExec `Trjitt.NativeExec.rawLeanSvmCtxSize "trjitt_lean_svm_ctx_size",
    c `Trjitt.SvmSyscalls `Trjitt.SvmSyscalls.fillBytes "trjitt_fill_bytes",
    c `Trjitt.Tactics.FrameSpec `Trjitt.Tactics.FrameSpec.CodeBuf.appendFixup "trjitt_ba_push_fixup",
    c `Trjitt.Tactics.FrameSpec `Trjitt.Tactics.FrameSpec.CodeBuf.pushPair "trjitt_ba_push_pair",
    c `Trjitt.Tactics.FrameSpec `Trjitt.Tactics.FrameSpec.CodeBuf.pushTriple "trjitt_ba_push_triple",
    c `Trjitt.Backend.X64Packed `Trjitt.Backend.X64CodeBuf.pushPacked "trjitt_ba_push_packed",
    c `Trjitt.Backend.X64Word `Trjitt.Backend.X64Word.pushHere "trjitt_ba_push_packed_here",
    c `Trjitt.Tactics.FrameSpec `Trjitt.Tactics.FrameSpec.CodeBuf.pushWord "trjitt_ba_push_u32_le"
  ]

private def describe : ExternEntry → String
  | .standard b s => s!"{b} {repr s}"
  | .inline b s => s!"{b} inline {repr s}"
  | .adhoc b => s!"{b} adhoc"
  | .opaque => "opaque"

/-- Lean.Meta.Constructions.CtorIdx itself calls setImplementedBy. Recognize only the
compiler's protected pair for this inductive, with the case numbers in order and the
unsafe implementation reading the tag of exactly the discriminant. A suffix is insufficient. -/
private def generatedTag (env : Environment) (n impl : Name) : Bool := Id.run do
  let some ind := isCtorIdxCore? env n | return false
  unless impl == n.str "_impl" && ind.numCtors != 1 && isProtected env n &&
      isProtected env impl && env.getModuleIdxFor? ind.name == env.getModuleIdxFor? n &&
      env.getModuleIdxFor? n == env.getModuleIdxFor? impl do return false
  let some (.defnInfo src) := env.find? n | return false
  let some (.defnInfo dst) := env.find? impl | return false
  unless src.type == dst.type && src.safety == .safe && dst.safety == .unsafe do return false
  let cases := src.value.getLambdaBody
  let arity := ind.numParams + ind.numIndices
  unless cases.isAppOfArity (mkCasesOnName ind.name) (arity + 2 + ind.numCtors) do return false
  let args := cases.getAppArgs
  unless args[arity+1]! == mkBVar 0 do return false
  for i in [:ind.numCtors] do
    unless args[arity+2+i]!.getLambdaBody == mkRawNatLit i do return false
  let some (ty, x) := dst.value.getLambdaBody.app2? `getObjTagNat | return false
  return ty.isAppOfArity ind.name arity && x == mkBVar 0

private def substitutions (env : Environment) (mod n : Name) (r : Report) : Report := Id.run do
  let mut r := r
  if let some data := getExternAttrData? env n then
    let detail := String.intercalate ", " (data.entries.map describe)
    r := { r with externs := r.externs.push ⟨mod, n, detail⟩ }
    unless externManifest.any (fun (m, d, e) => m == mod && d == n && data.entries == [e]) do
      r := { r with findings := r.findings.push ⟨"P0", "tcb.extern", mod, n, detail⟩ }
  if let some impl := Compiler.getImplementedBy? env n then
    let entry : Binding := ⟨mod, n, impl.toString⟩
    if generatedTag env n impl then
      r := { r with generatedCtorIdx := r.generatedCtorIdx.push entry }
    else
      r := { r with implementedBy := r.implementedBy.push entry
                    findings := r.findings.push ⟨"P0", "tcb.implemented_by", mod, n, impl.toString⟩ }
  return r

/-- Count registered proofs, including scoped entries and replacements of foreign constants.
The final from→to map can lose earlier proofs for the same constant. -/
private def rewrites (env : Environment) (idx : ModuleIdx) (mod : Name) (r : Report) :
    MetaM Report := do
  let mut r := r
  for entry in Compiler.CSimp.ext.ext.getModuleEntries env idx do
    let e := match entry with | .global e | .scoped _ e => e
    let detail := s!"{e.fromDeclName} → {e.toDeclName}"
    let ci ← getConstInfo e.thmName
    let axioms ← collectAxioms e.thmName
    if ci.isUnsafe || ci.isPartial || !axioms.all (AxiomGate.allowedAxioms.contains ·) then
      r := { r with findings := r.findings.push ⟨"P0", "tcb.csimp", mod, e.thmName, detail⟩ }
    else
      r := { r with csimp := r.csimp.push ⟨mod, e.thmName, detail⟩ }
  return r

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

/-- Index by final component to avoid formatting every generated theorem name. -/
private abbrev Suffixes := Std.HashMap Name (List Name)

private def indexNames (names : Suffixes) (ss : Array String) : Suffixes :=
  ss.foldl (init := names) fun acc s =>
    let n := s.toName
    acc.alter (n.updatePrefix .anonymous) fun old => some (n :: old.getD [])

private def namedBySuffix (named : Suffixes) (n : Name) : Bool :=
  let candidates := named.getD (n.updatePrefix .anonymous) []
  candidates.any (·.isSuffixOf (privateToUserName n))

private def isResult (named : Suffixes) (n : Name) : Bool :=
  (!isPrivateName n && n.isStr && ["_sound", "_spec", "_e2e"].any (n.getString!.endsWith ·)) ||
    namedBySuffix named n

/-- Only standard Nat instances support this arithmetic. A local LT or OfNat instance
may give the same surface syntax a completely different meaning. -/
private def natLiteral? (e : Expr) : Option Nat := do
  let e := e.consumeMData
  if let some n := e.rawNatLit? then return n
  if e.isConstOf `Nat.zero then return 0
  let some (_, v, _) := e.app3? `OfNat.ofNat | none
  let n ← v.rawNatLit?
  guard (e == mkNatLit n)
  return n

/-- Half-open interval, with no upper bound by default. -/
private structure Bound where
  term : Expr
  lo : Nat := 0
  hi : Option Nat := none

private def bound? (t : Expr) : Option Bound := do
  if let some (ty, a, b) := t.eq? then
    guard (ty.isConstOf `Nat)
    if let some n := natLiteral? b then return ⟨a, n, some (n+1)⟩
    let n ← natLiteral? a
    return ⟨b, n, some (n+1)⟩
  let (a, b, strict) ← match t.getAppFn.constName? with
    | some `Nat.lt | some `Nat.le => do
      let (a, b) ← t.app2? t.getAppFn.constName!
      pure (a, b, t.isAppOf `Nat.lt)
    | some `LT.lt | some `LE.le | some `GT.gt | some `GE.ge => do
      let (ty, inst, a, b) ← t.app4? t.getAppFn.constName!
      let strict := t.isAppOf `LT.lt || t.isAppOf `GT.gt
      guard (ty.isConstOf `Nat && inst.isConstOf (if strict then `instLTNat else `instLENat))
      pure (if t.isAppOf `GT.gt || t.isAppOf `GE.ge then (b, a, strict) else (a, b, strict))
    | _ => none
  if let some n := natLiteral? b then
    return { term := a, hi := some (if strict then n else n+1) }
  let n ← natLiteral? a
  return { term := b, lo := if strict then n+1 else n }

private def Bound.excludes (a : Bound) (n : Nat) : Bool :=
  n < a.lo || a.hi.any (· ≤ n)

private def negated? (t : Expr) : Option Expr := do
  if let some p := t.not? then return p
  if let some (ty, x, y) := t.ne? then
    return mkApp3 (mkConst `Eq t.getAppFn.constLevels!) ty x y
  let (p, q) ← t.arrow?
  guard (q.consumeMData.isConstOf `False)
  return p.consumeMData

private def ctor? (env : Environment) (e : Expr) : Option ConstructorVal := do
  let some (.ctorInfo c) := env.find? (← e.getAppFn.constName?) | none
  guard (e.getAppNumArgs == c.numParams + c.numFields)
  return c

private def distinctValues (env : Environment) (ty a b : Expr) : MetaM Bool := do
  if a == b then return false
  if let some ca := ctor? env a then
    if let some cb := ctor? env b then
      -- Distinct constructors of an inductive proposition need not give distinct proofs.
      return ca.induct == cb.induct && ca.cidx != cb.cidx && !(← isProp ty)
  let literal := fun (e : Expr) =>
    e.isLit || e.isAppOf `OfNat.ofNat || e.isAppOf `Char.ofNat ||
    (e.isAppOf `Neg.neg && e.appArg!.isAppOf `OfNat.ofNat)
  unless literal a && literal b do return false
  -- Compare values, not numeral tokens (e.g. 256 and 0 coincide at UInt8).
  try
    return (← whnf (← mkDecide (← mkEq a b))).isConstOf `Bool.false
  catch _ => return false

private def conflict? (env : Environment) (p q : Expr) : MetaM (Option String) := do
  if negated? p == some q || negated? q == some p then
    return some "proposition and its negation"
  if let some a := bound? p then
    if let some b := bound? q then
      if a.term == b.term && (a.hi.any (· ≤ b.lo) || b.hi.any (· ≤ a.lo)) then
        return some "disjoint Nat intervals"
  if let some (ty, a, b) := p.eq? then
    if let some (_, c, d) := q.eq? then
      for (x, y) in [(a, b), (b, a)] do
        if (x == c && (← distinctValues env ty y d)) ||
            (x == d && (← distinctValues env ty y c)) then
          return some "distinct constructors or literals"
  return none

/-- A single DAG walk collects uses in the proof and dependent signature. A binder
cannot occur in its own type or any earlier type. -/
private def statements (env : Environment) (spec : Bool) (mod : Name) (d : TheoremVal) :
    MetaM (Array Finding) := do
  let mut issues := #[]
  for n in d.type.getUsedConstants do
    if barrier env n then
      issues := issues.push ⟨"P1", "proof.opaque_loop_in_spec", mod, d.name, s!"references {n}"⟩
  if !spec && (d.type.find? fun e => e.isForall && e.binderInfo.isInstImplicit).isNone then
    return issues
  forallTelescope d.type fun xs target => do
    let mut issues := issues
    let mut used : CollectFVars.State := {}
    if spec then
      used := collectFVars (collectFVars {} (d.value.beta xs)) target
      for x in xs do used := collectFVars used (← x.fvarId!.getDecl).type
    let mut prior : Array (String × Expr) := #[]
    let contradiction := fun detail =>
      Finding.mk "P0" "spec.contradiction" mod d.name detail
    for i in [:xs.size] do
      let x := xs[i]!
      let decl ← x.fvarId!.getDecl
      let t := decl.type.consumeMData
      if !spec && !decl.binderInfo.isInstImplicit then continue
      let head ← whnfR t
      let label := s!"premise {i+1} ({decl.userName})"
      if spec then
        if head.isConstOf `False then
          -- Preserve the existing advisory for an explicitly false premise.
          issues := issues.push ⟨"P1", "spec.vacuous_trivial", mod, d.name, label ++ " is False"⟩
        else if let some n := head.getAppFn.constName? then
          if let some (.inductInfo ind) := env.find? n then
            if ind.ctors.isEmpty && head.getAppNumArgs == ind.numParams + ind.numIndices then
              issues := issues.push (contradiction s!"{label} has empty inductive type {n}")
      if decl.binderInfo.isInstImplicit then
        if let some c := head.getAppFn.constName? then
          if isClass env c then
            let (entries, _) ← (← getGlobalInstancesIndex).getMatchLiberal head
            let erased ← getErasedInstances
            unless entries.any (fun e => e.globalName?.any (!erased.contains ·)) do
              issues := issues.push ⟨"P0", "spec.uninhabited_class", mod, d.name,
                s!"no global instances of {c}"⟩
      unless spec && (← isProp t) do continue
      if let some b := bound? t then
        if b.hi == some 0 || (natLiteral? b.term).any b.excludes then
          issues := issues.push (contradiction s!"{label} impossible Nat bound: {← ppExpr t}")
      if let some (ty, a, b) := t.eq? then
        if ← distinctValues env ty a b then
          issues := issues.push (contradiction s!"{label} impossible equality: {← ppExpr t}")
      for (other, p) in prior do
        if let some reason ← conflict? env p t then
          issues := issues.push (contradiction
            s!"{other} and {label}, {reason}: {← ppExpr p} vs {← ppExpr t}")
      prior := prior.push (label, t)
      if decl.binderInfo.isInstImplicit then continue
      if !head.isConstOf `False && ((← withReducible <| isDefEq t target) ||
          (t.isForall && t == (← mkForallFVars (xs.extract (i+1) xs.size) target).consumeMData)) then
        issues := issues.push ⟨"P1", "spec.vacuous_trivial", mod, d.name,
          label ++ " repeats the conclusion"⟩
      unless used.fvarSet.contains x.fvarId! do
        issues := issues.push ⟨"P2", "spec.unused", mod, d.name,
          label ++ " absent from proof and remaining signature"⟩
    return issues

/-- AxiomGate logs the resolved kernel name, including namespace and private prefix.
Read these before checking any declarations: a later module can verify an imported theorem.
Direct `lean -o` builds may lack Lake traces. In that case conservatively match source
identifiers by suffix, just as for the paper. -/
private structure Gates where
  resolved : Std.HashSet Name := {}
  fallback : Suffixes := {}

private def readGates (mods : Std.HashSet Name) : IO Gates := do
  let mut g : Gates := {}
  for m in mods do
    let trace := (← findOLean m).withExtension "trace"
    let log ← if ← trace.pathExists then IO.FS.readFile trace else pure ""
    let entries := (log.splitOn "[AxiomGate OK] `").drop 1
    for entry in entries do
      g := { g with resolved := g.resolved.insert ((entry.takeWhile (· != '`')).toString.toName) }
    let file := (System.mkFilePath (m.components.map toString)).withExtension "lean"
    if ← file.pathExists then
      let text ← IO.FS.readFile file
      unless text.contains "#trjitt_verify_axioms" do continue
      let commands := ((text.splitOn "#trjitt_verify_axioms").drop 1).filterMap fun rest => do
        guard (rest.toSlice.front?.any Char.isWhitespace)
        let arg := (rest.trimAsciiStart.takeWhile (!·.isWhitespace)).toString
        guard (!arg.isEmpty)
        return (arg.dropPrefix "_root_.").toString
      if commands.length > entries.length then
        g := { g with fallback := indexNames g.fallback commands.toArray }
  return g

private def audit (named : Suffixes) (gates : Gates) (report : Report) : MetaM Report := do
  let env ← getEnv
  let seen := Std.HashSet.ofArray report.modules
  let mut r := report
  for i in [:env.header.modules.size] do
    let mod := env.header.modules[i]!.module
    if seen.contains mod then continue
    let own := (`Trjitt).isPrefixOf mod
    let data := env.header.moduleData[i]!
    -- A foreign module can contribute declarations to our namespace.
    if !own && !data.constNames.any (fun n => (`Trjitt).isPrefixOf (privateToUserName n)) then continue
    r := { r with modules := r.modules.push mod }
    r ← rewrites env i mod r
    for (m, n, _) in externManifest do
      if m == mod && !isExtern env n then
        r := { r with findings := r.findings.push ⟨"P0", "tcb.missing_extern", mod, n,
          "manifest entry missing from compiled module"⟩ }
    -- Code generation may own extra names outside the kernel constant table.
    for n in data.extraConstNames do
      if own || (`Trjitt).isPrefixOf (privateToUserName n) then
        r := substitutions env mod n r
    for ci in data.constants do
      let name := ci.name
      unless own || (`Trjitt).isPrefixOf (privateToUserName name) do continue
      unless (env.getModuleIdxFor? name).any (·.toNat == i) do continue
      r := substitutions env mod name { r with declarations := r.declarations + 1 }
      match ci with
      | .thmInfo d =>
        let verified := gates.resolved.contains name ||
          (!gates.fallback.isEmpty && namedBySuffix gates.fallback name)
        let spec := verified || isResult named name
        r := { r with theorems := r.theorems + 1
                      results := r.results + (if spec then 1 else 0)
                      verifiedTheorems := r.verifiedTheorems + (if verified then 1 else 0)
                      findings := r.findings ++ (← statements env spec mod d) }
      | .defnInfo d =>
        if d.safety == .safe then r := { r with safeDefinitions := r.safeDefinitions + 1 }
      | _ => pure ()
      for ax in ← collectAxioms name do
        unless AxiomGate.allowedAxioms.contains ax do
          r := { r with findings := r.findings.push ⟨"P0", "axiom.illegal", mod, name, s!"depends on {ax}"⟩ }
  return r

/-! ## What is proved and run by nothing -/

/-- Components that no program reaches and that stay, by name or by module, each with its reason. An entry that is no longer needed is
reported too. -/
private def keptUnused : Array (Name × String) :=
  let pieces := "an emitter cut in pieces, to prove where each piece lies in an image"
  #[
    (`Trjitt.Backend.Arm64Meter, "open: the ARM64 emitter is to charge off a spanning tree, as the x86-64 one does"),
    (`Trjitt.Ir.StackAliasFold.stackAliasFoldPass, "the first stage of Quick by itself, for the proofs of what Quick keeps"),
    (`Trjitt.Ir.cabiOptPass, "Full, under the name the older theorems use"),
    (`Trjitt.Decompile.SkewWindow.Code.ir, "names the program of a kept path in a theorem about a host"),
    (`Trjitt.Backend.X64LayoutProofs, pieces),
    (`Trjitt.Backend.X64LazyLayoutProofs, pieces),
    (`Trjitt.Backend.X64LazyLinkProofs, pieces),
    (`Trjitt.Backend.X64LazyMeterProofs, pieces),
    (`Trjitt.Backend.X64LazyStackProofs, pieces),
    (`Trjitt.Backend.X64LazyRuntimePlacement, pieces)
  ]

/-- What a program is compiled from, through and to. -/
private def codeTypes : List Name :=
  [`Trjitt.Ir.PackedIrProg, `Trjitt.Tactics.FrameSpec.CodeBuf, `Trjitt.Backend.X64Emit.EmitState,
    `Trjitt.Decompile.Kind.Graph, `Trjitt.Decompile.Kind.HGraph]

/-- A pass, or a definition that makes code out of code. -/
private def isComponent (type : Expr) : Bool :=
  let made := type.getForallBody
  made.getAppFn.isConstOf `Trjitt.Ir.VerifiedPackedPass ||
    ((made.getAppFn.constName? :: made.getAppArgs.toList.map (·.getAppFn.constName?)).any fun n => n.any codeTypes.contains) &&
      (type.find? fun e => e.isForall && e.bindingDomain!.getAppFn.constName?.any codeTypes.contains).isSome

/-- The constants that running `e` can use. Types of binders are left out: a proposition there runs nothing. -/
private partial def runs (e : Expr) : StateM (Std.HashSet Expr × Array Name) Unit := do
  if (← get).1.contains e then return
  modify fun (s, a) => (s.insert e, a)
  match e with
  | .const n _ => modify fun (s, a) => (s, a.push n)
  | .app f a => runs f; runs a
  | .lam _ _ b _ => runs b
  | .letE _ _ v b _ => runs v; runs b
  | .mdata _ b => runs b
  | .proj _ _ b => runs b
  | _ => pure ()

/-- `seen` and all that `roots` run: through definitions, and through what the compiler puts in their place. -/
private def reach (env : Environment) (roots : Array Name) (seen : NameSet) : NameSet := Id.run do
  let csimp := (Compiler.CSimp.ext.getState env).map
  let mut seen := seen
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    let some ci := env.find? n | continue
    if ci.isTheorem then continue
    seen := seen.insert n
    if let some e := csimp.find? n then todo := todo.push e.toDeclName
    if let some m := Compiler.getImplementedBy? env n then todo := todo.push m
    todo := todo.push (Compiler.mkUnsafeRecName n)
    if let some v := ci.value? (allowOpaque := true) then todo := todo ++ ((runs v).run ({}, #[])).2.2
  return seen

/-- `seen` and all that the statements and proofs of `roots` mention. -/
private def restsOn (env : Environment) (roots : Array Name) (seen : NameSet) : NameSet := Id.run do
  let mut seen := seen
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    let some ci := env.find? n | continue
    seen := seen.insert n
    todo := todo ++ ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  return seen

/-- The words of the C that calls the exported functions. -/
private def calledFromC : IO (Std.HashSet String) := do
  let mut words := {}
  for dir in (["ffi", "sim", "include", "tests"] : List System.FilePath) do
    unless ← dir.pathExists do continue
    for file in ← dir.walkDir do
      if file.extension.any ["c", "h"].contains then
        for w in (← IO.FS.readFile file).split (fun c => !(c.isAlphanum || c == '_')) do
          if w.startsWith "trjitt_" then words := words.insert w.toString
  return words

/-- The constants on the two sides of each equation in `type`. -/
private partial def equations (type : Expr) : Array (Array Name × Array Name) := Id.run do
  if (type.find? (·.isConstOf ``Eq)).isNone then return #[]
  let (_, _, out) := (go type).run ({}, #[])
  return out
where
  go (e : Expr) : StateM (Std.HashSet Expr × Array (Array Name × Array Name)) Unit := do
    if (← get).1.contains e then return
    modify fun (s, a) => (s.insert e, a)
    if let some (_, a, b) := e.eq? then modify fun (s, out) => (s, out.push (a.getUsedConstants, b.getUsedConstants))
    match e with
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ _ v b _ => go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => pure ()

/-- A component that is in some theorem and in no program. Emitters are also written a second time to state what the first one does. A second
form is one that an equation sets against an emitter in use, or that such a form is made of, or that a proof about programs or about a result
named for readers rests on. Those are left out. For a pass only an equation counts whose other side is all in use. Code that is still a list
of bytes or words has no type of its own and is not seen here. -/
private def unused (envs : Array Environment) (named : Suffixes) (inC : Std.HashSet String) : Array Finding := Id.run do
  let mut out := #[]
  let mut live : NameSet := {}
  let mut rest : NameSet := {}
  let mut told : NameSet := {}
  for env in envs do
    let own := env.header.modules.zipIdx.filter fun (m, _) => (`Trjitt).isPrefixOf m.module
    let names := own.flatMap fun (_, i) => env.header.moduleData[i]!.constants
    let called := fun n => (getExportNameFor? env n).any fun c => inC.contains c.toString
    let roots := (names.map (·.name)).filter fun n => called n || n == `main
    let csimp := (Compiler.CSimp.ext.getState env).thmNames
    let results := (names.map (·.name)).filter fun n => namedBySuffix named n || csimp.contains n
    -- Closures go on from one environment to the next. Only `main` is another in each.
    live := reach env roots (live.erase `main)
    rest := restsOn env (roots ++ results) (rest.erase `main)
    for ci in names do
      if ci.isTheorem then for c in ci.type.getUsedConstants do told := told.insert c
  let mut idle : NameSet := {}
  for env in envs do
    for (m, i) in env.header.modules.zipIdx do
      unless (`Trjitt).isPrefixOf m.module do continue
      for ci in env.header.moduleData[i]!.constants do
        if !ci.isTheorem && told.contains ci.name && !live.contains ci.name && isComponent ci.type then idle := idle.insert ci.name
  let mut second : Array Name := #[]
  let mut equal : NameSet := {}
  for env in envs do
    for (m, i) in env.header.modules.zipIdx do
      unless (`Trjitt).isPrefixOf m.module do continue
      for ci in env.header.moduleData[i]!.constants do
        unless ci.isTheorem && (ci.type.find? fun e => e.constName?.any idle.contains).isSome do continue
        for (a, b) in equations ci.type do
          for (x, y) in [(a, b), (b, a)] do
            let parts := x.filter fun n => (env.find? n).any (isComponent ·.type)
            if parts.any live.contains then second := second ++ y
            if !parts.isEmpty && parts.all live.contains then equal := y.foldl .insert equal
    rest := reach env (second.filter fun n => !live.contains n) rest
  let mut done : NameSet := {}
  let mut met : NameSet := {}
  for env in envs do
    for (m, i) in env.header.modules.zipIdx do
      unless (`Trjitt).isPrefixOf m.module && !done.contains m.module do continue
      done := done.insert m.module
      for ci in env.header.moduleData[i]!.constants do
        let n := ci.name
        if let some c := getExportNameFor? env n then
          unless inC.contains c.toString do
            out := out.push ⟨"P0", "unused.export", m.module, n, s!"no C file names {c}"⟩
        unless idle.contains n && !n.isInternalDetail && (IR.findEnvDecl env n).isSome do continue
        let pass := ci.type.getForallBody.getAppFn.isConstOf `Trjitt.Ir.VerifiedPackedPass
        if if pass then equal.contains n else rest.contains n then continue
        if let some (k, _) := keptUnused.find? fun (k, _) => k == n || k == m.module then
          met := met.insert k
          continue
        out := out.push ⟨"P0", "unused.component", m.module, n, "proved, and no exported function and no `main` reaches it"⟩
  for (n, why) in keptUnused do
    if done.contains `Trjitt.CAbiExports && !met.contains n then
      out := out.push ⟨"P0", "unused.kept", `Trjitt.EnvAudit, n, s!"no longer an unused component: {why}"⟩
  return out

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
private unsafe def definesMain (m : Name) : IO Bool := do
  -- No initializers run and only the Bool escapes this preliminary read.
  let (data, region) ← readModuleData (← findOLean m)
  try return data.constNames.contains `main
  finally region.free

/-- Kernel-check the fixtures too. Use both hypotheses in a conjunction so the
contradiction tests cannot pass just by noticing an unused argument. -/
private def selfTest : MetaM Nat := do
  let passed ← IO.mkRef 0
  let check (name : Name) (xs : Array Expr) (type value : Expr)
      (expected : Option (String × String)) : MetaM Unit := do
    let d : TheoremVal := { name, levelParams := [], type := ← mkForallFVars xs type
                            value := ← mkLambdaFVars xs value }
    addDecl (.thmDecl d)
    let issues ← statements (← getEnv) true `Trjitt.Test d
    unless issues.map (fun f => (f.severity, f.rule)) == expected.toArray do
      throwError "self-test {name}: expected {repr expected}, got {toJson issues}"
    if expected.isSome then passed.modify (· + 1)
  let pair (name : Name) (x p q : Expr) (bad := true) : MetaM Unit := do
    let type ← mkArrow p (← mkArrow q (mkApp2 (mkConst `And) p q))
    let proof := mkLambda `h1 .default p <| mkLambda `h2 .default q <|
      mkApp4 (mkConst `And.intro) p q (mkBVar 1) (mkBVar 0)
    check name #[x] type proof (if bad then some ("P0", "spec.contradiction") else none)
  withLocalDeclD `P (mkSort .zero) fun p => do
    check `Test.unused #[p] (← mkArrow p (mkConst `True))
      (mkLambda `h .default p (mkConst `True.intro)) (some ("P2", "spec.unused"))
    check `Test.repeated #[p] (← mkArrow p p)
      (mkLambda `h .default p (mkBVar 0)) (some ("P1", "spec.vacuous_trivial"))
    pair `Test.not p p (mkNot p)
    pair `Test.arrow p (← mkArrow p (mkConst `False)) p
  withLocalDeclD `b (mkConst `Bool) fun b => do
    pair `Test.bool b (← mkEq b (mkConst `Bool.true)) (← mkEq b (mkConst `Bool.false))
  let nat := mkConst `Nat
  withLocalDeclD `n nat fun n => do
    pair `Test.bounds n (← mkLT n (mkNatLit 3)) (← mkLE (mkNatLit 5) n)
    pair `Test.literals n (← mkEq n (mkNatLit 2)) (← mkEq n (mkNatLit 3))
    pair `Test.touching n (← mkLE n (mkNatLit 3)) (← mkLE (mkNatLit 3) n) false
  withLocalDeclD `o (mkApp (mkConst `Option [.zero]) nat) fun o => do
    pair `Test.option o (← mkEq (mkApp (mkConst `Option.none [.zero]) nat) o)
      (← mkEq o (mkApp2 (mkConst `Option.some [.zero]) nat (mkNatLit 0)))
  let empty := mkConst `PEmpty [.one]
  check `Test.empty #[] (← mkArrow empty (mkConst `True))
    (mkLambda `x .default empty (mkConst `True.intro)) (some ("P0", "spec.contradiction"))
  let n := `Test.rogue
  addDecl (.defnDecl { name := n, levelParams := [], type := nat, value := mkNatLit 0
                       hints := .opaque, safety := .safe })
  let env ← getEnv
  let checkAttr (r : Report) (rule : String) : MetaM Unit := do
    unless r.findings.map (fun f => (f.severity, f.rule, f.declaration)) == #[("P0", rule, n)] do
      throwError "self-test {rule}: got {toJson r.findings}"
    passed.modify (· + 1)
  let .ok ext := externAttr.setParam env n { entries := [.inline `c "0"] }
    | throwError "cannot install test extern"
  checkAttr (substitutions ext `Trjitt.Test n {}) "tcb.extern"
  let .ok impl := Compiler.setImplementedBy env n `Nat.zero
    | throwError "cannot install test implementation"
  checkAttr (substitutions impl `Trjitt.Test n {}) "tcb.implemented_by"
  passed.get

/-- Each executable root defines its own `main`. Reuse the library's mapped modules
without sharing any executable's constants or extension entries with another root. -/
private unsafe def environments (mods : Array Name) : IO (Array Environment) := do
  let exes ← mods.filterM definesMain
  let lib := (mods.filter (!exes.contains ·)).map fun m => { module := m : Import }
  let (_, base) ← withImporting <| (importModulesCore lib).run
  let mut envs := #[]
  for extra in #[#[]] ++ exes.map (fun m => #[{ module := m : Import }]) do
    if lib.isEmpty && extra.isEmpty then continue
    enableInitializersExecution
    let env ← withImporting do
      let (_, state) ← (importModulesCore extra).run base
      finalizeImport state (lib ++ extra) {} (leakEnv := false) (loadExts := true)
    envs := envs.push env
  return envs

unsafe def run (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let json := args.contains "--json"
  if args.contains "--self-test" then
    enableInitializersExecution
    let env ← importModules #[{ module := `Trjitt.AxiomGate }] {} (loadExts := true)
    let (count, _, _) ← selfTest.toIO
      { fileName := "<audit-self-test>", fileMap := default, maxHeartbeats := 0 } { env }
    if json then IO.println (Json.mkObj [("passed", toJson count)]).compress
    else IO.println s!"Self-test passed: {count}/{count} planted defects detected (100%), clean controls passed."
    return 0
  let targets := args.filter fun a => a != "--json" && a != "--only-unused"
  let mods ← if targets.isEmpty then discover else pure (targets.toArray.map String.toName)
  let envs ← environments mods
  let mut named : Suffixes := {}
  for file in papers do
    if ← file.pathExists then named := indexNames named (namedIn (← IO.FS.readFile file))
  let gates ← readGates (Std.HashSet.ofArray <|
    (envs.flatMap (·.header.moduleNames)).filter (`Trjitt).isPrefixOf)
  let mut r : Report := {}
  if args.contains "--only-unused" then
    for f in unused envs named (← calledFromC) do IO.println s!"{f.rule} {f.moduleName} {f.declaration}: {f.detail}"
    return 0
  for env in envs do
    let (result, _, _) ← (audit named gates r).toIO
      { fileName := "<audit>", fileMap := default, maxHeartbeats := 0 } { env }
    r := result
  -- Part of the library reaches less than all of it.
  if targets.isEmpty then r := { r with findings := r.findings ++ unused envs named (← calledFromC) }
  if r.modules.isEmpty then throw <| IO.userError "No Trjitt modules in import closure"
  let key := fun (f : Finding) => s!"{f.severity} {f.moduleName} {f.declaration} {f.rule} {f.detail}"
  let order := fun (a b : Binding) =>
    Name.lt a.moduleName b.moduleName || (a.moduleName == b.moduleName && Name.lt a.declaration b.declaration)
  r := { r with modules := r.modules.qsort Name.lt
                externs := r.externs.qsort order
                implementedBy := r.implementedBy.qsort order
                generatedCtorIdx := r.generatedCtorIdx.qsort order
                csimp := r.csimp.qsort order
                findings := r.findings.qsort fun a b => key a < key b }
  let p0 := (r.findings.filter (·.severity == "P0")).size
  if json then
    IO.println (toJson r).compress
  else
    for e in r.externs do IO.println s!"@[extern] {e.moduleName} {e.declaration}: {e.detail}"
    for issue in r.findings do
      IO.println s!"{issue.severity} {issue.rule} {issue.moduleName} {issue.declaration}: {issue.detail}"
    IO.println s!"{r.externs.size} @[extern], {r.implementedBy.size} user @[implemented_by] \
      ({r.generatedCtorIdx.size} Lean-generated ctorIdx mappings listed separately in --json), \
      {r.csimp.size} proved @[csimp] rewrites."
    IO.println s!"Checked {r.declarations} declarations across {r.modules.size} Trjitt modules: \
      {r.theorems} theorems ({r.results} results including {r.verifiedTheorems} AxiomGate theorems), \
      {r.safeDefinitions} safe definitions, {p0} P0, {r.findings.size - p0} warnings."
  return if p0 == 0 then 0 else 1

end Trjitt.EnvAudit

unsafe def main (args : List String) : IO UInt32 := Trjitt.EnvAudit.run args
