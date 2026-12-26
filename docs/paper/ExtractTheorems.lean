-- SPDX-License-Identifier: Apache-2.0
import Lean

/-!
# The theorem statements of the paper

    lake env lean --run docs/paper/ExtractTheorems.lean [docs/paper/generated_theorems.tex]

Writes the statement of every declaration in `targets` as a LaTeX macro. A statement is what Lean's pretty printer makes of
the type in the compiled module, not of the source text, so build the library first. A declaration that depends on an axiom
other than Lean's three standard ones stops the run.

Beside each statement stands the git blob of the module's source. `verify_paper_claims.py` compares it with the pinned commit.
-/

open Lean Meta

/-- The macro's name, the module, the declaration, and namespaces to leave out when printing. -/
def targets : Array (String × Name × Name × List Name) :=
  let ir := [`Trjitt, `Trjitt.Sbpf, `Trjitt.Ir, `Trjitt.Backend]
  let exp := ir ++ [`Trjitt.ExportsProved, `Trjitt.CAbiExports, `Trjitt.Backend.TargetCfgSim]
  let tape := [`Trjitt, `Trjitt.Sbpf, `Trjitt.Decompile, `Trjitt.Decompile.FissionCert]
  let kind := [`Trjitt, `Trjitt.Sbpf, `Trjitt.SvmSyscalls, `Trjitt.Decompile, `Trjitt.Decompile.Kind]
  let slot := ir ++ [`Trjitt.Ir.SlotSpec, `Trjitt.Ir.SlotSpecialize]
  let token := [`Trjitt, `Trjitt.Sbpf, `Trjitt.Decompile, `Trjitt.Decompile.FastLane, `Trjitt.Decompile.SplToken]
  let skew := [`Trjitt, `Trjitt.SkewSpan, `Trjitt.SkewSpan.Skew]
  #[("RegistriesExport", `Trjitt.ExportsProved, `Trjitt.ExportsProved.registries_export, exp),
    ("ImageX", `Trjitt.ExportsProved, `Trjitt.ExportsProved.image_x64, exp),
    ("ImageXEnds", `Trjitt.ExportsProved, `Trjitt.ExportsProved.image_x64_ends, exp),
    ("ImageArm", `Trjitt.ExportsProved, `Trjitt.ExportsProved.image_arm64, exp),
    ("ImageArmEnds", `Trjitt.ExportsProved, `Trjitt.ExportsProved.image_arm64_ends, exp),
    ("Covered", `Trjitt.Backend.X64PlannedCover, `Trjitt.Backend.X64PlannedCover.covered_of_planned, ir ++ [`Trjitt.Backend.X64PlannedCover]),
    ("X64MemCallExec", `Trjitt.Backend.X64MemCallExec, `Trjitt.Backend.X64MemCall.memCall_exec, ir ++ [`Trjitt.Backend.X64MemCall]),
    ("ArrangeSpec", `Trjitt.Backend.BlockOrder, `Trjitt.Backend.BlockOrder.arrange_spec, ir ++ [`Trjitt.Backend.BlockOrder]),
    ("FrameAccess", `Trjitt.Ir.FrameBounds, `Trjitt.Ir.frameAccess_in_stack, ir),
    ("RodataFoldSound", `Trjitt.Ir.RodataFold, `Trjitt.Ir.RodataFold.foldRodata_sound, ir ++ [`Trjitt.Ir.RodataFold]),
    ("GlueCoherent", `Trjitt.OverlapRegionLookup, `Trjitt.OverlapRegionLookup.glue_coherent, ir ++ [`Trjitt.OverlapRegionLookup]),
    ("FullPasses", `Trjitt.Ir.FusedPipeline, `Trjitt.Ir.FusedPipeline.optimizePackedFusedFull_run_eq, ir ++ [`Trjitt.Ir.FusedPipeline]),
    ("SkewElideTarget", `Trjitt.Ir.SkewElide, `Trjitt.Ir.SkewElide.skewElide_target_sound, exp ++ [`Trjitt.Ir.SkewElide]),
    ("SkewMeterYield", `Trjitt.Ir.SkewMeter, `Trjitt.Ir.SkewMeter.chord_syscall_yieldObsEq_sound, exp ++ [`Trjitt.Ir.SkewMeter]),
    ("TxRuns", `Trjitt.ExportsTransaction, `Trjitt.ExportsProved.Text.tx_runs, exp ++ [`Trjitt.Backend.X64ProgramWitness, `Trjitt.Backend.X64EntryLive, `Trjitt.ExportsProved.Text]),
    ("CpiX", `Trjitt.CpiNative, `Trjitt.CpiNative.cpi_image_x64, exp ++ [`Trjitt.Cpi, `Trjitt.CpiNative]),
    ("CpiArm", `Trjitt.CpiNative, `Trjitt.CpiNative.cpi_image_arm64, exp ++ [`Trjitt.Cpi, `Trjitt.CpiNative]),
    ("TieredX", `Trjitt.TieredSound, `Trjitt.Tiered.tiered_schedule_sound_x64, exp ++ [`Trjitt.Tiered]),
    ("TapeSound", `Trjitt.Decompile.FissionTapeSound, `Trjitt.Decompile.FissionCert.certifyFissionTape_sound, tape),
    ("TapeBudget", `Trjitt.Decompile.FissionTapeSound, `Trjitt.Decompile.FissionCert.certifyFissionTape_budget, tape),
    ("GuardMemo", `Trjitt.Decompile.GuardMemo, `Trjitt.Decompile.FissionCert.guardSplit_memo_sound, tape),
    ("Shift", `Trjitt.Decompile.ShiftCert, `Trjitt.Decompile.FissionCert.certified_shift, tape),
    ("KeptSound", `Trjitt.Decompile.TapeKept, `Trjitt.Decompile.TapeCode.kept_sound, tape ++ [`Trjitt.Decompile.TapeCode]),
    ("ScriptLies", `Trjitt.Decompile.KindSynth, `Trjitt.Decompile.Kind.script_lies, kind),
    ("SynthSound", `Trjitt.Decompile.KindSynth, `Trjitt.Decompile.Kind.Synth.sound, kind),
    ("Synthesized", `Trjitt.Decompile.KindWritten, `Trjitt.Decompile.Kind.synthesized_sound, kind),
    ("HandoverResume", `Trjitt.Decompile.KindHandover, `Trjitt.Decompile.Kind.handover_packed_resume_sound, kind),
    ("StitchSkew", `Trjitt.SkewSpan, `Trjitt.SkewSpan.Skew.stitchSkew, skew),
    ("StitchObserves", `Trjitt.SkewSpan, `Trjitt.SkewSpan.Skew.stitchSkew_observesWithin, skew),
    ("KeptKind", `Trjitt.Decompile.KindKept, `Trjitt.Decompile.Kind.kept_kind_sound, kind),
    ("KindUndo", `Trjitt.Decompile.KindUndo, `Trjitt.Decompile.Kind.undo_sound, kind),
    ("KindBuiltin", `Trjitt.Decompile.KindObeys, `Trjitt.Decompile.Kind.builtin_obeys, kind),
    ("SlotSpec", `Trjitt.Ir.SlotSpecialize, `Trjitt.Ir.SlotSpecialize.specializeProg_sound, slot),
    ("Envelope", `Trjitt.Ir.SlotSpecialize, `Trjitt.Ir.SlotSpecialize.envelope_confined, slot),
    ("SparseFastPrefix", `Trjitt.Ir.SlotSpecFast, `Trjitt.Ir.SlotSpecFast.sparseFastPrefix_sound, slot ++ [`Trjitt.Ir.SlotSpecFast]),
    ("AccountTierTake", `Trjitt.Decompile.EarlyKernelSound, `Trjitt.Decompile.EarlyKernel.accountTier_take_sound, [`Trjitt, `Trjitt.Decompile, `Trjitt.Decompile.EarlyKernel]),
    ("WaveStateReplay", `Trjitt.Decompile.SkewWaveState, `Trjitt.Decompile.SkewWaveState.waveState_stream_replay_sound, [`Trjitt, `Trjitt.Decompile, `Trjitt.Decompile.EarlyKernel, `Trjitt.Decompile.SkewWaveState]),
    ("SplitFission", `Trjitt.Decompile.PoolFission, `Trjitt.Decompile.PoolFission.split_fission_batch_sound, [`Trjitt, `Trjitt.Decompile, `Trjitt.Decompile.PoolFission, `Trjitt.Decompile.FastLane]),
    ("ClmmKernel", `Trjitt.PoolFissionClmm, `Trjitt.PoolFissionClmm.kernel_sound, [`Trjitt, `Trjitt.PoolFissionClmm, `Trjitt.Decompile.PoolFission]),
    ("Division", `Trjitt.Decompile.Udiv128Host, `Trjitt.Decompile.Udiv128.intrinsicAt_sound, [`Trjitt, `Trjitt.Sbpf, `Trjitt.Decompile, `Trjitt.Decompile.Udiv128]),
    ("Transfer", `Trjitt.Decompile.VerifiedTokenFastPath, `Trjitt.Decompile.TokenFastPath.transfer_instr, token ++ [`Trjitt.Decompile.TokenFastPath]),
    ("NativeRun", `Trjitt.Backend.Simd8MemCtrlProofs, `Trjitt.Backend.Simd8Select.native_run_sound, ir ++ [`Trjitt.Backend.Simd8Select])]

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- One character of a statement in a typewriter font. -/
def texChar : Char → String
  | '\\' => "\\textbackslash{}" | '{' => "\\{" | '}' => "\\}" | '_' => "\\_" | '%' => "\\%" | '&' => "\\&" | '#' => "\\#" | '$' => "\\$"
  | '^' => "\\textasciicircum{}" | '~' => "\\textasciitilde{}" | '\'' => "\\textquotesingle{}" | '-' => "{-}" | '`' => "\\textasciigrave{}"
  | '<' => "\\ensuremath{<}" | '>' => "\\ensuremath{>}"
  | '∀' => "\\ensuremath{\\forall}" | '∃' => "\\ensuremath{\\exists}" | '→' => "\\ensuremath{\\to}" | '↦' => "\\ensuremath{\\mapsto}"
  | '↔' => "\\ensuremath{\\leftrightarrow}" | '∧' => "\\ensuremath{\\land}" | '∨' => "\\ensuremath{\\lor}" | '¬' => "\\ensuremath{\\neg}"
  | '≠' => "\\ensuremath{\\neq}" | '≤' => "\\ensuremath{\\le}" | '≥' => "\\ensuremath{\\ge}" | '∈' => "\\ensuremath{\\in}" | '×' => "\\ensuremath{\\times}"
  | '∘' => "\\ensuremath{\\circ}" | '⟨' => "\\ensuremath{\\langle}" | '⟩' => "\\ensuremath{\\rangle}" | '·' => "\\ensuremath{\\cdot}" | '∣' => "\\ensuremath{\\mid}"
  | '⊕' => "\\ensuremath{\\oplus}" | '⊆' => "\\ensuremath{\\subseteq}" | '∩' => "\\ensuremath{\\cap}" | '∪' => "\\ensuremath{\\cup}" | 'ℤ' => "\\ensuremath{\\mathbb{Z}}"
  | 'α' => "\\ensuremath{\\alpha}" | 'β' => "\\ensuremath{\\beta}" | 'γ' => "\\ensuremath{\\gamma}" | 'δ' => "\\ensuremath{\\delta}" | 'Δ' => "\\ensuremath{\\Delta}" | 'τ' => "\\ensuremath{\\tau}"
  | 'ρ' => "\\ensuremath{\\rho}" | 'σ' => "\\ensuremath{\\sigma}" | 'Φ' => "\\ensuremath{\\Phi}" | 'ℕ' => "\\ensuremath{\\mathbb{N}}"
  | '₀' => "\\ensuremath{{}_0}" | '₁' => "\\ensuremath{{}_1}" | '₂' => "\\ensuremath{{}_2}" | '₃' => "\\ensuremath{{}_3}" | '₄' => "\\ensuremath{{}_4}" | '✝' => ""
  | '↑' => "\\ensuremath{\\uparrow}" | '∉' => "\\ensuremath{\\notin}" | '∅' => "\\ensuremath{\\emptyset}" | 'ₓ' => "\\ensuremath{{}_x}"
  | ' ' => "\\ " | '\n' => "\\\\\n"
  | c => String.singleton c

def tex (s : String) : String := String.join (s.toList.map texChar)

/-- Characters in a line of one column of the paper. Longer names break at the next space. -/
def columns : Nat := 60

/-- The statement of `decl`, and the axioms behind it. -/
def statement (env : Environment) (decl : Name) (opens : List Name) : IO (String × Array Name) := do
  let opts := Options.empty.setBool `pp.unicode.fun true |>.setBool `pp.proofs false
  let ctx : Core.Context := { fileName := "<extract>", fileMap := .ofString "", options := opts, openDecls := opens.map (.simple · []), maxHeartbeats := 0 }
  let act : CoreM (String × Array Name) := do
    let sig ← (PrettyPrinter.ppSignature decl).run' {} {}
    return (sig.fmt.pretty columns, ← collectAxioms decl)
  match ← (act.run ctx { env }).toIO' with
  | .ok (r, _) => return r
  | .error e => throw <| IO.userError s!"{decl}: {← e.toMessageData.toString}"

def fileOf (mod : Name) : String := mod.toString.replace "." "/" ++ ".lean"

unsafe def main (args : List String) : IO Unit := do
  let out := args.headD "docs/paper/generated_theorems.tex"
  initSearchPath (← findSysroot)
  let mut mods : Array Name := #[]
  for (_, mod, _, _) in targets do
    unless mods.contains mod do mods := mods.push mod
  enableInitializersExecution
  let env ← importModules (mods.map fun m => { module := m }) {} (loadExts := true)
  let mut body := "% Written by ExtractTheorems.lean from the compiled library. Do not edit.\n"
  for mod in mods do
    let blob := (← IO.Process.run { cmd := "git", args := #["hash-object", fileOf mod] }).trimAscii
    body := body ++ s!"% source {fileOf mod} {blob}\n"
  let mut rows := ""
  for (macroName, mod, decl, opens) in targets do
    let some info := env.find? decl | throw <| IO.userError s!"{decl} is not in {mod}"
    let (sig, axioms) ← statement env decl opens
    for a in axioms do
      unless allowed.contains a do throw <| IO.userError s!"{decl} depends on {a}"
    let word := match info with | .thmInfo _ => "theorem " | _ => "def "
    body := body ++ s!"% declaration {decl.getString!} {fileOf mod}\n\\newcommand\{\\Lean{macroName}}\{\\begin\{leanbox}\n{tex (word ++ sig)}\n\\end\{leanbox}}\n"
    rows := rows ++ s!"\\decl\{{decl.getString!.replace "_" "\\_"}} & \\srcfile\{{(fileOf mod).replace "_" "\\_"}} \\\\\n"
    IO.println s!"{decl}: {axioms.toList}"
  body := body ++ "\\newcommand{\\LeanIndexRows}{%\n" ++ rows ++ "}\n"
  IO.FS.writeFile out body
