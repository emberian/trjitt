import Lean
import waterfall
import waterfall.Parallel
import waterfall.Suggestions
import waterfall.Premises
import waterfall.Repair
import Trjitt.AxiomGate
import Trjitt.Tactics.ProofAuto
import Trjitt.Tactics.AutoCong

/-!
# Domain-Adapted `waterfall` Proof-Search Critics & Portfolio Bridge (`Trjitt.Tactics.Waterfall`)

Connects our in-tree vendored `waterfall` engine (`waterfall` / `waterfall?`) directly to
`Trjitt.Tactics.ProofAuto` and `Trjitt.Tactics.AutoCong`:

1. **`portfolioCloserCritic` (`Group.close`):**
   - Extends `waterfall`'s stock leaf closers (`rfl`, `simp_all`, `grind`) with our deterministic
     `runTrjittPortfolioWithCongr` ladder (`trjitt_congr`, `trjitt_fin_reg`, `trjitt_mono_bfs`,
     `omega`, `bv_omega`, `trjitt_pull_frame`, `trjitt_invert_step`), carrying checked `command?`
     syntax so `trjitt_waterfall?` renders spliceable Lean proof scripts.
2. **`invertStepCritic` & `wpRunCritic` (`Group.hypotheses`):**
   - Proposes operational-semantics match/branch inversion + dead-branch reaping (`trjitt_invert_step`)
     and `DiscrTree`-indexed `Arm64Wp` / `X64Wp` straight-line machine stepping (`trjitt_wp_run`)
     inside `waterfall`'s backtracking search tree.
3. **`trjitt_waterfall` / `trjitt_waterfall?` Tactics:**
   - Drop-in compiler-verification proof search supporting all standard `waterfall.Options`
     (`effort := ...`, `cpus := ...`, `premises := ...`, `mode := .committed`).
   - Every produced proof is a 100% pure Lean kernel term (`[propext, Classical.choice, Quot.sound]`).
-/

namespace Trjitt.Tactics.Waterfall

open Lean Meta Elab Tactic
open Trjitt.Tactics.ProofAuto
open Trjitt.Tactics.AutoCong

/-- Leaf closer critic injecting `AutoCong.runTrjittPortfolioWithCongr` into `waterfall`'s `.close` group. -/
def portfolioCloserCritic : waterfall.Critic where
  Evidence := TSyntax `tactic
  observe := fun goal => do
    setGoals [goal]
    match ← runTrjittPortfolioWithCongr with
    | some stx => return #[stx]
    | none => return #[]
  repair := fun _ stx => do
    return #[{
      cost := 0
      label := "trjitt_portfolio"
      closure := .simplification
      command? := some stx
      run := evalTactic stx
    }]

/-- Hypothesis-group critic proposing `trjitt_invert_step` when operational hypotheses split cleanly. -/
def invertStepCritic : waterfall.Critic where
  Evidence := Unit
  observe := fun goal => do
    setGoals [goal]
    if ← runTrjittInvertStep #[] 16 then
      return #[()]
    else
      return #[]
  repair := fun _ _ => do
    let cmd ← `(tactic| trjitt_invert_step)
    return #[{
      cost := 1
      label := "trjitt_invert_step"
      command? := some cmd
      run := do
        unless ← runTrjittInvertStep #[] 16 do
          throwError "trjitt_invert_step made no progress"
    }]

/-- Hypothesis-group critic proposing `trjitt_wp_run` on `Arm64Wp`/`X64Wp`/`Arm64StepSpec`/`X64StepSpec` goals. -/
def wpRunCritic : waterfall.Critic where
  Evidence := Unit
  observe := fun goal => do
    setGoals [goal]
    if ← runTrjittWpRun #[] 64 then
      return #[()]
    else
      return #[]
  repair := fun _ _ => do
    let cmd ← `(tactic| trjitt_wp_run)
    return #[{
      cost := 1
      label := "trjitt_wp_run"
      command? := some cmd
      run := do
        unless ← runTrjittWpRun #[] 64 do
          throwError "trjitt_wp_run made no progress"
    }]

/-- Build `waterfall.Hooks` augmented with `Trjitt`'s domain closer & operational/WP critics. -/
def trjittHooks (mode : waterfall.Mode) (rules : Array (TSyntax `term) := #[])
    (leafLemmas : Array Name := #[]) : waterfall.Hooks :=
  let base := mode.hooks rules leafLemmas
  let withClose := waterfall.Critic.hooks #[portfolioCloserCritic] base .close
  waterfall.Critic.hooks #[wpRunCritic, invertStepCritic] withClose .hypotheses

private def selectLeafPremises (options : waterfall.Options) : TacticM (Array Name) := do
  waterfall.Premises.select (← getUnsolvedGoals) options.premises options.premiseModules

declare_config_elab elabTrjittWfOptions waterfall.Options

/-- Domain-adapted `waterfall` search combining inductive/case-split proof search with
    `trjitt_congr`, `trjitt_invert_step`, `trjitt_mono_bfs`, `trjitt_wp_run`, `trjitt_fin_reg`,
    `trjitt_pull_frame`, and `bv_omega`. -/
syntax (name := trjittWaterfallTac) "trjitt_waterfall" Lean.Parser.Tactic.optConfig (" [" term,* "]")? : tactic

/-- Like `trjitt_waterfall`, emitting a checked spliceable Lean proof script suggestion. -/
syntax (name := trjittWaterfallSuggestTac) "trjitt_waterfall?" Lean.Parser.Tactic.optConfig (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| trjitt_waterfall $cfg:optConfig $[[$rules,*]]?) => do
    let options ← elabTrjittWfOptions cfg
    let ruleArr := rules.map (·.getElems) |>.getD #[]
    let leafLemmas ← selectLeafPremises options
    discard <| waterfall.Parallel.run options.cpus options.toConfig ruleArr
      (fun use => use (trjittHooks options.mode ruleArr leafLemmas))
  | `(tactic| trjitt_waterfall? $cfg:optConfig $[[$rules,*]]?) => do
    let options ← elabTrjittWfOptions cfg
    let ruleArr := rules.map (·.getElems) |>.getD #[]
    let ref ← getRef
    let leafLemmas ← selectLeafPremises options
    discard <| waterfall.Parallel.run options.cpus options.toConfig ruleArr
      (waterfall.Suggestions.run ref ruleArr (trjittHooks options.mode ruleArr leafLemmas))

/-! ## Smoke Tests & `#trjitt_verify_axioms` Gates -/

section SmokeTests

theorem test_trjitt_waterfall_inductive_and_congr (xs ys zs : List Nat) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  trjitt_waterfall

theorem test_trjitt_waterfall_codebuf_bfs_and_bv
    (b0 : FrameSpec.CodeBuf) (s : List UInt8) (off : Nat)
    (hs : FrameSpec.CodeBuf.SliceAt b0.bytes off s)
    (x : BitVec 64) :
    FrameSpec.CodeBuf.SliceAt (((b0.emitU8 0x90).emitU32LE 7).markPc 0).bytes off s ∧
      x + 0#64 = x := by
  trjitt_waterfall

#trjitt_verify_axioms test_trjitt_waterfall_inductive_and_congr
#trjitt_verify_axioms test_trjitt_waterfall_codebuf_bfs_and_bv

end SmokeTests

end Trjitt.Tactics.Waterfall
