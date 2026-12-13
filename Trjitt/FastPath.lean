import Lean
import Trjitt.AxiomGate
import Trjitt.FastEmit
import Trjitt.Pass.SuperInsn
import Trjitt.Pass.FullPipeline

/-!
# Runtime Fast Path (`Trjitt.FastPath`)

`@[csimp]` replaces a constant only inside definitions that are *compiled* while the lemma is in
scope. A runtime entry point that calls `optimizeSbpf` from a module that does not import the fast
lemmas runs the reference (proof-oriented) implementation, silently. This module is the single
import every executable entry point uses, and it provides:

1. `@[csimp]` twins for the composed pipelines defined in modules compiled before `FastEmit`
   (`optimizeSbpfSuper`, `optimizeIrFull`, `optimizeSbpfFull`, `optimizeSbpfFullSuper`,
   `optimizeSbpfFullCarry`). Their reference bodies were compiled against the reference passes, so
   they need their own replacement; each twin is the same composition with the fast passes, and
   each equation is checked by the kernel.
2. `#trjitt_assert_fast_path decl [c₁, …]`: a compile-time check over the generated IR. It fails if
   some `cᵢ` has no `@[csimp]` replacement in scope (for example because the import was dropped), or
   if the compiled code of `decl` (following compiler-generated auxiliaries of the current module)
   still calls some `cᵢ` directly.
-/

namespace Trjitt.FastPath

open Lean Elab Command
open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.FastEmit

/-! ## 1. Pipeline twins -/

def fastOptimizeSbpfSuper (prog : VerifiedProgram) : Trjitt.Pass.SuperInsn.SuperProg :=
  Trjitt.Pass.SuperInsn.superInsnPass (fastOptimizeSbpf prog)

@[csimp] theorem optimizeSbpfSuper_eq_fast :
    Trjitt.Pass.SuperInsn.optimizeSbpfSuper = fastOptimizeSbpfSuper := by
  funext prog
  unfold Trjitt.Pass.SuperInsn.optimizeSbpfSuper fastOptimizeSbpfSuper
  rw [optimizeSbpf_eq_fast]

def fastOptimizeIrFull (prog : IrProg) : IrProg :=
  Trjitt.Pass.SpillForward.spillForward (fastDynamicFrame (fastWindowedRce
    (Trjitt.Pass.CorpusSuperopt.corpusSuperoptPass
      (Trjitt.Pass.SpaceAge1Pass.normalizeAffineMemOrigins (fastPeephole prog)))))

@[csimp] theorem optimizeIrFull_eq_fast :
    Trjitt.Pass.FullPipeline.optimizeIrFull = fastOptimizeIrFull := by
  funext prog
  unfold fastOptimizeIrFull
  rw [Trjitt.Pass.FullPipeline.optimizeIrFull_eq, peephole_eq_fast, windowedRce_eq_fast,
    dynamicFrame_eq_fast]

def fastOptimizeSbpfFull (prog : VerifiedProgram) : IrProg :=
  fastOptimizeIrFull (Trjitt.Pass.Ir.liftSbpf prog)

@[csimp] theorem optimizeSbpfFull_eq_fast :
    Trjitt.Pass.FullPipeline.optimizeSbpfFull = fastOptimizeSbpfFull := by
  funext prog
  unfold Trjitt.Pass.FullPipeline.optimizeSbpfFull fastOptimizeSbpfFull
  rw [optimizeIrFull_eq_fast]

def fastOptimizeSbpfFullSuper (prog : VerifiedProgram) : Trjitt.Pass.SuperInsn.SuperProg :=
  Trjitt.Pass.SuperInsn.superInsnPass (fastOptimizeSbpfFull prog)

@[csimp] theorem optimizeSbpfFullSuper_eq_fast :
    Trjitt.Pass.FullPipeline.optimizeSbpfFullSuper = fastOptimizeSbpfFullSuper := by
  funext prog
  unfold Trjitt.Pass.FullPipeline.optimizeSbpfFullSuper fastOptimizeSbpfFullSuper
  rw [optimizeSbpfFull_eq_fast]

def fastOptimizeSbpfFullCarry (prog : VerifiedProgram) : Trjitt.Pass.SpaceAge1Pass.CarryProg :=
  Trjitt.Pass.SpaceAge1Pass.u128CarryPass (fastOptimizeSbpfFull prog)

@[csimp] theorem optimizeSbpfFullCarry_eq_fast :
    Trjitt.Pass.FullPipeline.optimizeSbpfFullCarry = fastOptimizeSbpfFullCarry := by
  funext prog
  unfold Trjitt.Pass.FullPipeline.optimizeSbpfFullCarry fastOptimizeSbpfFullCarry
  rw [optimizeSbpfFull_eq_fast]

#trjitt_verify_axioms optimizeSbpfSuper_eq_fast
#trjitt_verify_axioms optimizeIrFull_eq_fast
#trjitt_verify_axioms optimizeSbpfFull_eq_fast
#trjitt_verify_axioms optimizeSbpfFullSuper_eq_fast
#trjitt_verify_axioms optimizeSbpfFullCarry_eq_fast

/-! ## 2. Compile-time fast-path assertion over generated IR -/

/-- Names called (`fap`/`pap`) by the IR of `root`, following only declarations of the current
    module (compiler-generated lambdas, specializations, boxed wrappers). -/
partial def reachableCalls (env : Environment) (root : Name) : Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut out : Array Name := #[]
  let mut todo : Array Name := #[root]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match IR.findEnvDecl env n with
    | none => pure ()
    | some d =>
      for c in IR.collectUsedDecls env [d] do
        if c != n then
          out := out.push c
          if (env.getModuleIdxFor? c).isNone && !seen.contains c then
            todo := todo.push c
  return out

/-- `#trjitt_assert_fast_path decl [c₁, …, cₙ]` fails unless every `cᵢ` has a `@[csimp]`
    replacement in scope and the compiled code of `decl` never calls any `cᵢ`. -/
elab "#trjitt_assert_fast_path " root:ident " [" cs:ident,* "]" : command => do
  let env ← getEnv
  let rootName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo root
  if (IR.findEnvDecl env rootName).isNone then
    throwError m!"[FastPath FAIL] `{rootName}` has no compiled IR in this module"
  let csimpMap := (Compiler.CSimp.ext.getState env).map
  let calls := reachableCalls env rootName
  for c in cs.getElems do
    let cName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    match csimpMap.find? cName with
    | none =>
      throwError m!"[FastPath FAIL] `{cName}` has no @[csimp] replacement in scope (missing import Trjitt.FastPath?)"
    | some e =>
      if calls.any (fun n => n == cName || n == cName ++ `_redArg || n == cName ++ `_boxed) then
        throwError m!"[FastPath FAIL] compiled `{rootName}` still calls reference `{cName}` instead of `{e.toDeclName}`"
  logInfo m!"[FastPath OK] `{rootName}`: {cs.getElems.size} reference constants replaced"

end Trjitt.FastPath
