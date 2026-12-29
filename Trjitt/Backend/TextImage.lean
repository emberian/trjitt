import Trjitt.Ir.FastFrontend
import Trjitt.Ir.OptPresetProofs
import Trjitt.Backend.MachPlan

/-!
# From a text to an image

`imageOf`: verify a text, run a pipeline over it, plan it and compile it with a given backend. The C exports are equal to this at the backends
the target theorems are about (`Trjitt/CAbiExports.lean`), and the witness programs of the backends are stated with it.
-/

namespace Trjitt.Backend

open Trjitt.Sbpf Trjitt.Ir

def imageOf (compile : PackedIrProg → MachPlan → CompiledArtifact) (preset : OptPreset) (ver : Version) (cfg : AgaveConfig) (code : ByteArray)
    (entryPc : Nat) : Except VerifyError ByteArray := do
  let ir := preset.pass.run (← FastFrontend.verifyAndLiftPacked ver cfg code entryPc)
  return (compile ir (buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir))).code

/-- What the text is compiled to, once it is known what it verifies to. -/
theorem imageOf_of_verified {compile : PackedIrProg → MachPlan → CompiledArtifact} {preset : OptPreset} {ver : Version} {cfg : AgaveConfig}
    {code : ByteArray} {entryPc : Nat} {prog : VerifiedProgram} (h : verifyProgramWithConfig ver code entryPc cfg = .ok prog) :
    imageOf compile preset ver cfg code entryPc =
      let ir := preset.pass.run (liftVerifiedProgramWithRaw prog code)
      .ok (compile ir (buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir))).code := by
  unfold imageOf FastFrontend.verifyAndLiftPacked
  rw [h]
  rfl

/-- Exact `numSlots` equality for `verifyProgramWithConfig`. -/
theorem verifyProgramWithConfig_numSlots_eq (ver : Version) (text : ByteArray) (entryPc : Nat)
    (cfg : AgaveConfig) (prog : VerifiedProgram)
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog) :
    prog.numSlots = text.size / 8 := by
  dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoopWithMode ver text (text.size / 8) 0
      (Array.replicate (text.size / 8) none) ver.staticSyscalls with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    cases hmk : verifyMarkLeadersLoopWithMode (text.size / 8) insns ver.staticSyscalls (text.size / 8) 0
        (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp; rfl

/-- Exact `entryPc` equality for `verifyProgramWithConfig`. -/
theorem verifyProgramWithConfig_entryPc_eq (ver : Version) (text : ByteArray) (entryPc : Nat)
    (cfg : AgaveConfig) (prog : VerifiedProgram)
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog) :
    prog.entryPc = entryPc := by
  dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoopWithMode ver text (text.size / 8) 0
      (Array.replicate (text.size / 8) none) ver.staticSyscalls with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    cases hmk : verifyMarkLeadersLoopWithMode (text.size / 8) insns ver.staticSyscalls (text.size / 8) 0
        (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp; rfl

/-- `Full` on a program that the frontend returned: nobody need ask whether its slots are the text's. -/
theorem _root_.Trjitt.Ir.FlatOptimizer.run_lifted {ver : Version} {cfg : AgaveConfig} {code : ByteArray} {e : Nat} {p : PackedIrProg}
    (h : FastFrontend.verifyAndLiftPacked ver cfg code e = .ok p) : FlatOptimizer.run p = OptPreset.full.pass.run p := by
  unfold FastFrontend.verifyAndLiftPacked at h
  cases hp : verifyProgramWithConfig ver code e cfg with
  | error _ => rw [hp] at h; cases h
  | ok prog => rw [hp] at h; injection h with h; rw [← h]; exact (FlatOptimizer.full_lifted hp).symm

/-- The same for whatever is made of the optimized program: nothing has to look at the two optimizers to see it. -/
theorem _root_.Trjitt.Ir.FlatOptimizer.bind_run {α : Type} (f : PackedIrProg → α) (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (e : Nat) :
    (FastFrontend.verifyAndLiftPacked ver cfg code e >>= fun p => pure (f (FlatOptimizer.run p)) : Except VerifyError α) =
      FastFrontend.verifyAndLiftPacked ver cfg code e >>= fun p => pure (f (OptPreset.full.pass.run p)) := by
  cases h : FastFrontend.verifyAndLiftPacked ver cfg code e with
  | error _ => rfl
  | ok p => exact congrArg (fun q => Except.ok (f q)) (FlatOptimizer.run_lifted h)

#trjitt_verify_axioms Trjitt.Ir.FlatOptimizer.run_lifted
#trjitt_verify_axioms Trjitt.Ir.FlatOptimizer.bind_run
#trjitt_verify_axioms imageOf_of_verified
#trjitt_verify_axioms verifyProgramWithConfig_numSlots_eq
#trjitt_verify_axioms verifyProgramWithConfig_entryPc_eq

end Trjitt.Backend
