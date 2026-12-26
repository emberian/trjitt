import Trjitt.Ir.FusedPipeline

/-!
# The two optimizer pipelines a host can choose

Below the C exports and below the proofs about compiled images, so that neither depends on the other for the choice.
-/

namespace Trjitt.Ir

/-- The host can choose either compilation policy on any invocation. Heat counts
    and other profile data never enter verification, optimization or execution. -/
inductive OptPreset where
  | full
  | quick
  deriving DecidableEq, Repr

def OptPreset.pass : OptPreset → VerifiedPackedPass packedSemantics.runFuel
  | .full => FusedPipeline.optimizePackedFusedFull
  | .quick => VerifiedPackedPass.compose DirectEntries.splitBlocks FusedPipeline.optimizePackedQuick

theorem OptPreset.numSlots_eq (preset : OptPreset) (p : PackedIrProg) :
    (preset.pass.run p).numSlots = p.numSlots := by
  cases preset
  · exact FusedPipeline.optimizePackedFusedFull_numSlots_eq p
  · exact FusedPipeline.optimizePackedQuick_numSlots_eq (DirectEntries.splitBlocks.run p)

/-- The original C ABI defaults to full optimization. -/
abbrev cabiOptPass : VerifiedPackedPass packedSemantics.runFuel :=
  FusedPipeline.optimizePackedFusedFull

theorem cabiOptPass_numSlots_eq (p : PackedIrProg) :
    (cabiOptPass.run p).numSlots = p.numSlots :=
  FusedPipeline.optimizePackedFusedFull_numSlots_eq p

#trjitt_verify_axioms OptPreset.numSlots_eq
#trjitt_verify_axioms cabiOptPass_numSlots_eq

end Trjitt.Ir
