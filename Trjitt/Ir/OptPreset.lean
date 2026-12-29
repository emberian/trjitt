import Trjitt.Ir.FlatTaken
import Trjitt.Ir.TargetIrWfPasses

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
  | .full => FlatOptimizer.full
  | .quick => VerifiedPackedPass.compose DirectEntries.splitBlocks FusedPipeline.optimizePackedQuick

theorem OptPreset.numSlots_eq (preset : OptPreset) (p : PackedIrProg) :
    (preset.pass.run p).numSlots = p.numSlots := by
  cases preset
  · exact (FlatOptimizer.full_header p).2.2.1
  · exact FusedPipeline.optimizePackedQuick_numSlots_eq (DirectEntries.splitBlocks.run p)

/-- The original C ABI defaults to full optimization. -/
abbrev cabiOptPass : VerifiedPackedPass packedSemantics.runFuel :=
  FlatOptimizer.full

theorem cabiOptPass_numSlots_eq (p : PackedIrProg) :
    (cabiOptPass.run p).numSlots = p.numSlots :=
  (FlatOptimizer.full_header p).2.2.1

/-! ## What the back ends ask for -/

open Trjitt.Sbpf FusedPipeline

/-- `Full` for any program. (`Quick` needs `Fresh`, this one does not.) -/
theorem OptPreset.full_targetIrWf (p : PackedIrProg) (h : TargetIrWf p) (_ : Fresh p) : TargetIrWf (FlatOptimizer.full.run p) := FlatOptimizer.full_targetIrWf p h
theorem OptPreset.full_header (p : PackedIrProg) : SameHeader (FlatOptimizer.full.run p) p := FlatOptimizer.full_header p

/-- **What a host can choose is `TargetIrWf`**, for a program with nothing fused. -/
theorem optPreset_targetIrWf (o : OptPreset) (p : PackedIrProg) (h : TargetIrWf p) (hn : Fresh p) : TargetIrWf (o.pass.run p) := by
  cases o with
  | full => exact FlatOptimizer.full_targetIrWf p h
  | quick => exact optimizePackedQuick_targetIrWf _ (splitBlocks_targetIrWf p h) fun q hq => hn q hq

/-- Either pipeline keeps the header. -/
theorem OptPreset.header (o : OptPreset) (p : PackedIrProg) : SameHeader (o.pass.run p) p ∧ (o.pass.run p).entryPc = p.entryPc := by
  refine ⟨?_, o.pass.entryPc_eq p⟩
  cases o with
  | full => exact FlatOptimizer.full_header p
  | quick =>
    have hh := SameHeader.of_hdr (optimizePackedQuick_hdr (DirectEntries.splitBlocks.run p))
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2⟩

#trjitt_verify_axioms optPreset_targetIrWf
#trjitt_verify_axioms OptPreset.header
#trjitt_verify_axioms OptPreset.numSlots_eq
#trjitt_verify_axioms cabiOptPass_numSlots_eq

end Trjitt.Ir
