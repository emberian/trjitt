-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatOptimizer
import Trjitt.Ir.FusedPipeline

/-!
# The two optimizer pipelines a host can choose

Below the C exports and below the proofs about compiled images, so that neither depends on the other for the choice.
-/

set_option autoImplicit false

namespace Trjitt.Ir

/-- The host can choose either compilation policy on any invocation. Heat counts
    and other profile data never enter verification, optimization or execution. -/
inductive OptPreset where
  | full
  | quick
  deriving DecidableEq, Repr

/-- Pure IR execution of the chosen optimization preset (`OptPresetProofs.runIr_eq` equates this to `OptPreset.pass.run`). -/
def OptPreset.runIr : OptPreset → PackedIrProg → PackedIrProg
  | .full => FlatOptimizer.optimize
  | .quick => fun p => FusedPipeline.optimizePackedQuick.run (DirectEntries.splitBlocks.run p)

end Trjitt.Ir
