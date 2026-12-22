import Trjitt.Backend.Arm64StoreWalk

/-!
# The emitted store helper contains the store walk
-/

namespace Trjitt.Backend.Arm64SlowMem

open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Backend.Arm64Emit

set_option maxRecDepth 20000 in
/-- Words 42 to 71 of the store helper: the ext-region loop. -/
theorem storeLoop_emitted :
    let img := (emitSlowMemHelperToBuf {} .v3 (.forVersion .v3) true).bytes
    ((img.extract (4 * 42) (4 * 72)).toList == CodeBuf.wordsToLEBytes storeLoopWords) = true := by
  decide +kernel

#trjitt_verify_axioms storeLoop_emitted

end Trjitt.Backend.Arm64SlowMem
