import Trjitt.Backend.Arm64StoreWalk

/-!
# The emitted store helper contains the search and what follows it
-/

namespace Trjitt.Backend.Arm64SlowMem

open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Backend.Arm64Emit

set_option maxRecDepth 20000 in
/-- Words 41 to 71 of the store helper: the search of the ext-region table and the entry it ends at. -/
theorem storeSearch_emitted :
    let img := (emitSlowMemHelperToBuf {} .v3 (.forVersion .v3) true).bytes
    ((img.extract (4 * 41) (4 * 72)).toList == CodeBuf.wordsToLEBytes (storeSearchWords ++ storeEntryWords)) = true := by
  decide +kernel

#trjitt_verify_axioms storeSearch_emitted

end Trjitt.Backend.Arm64SlowMem
