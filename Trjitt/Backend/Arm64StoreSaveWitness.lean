import Trjitt.Backend.Arm64StoreRestore

/-!
# The emitted store helper contains the save, the host call and the restore
-/

namespace Trjitt.Backend.Arm64SlowMem

open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Backend.Arm64Emit

set_option maxRecDepth 20000 in
/-- Words 87 to 102 of the store helper. -/
theorem save_emitted :
    let img := (emitSlowMemHelperToBuf {} .v3 (.forVersion .v3) true).bytes
    ((img.extract (4 * 87) (4 * 103)).toList == CodeBuf.wordsToLEBytes saveWords) = true := by
  decide +kernel

#trjitt_verify_axioms save_emitted

set_option maxRecDepth 20000 in
/-- Word 103 of the store helper is the `BLR`; words 104 to 113 are the restore. -/
theorem restore_emitted :
    let img := (emitSlowMemHelperToBuf {} .v3 (.forVersion .v3) true).bytes
    ((img.extract (4 * 103) (4 * 114)).toList ==
      CodeBuf.wordsToLEBytes (Trjitt.Emit.Arm64Encoder.encodeBlr Trjitt.Backend.Arm64IsaLemmas.xTmp2 :: restoreWords)) = true := by
  decide +kernel

#trjitt_verify_axioms restore_emitted

end Trjitt.Backend.Arm64SlowMem
