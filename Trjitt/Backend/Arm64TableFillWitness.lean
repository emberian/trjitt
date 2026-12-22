import Trjitt.Backend.Arm64TableFill

/-!
# The emitted region-table initializer is `tableFillWords`
-/

namespace Trjitt.Backend.Arm64SlowMem

open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Backend.Arm64Emit

set_option maxRecDepth 20000 in
/-- `emitArm64InitRegionTables` writes `tableFillWords` (v3). -/
theorem tableFill_emitted_v3 :
    ((emitArm64InitRegionTables {} .v3 (.forVersion .v3) arm64RoWinTblOff arm64WrWinTblOff).bytes.toList ==
      CodeBuf.wordsToLEBytes (tableFillWords .v3)) = true := by decide +kernel

#trjitt_verify_axioms tableFill_emitted_v3

set_option maxRecDepth 20000 in
/-- `emitArm64InitRegionTables` writes `tableFillWords` (v0). -/
theorem tableFill_emitted_v0 :
    ((emitArm64InitRegionTables {} .v0 (.forVersion .v0) arm64RoWinTblOff arm64WrWinTblOff).bytes.toList ==
      CodeBuf.wordsToLEBytes (tableFillWords .v0)) = true := by decide +kernel

#trjitt_verify_axioms tableFill_emitted_v0

end Trjitt.Backend.Arm64SlowMem
