import Trjitt.Backend.Arm64StoreCow

/-!
# The emitted store helper ends with the copy-on-write block

Words 87 to 113 are covered by `Arm64StoreSaveWitness`, and the rebuild's words by
`Arm64TableFillWitness`; here are the words around them, and the rebuild in place.
-/

namespace Trjitt.Backend.Arm64SlowMem

open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Backend.Arm64Emit Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64IsaLemmas

/-- Words of the v3 store helper from word `i` on. -/
def storeHelperHas (i : Nat) (ws : List (BitVec 32)) : Bool :=
  let img := (emitSlowMemHelperToBuf {} .v3 (.forVersion .v3) true).bytes
  (img.extract (4 * i) (4 * (i + ws.length))).toList == CodeBuf.wordsToLEBytes ws

set_option maxRecDepth 20000 in
/-- The attempt limit and the trampoline check. -/
theorem cowHead_emitted :
    storeHelperHas 83 cowHeadWords = true := by decide +kernel

#trjitt_verify_axioms cowHead_emitted

set_option maxRecDepth 20000 in
/-- The exit-code branch. -/
theorem cowBranch_emitted :
    storeHelperHas 114 [encodeCbnz64 xTmp1 (BitVec.ofInt 19 (-42))] = true := by decide +kernel

#trjitt_verify_axioms cowBranch_emitted

set_option maxRecDepth 20000 in
/-- The rebuild of the read table, in place. -/
theorem cowReadTable_emitted :
    storeHelperHas 115 (encodeMovz64 xWin0 1#16 2#2 :: ((tableItems .v3).take 5).flatMap Item.hoistedWords) = true := by decide +kernel

#trjitt_verify_axioms cowReadTable_emitted

set_option maxRecDepth 20000 in
/-- The rebuild of the write table, in place. -/
theorem cowWriteTable_emitted :
    storeHelperHas (116 + (((tableItems .v3).take 5).flatMap Item.hoistedWords).length)
      (((tableItems .v3).drop 5).flatMap Item.hoistedWords) = true := by decide +kernel

#trjitt_verify_axioms cowWriteTable_emitted

set_option maxRecDepth 20000 in
/-- The jump back; these are the helper's last words. -/
theorem cowTail_emitted :
    (storeHelperHas (115 + (tableFillWords .v3).length) (cowTailWords (tableFillWords .v3).length) &&
     (emitSlowMemHelperToBuf {} .v3 (.forVersion .v3) true).bytes.size == 4 * (115 + (tableFillWords .v3).length + 3)) = true := by decide +kernel

#trjitt_verify_axioms cowTail_emitted

end Trjitt.Backend.Arm64SlowMem
