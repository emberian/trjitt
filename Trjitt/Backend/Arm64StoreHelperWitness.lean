import Trjitt.Backend.Arm64StoreCowWitness
import Trjitt.Backend.Arm64StoreHelper

/-!
# The emitted store helper starts and leaves as `storeHelperWords` says

`Arm64SlowMemWitness`, `Arm64StoreWalkWitness`, `Arm64StoreSaveWitness` and `Arm64StoreCowWitness`
cover the lookup and the copy-on-write block; these are the remaining words.
-/

namespace Trjitt.Backend.Arm64SlowMem

open Trjitt.Sbpf Trjitt.Backend.Arm64Emit

set_option maxRecDepth 20000 in
/-- The pushes, the counter and the wrap guard. -/
theorem storeEnter_emitted : storeHelperHas 0 (storeEnterWords ++ guardWords 64) = true := by decide +kernel

#trjitt_verify_axioms storeEnter_emitted

set_option maxRecDepth 20000 in
/-- The table bounds. -/
theorem storeTable_emitted : storeHelperHas 39 storeTableWords = true := by decide +kernel

#trjitt_verify_axioms storeTable_emitted

set_option maxRecDepth 20000 in
/-- The failure exit and both ways out. -/
theorem storeExits_emitted :
    storeHelperHas 72 (storeMissWords ++ (storeLeaveWords ++ storeLeaveWords)) = true := by decide +kernel

#trjitt_verify_axioms storeExits_emitted

/-- The pieces are adjacent: words 0, 9, 39, 72 and 83 are where `storeHelperWords` puts them. -/
theorem storeHelper_offsets :
    (storeEnterWords ++ guardWords 64).length = 9 ∧ storeLookupWords.length = 63 ∧
      (storeMissWords ++ (storeLeaveWords ++ storeLeaveWords)).length = 11 := by decide

end Trjitt.Backend.Arm64SlowMem
