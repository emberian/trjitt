import Trjitt.Backend.Arm64Lookup

/-!
# The emitted slow-path helper contains the probes

Kernel evaluation of `emitSlowMemHelperToBuf`, kept apart from the proofs over arbitrary states
so that checking those does not run the emitter.
-/

namespace Trjitt.Backend.Arm64SlowMem

open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Backend.Arm64Emit

/-- The words the emitter writes at word `i` of the helper are `ws`. -/
def helperHas (ver : Version) (isStore : Bool) (i : Nat) (ws : List (BitVec 32)) : Bool :=
  let img := (emitSlowMemHelperToBuf {} ver (.forVersion ver) isStore).bytes
  (img.extract (4 * i) (4 * (i + ws.length))).toList == CodeBuf.wordsToLEBytes ws

set_option maxRecDepth 20000 in
/-- Words 2 to 36 of the load helper: the first four pieces of `lookupWords`. -/
theorem lookup_emitted_flat :
    (helperHas .v3 false 2 (guardWords 58) &&
     helperHas .v3 false 7 (probeWords 2#16 15#7 53) &&
     helperHas .v3 false 17 (probeWords 4#16 19#7 43) &&
     helperHas .v3 false 27 (probeWords 3#16 17#7 33)) = true := by decide +kernel

#trjitt_verify_axioms lookup_emitted_flat

set_option maxRecDepth 20000 in
/-- Words 37 to 63 of the load helper: the last three pieces of `lookupWords`. -/
theorem lookup_emitted_table :
    (helperHas .v3 false 37 (rodataWords .v3 13#7 23) &&
     helperHas .v3 false 47 tableWords &&
     helperHas .v3 false 50 loopWords) = true := by decide +kernel

#trjitt_verify_axioms lookup_emitted_table

set_option maxRecDepth 20000 in
/-- Guard, stack, input and heap probes of the store helper. -/
theorem storeProbes_emitted :
    (helperHas .v3 true 4 (guardWords 64) &&
     helperHas .v3 true 9 (probeWords 2#16 25#7 60) &&
     helperHas .v3 true 19 (probeWords 4#16 29#7 50) &&
     helperHas .v3 true 29 (probeWords 3#16 27#7 40)) = true := by decide +kernel

#trjitt_verify_axioms storeProbes_emitted

end Trjitt.Backend.Arm64SlowMem
