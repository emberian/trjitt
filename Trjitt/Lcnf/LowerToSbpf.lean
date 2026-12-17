import Trjitt.Lcnf.LowerToSbpf.Compile
import Trjitt.Lcnf.LowerToSbpf.Exec
import Trjitt.Lcnf.LowerToSbpf.Sound
import Trjitt.Lcnf.LowerToSbpf.Erasure
import Trjitt.Lcnf.LowerToSbpf.Encode
import Trjitt.Lcnf.LowerToSbpf.Examples

/-!
# Trjitt.Lcnf.LowerToSbpf

The compiler from `LcnfFun` to sBPF v3 and its theorems, in six modules:

* `LowerToSbpf.Compile`: `compileCode`, `compileLcnfToSbpf` and the instruction emitters.
* `LowerToSbpf.Exec`: `CodeAt`, `ExecSteps`, `ReachesHalt` and the lemmas that run the emitters.
* `LowerToSbpf.Sound`: `compileCode_sound` and the function-level theorems
  `compileLcnfToSbpf_sound_outcome`, `_sound`, `_abort_sound`, `_trap_sound`.
* `LowerToSbpf.Erasure`: `compileLcnfToSbpf_zero_erasure`.
* `LowerToSbpf.Encode`: `encodeProgramText` and its decode round trip.
* `LowerToSbpf.Examples`: `solanaVaultFun`, `countdownLoopFun` and checks on concrete inputs.
-/
