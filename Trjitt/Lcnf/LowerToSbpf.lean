import Trjitt.Lcnf.LowerToSbpf.Frame
import Trjitt.Lcnf.LowerToSbpf.Compile
import Trjitt.Lcnf.LowerToSbpf.Exec
import Trjitt.Lcnf.LowerToSbpf.Operands
import Trjitt.Lcnf.LowerToSbpf.Sound
import Trjitt.Lcnf.LowerToSbpf.Function
import Trjitt.Lcnf.LowerToSbpf.Erasure
import Trjitt.Lcnf.LowerToSbpf.Encode
import Trjitt.Lcnf.LowerToSbpf.Examples

/-!
# Trjitt.Lcnf.LowerToSbpf

The compiler from `LcnfFun` to sBPF v3 and its theorems:

* `LowerToSbpf.Frame`: the private words of the stack frame, and the memory without them.
* `LowerToSbpf.Compile`: the allocation plan, the emitters, `compileCode`, `compileLcnfToSbpf`.
* `LowerToSbpf.Exec`: `CodeAt`, `ExecSteps`, `ReachesHalt`, locations, constants, parallel moves.
* `LowerToSbpf.Operands`: the code of one binding, load, store or branch.
* `LowerToSbpf.Sound`: `compileCode_sound`, for every allocation plan.
* `LowerToSbpf.Function`: `compileLcnfToSbpf_sound_outcome`, `_sound`, `_abort_sound`,
  `_trap_sound`.
* `LowerToSbpf.Erasure`: `compileLcnfToSbpf_zero_erasure`.
* `LowerToSbpf.Encode`: `encodeProgramText` and its decode round trip.
* `LowerToSbpf.Examples`: example programs and checks on concrete inputs.
-/
