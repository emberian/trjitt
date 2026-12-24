-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeHost
import Trjitt.Ir.OptPreset
import Trjitt.Backend.TargetBytes

/-!
# Machine code for kept paths

`nativeOf` compiles the program that `lowerTapes` made as the library compiles every program: the verifier's decoding of it, through an optimizer pipeline, to `compileFor`. These are the
images that `x64_paths_run` and `arm64_paths_run` speak of (`TapeRun.lean`, `TapeMachine.lean`).

Without the optimizer a kept path runs several times slower: it is the optimizer that lets the words of the frame be reached without a look at where they are.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf Trjitt.Ir Trjitt.Backend
open Trjitt.Backend.X64PlannerCover (planOf)

/-- `arch` as elsewhere: 1 is ARMv8-A, 2 is x86-64. What is too large for the theorems is refused. -/
def nativeOf (o : OptPreset) (arch : UInt32) (prog : VerifiedProgram) (text : ByteArray) : Except String ByteArray :=
  let ir := o.pass.run (liftVerifiedProgramWithRaw prog text)
  let code := codeFor arch #[] ir (planOf ir)
  if arch = 1 then if code.size ≠ 0 then .ok code else .error "an image whose branches do not reach"
  else if arch = 2 then if 3 * code.size < 2 ^ 31 then .ok code else .error "a large image"
  else .error "no compiler for this machine"

end Trjitt.Decompile.TapeCode
