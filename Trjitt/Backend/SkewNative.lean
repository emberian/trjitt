-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64SkewPair
import Trjitt.Backend.X64CompiledHelpers
import Trjitt.Backend.Arm64SkewLdx
import Trjitt.Backend.Arm64Relocation
import Trjitt.Backend.SkewWindows
import Trjitt.Backend.Arm64SkewWitness
import Trjitt.Backend.SkewGrowthWitness

/-! Native load proofs for checked skew tables. These statements concern
the load code in the final images and the host's response to a miss. -/
namespace Trjitt.Backend.X64CompiledHelpers
open Sbpf Ir X64HostOracle X64ServingHost.LazyReader X64DriverTotal X64OpSimSlow X64Emit

/-- The actual translated-load label of a compiled image, instantiated
with a host which writes the candidate length in machine memory. -/
theorem compiled_reader {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv}
    (C : Capacity) (a : X64Arch) (h : DriverFits ir plan)
    (gaps : plan.cfg.enableStackFrameGaps = false)
    (len : (compileX64 ir plan).code.size ≤ env.code.len)
    (size : (compileX64 ir plan).code.size < 2 ^ 31) :
    LoadsAt a (reader C ir.version a.profile env) plan.cfg (compileX64 ir plan).code
      (finalAt ir plan (ir.numSlots + 1)) :=
  compiled_loadsAt h gaps len size

#trjitt_verify_axioms compiled_reader
#trjitt_verify_axioms X64StoreFault.LoadTranslated
end Trjitt.Backend.X64CompiledHelpers

namespace Trjitt.Backend.Arm64Relocation

#trjitt_verify_axioms ldx_slot_linked_oracle
end Trjitt.Backend.Arm64Relocation
