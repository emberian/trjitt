import Trjitt.Backend.X64ProgramSim
import Trjitt.Backend.X64WindowGuard

/-!
# What the host does at windows

`ways`: the window items of a block and the edges into a block behind its window checks do what `programSim` asks of them, in every placement of guest memory.
-/

set_option autoImplicit false

namespace Trjitt.Backend.X64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64HostOracle Trjitt.Backend.X64MemBetween Trjitt.Backend.X64Adequacy Trjitt.Backend.X64OpSimCall

variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}

/-- What holds on an edge into a block behind its window checks. -/
abbrev edges (arch : X64Arch) (ir : PackedIrProg) (plan : MachPlan)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Edges :=
  fun a i vmE β st s => Edged arch a ir plan i vmE β st s (policy := policy)

theorem ways (X : Setting arch a ir plan fast H) : WaysAll arch a ir plan fast (edges arch ir plan) H :=
  ⟨⟨edgeLaws X, fun _ hi => rides X hi⟩, fun L h => ⟨edgeLaws (X.moved L h), fun _ hi => rides (X.moved L h) hi⟩⟩

#trjitt_verify_axioms ways

end Trjitt.Backend.X64ProgramSim
