import ZellicX86.Spec.Word
import Trjitt.Emit.MemAndCallSim.Base
import Trjitt.Backend.MachPlan

/-!
# What a checked window pointer stands for
-/

namespace Trjitt.Backend.IndexedWinGuard

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Emit.MemAndCallSim ZellicX86

/-- Validated host window pointer invariant bridging indexed `WinGuard` fast-path hits directly
    to `Sbpf.WinValid` and 1-instruction `fastWinLoad`/`fastWinStore` proofs. -/
def CheckedWinPtrValid (arena : NativeArena) (vm : VmState) (g : WindowGuardPlan)
    (hostPtr : BitVec 64) : Prop :=
  ∃ (rid : MemRegionId) (hostOff : Nat),
    hostPtr = Addr.add (arena.regionPtr rid) hostOff ∧
    WinValid vm {
      region   := rid
      baseReg  := g.baseReg
      baseVal  := vm.getReg g.baseReg
      minOff   := g.minOff.toInt
      span     := g.span.toNat
      hostOff  := hostOff
      writable := g.writable
    } ∧
    hostOff + g.span.toNat ≤ (getRegion vm.mem rid).data.size

end Trjitt.Backend.IndexedWinGuard
