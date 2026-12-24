import Trjitt.Sbpf

/-!
# Where a guest branch goes
-/

namespace Trjitt.Backend.Arm64Emit

/-- Compute guest jump target PC `((pc : Int) + 1 + off.toInt).toNat`. -/
@[inline] def jumpPcOf (pc : Nat) (off : Int16) : Nat :=
  ((pc : Int) + 1 + off.toInt).toNat

end Trjitt.Backend.Arm64Emit
