import Trjitt.Decompile.Owner

/-! Closed guard witnesses without reducing the ELF loader or a 32 KiB
allocation. Only the bytes relevant to the guard are populated. -/
namespace Trjitt.Decompile.Witness
open Sbpf SplToken Layout

-- Both branches have displacement zero. The first condition is false,
-- the second true. Neither should introduce a guard.
#decompile joined from [0 "1500000001000000 1d00000000000000 9500000000000000"]

theorem joined_guard (b : ByteArray) : joinedGuard b := ⟨Nat.zero_le _, trivial⟩

private def byte (n : UInt8) (i : Nat) : UInt8 :=
  let ix := 31360 + aligned n.toNat
  if i == ix - 8 then 9
  else if i == ix then 3
  else if i == ix + 1 then 0x90
  else if i == ix + 2 then 0xd0
  else if i == ix + 3 then 3
  else match i with
  | 0 => 3
  | 88 | 10592 => 165
  | 10512 | 21016 => 255
  | 21096 => n
  | 204 | 10708 | 21017 => 1
  | 160 => 0x40
  | 161 => 0x42
  | 162 => 0x0f
  | 10664 => 5
  | _ => 0

private def build (n : UInt8) (len : Nat) : ByteArray :=
  ⟨Array.ofFn (fun i : Fin len => byte n i.val)⟩

private abbrev input (n : UInt8) := build n 32000

private theorem get (n : UInt8) (len i : Nat) (hi : i < len) :
    (build n len).get! i = byte n i := by
  change (build n len).data[i]! = _
  rw [getElem!_pos _ _ (by simpa [build] using hi)]
  simp [build]

private theorem size (n : UInt8) (len : Nat) : (build n len).size = len := by
  change (build n len).data.size = len
  simp [build]

local macro "witness" : tactic =>
  `(tactic| (
    constructor
    all_goals
      try simp (disch := decide) only [input, size, sameKey, readU64LE, readU32LE, get]
    all_goals decide +kernel))

set_option maxHeartbeats 1000000 in
theorem guards : transferGuard (input 0) ∧ transferGuard (input 9) := by
  have a : OwnerInput ⟨165, 165, 0⟩ (input 0) := by witness
  have b : OwnerInput ⟨165, 165, 9⟩ (input 9) := by witness
  exact ⟨a.guard, b.guard⟩

#trjitt_verify_axioms joined_guard
#trjitt_verify_axioms joined_returns
#trjitt_verify_axioms guards
end Trjitt.Decompile.Witness
