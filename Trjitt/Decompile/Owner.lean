import Trjitt.Decompile.SplToken
import Trjitt.MainnetInputs

/-! A sufficient account-level precondition and the benchmark instantiation. -/

namespace Trjitt.Decompile.SplToken
open Sbpf MainnetBench

def sameKey (b : ByteArray) (i j : Nat) : Prop :=
  readU64LE b i = readU64LE b j ∧
  readU64LE b (i + 8) = readU64LE b (j + 8) ∧
  readU64LE b (i + 16) = readU64LE b (j + 16) ∧
  readU64LE b (i + 24) = readU64LE b (j + 24)

/-- Sufficient fields in the aligned three-account ABI. These are facts
about the input buffer, independent of any execution or verifier state. -/
structure OwnerInput (b : ByteArray) : Prop where
  size : 31369 ≤ b.size
  count : b.get! 0 = 3
  srcLen : readU64LE b 88 = 165
  freshDst : b.get! 10512 = 255
  dstLen : readU64LE b 10592 = 165
  freshAuth : b.get! 21016 = 255
  authLen : readU64LE b 21096 = 0
  ixLen : readU64LE b 31352 = 9
  tag : b.get! 31360 = 3
  initializedSrc : b.get! 204 = 1
  initializedDst : b.get! 10708 = 1
  mint : sameKey b 96 10600
  owner : sameKey b 128 21024
  noDelegate : b.get! 168 = 0
  signer : b.get! 21017 = 1
  nonNative : b.get! 205 = 0
  positive : amount b ≠ 0
  funds : amount b ≤ readU64LE b src

theorem OwnerInput.guard {b : ByteArray} (h : OwnerInput b) : transferGuard b := by
  have hm := h.mint
  have ho := h.owner
  simp [sameKey] at hm ho
  have hp : readU64LE b 31361 ≠ 0 := h.positive
  have hf : ¬readU64LE b 160 < readU64LE b 31361 := UInt64.not_lt.mpr h.funds
  simp [transferGuard, h.size, h.count, h.srcLen, h.freshDst, h.dstLen, h.freshAuth, h.authLen,
    h.ixLen, h.tag, h.initializedSrc, h.initializedDst, h.noDelegate, h.signer, h.nonNative,
    hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, ho.1, ho.2.1, ho.2.2.1, ho.2.2.2, hp, hf]

/-- Exact reference execution from the same VM initializer as the mainnet benchmark. -/
theorem Certificate.scenario {elf b : ByteArray} (c : Certificate elf)
    (h : transferGuard b)
    (sys : SyscallHandler) (cu : Int64) (fuel : Nat) (budget : 76 ≤ cu.toInt) :
    let vm := scenarioVm c.image c.prog b cu
    runFuel c.prog sys (fuel + 76) vm =
      .halt .ok ((transfer b 0x200001000).vm vm (cu - 76)) := by
  let vm := scenarioVm c.image c.prog b cu
  have hs : StackBelow vm := by
    simp only [StackBelow, vm, scenarioVm, zeroByteArray, ElfReloc.zeroByteArray_size, c.version]
    split <;> decide
  have he : (entry c.prog.entryPc b 0x200001000).vm vm cu = vm := by
    dsimp only [vm, scenarioVm]
    rw [c.version]
    rfl
  have hr := c.run h 0x200001000 sys vm cu fuel hs budget
  rw [he] at hr
  exact hr

#trjitt_verify_axioms OwnerInput.guard
#trjitt_verify_axioms Certificate.scenario
end Trjitt.Decompile.SplToken
