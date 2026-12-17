import Trjitt.Decompile.SplToken
import Trjitt.MainnetInputs

/-! A sufficient account-level precondition and the benchmark instantiation. -/

namespace Trjitt.Decompile.SplToken
set_option maxRecDepth 48000
open Sbpf MainnetBench

def sameKey (b : ByteArray) (i j : Nat) : Prop :=
  readU64LE b i = readU64LE b j ∧
  readU64LE b (i + 8) = readU64LE b (j + 8) ∧
  readU64LE b (i + 16) = readU64LE b (j + 16) ∧
  readU64LE b (i + 24) = readU64LE b (j + 24)

open Layout

/-- Derived headers for three distinct accounts. -/
structure Lengths where
  source : UInt64
  dest : UInt64
  owner : UInt64

def Lengths.dstHeader (l : Lengths) := after first l.source.toNat
def Lengths.authHeader (l : Lengths) := after l.dstHeader l.dest.toNat
def Lengths.ix (l : Lengths) := after l.authHeader l.owner.toNat + 8

/-- Sufficient fields in the aligned three-account ABI. The 355-byte
authority takes the separate multisig dispatch. -/
structure OwnerInput (l : Lengths) (b : ByteArray) : Prop where
  size : l.ix + 9 ≤ b.size
  bounded : base.toNat + b.size < UInt64.size
  count : b.get! 0 = 3
  srcLen : readU64LE b (lengthField first) = l.source
  freshDst : b.get! l.dstHeader = 255
  dstLen : readU64LE b (lengthField l.dstHeader) = l.dest
  freshAuth : b.get! l.authHeader = 255
  authLen : readU64LE b (lengthField l.authHeader) = l.owner
  legacySrc : l.source = 165
  legacyDst : l.dest = 165
  ordinary : l.owner ≠ 355
  ixLen : 9 ≤ readU64LE b (l.ix - 8)
  tag : b.get! l.ix = 3
  initializedSrc : b.get! (data first + 108) = 1
  initializedDst : b.get! (data l.dstHeader + 108) = 1
  mint : sameKey b (data first) (data l.dstHeader)
  owner : sameKey b (data first + 32) (l.authHeader + 8)
  noDelegate : b.get! (data first + 72) = 0
  signer : b.get! (l.authHeader + 1) = 1
  nonNative : b.get! (data first + 109) = 0
  positive : readU64LE b (l.ix + 1) ≠ 0
  funds : readU64LE b (l.ix + 1) ≤ readU64LE b src

namespace OwnerInput
variable {l : Lengths} {b : ByteArray} (h : OwnerInput l b)
include h

theorem offsets : l.dstHeader = destination ∧ l.authHeader = authority ∧
    l.ix = aligned l.owner.toNat + 31360 := by
  simp only [Lengths.ix, Lengths.authHeader, Lengths.dstHeader, h.legacySrc, h.legacyDst]
  exact ⟨rfl, rfl, rfl⟩

theorem ptr (i : Nat) :
    offset (base + ((readU64LE b 21096 + 7) &&& 18446744073709551608)) i =
      aligned l.owner.toNat + i := by
  have ha := h.authLen
  rw [h.offsets.2.1] at ha
  change readU64LE b 21096 = _ at ha
  rw [ha]
  apply Layout.pointer
  have := h.size
  have hb := h.bounded
  rw [h.offsets.2.2, aligned_pad] at this
  change 17179869184 + b.size < 18446744073709551616 at hb
  omega

theorem instruction_eq : instruction b = l.ix := (h.ptr 31360).trans h.offsets.2.2.symm

theorem guard : transferGuard b := by
  have hs := h.size
  have hb := h.bounded
  have hm := h.mint
  have ho := h.owner
  have hf := UInt64.not_lt.mpr h.funds
  have hi := UInt64.not_lt.mpr h.ixLen
  have ha := h.authLen
  have hd := h.dstLen
  have h₁ := h.freshDst
  have h₂ := h.freshAuth
  have h₃ := h.signer
  have h₄ := h.initializedDst
  have hp := h.positive
  have ht := h.tag
  simp only [h.offsets.1, h.offsets.2.1, h.offsets.2.2, sameKey, h.legacyDst,
    destination, authority, after, data, first, lengthField, src, amountField] at hs hm ho hf hi ha hd h₁ h₂ h₃ h₄ hp ht
  simp [aligned] at hm ho ha hd h₁ h₂ h₃ h₄
  have hsrc : readU64LE b 88 = 165 := h.srcLen.trans h.legacySrc
  have hx : b.get! 204 = 1 := h.initializedSrc
  have hy : b.get! 168 = 0 := h.noDelegate
  have hz : b.get! 205 = 0 := h.nonNative
  change ¬readU64LE b 160 < readU64LE b (aligned l.owner.toNat + 31361) at hf
  rw [Nat.add_sub_assoc (by decide : 8 ≤ 31360)] at hi
  change ¬readU64LE b (aligned l.owner.toNat + 31352) < 9 at hi
  change readU64LE b (aligned l.owner.toNat + 31361) ≠ 0 at hp
  simp only [transferGuard, h.ptr]
  simp [h.count, hsrc, h₁, h₂, h₃, h₄, ha, hd, hx, hy, hz, hm.1, hm.2.1, hm.2.2.1,
    hm.2.2.2, ho.1, ho.2.1, ho.2.2.1, ho.2.2.2, hp, ht, hf, hi, h.ordinary, Nat.add_assoc]
  <;> omega

/-- The generated stores expressed entirely at ABI-derived offsets. -/
theorem balances (sp : UInt64) :
    let i := amountField first
    let j := amountField l.dstHeader
    let a := readU64LE b (l.ix + 1)
    (transfer b sp).data =
      write64 (write64 b i (readU64LE b i - a)) j (readU64LE b j + a) := by
  rw [transfer_data, amount, h.instruction_eq, h.offsets.1]

end OwnerInput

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
#trjitt_verify_axioms OwnerInput.balances
#trjitt_verify_axioms Certificate.scenario
end Trjitt.Decompile.SplToken
