import Trjitt.Decompile.CheckedToken

/-! A sufficient account-level precondition for the TransferChecked owner path. -/

namespace Trjitt.Decompile.SplToken
set_option maxRecDepth 48000
open Sbpf

open Layout

/-- Data lengths of the four accounts of the instruction. -/
structure CheckedLengths where
  source : UInt64
  mint : UInt64
  dest : UInt64
  owner : UInt64

def CheckedLengths.mintHeader (l : CheckedLengths) := after first l.source.toNat
def CheckedLengths.dstHeader (l : CheckedLengths) := after l.mintHeader l.mint.toNat
def CheckedLengths.authHeader (l : CheckedLengths) := after l.dstHeader l.dest.toNat
def CheckedLengths.ix (l : CheckedLengths) := after l.authHeader l.owner.toNat + 8

/-- Sufficient fields in the aligned four-account ABI the runtime serializes for
TransferChecked(amount, decimals) with accounts source, mint, destination and a
single owner: each account a first reference, instruction data tag 12, the amount
as a little-endian u64 and the decimals byte. The fields are the SPL Token layouts:
token account mint at 0, owner at 32, amount at 64, delegate tag at 72, state at
108, is-native tag at 109; mint decimals at 44 and initialized flag at 45. Every
field is a check the binary makes on this path, stated over the bytes it reads.
A serialized transaction discharges it from the account states and instruction
data before execution; the 355-byte authority takes the separate multisig
dispatch. -/
structure CheckedInput (l : CheckedLengths) (b : ByteArray) : Prop where
  size : l.ix + 10 ≤ b.size
  bounded : base.toNat + b.size < UInt64.size
  count : b.get! 0 = 4
  srcLen : readU64LE b (lengthField first) = l.source
  freshMint : b.get! l.mintHeader = 255
  mintLen : readU64LE b (lengthField l.mintHeader) = l.mint
  freshDst : b.get! l.dstHeader = 255
  dstLen : readU64LE b (lengthField l.dstHeader) = l.dest
  freshAuth : b.get! l.authHeader = 255
  authLen : readU64LE b (lengthField l.authHeader) = l.owner
  tokenSrc : l.source = 165
  mintSize : l.mint = 82
  tokenDst : l.dest = 165
  ordinary : l.owner ≠ 355
  ixLen : 10 ≤ readU64LE b (l.ix - 8)
  tag : b.get! l.ix = 12
  initializedSrc : b.get! (data first + 108) = 1
  initializedDst : b.get! (data l.dstHeader + 108) = 1
  mint : sameKey b (data first) (data l.dstHeader)
  mintKey : sameKey b (l.mintHeader + 8) (data first)
  mintInitialized : b.get! (data l.mintHeader + 45) = 1
  decimals : b.get! (l.ix + 9) = b.get! (data l.mintHeader + 44)
  owner : sameKey b (data first + 32) (l.authHeader + 8)
  noDelegate : b.get! (data first + 72) ≠ 1
  signer : b.get! (l.authHeader + 1) ≠ 0
  nonNative : b.get! (data first + 109) ≠ 1
  positive : readU64LE b (l.ix + 1) ≠ 0
  funds : readU64LE b (l.ix + 1) ≤ readU64LE b (amountField first)

private theorem byte_ne {x n : UInt8} (h : x ≠ n) : (x.toUInt64 != n.toUInt64) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro e
  exact h (by simpa using congrArg UInt64.toUInt8 e)

private theorem byte_beq {x n : UInt8} (h : x ≠ n) : (x.toUInt64 == n.toUInt64) = false := by
  simpa using byte_ne h

namespace CheckedInput
variable {l : CheckedLengths} {b : ByteArray} (h : CheckedInput l b)
include h

theorem offsets : l.mintHeader = mintAccount ∧ l.dstHeader = checkedDestination ∧
    l.authHeader = checkedAuthority ∧ l.ix = aligned l.owner.toNat + 41784 := by
  simp only [CheckedLengths.ix, CheckedLengths.authHeader, CheckedLengths.dstHeader,
    CheckedLengths.mintHeader, h.tokenSrc, h.mintSize, h.tokenDst]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The path's mask-and-add addressing of the instruction data. -/
theorem ptr (c : UInt64) (hc : c.toNat ≤ 41793) :
    offset (base + ((readU64LE b 31520 + 7) &&& 18446744073709551608) + c) 0 =
      aligned l.owner.toNat + c.toNat := by
  have ha := h.authLen
  rw [h.offsets.2.2.1] at ha
  change readU64LE b 31520 = _ at ha
  have hs := h.size
  have hb := h.bounded
  rw [h.offsets.2.2.2, aligned_pad] at hs
  change 17179869184 + b.size < 18446744073709551616 at hb
  have hn : l.owner.toNat + 7 < 2 ^ 64 := by omega
  rw [ha, offset, UInt64.add_assoc, UInt64.add_comm base, UInt64.add_sub_cancel, Nat.add_zero,
    UInt64.toNat_add, mask_align _ hn, Nat.mod_eq_of_lt (by rw [aligned_pad]; omega)]

theorem amount_eq : checkedAmount b = readU64LE b (l.ix + 1) := by
  rw [checkedAmount, show lengthField checkedAuthority = 31520 from rfl,
    h.ptr 41785 (by decide), h.offsets.2.2.2]
  rfl

theorem guard : transferCheckedGuard b := by
  have hs := h.size
  have hb := h.bounded
  have hm := h.mint
  have hk := h.mintKey
  have ho := h.owner
  have hf := UInt64.not_lt.mpr h.funds
  have hi := UInt64.not_lt.mpr h.ixLen
  have hp := h.positive
  have ht := h.tag
  have hd := h.decimals
  have p₀ : offset (base + ((readU64LE b 31520 + 7) &&& 18446744073709551608) + 41776) 0 =
      aligned l.owner.toNat + 41776 := h.ptr 41776 (by decide)
  have p₁ : offset (base + ((readU64LE b 31520 + 7) &&& 18446744073709551608) + 41784) 0 =
      aligned l.owner.toNat + 41784 := h.ptr 41784 (by decide)
  have p₂ : offset (base + ((readU64LE b 31520 + 7) &&& 18446744073709551608) + 41785) 0 =
      aligned l.owner.toNat + 41785 := h.ptr 41785 (by decide)
  have p₃ : offset (base + ((readU64LE b 31520 + 7) &&& 18446744073709551608) + 41793) 0 =
      aligned l.owner.toNat + 41793 := h.ptr 41793 (by decide)
  obtain ⟨o₁, o₂, o₃, o₄⟩ := h.offsets
  have h₁ : b.get! 10512 = 255 := by have := h.freshMint; rw [o₁] at this; exact this
  have h₂ : b.get! 20936 = 255 := by have := h.freshDst; rw [o₂] at this; exact this
  have h₃ : b.get! 31440 = 255 := by have := h.freshAuth; rw [o₃] at this; exact this
  have l₁ : readU64LE b 88 = 165 := h.srcLen.trans h.tokenSrc
  have l₂ : readU64LE b 10592 = 82 := by
    have := h.mintLen; rw [o₁] at this; exact this.trans h.mintSize
  have l₃ : readU64LE b 21016 = 165 := by
    have := h.dstLen; rw [o₂] at this; exact this.trans h.tokenDst
  have l₄ : readU64LE b 31520 = l.owner := by have := h.authLen; rw [o₃] at this; exact this
  have i₁ : b.get! 204 = 1 := h.initializedSrc
  have i₂ : b.get! 21132 = 1 := by have := h.initializedDst; rw [o₂] at this; exact this
  have i₃ : b.get! 10645 = 1 := by have := h.mintInitialized; rw [o₁] at this; exact this
  have nd : ((b.get! 168).toUInt64 != 1) = true := byte_ne (n := 1) h.noDelegate
  have nn : ((b.get! 205).toUInt64 != 1) = true := byte_ne (n := 1) h.nonNative
  have sg : ((b.get! 31441).toUInt64 == 0) = false := by
    have := h.signer; rw [o₃] at this; exact byte_beq (n := 0) this
  have ow : (readU64LE b 31520 != 355) = true := by
    rw [l₄]; simpa using h.ordinary
  rw [o₁] at hk hd
  rw [o₂] at hm
  rw [o₃] at ho
  rw [o₄] at hs hf hi hp ht hd
  simp only [sameKey, data, first, mintAccount, checkedDestination, checkedAuthority, after,
    aligned] at hm hk ho hd
  simp only [Nat.reduceAdd] at hm hk ho
  change b.get! (aligned l.owner.toNat + 41784 + 9) = b.get! 10644 at hd
  change ¬readU64LE b 160 < readU64LE b (aligned l.owner.toNat + 41784 + 1) at hf
  rw [Nat.add_sub_assoc (by decide : 8 ≤ 41784)] at hi
  change ¬readU64LE b (aligned l.owner.toNat + 41776) < 10 at hi
  change readU64LE b (aligned l.owner.toNat + 41784 + 1) ≠ 0 at hp
  rw [Nat.add_assoc] at hd hf hp
  change 17179869184 + b.size < 18446744073709551616 at hb
  have hbase : base.toNat = 17179869184 := rfl
  have hsize : UInt64.size = 18446744073709551616 := rfl
  unfold transferCheckedGuard
  simp only [p₀, p₁, p₂, p₃]
  simp [h.count, l₁, l₂, l₃, h₁, h₂, h₃, i₁, i₂, i₃, nd, nn, sg, ow, hm.1, hm.2.1, hm.2.2.1,
    hm.2.2.2, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, ho.1, ho.2.1, ho.2.2.1, ho.2.2.2, hd, hf, hi,
    hp, ht, hbase, hsize]
  all_goals (simp only [aligned_pad] at *; omega)

/-- The generated stores expressed entirely at ABI-derived offsets. -/
theorem balances (sp r2 : UInt64) :
    let i := amountField first
    let j := amountField l.dstHeader
    let a := readU64LE b (l.ix + 1)
    (transferChecked b sp r2).data =
      write64 (write64 b i (readU64LE b i - a)) j (readU64LE b j + a) := by
  rw [transferChecked_data, h.amount_eq, h.offsets.2.1]

end CheckedInput

/-! Closed instances of the precondition for authority lengths 0 and 9, built
without the ELF loader: only the bytes the precondition names are populated.
Mint key 0x11, owner key 0x22, balances 1000000 and 5, amount 250000, decimals 6. -/
namespace CheckedWitness

private def byte (n : UInt8) (i : Nat) : UInt8 :=
  let ix := 41784 + aligned n.toNat
  if i == ix - 8 then 10
  else if i == ix then 12
  else if i == ix + 1 then 0x90
  else if i == ix + 2 then 0xd0
  else if i == ix + 3 then 3
  else if i == ix + 9 then 6
  else if 96 ≤ i ∧ i < 128 ∨ 10520 ≤ i ∧ i < 10552 ∨ 21024 ≤ i ∧ i < 21056 then 0x11
  else if 128 ≤ i ∧ i < 160 ∨ 31448 ≤ i ∧ i < 31480 then 0x22
  else match i with
  | 0 => 4
  | 88 | 21016 => 165
  | 10592 => 82
  | 10512 | 20936 | 31440 => 255
  | 31520 => n
  | 204 | 21132 | 10645 | 31441 => 1
  | 10644 => 6
  | 160 => 0x40
  | 161 => 0x42
  | 162 => 0x0f
  | 21088 => 5
  | _ => 0

private def build (n : UInt8) (len : Nat) : ByteArray :=
  ⟨Array.ofFn (fun i : Fin len => byte n i.val)⟩

private abbrev input (n : UInt8) := build n 42000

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

set_option maxHeartbeats 2000000 in
theorem guards : transferCheckedGuard (input 0) ∧ transferCheckedGuard (input 9) := by
  have a : CheckedInput ⟨165, 82, 165, 0⟩ (input 0) := by witness
  have b : CheckedInput ⟨165, 82, 165, 9⟩ (input 9) := by witness
  exact ⟨a.guard, b.guard⟩

end CheckedWitness

#trjitt_verify_axioms CheckedInput.guard
#trjitt_verify_axioms CheckedInput.balances
#trjitt_verify_axioms CheckedWitness.guards
end Trjitt.Decompile.SplToken
