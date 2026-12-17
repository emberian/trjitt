import Trjitt.Decompile.Rules
import Trjitt.SvmSyscalls

/-! Addresses in the aligned, nonduplicate Solana input ABI. -/

namespace Trjitt.Decompile
open Sbpf

/-- Rebase a pointer register before applying a positive displacement. -/
def offset (r : UInt64) (i : Nat) := (r - base).toNat + i

theorem offset_addr (r : UInt64) (i : Nat) :
    r + UInt64.ofNat i = base + UInt64.ofNat (offset r i) := by
  rw [offset, UInt64.ofNat_add, UInt64.ofNat_toNat, ← UInt64.add_assoc,
    UInt64.add_comm base, UInt64.sub_add_cancel]

namespace Layout

def aligned (n : Nat) := (n + 7) / 8 * 8

theorem aligned_pad (n : Nat) : aligned n = n + (8 - n % 8) % 8 := by
  unfold aligned
  omega

abbrev first : Nat := 8
abbrev data (header : Nat) := header + 88
abbrev lengthField (header : Nat) := header + 80
abbrev amountField (header : Nat) := data header + 64

/-- Data, growth allowance, alignment and rent epoch, in serializer order. -/
def after (header n : Nat) := aligned n + (data header + 10240 + 8)

theorem after_eq (h n : Nat) :
    after h n = SvmSyscalls.rentOffset h n 10240 + 8 := by
  unfold after data SvmSyscalls.rentOffset
  rw [aligned_pad]
  omega

def sameKey (b : ByteArray) (i j : Nat) : Prop :=
  readU64LE b i = readU64LE b j ∧
  readU64LE b (i + 8) = readU64LE b (j + 8) ∧
  readU64LE b (i + 16) = readU64LE b (j + 16) ∧
  readU64LE b (i + 24) = readU64LE b (j + 24)

instance (b : ByteArray) (i j : Nat) : Decidable (sameKey b i j) := by
  unfold sameKey; infer_instance

def next (b : ByteArray) (header : Nat) :=
  after header (readU64LE b (lengthField header)).toNat

/-- Equivalence between the machine alignment idiom and serializer padding. -/
theorem mask_align (n : UInt64) (h : n.toNat + 7 < 2^64) :
    ((n + 7) &&& 18446744073709551608).toNat = aligned n.toNat := by
  rw [UInt64.toNat_and, UInt64.toNat_add, show (7 : UInt64).toNat = 7 from rfl, Nat.mod_eq_of_lt h]
  let x := n.toNat + 7
  let mask : Nat := 18446744073709551608
  have low : (x &&& mask) % 2^3 = 0 := by
    rw [Nat.and_mod_two_pow, show mask % 2^3 = 0 by unfold mask; decide +kernel, Nat.and_zero]
  have high : (x &&& mask) >>> 3 = x >>> 3 := by
    rw [Nat.shiftRight_and_distrib, show mask >>> 3 = 2^61 - 1 by unfold mask; decide +kernel,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by unfold x; omega)]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at high
  change x &&& mask = x / 8 * 8
  omega

theorem pointer (n : UInt64) (i : Nat) (h : n.toNat + 7 < 2^64) :
    offset (base + ((n + 7) &&& 18446744073709551608)) i = aligned n.toNat + i := by
  rw [offset, UInt64.add_comm base, UInt64.add_sub_cancel, mask_align _ h]

#trjitt_verify_axioms after_eq
end Layout
end Trjitt.Decompile
