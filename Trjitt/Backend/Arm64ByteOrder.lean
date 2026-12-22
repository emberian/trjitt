import Trjitt.Backend.Arm64IsaLemmas
import Trjitt.Backend.BitVecBridges

/-!
# `REV16`, `REV` and the guest byte swaps

LNSym's `rev_vector` at the three shapes the endian ops use, against the byte swaps of the guest
semantics.
-/

namespace Trjitt.Backend.Arm64ByteOrder

open BitVec
open Trjitt.Sbpf
open Trjitt.Tactics
open Trjitt.Backend.BitVecBridges

/-- Dropping the low byte of a truncated number. -/
theorem mod_div_256 (n k : Nat) : n % (256 * k) / 256 = n / 256 % k := Nat.mod_mul_right_div_self n 256 k

theorem md16 (n : Nat) : n % 65536 / 256 = n / 256 % 256 := mod_div_256 n 256
theorem md24 (n : Nat) : n % 16777216 / 256 = n / 256 % 65536 := mod_div_256 n 65536
theorem md32 (n : Nat) : n % 4294967296 / 256 = n / 256 % 16777216 := mod_div_256 n 16777216
theorem md40 (n : Nat) : n % 1099511627776 / 256 = n / 256 % 4294967296 := mod_div_256 n 4294967296
theorem md48 (n : Nat) : n % 281474976710656 / 256 = n / 256 % 1099511627776 :=
  mod_div_256 n 1099511627776
theorem md56 (n : Nat) : n % 72057594037927936 / 256 = n / 256 % 281474976710656 :=
  mod_div_256 n 281474976710656

theorem mm (n k : Nat) : n % (256 * k) % 256 = n % 256 := Nat.mod_mul_right_mod n 256 k

theorem mm16 (n : Nat) : n % 65536 % 256 = n % 256 := mm n 256
theorem mm24 (n : Nat) : n % 16777216 % 256 = n % 256 := mm n 65536
theorem mm32 (n : Nat) : n % 4294967296 % 256 = n % 256 := mm n 16777216
theorem mm40 (n : Nat) : n % 1099511627776 % 256 = n % 256 := mm n 4294967296
theorem mm48 (n : Nat) : n % 281474976710656 % 256 = n % 256 := mm n 1099511627776

theorem rev16_toNat (y : BitVec 64) :
    (setWidth 64 (setWidth 16 (setWidth 64 (rev_vector 32 16 8 (setWidth 32 y)
      (by decide) (by decide) (by decide) (by decide) (by decide))))).toNat =
      y.toNat % 256 * 256 + y.toNat / 256 % 256 := by
  simp [rev_vector, rev_elems]
  trjitt_bv_norm
  rw [Nat.mul_add_mod', md16, Nat.mod_mod]
  omega

theorem bswap16_toNat (x : UInt64) :
    (bswap16 x).toBitVec.toNat = x.toBitVec.toNat % 256 * 256 + x.toBitVec.toNat / 256 % 256 := by
  unfold bswap16
  trjitt_bv_norm
  omega

theorem rev16_low (x : UInt64) :
    setWidth 64 (setWidth 16 (setWidth 64 (rev_vector 32 16 8 (setWidth 32 x.toBitVec)
      (by decide) (by decide) (by decide) (by decide) (by decide)))) = (bswap16 x).toBitVec :=
  BitVec.eq_of_toNat_eq ((rev16_toNat _).trans (bswap16_toNat x).symm)

theorem rev32_eq (y : BitVec 32) :
    rev_vector 32 32 8 y (by decide) (by decide) (by decide) (by decide) (by decide) =
      ZellicX86.bswap y := by
  apply BitVec.eq_of_toNat_eq
  simp [rev_vector, rev_elems, ZellicX86.bswap, ZellicX86.toBytesLE, ZellicX86.ofBytesLE, List.range,
    List.range.loop]
  trjitt_bv_norm
  simp only [md16, md24, Nat.div_div_eq_div_mul, Nat.reduceMul, Nat.mod_mod, mm16]
  generalize e0 : y.toNat % 256 = d0
  generalize e1 : y.toNat / 256 % 256 = d1
  generalize e2 : y.toNat / 65536 % 256 = d2
  generalize e3 : y.toNat / 16777216 % 256 = d3
  have h0 : d0 < 256 := by omega
  have h1 : d1 < 256 := by omega
  have h2 : d2 < 256 := by omega
  clear e0 e1 e2 e3
  rw [Nat.mod_eq_of_lt (a := d0 * 256) (by omega),
    Nat.mod_eq_of_lt (a := (d1 + d0 * 256) * 256) (by omega),
    Nat.mod_eq_of_lt (a := (d2 + (d1 + d0 * 256) * 256) * 256) (by omega)]
  omega

theorem rev64_eq (y : BitVec 64) :
    rev_vector 64 64 8 y (by decide) (by decide) (by decide) (by decide) (by decide) =
      ZellicX86.bswap y := by
  apply BitVec.eq_of_toNat_eq
  simp [rev_vector, rev_elems, ZellicX86.bswap, ZellicX86.toBytesLE, ZellicX86.ofBytesLE, List.range,
    List.range.loop]
  trjitt_bv_norm
  simp only [md16, md24, md32, md40, md48, md56, Nat.div_div_eq_div_mul, Nat.reduceMul, Nat.mod_mod,
    mm16, mm24, mm32, mm40, mm48]
  generalize e0 : y.toNat % 256 = d0
  generalize e1 : y.toNat / 256 % 256 = d1
  generalize e2 : y.toNat / 65536 % 256 = d2
  generalize e3 : y.toNat / 16777216 % 256 = d3
  generalize e4 : y.toNat / 4294967296 % 256 = d4
  generalize e5 : y.toNat / 1099511627776 % 256 = d5
  generalize e6 : y.toNat / 281474976710656 % 256 = d6
  generalize e7 : y.toNat / 72057594037927936 % 256 = d7
  have h0 : d0 < 256 := by omega
  have h1 : d1 < 256 := by omega
  have h2 : d2 < 256 := by omega
  have h3 : d3 < 256 := by omega
  have h4 : d4 < 256 := by omega
  have h5 : d5 < 256 := by omega
  have h6 : d6 < 256 := by omega
  clear e0 e1 e2 e3 e4 e5 e6 e7
  rw [Nat.mod_eq_of_lt (a := d0 * 256) (by omega),
    Nat.mod_eq_of_lt (a := (d1 + d0 * 256) * 256) (by omega),
    Nat.mod_eq_of_lt (a := (d2 + (d1 + d0 * 256) * 256) * 256) (by omega),
    Nat.mod_eq_of_lt (a := (d3 + (d2 + (d1 + d0 * 256) * 256) * 256) * 256) (by omega),
    Nat.mod_eq_of_lt (a := (d4 + (d3 + (d2 + (d1 + d0 * 256) * 256) * 256) * 256) * 256) (by omega),
    Nat.mod_eq_of_lt (a := (d5 + (d4 + (d3 + (d2 + (d1 + d0 * 256) * 256) * 256) * 256) * 256) * 256)
      (by omega),
    Nat.mod_eq_of_lt
      (a := (d6 + (d5 + (d4 + (d3 + (d2 + (d1 + d0 * 256) * 256) * 256) * 256) * 256) * 256) * 256)
      (by omega)]
  omega

#trjitt_verify_axioms rev16_low
#trjitt_verify_axioms rev32_eq
#trjitt_verify_axioms rev64_eq

end Trjitt.Backend.Arm64ByteOrder
