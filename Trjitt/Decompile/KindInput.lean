-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Layout
import Trjitt.Decompile.KindEffect

/-!
# The input as the host walks it, and the key of a call

The host finds the accounts' lengths by a walk over the serialized input, and tells the kinds of a program's calls apart by a key. It reads the bytes, which may lie in many
regions; where to read next and what a key is made of is said here, in functions of words alone.
-/

namespace Trjitt.Decompile.Kind
open Sbpf SvmSyscalls

/-- The most that the walk takes for the length of an account's data. -/
abbrev dataMost : UInt64 := 0x40000000

/-- Behind the account whose record begins at `a`. `mark`: its first byte; `len`: the word at `lengthAt a`, which counts only for an account that is not named a second time.
0: that is no account. -/
@[export trjitt_kind_next_account]
def nextAccount (a mark len : UInt64) : UInt64 :=
  if mark != 0xFF then a + 8 else if len > dataMost then 0 else ((a + len + 10335) &&& 0xFFFFFFFFFFFFFFF8) + 8

/-- **It goes where the runtime's serializer goes** (`rentOffset`, `serializeSolanaInputWithSlack`): records begin at multiples of 8. -/
theorem nextAccount_eq {a len : UInt64} (ha : a.toNat % 8 = 0) (hb : a.toNat < 2 ^ 63) (hl : len.toNat ≤ 0x40000000) :
    (nextAccount a 0xFF len).toNat = rentOffset a.toNat len.toNat 10240 + 8 := by
  have hm : ¬ len > dataMost := by
    show ¬ dataMost < len
    rw [UInt64.lt_iff_toNat_lt]; show ¬ 0x40000000 < len.toNat; omega
  have e1 : (a + len + 10328).toNat = a.toNat + len.toNat + 10328 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, show (10328 : UInt64).toNat = 10328 from rfl]; omega
  have e2 : a + len + 10335 = a + len + 10328 + 7 := by rw [UInt64.add_assoc (a + len)]; rfl
  unfold nextAccount
  rw [ite_eq_right (by decide), ite_eq_right hm, e2, UInt64.toNat_add, show (0xFFFFFFFFFFFFFFF8 : UInt64) = 18446744073709551608 from rfl, Layout.mask_align _ (by omega), e1, show (8 : UInt64).toNat = 8 from rfl]
  unfold Layout.aligned rentOffset
  omega

/-- An account that is named again has eight bytes. -/
theorem nextAccount_again {a mark len : UInt64} (h : mark ≠ 0xFF) : nextAccount a mark len = a + 8 := by
  unfold nextAccount; rw [ite_eq_left (by simpa using h)]

/-- The key of a call: the first bytes of its instruction, roughly how long that is, and how many accounts there are. Never 0, which marks a free place. A key is only a guess
at which calls go the same way: a wrong one makes a kind miss. -/
@[export trjitt_kind_key]
def callKey (tag len accounts : UInt64) : UInt64 :=
  let size := if len ≤ 8 then len else len.log2 + 9
  let key := (tag ^^^ ((size + (accounts <<< (8 : UInt64))) * 0x9E3779B97F4A7C15)) * 0xFF51AFD7ED558CCD
  if key == 0 then 1 else key

theorem callKey_ne (tag len accounts : UInt64) : callKey tag len accounts ≠ 0 := by
  have go : ∀ k : UInt64, (if (k == 0) = true then 1 else k) ≠ 0 := by
    intro k
    by_cases h : (k == 0) = true
    · rw [ite_eq_left h]; decide
    · rw [ite_eq_right h]; simpa using h
  exact go _

end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.nextAccount_eq
#trjitt_verify_axioms Trjitt.Decompile.Kind.callKey_ne
