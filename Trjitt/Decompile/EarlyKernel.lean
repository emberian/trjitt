-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Sbpf

/-!
# Whether a result that waits may be taken

What a host decides at the turn of a transaction that ran early, in functions of machine words. `Trjitt/Decompile/CKernel.lean` proves a first-order C99 kernel model equal to them and
`scripts/kernel_c.py` emits `include/trjitt_early.h` from it, for a process that has no Lean runtime. They allocate nothing. What the answers mean is `all_take` and `first_take` in `EarlyKernelSound.lean`.

A *room* is the least and the most that a balance may have been at the start of the run for all of the run's questions about it to be answered as they were.
A run that sees the balance itself has the room of that one balance.
-/

namespace Trjitt.Decompile.EarlyKernel

/-- Word `i` of a table. In C the table is a pointer to its bytes. -/
@[extern c inline "((uint64_t const *)lean_sarray_cptr(#1))[#2]"]
def word (b : @& ByteArray) (i : UInt64) : UInt64 := Sbpf.readU64LE b (8 * i.toNat)

def none_ : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- Sentinel version name marking an account read from an uncommitted overlay or predicted sysvar rather than `accdb`. -/
def overlay_ : UInt64 := 0xFFFFFFFFFFFFFFFE

/-- Account `i` holds if either its committed version name is unchanged, or it was read from an overlay whose exact contents match. -/
def acctOk (name now ovEq : @& ByteArray) (i : UInt64) : Bool :=
  if word name i == overlay_ then word ovEq i != 0 else word name i == word now i

/-- The first index from `i` on, and below `n`, at which the tables differ. -/
def differ (a b : @& ByteArray) (n i : UInt64) : UInt64 :=
  if h : i < n then if word a i == word b i then differ a b n (i + 1) else i else none_
termination_by n.toNat - i.toNat
decreasing_by
  have h1 := UInt64.lt_iff_toNat_lt.mp h
  have h2 := n.toNat_lt
  have : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)
  omega

/-- The first index from `i` on, and below `n`, at which an account does not hold (by version name or overlay content witness). -/
def differOv (name now ovEq : @& ByteArray) (n i : UInt64) : UInt64 :=
  if h : i < n then if acctOk name now ovEq i then differOv name now ovEq n (i + 1) else i else none_
termination_by n.toNat - i.toNat
decreasing_by
  have h1 := UInt64.lt_iff_toNat_lt.mp h
  have h2 := n.toNat_lt
  have : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)
  omega

/-- **Which of `n` accounts has not the name that the run saw.** Account 0, the fee payer, is named only if it is the only one. All ones: every account has its name. -/
def changed (name now : @& ByteArray) (n : UInt64) : UInt64 :=
  let i := differ name now n 1
  if i != none_ then i else if n != 0 && word name 0 != word now 0 then 0 else none_

/-- **Which of `n` accounts (some possibly overlay-fed) does not hold.** Account 0, the fee payer, is named only if it is the only one. All ones: every account holds. -/
def changedOv (name now ovEq : @& ByteArray) (n : UInt64) : UInt64 :=
  let i := differOv name now ovEq n 1
  if i != none_ then i else if n != 0 && !acctOk name now ovEq 0 then 0 else none_

/-- The least of the room after the question whether there is at least `x`, when there was `now`, `start` at the start of the run. -/
@[export trjitt_early_least]
def least (lo start now x : UInt64) : UInt64 :=
  if now < x then lo
  else if start ≤ now - x then lo
  else if lo < start - (now - x) then start - (now - x) else lo

/-- The most of the room after the same question. -/
@[export trjitt_early_most]
def most (hi start now x : UInt64) : UInt64 :=
  if x ≤ now then hi
  else if none_ - start ≤ x - now - 1 then hi
  else if start + (x - now - 1) < hi then start + (x - now - 1) else hi

/-- **Whether the result holds for an account whose name is another.** `same`: all of the account but the balance is as the run saw it. -/
@[export trjitt_early_payer]
def payer (same : Bool) (lo hi balance : UInt64) : Bool := same && lo ≤ balance && balance ≤ hi

/-- **The balance to store**: that of now, with as much more or less as the run left. -/
@[export trjitt_early_balance]
def balance (start left now : UInt64) : UInt64 := now + (left - start)

end Trjitt.Decompile.EarlyKernel
