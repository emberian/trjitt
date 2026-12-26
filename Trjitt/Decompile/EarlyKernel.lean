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

/-- Word `i` of a table. Missing bytes of a partial word individually contribute zero. -/
def word (b : @& ByteArray) (i : UInt64) : UInt64 := Sbpf.readU64LE b (8 * i.toNat)

/-- Keep the offset in Nat. On a short tail, preserve the low bytes that
    the full-width slab reader would discard. -/
@[inline] def wordFast (b : @& ByteArray) (i : UInt64) : UInt64 :=
  let off := 8 * i.toNat
  if off + 8 ≤ b.size then FastByteSlab.baReadU64LE b off else Sbpf.readU64LE b off

@[csimp] theorem word_eq_fast : @word = @wordFast := by
  funext b i
  unfold word wordFast
  dsimp only
  split
  · rename_i h
    simp only [FastByteSlab.baReadU64LE, FastByteSlab.baReadU32LE, h,
      show 8 * i.toNat + 4 ≤ b.size by omega, ↓reduceIte]
    rfl
  · rfl

#trjitt_verify_axioms word_eq_fast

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

/-! ## Multi-tier per-account validation and selective chunk commit -/

/-- Tier 0 (`O(1)`): exact committed version match, or uncommitted overlay content witness (`seenVer == overlay_`). -/
@[export trjitt_early_ver_ok]
def verOk (seenVer ver : UInt64) (ovEq : Bool) : Bool :=
  if seenVer == overlay_ then ovEq else seenVer == ver

/-- Tier 2: generalized `[lo, hi]` balance or accumulator room check (`lamports` or SPL Token `u64 amount` at offset 64). -/
@[export trjitt_early_room_ok]
def roomOk (lo hi cur : UInt64) : Bool :=
  lo ≤ cur && cur ≤ hi

/-- Close a balance room's lower bound against `u64` underflow for net debit `seen -> post`. -/
@[export trjitt_early_least_end]
def leastEnd (lo seen post : UInt64) : UInt64 :=
  least lo seen post 0

/-- Close a balance room's upper bound against `u64` overflow for net credit `seen -> post`. -/
@[export trjitt_early_most_end]
def mostEnd (hi seen post : UInt64) : UInt64 :=
  if seen < post then most hi seen seen (0 - (post - seen)) else hi

/-- Tier 1 (unread data write-lock severing): header `(owner, exec, data_len)` matches, `account.data` was never read (`!dataReadTouched`), and `curLam` lies in `[lamLo, lamHi]`. -/
@[export trjitt_early_unread_data_ok]
def unreadDataOk (hdrSame dataReadTouched : Bool) (lamLo lamHi curLam : UInt64) : Bool :=
  hdrSame && !dataReadTouched && lamLo ≤ curLam && curLam ≤ lamHi

/-- Clamped chunk index `0..63` of byte offset `off` at power-of-two chunk shift `shift` (`2^(shift & 63)` bytes per chunk; offsets in chunk 63 or above map to bit 63). -/
@[export trjitt_early_chunk_idx]
def chunkIdx (off shift : UInt64) : UInt64 :=
  let q := off >>> (shift &&& 63)
  if q < 63 then q else 63

/-- Single-bit 64-bit chunk mask `1ULL << chunkIdx(off, shift)`. -/
@[export trjitt_early_chunk_bit]
def chunkBit (off shift : UInt64) : UInt64 :=
  (1 : UInt64) <<< (chunkIdx off shift &&& 63)

/-- Record byte offset `off` (at chunk shift `shift`) into a 64-bit chunk mask (`mask | chunkBit(off, shift)`). -/
@[export trjitt_early_chunk_mark]
def chunkMark (mask off shift : UInt64) : UInt64 :=
  mask ||| chunkBit off shift

/-- Tier 3 (64-bit chunk read/dirty mask): header matches, `curLam` lies in `[lamLo, lamHi]`, and no read data chunk was dirtied since `seenVer` (`(readChunks & dirtyChunksSince) == 0`). -/
@[export trjitt_early_chunks_ok]
def chunksOk (hdrSame : Bool) (lamLo lamHi curLam readChunks dirtyChunksSince : UInt64) : Bool :=
  hdrSame && lamLo ≤ curLam && curLam ≤ lamHi && (readChunks &&& dirtyChunksSince) == 0

/-- Whole-chunk selective merge safety: every chunk in `writtenChunks` outside `fullWrittenChunks` is disjoint from `dirtyChunksSince`. -/
@[export trjitt_early_chunk_merge_ok]
def chunkMergeOk (writtenChunks fullWrittenChunks dirtyChunksSince : UInt64) : Bool :=
  ((writtenChunks ^^^ (writtenChunks &&& fullWrittenChunks)) &&& dirtyChunksSince) == 0

/-- Selective 64-bit word choice by `writtenChunks`: `postWord` when `(writtenChunks & chunkMask) != 0`, else `curWord`. -/
@[export trjitt_early_chunk_select]
def chunkSelect (writtenChunks chunkMask postWord curWord : UInt64) : UInt64 :=
  if (writtenChunks &&& chunkMask) != 0 then postWord else curWord

/-! ### Words that only move, at any byte offset

A balance inside the data of an account (the supply of a mint at byte 36, an amount at byte 64, a counter of fees anywhere) has a room as lamports have.
The host compares the rest of the account and leaves the words out that have a room. -/

/-- The bytes of word `i` of a table that lie in the eight bytes at byte offset `off`, which need not be aligned. -/
@[export trjitt_early_window_mask]
def windowMask (off i : UInt64) : UInt64 :=
  let w := off >>> 3
  let s := (off &&& 7) <<< 3
  if i == w then none_ <<< (s &&& 63)
  else if s == 0 then 0
  else if i == w + 1 then none_ >>> ((64 - s) &&& 63)
  else 0

/-- What differs between two words outside of `mask`. -/
def wordRest (a b mask : UInt64) : UInt64 := (a ^^^ b) ^^^ ((a ^^^ b) &&& mask)

/-- The first index from `i` on, and below `n`, at which the tables differ outside of `mask`. -/
def differRest (a b mask : @& ByteArray) (n i : UInt64) : UInt64 :=
  if h : i < n then if wordRest (word a i) (word b i) (word mask i) == 0 then differRest a b mask n (i + 1) else i else none_
termination_by n.toNat - i.toNat
decreasing_by
  have h1 := UInt64.lt_iff_toNat_lt.mp h
  have h2 := n.toNat_lt
  have : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)
  omega

/-- Unified multi-tier per-account validation decision:
    - `1`: Tier 0 (`O(1)` exact version or overlay match),
    - `2`: Tier 1 (unread `account.data` write-lock severing + `[lamLo, lamHi]` balance room),
    - `3`: Tier 3 (`(readChunks & dirtyChunksSince) == 0` 64-bit chunk mask + `[lamLo, lamHi]` balance room),
    - `0`: Stale (re-run required). -/
@[export trjitt_early_account_tier]
def accountTier
    (seenVer ver : UInt64) (ovEq hdrSame dataReadTouched : Bool)
    (lamLo lamHi curLam readChunks dirtyChunksSince : UInt64) : UInt8 :=
  if verOk seenVer ver ovEq then 1
  else if unreadDataOk hdrSame dataReadTouched lamLo lamHi curLam then 2
  else if chunksOk hdrSame lamLo lamHi curLam readChunks dirtyChunksSince then 3
  else 0

/-! ## Guards that held at a stamped version -/

/-- Whether the guards of schema `wantSchema` still hold for an account on which they held at version `stampedVer`: they are the guards
that were stamped, the account is a committed one, and either its version is that one, or its owner, flags and length are
(`sameOwnerLen`) and no chunk that the guards read (`guardChunks`) was written since. Schema 0 stands for no guards. -/
@[export trjitt_early_guard_memo_ok]
def guardMemoOk (stampedSchema wantSchema stampedVer curVer guardChunks dirtyChunksSince : UInt64) (sameOwnerLen : Bool) : Bool :=
  wantSchema != 0 && stampedSchema == wantSchema && curVer != overlay_ &&
    (stampedVer == curVer || sameOwnerLen && (guardChunks &&& dirtyChunksSince) == 0)

end Trjitt.Decompile.EarlyKernel
