-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64CodeBuf
import Trjitt.Backend.X64Packed
import Trjitt.Backend.X64Word
import Trjitt.ByteBounds
import Trjitt.FastByteSlab
import Trjitt.NativeExec

/-!
# Refinement of the byte operations in ffi/trjitt_ffi.c

A value model of the 64-bit Lean ABI. `Slab` describes a live scalar array
with a representable size and a contiguous payload. `Result` records the
ownership path and the view through the old pointer. The model trusts the
runtime's allocation, copy, push and reference counting contracts. As in
the C code, results of allocating operations describe normal returns.
`zero` also distinguishes rejection of an unrepresentable request.

The theorems compare this model to the kernel bodies. They do not check
the translation of C source to machine instructions.
-/

namespace Trjitt.FfiSlabModelSound
open FastByteSlab Tactics.FrameSpec Backend.X64CodeBuf SvmSyscalls

abbrev tagLimit : Nat := 2^63
abbrev sizeMax : Nat := 2^64 - 1

/-- `p` is the high part of an arbitrary aligned heap address. No
    conclusion about the represented natural follows from its address. -/
def natWord (p n : Nat) : Nat :=
  if n < tagLimit then 2 * n + 1 else 2 * (p % tagLimit)

def scalar (w : Nat) : Option Nat :=
  if w % 2 = 1 then some (w / 2) else none

theorem natWord_fits (p n : Nat) : natWord p n ≤ sizeMax := by
  have bound : 2 * tagLimit - 1 = sizeMax := by decide
  have hp := Nat.mod_lt p (show 0 < tagLimit by decide)
  unfold natWord
  split <;> omega

theorem scalar_word (p n : Nat) :
    scalar (natWord p n) = if n < tagLimit then some n else none := by
  unfold scalar natWord
  split <;> simp [show ∀ i : Nat, (2 * i + 1) / 2 = i by intro i; omega] <;> omega

/-- The base points at the first byte of the payload. `rc = 1` is the
    exclusive single-threaded case. Persistent and MT counts also take
    the nonlinear branch. -/
structure Slab where
  bytes : ByteArray
  base : Nat
  cap : Nat
  rc : Int
  fits : bytes.size ≤ cap
  small : bytes.size < tagLimit
  extent : base + cap ≤ sizeMax

/-- Test the tag before unboxing and the offset before subtraction.
    Return the address of the first byte only on success. -/
def address (s : Slab) (p off width : Nat) : Option Nat := do
  let i ← scalar (natWord p off)
  if i > s.bytes.size then none
  else if s.bytes.size - i < width then none
  else some (s.base + i)

theorem address_eq (s : Slab) (p off width : Nat) :
    address s p off width =
      if off + width ≤ s.bytes.size then some (s.base + off) else none := by
  have := s.small
  unfold address
  rw [scalar_word]
  split <;> simp only [bind, Option.bind] <;>
    (repeat' split) <;> first | rfl | omega

theorem address_safe (s : Slab) (p off width ptr : Nat)
    (h : address s p off width = some ptr) :
    ptr = s.base + off ∧ ptr + width ≤ s.base + s.bytes.size ∧ ptr + width ≤ sizeMax := by
  rw [address_eq] at h
  split at h
  · have := Option.some.inj h
    have := s.fits
    have := s.extent
    omega
  · contradiction

inductive Path where
  | unchanged | inPlace | copy | pushFallback
  deriving DecidableEq

/-- The original array is observable through a shared reference.
    Only an in-place store changes bytes at the original address. -/
structure Result (s : Slab) where
  bytes : ByteArray
  path : Path
  owned : path = .inPlace → s.rc = 1

/-- An exclusive slab that grows can be freed during a push. Its old
    pointer cannot be used afterwards. A retained alias remains live. -/
def Result.atOldPointer {s : Slab} (r : Result s) : Option ByteArray :=
  if r.path = .inPlace then some r.bytes
  else if r.path = .pushFallback ∧ s.rc = 1 then none
  else some s.bytes

theorem shared_preserved (s : Slab) (r : Result s) (h : s.rc ≠ 1) :
    r.atOldPointer = some s.bytes := by
  have distinct : r.path ≠ .inPlace := fun e => h (r.owned e)
  simp [Result.atOldPointer, h, distinct]

def unchanged (s : Slab) : Result s := ⟨s.bytes, .unchanged, by simp⟩

/-- `lean_sarray_ensure_exclusive` or the explicit allocate and copy
    in fill. The caller consumes one owned reference in either case. -/
def modify (s : Slab) (f : ByteArray → ByteArray) : Result s :=
  if h : s.rc = 1 then ⟨f s.bytes, .inPlace, fun _ => h⟩
  else ⟨f ⟨s.bytes.data.toList.toArray⟩, .copy, by simp⟩

theorem modify_bytes (s : Slab) (f : ByteArray → ByteArray) :
    (modify s f).bytes = f s.bytes := by
  unfold modify
  split <;> simp

theorem modify_path (s : Slab) (f : ByteArray → ByteArray) :
    (modify s f).path = if s.rc = 1 then Path.inPlace else Path.copy := by
  unfold modify
  split <;> rfl

/-- A native word is represented by bytes from least to most significant.
    Big-endian native memory reverses them. A bswap reverses them again.
    Both load-then-swap and swap-then-store have this action. -/
def native (big : Bool) (bs : List UInt8) := if big then bs.reverse else bs
def transfer (big : Bool) (bs : List UInt8) :=
  let word := native big bs
  if big then word.reverse else word

theorem transfer_eq (big : Bool) (bs : List UInt8) : transfer big bs = bs := by
  cases big <;> simp [transfer, native]

def loadBytes (b : ByteArray) (off : Nat) : Nat → List UInt8
  | 0 => []
  | n+1 => loadBytes b off n ++ [b.get! (off + n)]

def load (s : Slab) (big : Bool) (p off width : Nat) : List UInt8 :=
  match address s p off width with
  | none => List.replicate width 0
  | some ptr => transfer big (loadBytes s.bytes (ptr - s.base) width)

theorem load_eq (s : Slab) (big : Bool) (p off width : Nat) :
    load s big p off width = if off + width ≤ s.bytes.size
      then loadBytes s.bytes off width else List.replicate width 0 := by
  unfold load
  rw [address_eq]
  by_cases h : off + width ≤ s.bytes.size <;> simp [h, transfer_eq]

def decode16 (a b : UInt8) : UInt16 :=
  a.toUInt16 ||| (b.toUInt16 <<< 8)

def decode32 (a b c d : UInt8) : UInt32 :=
  a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)

def read16 (s : Slab) (big : Bool) (p off : Nat) : UInt16 :=
  match load s big p off 2 with
  | [a,b] => decode16 a b
  | _ => 0

def read32 (s : Slab) (big : Bool) (p off : Nat) : UInt32 :=
  match load s big p off 4 with
  | [a,b,c,d] => decode32 a b c d
  | _ => 0

def read64 (s : Slab) (big : Bool) (p off : Nat) : UInt64 :=
  match load s big p off 8 with
  | [a,b,c,d,e,f,g,h] =>
    (decode32 a b c d).toUInt64 ||| ((decode32 e f g h).toUInt64 <<< 32)
  | _ => 0

theorem read16_eq (s : Slab) (big : Bool) (p off : Nat) :
    read16 s big p off = baReadU16LE s.bytes off := by
  unfold read16 baReadU16LE
  rw [load_eq]
  by_cases h : off + 2 ≤ s.bytes.size <;> simp only [h, ↓reduceIte] <;> rfl

theorem read32_eq (s : Slab) (big : Bool) (p off : Nat) :
    read32 s big p off = baReadU32LE s.bytes off := by
  unfold read32 baReadU32LE
  rw [load_eq]
  by_cases h : off + 4 ≤ s.bytes.size <;> simp only [h, ↓reduceIte] <;> rfl

theorem read64_eq (s : Slab) (big : Bool) (p off : Nat) :
    read64 s big p off = baReadU64LE s.bytes off := by
  unfold read64 baReadU64LE
  rw [load_eq]
  by_cases h : off + 8 ≤ s.bytes.size <;> simp only [h, ↓reduceIte]
  · simp only [baReadU32LE, ite_eq_left (show off + 4 ≤ s.bytes.size by omega),
      ite_eq_left (show off + 4 + 4 ≤ s.bytes.size by omega)]
    rfl
  · rfl

def bytes16 (v : UInt16) : List UInt8 := [v.toUInt8, (v >>> 8).toUInt8]

def bytes32 (v : UInt32) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

def bytes64 (v : UInt64) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8,
   (v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8]

def storeBytes (b : ByteArray) (off : Nat) : List UInt8 → ByteArray
  | [] => b
  | x :: xs => storeBytes (b.set! off x) (off + 1) xs

def store (s : Slab) (big : Bool) (p off : Nat) (bs : List UInt8) : Result s :=
  match address s p off bs.length with
  | none => unchanged s
  | some ptr => modify s fun b => storeBytes b (ptr - s.base) (transfer big bs)

theorem store_path (s : Slab) (big : Bool) (p off : Nat) (bs : List UInt8) :
    (store s big p off bs).path =
      if off + bs.length ≤ s.bytes.size then
        if s.rc = 1 then Path.inPlace else Path.copy
      else Path.unchanged := by
  unfold store
  rw [address_eq]
  by_cases h : off + bs.length ≤ s.bytes.size <;> simp [h, modify_path, unchanged]

theorem store_eq (s : Slab) (big : Bool) (p off : Nat) (bs : List UInt8) :
    (store s big p off bs).bytes =
      if off + bs.length ≤ s.bytes.size then storeBytes s.bytes off bs else s.bytes := by
  unfold store
  rw [address_eq]
  by_cases h : off + bs.length ≤ s.bytes.size <;>
    simp [h, transfer_eq, modify_bytes, unchanged]

def write16 (s : Slab) (big : Bool) (p off : Nat) (v : UInt16) := store s big p off (bytes16 v)
def write32 (s : Slab) (big : Bool) (p off : Nat) (v : UInt32) := store s big p off (bytes32 v)
def write64 (s : Slab) (big : Bool) (p off : Nat) (v : UInt64) := store s big p off (bytes64 v)

theorem write16_eq (s : Slab) (big : Bool) (p off : Nat) (v : UInt16) :
    (write16 s big p off v).bytes = baWriteU16LE s.bytes off v := by
  unfold write16 baWriteU16LE
  rw [store_eq]
  simp only [UInt16.toUInt8_and, show (255 : UInt16).toUInt8 = -1 by rfl, UInt8.and_neg_one]
  rfl

theorem write32_eq (s : Slab) (big : Bool) (p off : Nat) (v : UInt32) :
    (write32 s big p off v).bytes = baWriteU32LE s.bytes off v := by
  unfold write32 baWriteU32LE
  rw [store_eq]
  simp only [UInt32.toUInt8_and, show (255 : UInt32).toUInt8 = -1 by rfl, UInt8.and_neg_one]
  rfl

theorem write64_eq (s : Slab) (big : Bool) (p off : Nat) (v : UInt64) :
    (write64 s big p off v).bytes = baWriteU64LE s.bytes off v := by
  unfold write64 baWriteU64LE
  rw [store_eq]
  simp only [UInt64.toUInt8_and, show (255 : UInt64).toUInt8 = -1 by rfl, UInt8.and_neg_one]
  rfl

/-! The words of `Trjitt.ByteBounds`: the offset is a machine word and nothing is tested, so the address is right only by the proof (`bounded_safe`). -/

theorem bounded_safe (s : Slab) (off : USize) (width : Nat) (h : off.toNat + width ≤ s.bytes.size) :
    s.base + off.toNat + width ≤ s.base + s.bytes.size ∧ s.base + off.toNat + width ≤ sizeMax := by
  have := s.fits
  have := s.extent
  omega

def get32 (s : Slab) (big : Bool) (off : USize) : UInt32 :=
  match transfer big (loadBytes s.bytes off.toNat 4) with
  | [a,b,c,d] => decode32 a b c d
  | _ => 0

def get64 (s : Slab) (big : Bool) (off : USize) : UInt64 :=
  match transfer big (loadBytes s.bytes off.toNat 8) with
  | [a,b,c,d,e,f,g,h] =>
    (decode32 a b c d).toUInt64 ||| ((decode32 e f g h).toUInt64 <<< 32)
  | _ => 0

def set32 (s : Slab) (big : Bool) (off : USize) (v : UInt32) : Result s :=
  modify s fun b => storeBytes b off.toNat (transfer big (bytes32 v))
def set64 (s : Slab) (big : Bool) (off : USize) (v : UInt64) : Result s :=
  modify s fun b => storeBytes b off.toNat (transfer big (bytes64 v))

theorem get32_eq (s : Slab) (big : Bool) (off : USize) (h : off.toNat + 4 ≤ s.bytes.size) :
    get32 s big off = baGetU32LE s.bytes off h := by
  rw [baGetU32LE_eq, ← read32_eq s big 0]
  unfold get32 read32
  rw [load_eq, ite_eq_left h, transfer_eq]

theorem get64_eq (s : Slab) (big : Bool) (off : USize) (h : off.toNat + 8 ≤ s.bytes.size) :
    get64 s big off = baGetU64LE s.bytes off h := by
  rw [baGetU64LE_eq, ← read64_eq s big 0]
  unfold get64 read64
  rw [load_eq, ite_eq_left h, transfer_eq]

theorem set32_eq (s : Slab) (big : Bool) (off : USize) (v : UInt32) (h : off.toNat + 4 ≤ s.bytes.size) :
    (set32 s big off v).bytes = baSetU32LE s.bytes off v h := by
  rw [baSetU32LE_eq, ← write32_eq s big 0]
  unfold set32 write32
  rw [store_eq, ite_eq_left (show off.toNat + (bytes32 v).length ≤ s.bytes.size from h), modify_bytes, transfer_eq]

theorem set64_eq (s : Slab) (big : Bool) (off : USize) (v : UInt64) (h : off.toNat + 8 ≤ s.bytes.size) :
    (set64 s big off v).bytes = baSetU64LE s.bytes off v h := by
  rw [baSetU64LE_eq, ← write64_eq s big 0]
  unfold set64 write64
  rw [store_eq, ite_eq_left (show off.toNat + (bytes64 v).length ≤ s.bytes.size from h), modify_bytes, transfer_eq]

/-- A write changes the array in place exactly when nobody else holds it. -/
theorem set_path (s : Slab) (big : Bool) (off : USize) (v : UInt32) (w : UInt64) :
    (set32 s big off v).path = (if s.rc = 1 then Path.inPlace else Path.copy) ∧
      (set64 s big off w).path = (if s.rc = 1 then Path.inPlace else Path.copy) :=
  ⟨modify_path .., modify_path ..⟩

/-- Bulk append writes into the reserved suffix. The fallback calls
    `lean_byte_array_push` in sequence, allowing the runtime to grow. -/
def bulk (b : ByteArray) (bs : List UInt8) : ByteArray :=
  ⟨(b.data.toList ++ bs).toArray⟩

def pushes (b : ByteArray) (bs : List UInt8) := bs.foldl ByteArray.push b

theorem bulk_eq (b : ByteArray) (bs : List UInt8) : bulk b bs = pushes b bs := by
  induction bs generalizing b with
  | nil => simp [bulk, pushes]
  | cons x xs ih =>
    change bulk b (x :: xs) = pushes (b.push x) xs
    rw [← ih]
    simp [bulk, ByteArray.push]

/-- For a fixup the fast path copies two native words and a tag.
    The fallback instead shifts the unswapped words one byte at a time. -/
def append (s : Slab) (fast slow : List UInt8) : Result s :=
  if h : s.rc = 1 ∧ fast.length ≤ s.cap - s.bytes.size then
    ⟨bulk s.bytes fast, .inPlace, fun _ => h.1⟩
  else ⟨pushes s.bytes slow, .pushFallback, by simp⟩

theorem append_path (s : Slab) (fast slow : List UInt8) :
    (append s fast slow).path =
      if s.rc = 1 ∧ s.bytes.size + fast.length ≤ s.cap then Path.inPlace else Path.pushFallback := by
  have := s.fits
  unfold append
  split <;> split <;> first | rfl | omega

theorem append_safe (s : Slab) (fast slow : List UInt8)
    (h : (append s fast slow).path = .inPlace) :
    s.bytes.size + fast.length ≤ s.cap ∧ s.base + s.bytes.size + fast.length ≤ sizeMax := by
  unfold append at h
  split at h
  · have := s.fits
    have := s.extent
    omega
  · contradiction

theorem append_eq (s : Slab) (bs : List UInt8) :
    (append s bs bs).bytes = pushes s.bytes bs := by
  unfold append
  split <;> simp [bulk_eq]

def pushPair (s : Slab) (a b : UInt8) := append s [a,b] [a,b]
def pushTriple (s : Slab) (a b c : UInt8) := append s [a,b,c] [a,b,c]

def push32 (s : Slab) (big : Bool) (v : UInt32) :=
  let bs := transfer big (bytes32 v)
  append s bs bs

def push64 (s : Slab) (big : Bool) (v : UInt64) :=
  let bs := transfer big (bytes64 v)
  append s bs bs

def pushFixup (s : Slab) (big : Bool) (pos tgt : UInt32) (kind : UInt8) :=
  append s (transfer big (bytes32 pos) ++ transfer big (bytes32 tgt) ++ [kind])
    (bytes32 pos ++ bytes32 tgt ++ [kind])

theorem pushPair_eq (s : Slab) (a b : UInt8) :
    (pushPair s a b).bytes = CodeBuf.pushPair s.bytes a b := by
  rw [pushPair, append_eq]
  rfl

theorem pushTriple_eq (s : Slab) (a b c : UInt8) :
    (pushTriple s a b c).bytes = CodeBuf.pushTriple s.bytes a b c := by
  rw [pushTriple, append_eq]
  rfl

theorem push32_eq (s : Slab) (big : Bool) (v : UInt32) :
    (push32 s big v).bytes = CodeBuf.pushWord s.bytes v := by
  simp only [push32, transfer_eq, append_eq]
  rfl

theorem push64_eq (s : Slab) (big : Bool) (v : UInt64) :
    (push64 s big v).bytes = pushLe64Fast s.bytes v := by
  simp only [push64, transfer_eq, append_eq]
  rfl

theorem pushFixup_eq (s : Slab) (big : Bool) (pos tgt : UInt32) (kind : UInt8) :
    (pushFixup s big pos tgt kind).bytes = CodeBuf.appendFixup s.bytes pos tgt kind := by
  simp only [pushFixup, transfer_eq, append_eq]
  rfl

/-- The low `k` bytes of a word, taken off one at a time as the fallback of `trjitt_ba_push_packed` does. -/
def lowBytes : Nat → UInt64 → List UInt8
  | 0, _ => []
  | k + 1, w => w.toUInt8 :: lowBytes k (w >>> 8)

/-- The fast path stores all eight bytes of the word, for which it asks room, and lets only `n` of them count. -/
def pushPacked (s : Slab) (big : Bool) (w : UInt64) (n : UInt8) : Result s :=
  if h : n.toNat ≤ 8 ∧ s.rc = 1 ∧ 8 ≤ s.cap - s.bytes.size then
    ⟨bulk s.bytes ((transfer big (bytes64 w)).take n.toNat), .inPlace, fun _ => h.2.1⟩
  else ⟨pushes s.bytes (lowBytes n.toNat w), .pushFallback, by simp⟩

/-- All eight bytes that the fast path stores are inside the array's block. -/
theorem pushPacked_safe (s : Slab) (big : Bool) (w : UInt64) (n : UInt8) (h : (pushPacked s big w n).path = .inPlace) :
    s.bytes.size + 8 ≤ s.cap ∧ s.base + s.bytes.size + 8 ≤ sizeMax := by
  unfold pushPacked at h
  split at h
  · have := s.fits
    have := s.extent
    omega
  · contradiction

theorem lowBytes_take (w : UInt64) : ∀ k, k ≤ 8 → (bytes64 w).take k = lowBytes k w := by
  have shift (a b : Nat) (ha : a < 64) (hb : b < 64) (hab : a + b < 64) :
      (w >>> a.toUInt64) >>> b.toUInt64 = w >>> (a + b).toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_shiftRight, Nat.toUInt64, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a + b < 2 ^ 64),
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab, Nat.shiftRight_add]
  have s2 : w >>> 8 >>> 8 = w >>> 16 := shift 8 8 (by decide) (by decide) (by decide)
  have s3 : w >>> 16 >>> 8 = w >>> 24 := shift 16 8 (by decide) (by decide) (by decide)
  have s4 : w >>> 24 >>> 8 = w >>> 32 := shift 24 8 (by decide) (by decide) (by decide)
  have s5 : w >>> 32 >>> 8 = w >>> 40 := shift 32 8 (by decide) (by decide) (by decide)
  have s6 : w >>> 40 >>> 8 = w >>> 48 := shift 40 8 (by decide) (by decide) (by decide)
  have s7 : w >>> 48 >>> 8 = w >>> 56 := shift 48 8 (by decide) (by decide) (by decide)
  intro k hk
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  all_goals simp [bytes64, lowBytes, s2, s3, s4, s5, s6, s7]

theorem pushes_lowBytes (k : Nat) (w : UInt64) (b : ByteArray) : pushes b (lowBytes k w) = packedLoop k w b := by
  induction k generalizing w b with
  | zero => rfl
  | succ k ih => exact ih (w >>> 8) (b.push w.toUInt8)

theorem pushPacked_eq (s : Slab) (big : Bool) (w : UInt64) (n : UInt8) :
    (pushPacked s big w n).bytes = Backend.X64CodeBuf.pushPacked s.bytes w n := by
  unfold pushPacked Backend.X64CodeBuf.pushPacked
  split
  · rename_i h
    rw [transfer_eq, lowBytes_take w _ h.1, bulk_eq, pushes_lowBytes]
  · exact pushes_lowBytes _ _ _

theorem pushHere_eq (s : Slab) (big : Bool) (w : UInt64) (n : UInt8) :
    (pushPacked s big w n).bytes = Backend.X64Word.pushHere s.bytes w n :=
  pushPacked_eq s big w n

/-- A boxed length is saturated before clipping. A boxed offset is
    always outside the slab, regardless of the address of the mpz. -/
def fillCount (s : Slab) (p q off len : Nat) : Nat :=
  match scalar (natWord p off) with
  | none => 0
  | some i =>
    let n := (scalar (natWord q len)).getD sizeMax
    if n = 0 ∨ i ≥ s.bytes.size then 0 else min n (s.bytes.size - i)

theorem fillCount_eq (s : Slab) (p q off len : Nat) :
    fillCount s p q off len = min len (s.bytes.size - off) := by
  have := s.small
  have : tagLimit ≤ sizeMax := by decide
  unfold fillCount
  rw [scalar_word, scalar_word]
  by_cases ho : off < tagLimit <;> by_cases hl : len < tagLimit <;>
    simp only [ho, hl, ↓reduceIte, Option.getD] <;> (repeat' split) <;> omega

theorem fill_safe (s : Slab) (p q off len : Nat)
    (h : 0 < fillCount s p q off len) :
    s.base + off + fillCount s p q off len ≤ s.base + s.bytes.size ∧
    s.base + off + fillCount s p q off len ≤ sizeMax := by
  rw [fillCount_eq] at *
  have := s.fits
  have := s.extent
  omega

/-- Effect of a memset, visiting the last byte first. -/
def memset (off : Nat) (v : UInt8) : Nat → ByteArray → ByteArray
  | 0, b => b
  | n+1, b => memset off v n (b.set! (off + n) v)

def fill (s : Slab) (p q off len : Nat) (v : UInt8) : Result s :=
  let count := fillCount s p q off len
  if count = 0 then unchanged s else modify s (memset off v count)

theorem fill_path (s : Slab) (p q off len : Nat) (v : UInt8) :
    (fill s p q off len v).path =
      if len = 0 ∨ off ≥ s.bytes.size then Path.unchanged
      else if s.rc = 1 then Path.inPlace else Path.copy := by
  unfold fill
  simp only [fillCount_eq]
  split
  · rw [ite_eq_left (by omega)]
    rfl
  · rw [ite_eq_right (by omega), modify_path]

theorem memset_eq (off : Nat) (v : UInt8) (n : Nat) (b : ByteArray) :
    memset off v n b = fillBytesSpec.go off v n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact ih _

/-- OOB `set!` is the identity in the kernel. Discard the entire
    out-of-range suffix before running a reference on a large length. -/
theorem clamp_fill (b : ByteArray) (off len : Nat) (v : UInt8) :
    fillBytesSpec.go off v (min len (b.size - off)) b = fillBytesSpec.go off v len b := by
  induction len with
  | zero => rfl
  | succ n ih =>
    by_cases h : n + 1 ≤ b.size - off
    · rw [Nat.min_eq_left h]
    · have hs : b.set! (off + n) v = b :=
        ByteArray.ext (Array.setIfInBounds_eq_of_size_le (by show b.size ≤ _; omega))
      rw [show min (n+1) (b.size - off) = min n (b.size - off) by omega, ih]
      change _ = fillBytesSpec.go off v n (b.set! (off + n) v)
      rw [hs]

theorem fill_eq (s : Slab) (p q off len : Nat) (v : UInt8) :
    (fill s p q off len v).bytes = fillBytes s.bytes off len v := by
  change _ = fillBytesSpec.go off v len s.bytes
  rw [← clamp_fill, ← memset_eq, ← fillCount_eq s p q]
  unfold fill
  dsimp only
  split
  · rename_i h
    rw [h]
    rfl
  · exact modify_bytes _ _

/-- Content of a zero-initialized allocation, independent of the
    representability of the request or the allocator's resource limit. -/
def zeroPayload (n : Nat) : ByteArray := ⟨(List.replicate n 0).toArray⟩

theorem pushZero_eq (n : Nat) (b : ByteArray) :
    ElfReloc.pushZeroBytes n b = bulk b (List.replicate n 0) := by
  induction n generalizing b with
  | zero => simp [ElfReloc.pushZeroBytes, bulk]
  | succ n ih => simp [ElfReloc.pushZeroBytes, ih, List.replicate_succ, bulk, ByteArray.push]

theorem zeroPayload_eq (n : Nat) : zeroPayload n = ElfReloc.zeroByteArray n := by
  rw [ElfReloc.zeroByteArray, pushZero_eq]
  rfl

/-- `none` models the mandatory panic on a boxed Nat, or resource
    exhaustion. A 64-bit scalar array has a 24-byte header. -/
def zero (p n : Nat) (available : Bool) : Option ByteArray := do
  let k ← scalar (natWord p n)
  if k + 24 ≤ sizeMax ∧ available then some (zeroPayload k) else none

theorem zero_eq (p n : Nat) (available : Bool) :
    zero p n available =
      if n < tagLimit ∧ available then some (ElfReloc.zeroByteArray n) else none := by
  unfold zero
  rw [scalar_word]
  by_cases h : n < tagLimit
  · have : tagLimit + 24 ≤ sizeMax := by decide
    have hn : n + 24 ≤ sizeMax := by omega
    simp only [h, hn, ↓reduceIte, bind, Option.bind, true_and, zeroPayload_eq]
  · simp [h]

set_option maxRecDepth 4096 in
/-- The private NativeExec binding has one call site, of size 112. -/
theorem nativeZero_eq : zeroPayload NativeExec.RawExecBuf.byteSize =
    NativeExec.RawExecBuf.create := by
  rw [zeroPayload_eq]
  rfl

#trjitt_verify_axioms natWord_fits
#trjitt_verify_axioms store_path
#trjitt_verify_axioms append_path
#trjitt_verify_axioms fill_path
#trjitt_verify_axioms scalar_word
#trjitt_verify_axioms address_eq
#trjitt_verify_axioms address_safe
#trjitt_verify_axioms shared_preserved
#trjitt_verify_axioms transfer_eq
#trjitt_verify_axioms read16_eq
#trjitt_verify_axioms read32_eq
#trjitt_verify_axioms read64_eq
#trjitt_verify_axioms write16_eq
#trjitt_verify_axioms write32_eq
#trjitt_verify_axioms write64_eq
#trjitt_verify_axioms bounded_safe
#trjitt_verify_axioms get32_eq
#trjitt_verify_axioms get64_eq
#trjitt_verify_axioms set32_eq
#trjitt_verify_axioms set64_eq
#trjitt_verify_axioms set_path
#trjitt_verify_axioms append_safe
#trjitt_verify_axioms pushPair_eq
#trjitt_verify_axioms pushTriple_eq
#trjitt_verify_axioms push32_eq
#trjitt_verify_axioms push64_eq
#trjitt_verify_axioms pushFixup_eq
#trjitt_verify_axioms pushPacked_safe
#trjitt_verify_axioms pushPacked_eq
#trjitt_verify_axioms pushHere_eq
#trjitt_verify_axioms fill_safe
#trjitt_verify_axioms fill_eq
#trjitt_verify_axioms zeroPayload_eq
#trjitt_verify_axioms zero_eq
#trjitt_verify_axioms nativeZero_eq

end Trjitt.FfiSlabModelSound
