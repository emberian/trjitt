-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64Packed
import Trjitt.FastByteSlab
import Trjitt.SvmSyscalls

/-!
Fourteen Lean functions on byte arrays are replaced by C when the compiler is built (`@[extern]`, `ffi/trjitt_ffi.c`). The
kernel sees the Lean bodies, and the theorems are about those. Here each body stands again under a name that is not replaced,
Lean checks that it is the body (`rfl`), and both run on all small arrays and offsets, on offsets of 2^63 and more, on arrays that
somebody else still holds, and on arrays that have to grow.

    tests/run_lean.sh tests/ByteFfi.lean
-/

open Trjitt Trjitt.ElfReloc Trjitt.FastByteSlab Trjitt.Tactics.FrameSpec Trjitt.Backend.X64CodeBuf

namespace Body

def get16 (b : ByteArray) (off : Nat) : UInt16 := if off + 2 ≤ b.size then (b.get! off).toUInt16 ||| ((b.get! (off + 1)).toUInt16 <<< 8) else 0
def get32 (b : ByteArray) (off : Nat) : UInt32 :=
  if off + 4 ≤ b.size then (b.get! off).toUInt32 ||| ((b.get! (off + 1)).toUInt32 <<< 8) ||| ((b.get! (off + 2)).toUInt32 <<< 16) ||| ((b.get! (off + 3)).toUInt32 <<< 24) else 0
def get64 (b : ByteArray) (off : Nat) : UInt64 := if off + 8 ≤ b.size then (get32 b off).toUInt64 ||| ((get32 b (off + 4)).toUInt64 <<< 32) else 0
def set16 (b : ByteArray) (off : Nat) (v : UInt16) : ByteArray := if off + 2 ≤ b.size then (b.set! off (v &&& 0xFF).toUInt8).set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8 else b
def set32 (b : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  if off + 4 ≤ b.size then (((b.set! off (v &&& 0xFF).toUInt8).set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8).set! (off + 2) ((v >>> 16) &&& 0xFF).toUInt8).set! (off + 3) ((v >>> 24) &&& 0xFF).toUInt8 else b
def set64 (b : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  if off + 8 ≤ b.size then
    (((((((b.set! off (v &&& 0xFF).toUInt8).set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8).set! (off + 2) ((v >>> 16) &&& 0xFF).toUInt8).set! (off + 3)
      ((v >>> 24) &&& 0xFF).toUInt8).set! (off + 4) ((v >>> 32) &&& 0xFF).toUInt8).set! (off + 5) ((v >>> 40) &&& 0xFF).toUInt8).set! (off + 6)
      ((v >>> 48) &&& 0xFF).toUInt8).set! (off + 7) ((v >>> 56) &&& 0xFF).toUInt8
  else b
def pair (b : ByteArray) (x y : UInt8) : ByteArray := (b.push x).push y
def triple (b : ByteArray) (x y z : UInt8) : ByteArray := ((b.push x).push y).push z
def word (b : ByteArray) (v : UInt32) : ByteArray := (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8
def fixup (b : ByteArray) (pos tgt : UInt32) (kind : UInt8) : ByteArray := (word (word b pos) tgt).push kind
def quad (b : ByteArray) (v : UInt64) : ByteArray :=
  (((((((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8).push (v >>> 32).toUInt8).push (v >>> 40).toUInt8).push
    (v >>> 48).toUInt8).push (v >>> 56).toUInt8
def packedGo : Nat → UInt64 → ByteArray → ByteArray
  | 0, _, b => b
  | k + 1, w, b => packedGo k (w >>> 8) (b.push w.toUInt8)
def packed (b : ByteArray) (w : UInt64) (n : UInt8) : ByteArray := packedGo n.toNat w b
def fill (b : ByteArray) (off len : Nat) (v : UInt8) : ByteArray := SvmSyscalls.fillBytesSpec b off len v
def zeros (n : Nat) : ByteArray := pushZeroBytes n (ByteArray.emptyWithCapacity n)

theorem get16_eq : baReadU16LE = get16 := rfl
theorem get32_eq : baReadU32LE = get32 := rfl
theorem get64_eq : baReadU64LE = get64 := rfl
theorem set16_eq : baWriteU16LE = set16 := rfl
theorem set32_eq : baWriteU32LE = set32 := rfl
theorem set64_eq : baWriteU64LE = set64 := rfl
theorem pair_eq : CodeBuf.pushPair = pair := rfl
theorem triple_eq : CodeBuf.pushTriple = triple := rfl
theorem word_eq : CodeBuf.pushWord = word := rfl
theorem fixup_eq : CodeBuf.appendFixup = fixup := rfl
theorem quad_eq : pushLe64Fast = quad := rfl
theorem packed_eq : pushPacked = packed := by
  have go : packedLoop = packedGo := by
    funext k
    induction k with
    | zero => rfl
    | succ k ih => funext w b; exact congrFun (congrFun ih _) _
  funext b w n; exact congrFun (congrFun (congrFun go _) _) _
theorem fill_eq : SvmSyscalls.fillBytes = fill := rfl
theorem zeros_eq : zeroByteArray = zeros := rfl

/-- Bytes past the end change nothing. So the body, which counts down from the length, need not run for a length of 2^64. -/
theorem fill_past (b : ByteArray) (off k d : Nat) (v : UInt8) (h : b.size ≤ off + k) : fill b off (k + d) v = fill b off k v := by
  induction d with
  | zero => rfl
  | succ d ih =>
    refine Eq.trans ?_ ih
    show SvmSyscalls.fillBytesSpec.go off v (k + d) (b.set! (off + (k + d)) v) = _
    rw [show b.set! (off + (k + d)) v = b from ByteArray.ext (Array.setIfInBounds_eq_of_size_le (by show b.size ≤ _; omega))]
    rfl

end Body

/-- `n` bytes that differ from each other, in a new array with room for `room` more. As a pure function its calls would be merged, and an array compared with itself. -/
@[noinline] def bytes (seed n : Nat) (room : Nat := 0) : IO ByteArray := do
  let r ← IO.mkRef (ByteArray.emptyWithCapacity (n + room))
  for i in [0:n] do r.modify (·.push (17 * i + 131 + seed).toUInt8)
  r.swap .empty

def main : IO UInt32 := do
  let bad ← IO.mkRef 0
  let runs ← IO.mkRef 0
  let same (what : String) (a b : ByteArray) : IO Unit := do
    runs.modify (· + 1)
    unless a.data == b.data do
      if (← bad.get) < 20 then IO.println s!"FAIL {what}: C {a.data}, Lean {b.data}"
      bad.modify (· + 1)
  let val (what : String) (a b : UInt64) : IO Unit := do
    runs.modify (· + 1)
    unless a == b do
      if (← bad.get) < 20 then IO.println s!"FAIL {what}: C {a}, Lean {b}"
      bad.modify (· + 1)
  -- A function that changes an array, on one that nobody else holds and on one that is held: the held one must not change.
  let change (what : String) (seed n : Nat) (c lean : ByteArray → ByteArray) : IO Unit := do
    let want := lean (← bytes seed n)
    same what (c (← bytes seed n)) want
    same (what ++ ", with room") (c (← bytes seed n 32)) want
    let held ← bytes seed n 32
    let r := c held
    same (what ++ ", held") r want
    same (what ++ ", the held array") held (← bytes seed n)
  let words : List UInt64 := [0, 1, 0x80, 0xFF00, 0x8000, 0x80000000, 0xFFFFFFFF, 0x0123456789ABCDEF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF]
  for n in [0:19] do
    let b ← bytes 0 n
    for off in List.range 21 ++ [2 ^ 32, 2 ^ 63 - 8, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 8, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 2 ^ 100] do
      val s!"read 16 at {off} of {n}" (baReadU16LE b off).toUInt64 (Body.get16 b off).toUInt64
      val s!"read 32 at {off} of {n}" (baReadU32LE b off).toUInt64 (Body.get32 b off).toUInt64
      val s!"read 64 at {off} of {n}" (baReadU64LE b off) (Body.get64 b off)
      for v in words do
        change s!"write 16 at {off} of {n}: {v}" off n (baWriteU16LE · off v.toUInt16) (Body.set16 · off v.toUInt16)
        change s!"write 32 at {off} of {n}: {v}" off n (baWriteU32LE · off v.toUInt32) (Body.set32 · off v.toUInt32)
        change s!"write 64 at {off} of {n}: {v}" off n (baWriteU64LE · off v) (Body.set64 · off v)
      for len in [0, 1, 2, 7, 8, 9, 18, 19, 20] do
        change s!"fill {len} at {off} of {n}" off n (SvmSyscalls.fillBytes · off len 0xA5) (Body.fill · off len 0xA5)
      for len in [2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 100] do  -- `fill_past`
        change s!"fill {len} at {off} of {n}" off n (SvmSyscalls.fillBytes · off len 0xA5) (Body.fill · off n 0xA5)
    for v in words do
      let x := v.toUInt8
      change s!"push pair behind {n}" 0 n (CodeBuf.pushPair · x 7) (Body.pair · x 7)
      change s!"push triple behind {n}" 0 n (CodeBuf.pushTriple · x 7 9) (Body.triple · x 7 9)
      change s!"push word {v} behind {n}" 0 n (CodeBuf.pushWord · v.toUInt32) (Body.word · v.toUInt32)
      change s!"push fixup {v} behind {n}" 0 n (CodeBuf.appendFixup · v.toUInt32 (v >>> 32).toUInt32 x) (Body.fixup · v.toUInt32 (v >>> 32).toUInt32 x)
      change s!"push quad {v} behind {n}" 0 n (pushLe64Fast · v) (Body.quad · v)
      for k in [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 255] do
        change s!"push {k} of {v} behind {n}" 0 n (pushPacked · v k.toUInt8) (Body.packed · v k.toUInt8)
  for n in [0, 1, 2, 7, 8, 9, 63, 64, 65, 4095, 4096, 4097, 100000] do same s!"zeros {n}" (zeroByteArray n) (Body.zeros n)
  -- Appending long enough to grow the array many times
  let mut c := ByteArray.empty
  let mut l := ByteArray.empty
  for i in [0:3000] do
    let v := (i * 0x9E3779B97F4A7C15).toUInt64
    c := pushLe64Fast (CodeBuf.appendFixup (CodeBuf.pushTriple (CodeBuf.pushWord c v.toUInt32) 1 2 3) v.toUInt32 7 9) v
    l := Body.quad (Body.fixup (Body.triple (Body.word l v.toUInt32) 1 2 3) v.toUInt32 7 9) v
  same "3,000 appends of each kind" c l
  IO.println s!"{← runs.get} comparisons of the C byte functions with their Lean bodies, {← bad.get} differ"
  return if (← bad.get) == 0 then 0 else 1
