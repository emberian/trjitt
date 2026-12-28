-- SPDX-License-Identifier: Apache-2.0
import Trjitt.FastByteSlab
import Trjitt.Decompile.KindCheck

/-!
# Flat tables for the builder of merged graphs

What a state knows is looked up by address, by variable and by pairs of values, some hundred times whenever two ways meet. `Flat` is a table from words to small numbers in one
byte array: open addressing, sixteen bytes a slot, at most half full. It is made for a known number of entries and never grows. Few entries have no table: a look through them all is as fast.
All here is advice.
-/

namespace Trjitt.Decompile.Kind
open Sbpf Trjitt.FastByteSlab

/-- Slots of a key and a number plus one; 0 is a free slot. -/
abbrev Flat := ByteArray

/-- A power of two that is at least twice `n`. -/
def Flat.room (n : Nat) : Nat := if n ≤ 8 then 16 else 2 <<< ((2 * n - 1).log2)

/-- A table for `n` entries. -/
def Flat.new (n : Nat) : Flat := zeroByteArray (16 * Flat.room n)

@[inline] def Flat.mask (t : Flat) : UInt64 := (t.size.toUInt64 >>> 4) - 1
@[inline] def Flat.home (t : Flat) (k : UInt64) : UInt64 := ((k * 0x9e3779b97f4a7c15) >>> 32) &&& t.mask

/-- The offset of the slot that has the key, or of the free one where it would go. -/
def Flat.seek (t : @& Flat) (k mask : UInt64) : Nat → UInt64 → UInt64
  | 0, i => i
  | n + 1, i =>
    if baReadU64LE t ((i <<< 4) + 8).toNat == 0 then i else
    if baReadU64LE t (i <<< 4).toNat == k then i else Flat.seek t k mask n ((i + 1) &&& mask)

/-- The number of a key plus one, or 0. -/
@[inline] def Flat.get (t : @& Flat) (k : UInt64) : UInt64 := baReadU64LE t ((Flat.seek t k t.mask t.size (t.home k) <<< 4) + 8).toNat

/-- `k` gets the number `v`, if it has none. -/
def Flat.add (t : Flat) (k v : UInt64) : Flat :=
  let i := Flat.seek t k t.mask t.size (t.home k)
  if baReadU64LE t ((i <<< 4) + 8).toNat == 0 then baWriteU64LE (baWriteU64LE t (i <<< 4).toNat k) ((i <<< 4) + 8).toNat (v + 1) else t

/-! ## Values as two words -/

/-- 0 for a constant, else the variable plus one. -/
@[inline] def Vl.who : Vl → UInt64 | .k _ => 0 | .v i _ => i.toUInt64 + 1
@[inline] def Vl.off : Vl → UInt64 | .k c => c | .v _ c => c

/-- `x`, with the parameters `args`, is `y`. -/
def Vl.meets (args : Array Vl) (x y : Vl) : Bool :=
  match x with
  | .k c => match y with | .k d => c == d | .v .. => false
  | .v i c =>
    if h : i < args.size then match args[i], y with
      | .k e, .k d => e + c == d
      | .v j e, .v l d => e + c == d && j == l
      | _, _ => false
    else match y with | .k d => c == d | .v .. => false

@[inline] def optMeets (args : Array Vl) (x y : Option Vl) : Bool := match x with
  | none => true
  | some x => match y with | some y => x.meets args y | none => false

/-! ## The known words of a state, by address -/

/-- Two addresses with one key are not worth a thought. -/
@[inline] def wordKey (who off : UInt64) (w : MemWidth) : UInt64 := (off + who * 0x9e3779b97f4a7c15) * 8 + (match w with | .b1 => 0 | .b2 => 1 | .b4 => 2 | .b8 => 3)

structure Index where
  /-- Empty where there are few cells. -/
  tab : Flat
  vals : Array Vl
  cells : List Cell

def Index.fill : List Cell → Flat → Array Vl → Flat × Array Vl
  | [], t, v => (t, v)
  | c :: l, t, v => Index.fill l (t.add (wordKey c.a.who c.a.off c.w) v.size.toUInt64) (v.push c.x)

def KSt.index (σ : KSt) : Index :=
  let n := σ.cells.length
  if n ≤ 8 then ⟨.empty, #[], σ.cells⟩ else
  let (t, v) := Index.fill σ.cells (Flat.new n) (Array.mkEmpty n)
  ⟨t, v, σ.cells⟩

def wordIn (who off : UInt64) (w : MemWidth) : List Cell → Option Vl
  | [] => none
  | c :: l => if c.a.off == off then if c.a.who == who then if c.w = w then some c.x else wordIn who off w l else wordIn who off w l else wordIn who off w l

def Index.findAt (m : Index) (who off : UInt64) (w : MemWidth) : Option Vl :=
  if m.tab.size = 0 then wordIn who off w m.cells else
  let i := m.tab.get (wordKey who off w)
  if i == 0 then none else m.vals[(i - 1).toNat]?
def Index.find (m : Index) (a : Vl) (w : MemWidth) : Option Vl := m.findAt a.who a.off w

/-! ## Bounds, by variable -/

structure Bounds where
  /-- Empty where there are few bounds. -/
  tab : Flat
  all : Array Bnd
  bnds : List Bnd

def Bounds.fill : List Bnd → Flat → Array Bnd → Flat × Array Bnd
  | [], t, v => (t, v)
  | b :: l, t, v => Bounds.fill l (match b.a with | .v i _ => t.add i.toUInt64 v.size.toUInt64 | .k _ => t) (v.push b)

def KSt.bounds (σ : KSt) : Bounds :=
  let n := σ.bnds.length
  if n ≤ 8 then ⟨.empty, #[], σ.bnds⟩ else
  let (t, v) := Bounds.fill σ.bnds (Flat.new n) (Array.mkEmpty n)
  ⟨t, v, σ.bnds⟩

/-- `KSt.span`. -/
def Bounds.span (B : Bounds) : Vl → Option (Nat × Nat)
  | .k c => some (c.toNat, c.toNat)
  | .v i c =>
    if B.tab.size = 0 then findBnd i c B.bnds else
    let j := B.tab.get i.toUInt64
    if j == 0 then none else match B.all[(j - 1).toNat]? with
      | some b => shiftBndU b.lo b.hi (c - b.a.off)
      | none => none

/-! ## Ranges in order -/

/-- Some range has a byte in `[l, h)`. -/
def overlaps : List (Nat × Nat) → (l h : Nat) → Bool
  | [], _, _ => false
  | s :: z, l, h => if s.1 < h then if l < s.2 then true else overlaps z l h else overlaps z l h

/-- In order, and no two touch. -/
def apartRanges : List (Nat × Nat) → Bool
  | s :: z@(t :: _) => if s.2 < t.1 then if s.1 < t.1 then apartRanges z else false else false
  | _ => true

/-- In order: starts and ends rise. -/
def risingRanges : List (Nat × Nat) → Bool
  | s :: z@(t :: _) => if s.1 ≤ t.1 then if s.2 ≤ t.2 then risingRanges z else false else false
  | _ => true

/-- Ranges in order of their starts, those that touch as one; `l` from behind. -/
def mergeRanges : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], l => l.reverse
  | s :: z, t :: r => mergeRanges z (if s.1 ≤ t.2 then (t.1, max t.2 s.2) :: r else s :: t :: r)
  | s :: z, [] => mergeRanges z [s]

/-- Ranges in order, those that touch as one. -/
def tidy (z : List (Nat × Nat)) : List (Nat × Nat) :=
  if apartRanges z then z else if risingRanges z then mergeRanges z [] else mergeRanges (z.toArray.qsort fun a b => a.1 < b.1).toList []

/-- What two lists of ranges in order have in common, from behind. -/
def meetRising : Nat → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | n + 1, a@(s :: a'), b@(t :: b'), l =>
    let lo := max s.1 t.1; let hi := min s.2 t.2
    let l := if lo < hi then (lo, hi) :: l else l
    if s.2 < t.2 then meetRising n a' b l else meetRising n a b' l
  | _, _, _, l => l

/-- What both have, in order. -/
def meetRanges (a b : List (Nat × Nat)) : List (Nat × Nat) :=
  if risingRanges a && risingRanges b then tidy (meetRising (a.length + b.length) a b []).reverse
  else tidy (a.flatMap fun s => b.filterMap fun t => if max s.1 t.1 < min s.2 t.2 then some (max s.1 t.1, min s.2 t.2) else none)

/-- Each range of the first list is in one of the second; both are in order, or the answer may be no without a reason. -/
def withinRanges : Nat → List (Nat × Nat) → List (Nat × Nat) → Bool
  | _, [], _ => true
  | n + 1, a@(s :: a'), t :: b => if t.2 < s.2 then withinRanges n a b else if t.1 ≤ s.1 then withinRanges n a' (t :: b) else false
  | _, _, _ => false

end Trjitt.Decompile.Kind
