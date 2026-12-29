-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FrameWindowScan
import Trjitt.Ir.DirectEntries
import Trjitt.Backend.X64CodeBuf
import Trjitt.Ir.SlabCursor

/-!
# The optimizer of `Full` from flat words

Five walks: slots forward (block starts), blocks (edges, degrees, order), blocks in that order (facts carried forward, slots rewritten and lowered),
slots backward (liveness, then rounds over blocks), slots forward (dead definitions, window chains, macros).

The order of the blocks, and which of them wait for another look, are only a way to go: every walk tests what it relies on.
-/

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab

-- a shifted word is a word of the same width, and a literal beside it too
local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

@[inline] def r32 (t : ByteArray) (i : UInt32) : UInt32 := baReadU32LE t i.toNat
@[inline] def r64 (t : ByteArray) (i : UInt32) : UInt64 := baReadU64LE t i.toNat
@[inline] def r16 (t : ByteArray) (i : UInt32) : UInt16 := baReadU16LE t i.toNat
@[inline] def w32 (t : ByteArray) (i v : UInt32) : ByteArray := baWriteU32LE t i.toNat v
@[inline] def w64 (t : ByteArray) (i : UInt32) (v : UInt64) : ByteArray := baWriteU64LE t i.toNat v
@[inline] def w16 (t : ByteArray) (i : UInt32) (v : UInt16) : ByteArray := baWriteU16LE t i.toNat v
@[inline] def r8 (t : ByteArray) (i : UInt32) : UInt8 := if h : i.toNat < t.size then t.uget i.toUSize (by rw [SlabCursor.u32_toUSize_toNat]; exact h) else 0
@[inline] def w8 (t : ByteArray) (i : UInt32) (v : UInt8) : ByteArray := if h : i.toNat < t.size then t.uset i.toUSize v (by rw [SlabCursor.u32_toUSize_toNat]; exact h) else t

@[inline] def tagOf (lo : UInt64) : UInt32 := lo.toUInt32 &&& 0xFF
@[inline] def keyOf (lo : UInt64) : UInt32 := lo.toUInt32 &&& 0xFFFF
@[inline] def opOf  (lo : UInt64) : UInt32 := (lo.toUInt32 >>> 8) &&& 0xFF
@[inline] def dstOf (lo : UInt64) : UInt32 := (lo.toUInt32 >>> 16) &&& 0xFF
@[inline] def srcOf (lo : UInt64) : UInt32 := lo.toUInt32 >>> 24
@[inline] def offOf (lo : UInt64) : UInt32 := (lo >>> 32).toUInt16.toInt16.toInt32.toUInt32
@[inline] def off16 (lo : UInt64) : UInt32 := (lo >>> 32).toUInt32 &&& 0xFFFF
/-- The slot a branch at `pc` goes to; a place in front of the program wraps to a large number, and slot 0 is what today's `toNat` makes of it. -/
@[inline] def target (pc : UInt32) (lo : UInt64) : UInt32 := let t := pc + 1 + offOf lo; if t ≥ 0x80000000 then 0 else t

@[inline] def setBit (t : ByteArray) (i : UInt32) : ByteArray := let k := i >>> 3; w8 t k (r8 t k ||| ((1 : UInt8) <<< (i &&& 7).toUInt8))
@[inline] def bit (t : ByteArray) (i : UInt32) : Bool := ((r8 t (i >>> 3) >>> (i &&& 7).toUInt8) &&& 1) == 1

/-! ### Cursors that come closer to the end -/

theorem lt_nat {a b : UInt32} (h : a < b) : a.toNat < b.toNat := UInt32.lt_iff_toNat_lt.mp h
theorem up_one {n pc : UInt32} (h : pc < n) : n.toNat - (pc + 1).toNat < n.toNat - pc.toNat := SlabCursor.next_lt h
theorem up_two {n pc : UInt32} (h : pc < n) (h1 : pc + 1 < n) : n.toNat - (pc + 2).toNat < n.toNat - pc.toNat := by
  have h := lt_nat h; have h1 := lt_nat h1; have hn := n.toNat_lt
  have e1 : (pc + 1).toNat = pc.toNat + 1 := SlabCursor.u32_add_toNat (k := 1) (by show _ + 1 < _; omega)
  rw [e1] at h1
  have e2 : (pc + 2).toNat = pc.toNat + 2 := SlabCursor.u32_add_toNat (k := 2) (by show _ + 2 < _; omega)
  omega
theorem up_to {n pc q : UInt32} (h : pc < n) (hq : pc < q) : n.toNat - q.toNat < n.toNat - pc.toNat := by
  have h := lt_nat h; have hq := lt_nat hq; omega
theorem down_one {k : UInt32} (h : ¬ k = 0) : (k - 1).toNat < k.toNat := by
  have h0 : k.toNat ≠ 0 := fun e => h (UInt32.toNat_inj.mp e)
  have h1 : (1 : UInt32) ≤ k := UInt32.le_iff_toNat_le.mpr (by show 1 ≤ k.toNat; omega)
  rw [UInt32.toNat_sub_of_le _ _ h1]
  show k.toNat - 1 < _; omega
theorem down_past {k m : UInt32} (h : ¬ k ≤ m) : (k - 1).toNat < k.toNat :=
  down_one fun e => h (by rw [e]; exact UInt32.le_iff_toNat_le.mpr (Nat.zero_le _))
theorem half_lt {m : UInt32} (h : ¬ m = 0) : (m >>> 1).toNat < m.toNat := by
  have h0 : m.toNat ≠ 0 := fun e => h (UInt32.toNat_inj.mp e)
  show (HShiftRight.hShiftRight m (1 : UInt32)).toNat < _
  rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow]; omega
/-- Over an `lddw` with its second half, or over one slot. -/
theorem up_wide {n pc : UInt32} {c : Bool} (h : pc < n) : n.toNat - (if _ : (c && decide (pc + 1 < n)) = true then pc + 2 else pc + 1).toNat < n.toNat - pc.toNat := by
  split
  · rename_i k; simp only [Bool.and_eq_true, decide_eq_true_eq] at k; exact up_two h k.2
  · exact up_one h
/-- An outer and an inner count as one number, so that the kernel can run a walk. The literal stands in front: behind, a product with an unknown `a` would unfold it by ones. -/
@[irreducible] def outIn (a b : Nat) : Nat := 4294967296 * a + b
theorem out_lt {a b c d : Nat} (h : a < b) (hc : c < 2 ^ 32) : outIn a c < outIn b d := by unfold outIn; omega
theorem in_lt {a c d : Nat} (h : c < d) : outIn a c < outIn a d := by unfold outIn; omega
/-- The first slot of the next eight. -/
theorem up_eight {n pc : UInt32} (hn : n.toNat < 2 ^ 27) (h : pc < n) : n.toNat - ((pc ||| 7) + 1).toNat < n.toNat - pc.toNat := by
  have h := lt_nat h
  have h1 : (pc ||| 7).toNat < 2 ^ 27 := by rw [UInt32.toNat_or]; exact Nat.or_lt_two_pow (by omega) (by decide)
  have h2 : pc.toNat ≤ (pc ||| 7).toNat := by rw [UInt32.toNat_or]; exact Nat.left_le_or
  rw [SlabCursor.u32_add_toNat (k := 1) (by show _ + 1 < _; omega)]
  show n.toNat - (_ + 1) < _; omega

/-! ### Tables that the kernel reads an entry of without making the others -/

def tableFrom (f : Nat → UInt8) : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, i => f i :: tableFrom f n (i + 1)
def tableOf (n : Nat) (f : Nat → UInt8) : Array UInt8 := ⟨tableFrom f n 0⟩

theorem tableFrom_length (f : Nat → UInt8) : ∀ n i, (tableFrom f n i).length = n
  | 0, _ => rfl
  | n + 1, i => congrArg (· + 1) (tableFrom_length f n (i + 1))
theorem tableFrom_get (f : Nat → UInt8) : ∀ n i k (h : k < (tableFrom f n i).length), (tableFrom f n i)[k] = f (i + k)
  | 0, _, _, h => by cases h
  | n + 1, i, 0, _ => rfl
  | n + 1, i, k + 1, h => by
    show (tableFrom f n (i + 1))[k]'(Nat.lt_of_succ_lt_succ h) = _
    rw [tableFrom_get f n (i + 1) k]; congr 1; omega
theorem tableOf_eq (n : Nat) (f : Nat → UInt8) : tableOf n f = Array.ofFn (n := n) fun i => f i.val := by
  apply Array.ext
  · rw [Array.size_ofFn]; exact tableFrom_length f n 0
  · intro i h1 h2
    rw [Array.getElem_ofFn]
    show (tableFrom f n 0)[i]'h1 = _
    rw [tableFrom_get f n 0 i h1, Nat.zero_add]

/-! ## 1. Block starts -/

structure Starts where
  bits  : ByteArray
  pub   : ByteArray
  flags : UInt32     -- 1 direct call, 2 callx, 4 not for us
  deriving Inhabited, DecidableEq

/-- Slots from `pc` on. `v`: a block starts behind every operation that ends one and where a branch or a direct call goes. `u`: where a `callx` may land: behind calls and
    returns, at the target of a direct call, at the target of a jump back, and at an address of the text that a constant names. `tv` is the address of the text. -/
def starts (s : ByteArray) (tv : UInt64) (n pc flags : UInt32) (v u : ByteArray) : Starts :=
  if pc < n then
    let lo := r64 s (pc <<< 4)
    let tag := tagOf lo
    if tag - 1 < 5 then starts s tv n (pc + 1) flags v u
    else if tag - 7 < 3 then starts s tv n (pc + 1) flags v u
    else if tag - 10 < 5 then
      let t := target pc lo
      starts s tv n (pc + 1) flags (setBit (setBit v (pc + 1)) t) (if (offOf lo).toInt32 ≤ 0 then setBit u t else u)
    else if tag == 6 then
      if pc + 1 < n && tagOf (r64 s ((pc + 1) <<< 4)) == 0 then
        let a := r64 s ((pc <<< 4) + 8) - tv
        starts s tv n (pc + 2) flags v (if a &&& 7 == 0 && a >>> 3 < n.toUInt64 && tagOf (r64 s ((a >>> 3).toUInt32 <<< 4)) != 0 then setBit u (a >>> 3).toUInt32 else u)
      else ⟨v, u, 4⟩
    else if tag == 15 then
      let t := (r64 s ((pc <<< 4) + 8)).toUInt32
      if t < n && tagOf (r64 s (t <<< 4)) != 0 then starts s tv n (pc + 1) (flags ||| 1) (setBit (setBit v (pc + 1)) t) (setBit (setBit u (pc + 1)) t)
      else starts s tv n (pc + 1) (flags ||| 1) (setBit v (pc + 1)) (setBit u (pc + 1))
    else if tag - 16 < 3 then starts s tv n (pc + 1) (if tag == 17 then flags ||| 2 else flags) (setBit v (pc + 1)) (setBit u (pc + 1))
    else ⟨v, u, 4⟩
  else ⟨v, u, flags⟩
termination_by n.toNat - pc.toNat
decreasing_by all_goals first | exact up_one ‹_› | (rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact up_two ‹_› h.1)

/-- The first `k` words of `v` with the bits of `u`. -/
def merge (u : ByteArray) (k : UInt32) (v : ByteArray) : ByteArray :=
  if h : k = 0 then v else let i := (k - 1) <<< 3; let w := r64 v i ||| r64 u i; merge u (k - 1) (w64 v i w)
termination_by k.toNat
decreasing_by exact down_one h

/-! ## 2. Blocks

32 bytes a block: start, end, the block behind it, the block a branch goes to, the block it calls, two predecessors, and a word: degree in bits 0 to 1 (3: many, or a
barrier), 4 public start, 8 ordered, 16 walked, 32 it left facts, 64 waits to be looked at again, 128 its liveness is known, the tag of the last operation from bit 16 on. -/

@[inline] def none32 : UInt32 := 0xFFFFFFFF
@[inline] def fld (B : ByteArray) (b k : UInt32) : UInt32 := r32 B ((b <<< 5) + k)
/-- Start and end of block `b` as one word. -/
@[inline] def ends (B : ByteArray) (b : UInt32) : UInt64 := r64 B (b <<< 5)
@[inline] def hi32 (x : UInt64) : UInt32 := (x >>> 32).toUInt32
@[inline] def put (B : ByteArray) (b k v : UInt32) : ByteArray := w32 B ((b <<< 5) + k) v

structure Cut where
  num : ByteArray    -- block + 1 of each slot that starts one
  B   : ByteArray
  nb  : UInt32
  long : Bool        -- a block of more than 1,023 slots, which has to be cut
  deriving Inhabited, DecidableEq

/-- `cur`: the bits of the word at `pc` that are left. -/
def cut (v : ByteArray) (n : UInt32) (hn : n.toNat < 2 ^ 27) (pc nb last : UInt32) (long : Bool) (num B : ByteArray) : Cut :=
  if pc < n then
    let w := r8 v (pc >>> 3) >>> (pc &&& 7).toUInt8
    if w == 0 then cut v n hn ((pc ||| 7) + 1) nb last long num B
    else if w &&& 1 == 1 then
      let B := if nb == 0 then B else put B (nb - 1) 4 pc
      cut v n hn (pc + 1) (nb + 1) pc (long || pc - last > 1023) (w32 num (pc <<< 2) (nb + 1)) (w64 B (nb <<< 5) (pc.toUInt64 ||| (n.toUInt64 <<< 32)))
    else cut v n hn (pc + 1) nb last long num B
  else ⟨num, B, nb, long || n - last > 1023⟩
termination_by n.toNat - pc.toNat
decreasing_by all_goals first | exact up_one ‹_› | exact up_eight hn ‹_›

/-- A start in every block that has run for 1,023 slots, in both sets. -/
def split (s : ByteArray) (n pc len : UInt32) (v u : ByteArray) : ByteArray × ByteArray :=
  if pc < n then
    if bit v pc then split s n (pc + 1) 1 v u
    else if len ≥ 1023 && tagOf (r64 s (pc <<< 4)) != 0 then split s n (pc + 1) 1 (setBit v pc) (setBit u pc)
    else split s n (pc + 1) (len + 1) v u
  else (v, u)
termination_by n.toNat - pc.toNat
decreasing_by all_goals exact up_one ‹_›

@[inline] def blockAt (num : ByteArray) (n pc : UInt32) : UInt32 := if pc < n then r32 num (pc <<< 2) - 1 else none32

@[inline] def barrier (B : ByteArray) (b : UInt32) : ByteArray := if b == none32 then B else put B b 28 (fld B b 28 ||| 3)
@[inline] def edge (B : ByteArray) (a b : UInt32) : ByteArray :=
  if b == none32 then B else
    let w := fld B b 28
    let d := w &&& 3
    if d == 0 then put (put B b 20 a) b 28 (w + 1)
    else if d == 1 then put (put B b 24 a) b 28 (w + 1)
    else if d == 2 then put B b 28 (w + 1)
    else B

structure Edges where
  B : ByteArray
  H : ByteArray      -- 8 bytes a block: the first block that branches to it or calls it, and the next one that goes where this one goes (each plus one)
  deriving Inhabited, DecidableEq

/-- Block `b` branches to `t` or calls it. -/
@[inline] def far (H : ByteArray) (b t : UInt32) : ByteArray :=
  if t == none32 then H else
    let h := r32 H (t <<< 3)
    w32 (w32 H ((b <<< 3) + 4) h) (t <<< 3) (b + 1)

/-- Whether the text at slot `q` is a call. A `callx` that lands inside a block runs the text, so that a return can come back behind such a slot even if the slot is no call
    any more. `raw` is empty for a program whose slots are its text's. -/
@[inline] def textCall (raw : ByteArray) (q : UInt32) : Bool := let c := r8 raw (q <<< 3); c == 0x85 || c == 0x8d

/-- The edges out of each block, from its last operation. `raw`: see `textCall`. An `lddw` that ends a block has its second half in the next: then `H` is empty, and the
    optimizer leaves the program as it is. -/
def edges (s raw num lead : ByteArray) (n nb b : UInt32) (B H : ByteArray) : Edges :=
  if b < nb then
    let se := ends B b
    let q := hi32 se - 1
    let lo := r64 s (q <<< 4)
    let tag := tagOf lo
    let x := fld B b 28 ||| (tag <<< 16) ||| (if bit lead se.toUInt32 then 4 else 0)
    let next := if b + 1 < nb then b + 1 else none32
    -- not the predecessors behind them: earlier blocks may have written those
    let B := put (put (w64 B ((b <<< 5) + 8) (next.toUInt64 ||| 0xFFFFFFFF00000000)) b 16 none32) b 28 x
    let B := if textCall raw q then barrier B next else B
    if tag - 11 < 4 then
      let t := blockAt num n (target q lo)
      let B := edge (put B b 12 t) b t
      edges s raw num lead n nb (b + 1) (if t == next then B else edge B b next) (far H b t)
    else if tag == 10 then
      let t := blockAt num n (target q lo)
      edges s raw num lead n nb (b + 1) (edge (put B b 8 t) b t) (far H b t)
    else if tag == 15 then
      let t := blockAt num n (r64 s ((q <<< 4) + 8)).toUInt32
      edges s raw num lead n nb (b + 1) (barrier (barrier (put B b 16 t) t) next) (far H b t)
    else if tag == 16 || tag == 17 then edges s raw num lead n nb (b + 1) (barrier B next) H
    else if tag == 18 then edges s raw num lead n nb (b + 1) (put B b 8 none32) H
    else if tag == 6 then ⟨B, .empty⟩
    else edges s raw num lead n nb (b + 1) (edge B b next) H
  else ⟨B, H⟩
termination_by nb.toNat - b.toNat
decreasing_by all_goals exact up_one ‹_›

structure Order where
  B : ByteArray
  order : ByteArray
  left : UInt32
  deriving Inhabited, DecidableEq

@[inline] def visit (B st : ByteArray) (sp b : UInt32) (k : ByteArray → ByteArray → UInt32 → Order) : Order :=
  if b == none32 then k B st sp else
    let w := fld B b 28
    if w &&& 8 == 0 then k (put B b 28 (w ||| 8)) (w32 st (sp <<< 2) (b <<< 1)) (sp + 1) else k B st sp

/-- Depth first from the entry, then from every block not seen. Blocks are written from the end of `order` down as they are finished. `fuel`: a block is entered once and
    finished once. -/
def dfs (nb fuel root : UInt32) (B st order : ByteArray) (sp left : UInt32) : Order :=
  if hf : fuel = 0 then ⟨B, order, left⟩
  else if sp != 0 then
    let top := r32 st ((sp - 1) <<< 2)
    let b := top >>> 1
    if top &&& 1 == 1 then dfs nb (fuel - 1) root B st (w32 order ((left - 1) <<< 2) b) (sp - 1) (left - 1)
    else
      let st := w32 st ((sp - 1) <<< 2) (top ||| 1)
      let s0 := fld B b 8
      let s1 := fld B b 12
      let cb := fld B b 16
      visit B st sp s1 fun B st sp => visit B st sp s0 fun B st sp => visit B st sp cb fun B st sp => dfs nb (fuel - 1) root B st order sp left
  else if root < nb then
    let w := fld B root 28
    if w &&& 8 == 0 then dfs nb (fuel - 1) (root + 1) (put B root 28 (w ||| 8)) (w32 st 0 (root <<< 1)) order 1 left
    else dfs nb (fuel - 1) (root + 1) B st order 0 left
  else ⟨B, order, left⟩
termination_by fuel.toNat
decreasing_by all_goals exact down_one hf

/-! ## 3. Facts forward

Four words of nibbles: `c` which register each register copies (0 none, else one more than its number); `o` from which register it is a constant away; `l` which register
holds the frame's eight bytes at an index, from loads and stores; `k` the same from stores alone. The distances of `o` and the offsets of `l` and `k` are in a record beside
them: `F`, 144 bytes: the four words at the start of a block, 11 distances from 32 on, 16 offsets of `l` from 80 on and of `k` from 112 on. -/

abbrev ones : UInt64 := 0x1111111111111111
abbrev sevens : UInt64 := 0x7777777777777777

/-- 15 in every nibble of `x` that is 0. -/
@[inline] def zeros (x : UInt64) : UInt64 := (((~~~(((x &&& sevens) + sevens) ||| x)) >>> 3) &&& ones) * 15
@[inline] def nib (t : UInt64) (i : UInt32) : UInt32 := (t >>> (i.toUInt64 <<< 2)).toUInt32 &&& 15
@[inline] def clr (t : UInt64) (i : UInt32) : UInt64 := t &&& ~~~((15 : UInt64) <<< (i.toUInt64 <<< 2))
@[inline] def ins (t : UInt64) (i v : UInt32) : UInt64 := clr t i ||| (v.toUInt64 <<< (i.toUInt64 <<< 2))
/-- Without the entries that name register `d`. -/
@[inline] def drop (t : UInt64) (d : UInt32) : UInt64 := if t == 0 then 0 else t &&& ~~~(zeros (t ^^^ (ones * (d.toUInt64 + 1))))
/-- Register `d` changes: a table by registers, and one by places in the frame. -/
@[inline] def killReg (t : UInt64) (d : UInt32) : UInt64 := if t == 0 then 0 else drop (clr t d) d
@[inline] def killIn (t : UInt64) (d : UInt32) : UInt64 := if d == 10 then 0 else drop t d
@[inline] def copyOf (t : UInt64) (r : UInt32) : UInt32 := if t == 0 then r else let v := nib t r; if v == 0 then r else v - 1

@[inline] def frameIdx (off : UInt32) : UInt32 := (off >>> 3) &&& 15
/-- Entry `i` of the table at `at_` goes if its eight bytes meet `[off, off + bytes)`. -/
@[inline] def meetAt (F : ByteArray) (at_ : UInt32) (t : UInt64) (i off bytes : UInt32) : UInt64 :=
  if nib t i == 0 then t else
    let d := (r16 F (at_ + (i <<< 1))).toInt16.toInt32.toUInt32 - off
    -- apart: d ≤ -8 or d ≥ bytes
    if d + 7 < bytes + 7 then clr t i else t
@[inline] def overlap (F : ByteArray) (at_ : UInt32) (t : UInt64) (off bytes : UInt32) : UInt64 :=
  if t == 0 then 0 else
    let i := frameIdx off
    meetAt F at_ (meetAt F at_ (meetAt F at_ t i off bytes) ((i + 1) &&& 15) off bytes) ((i - 1) &&& 15) off bytes
@[inline] def lookup (F : ByteArray) (at_ : UInt32) (t : UInt64) (off : UInt32) : UInt32 :=
  if t == 0 then 0 else
    let i := frameIdx off
    let v := nib t i
    if v != 0 && r16 F (at_ + (i <<< 1)) == off.toUInt16 then v else 0

/-! ### Runs of window accesses, as `FrameWindowScan` keeps them -/

@[inline] def recAt (i : UInt32) : UInt32 := (64 : UInt32) + (i <<< 5)
@[noinline] def grow (t : ByteArray) : ByteArray := if t.size == 0 then zeroByteArray (t.size + 64 + 32 * 64) else t ++ zeroByteArray t.size
@[inline] def addCandidate (t : ByteArray) (nc pc rid : UInt32) : ByteArray := w32 (w64 t (recAt nc + 24) (pc.toUInt64 ||| (rid.toUInt64 <<< 32))) 4 (nc + 1)
@[noinline] def openRun (t : ByteArray) (nc pc base lo hi : UInt32) : ByteArray :=
  let rid := r32 t 0
  let r := recAt rid
  let t := w32 (w64 (w64 t r (pc.toUInt64 ||| (pc.toUInt64 <<< 32))) (r + 8) (lo.toUInt64 ||| (hi.toUInt64 <<< 32))) (r + 16) 1
  addCandidate (w32 (w32 t ((8 : UInt32) + (base <<< 2)) rid) 0 (rid + 1)) nc pc rid
@[noinline] def access (t : ByteArray) (isOpen : Bool) (pc base lo bytes : UInt32) : ByteArray :=
  let nc := r32 t 4
  let t := if (recAt nc + 32).toNat ≤ t.size then t else grow t
  let hi := lo + bytes
  if isOpen then
    let rid := r32 t ((8 : UInt32) + (base <<< 2))
    let r := recAt rid
    let ext := r64 t (r + 8)
    let lo0 := ext.toUInt32
    let hi0 := (ext >>> 32).toUInt32
    let lo1 := if lo.toInt32 < lo0.toInt32 then lo else lo0
    let hi1 := if hi.toInt32 > hi0.toInt32 then hi else hi0
    if hi1 - lo1 ≤ 256 then
      let count := r32 t (r + 16) + 1
      addCandidate (w32 (w64 (w32 t (r + 4) pc) (r + 8) (lo1.toUInt64 ||| (hi1.toUInt64 <<< 32))) (r + 16) count) nc pc rid
    else openRun t nc pc base lo hi
  else openRun t nc pc base lo hi

@[noinline] def assign (nr i r0 r1 : UInt32) (t : ByteArray) : ByteArray :=
  if i < nr then
    let first := r32 t (recAt i)
    let zero := r0 == none32 || r32 t (recAt r0 + 4) < first ||
      (!(r1 == none32 || r32 t (recAt r1 + 4) < first) &&
        (let c0 := r32 t (recAt r0 + 16)
         let c1 := r32 t (recAt r1 + 16)
         c0 < c1 || (c0 == c1 && r32 t (recAt r0) ≤ r32 t (recAt r1))))
    if zero then assign nr (i + 1) i r1 (w32 t (recAt i + 20) 0) else assign nr (i + 1) r0 i (w32 t (recAt i + 20) 1)
  else t
termination_by nr.toNat - i.toNat
decreasing_by all_goals exact up_one ‹_›

/-- Each candidate through the window of its run: the tag goes up by 18, the window sits under the width, and the distance on top. -/
@[noinline] def windows (t : ByteArray) (nc i : UInt32) (s : ByteArray) : ByteArray :=
  if i < nc then
    let cr := r64 t (recAt i + 24)
    let p := cr.toUInt32 <<< 4
    let r := recAt (cr >>> 32).toUInt32
    let lo := r64 s p
    let ws := r32 t (r + 20)
    let delta := (offOf lo - r32 t (r + 8)) &&& 0xFFFF
    let lo' := (lo &&& 0x0000FFFFFFFF0000) ||| (tagOf lo + 18).toUInt64 ||| ((ws ||| (opOf lo <<< 1)) <<< 8).toUInt64 ||| (delta.toUInt64 <<< 48)
    windows t nc (i + 1) (w64 s p lo')
  else s
termination_by nc.toNat - i.toNat
decreasing_by all_goals exact up_one ‹_›

structure Ctx where
  order  : ByteArray
  nb     : UInt32
  least  : UInt32      -- the least offset of a frame access, as a signed number
  manual : Bool
  r10Win : Bool
  swap   : Bool
  callx  : Bool

/-- What two predecessors agree on, for a table with a row beside it: entry by entry from `i` on. -/
def agree4 (X : ByteArray) (p q i : UInt32) (t : UInt64) : UInt64 :=
  if i < 11 then agree4 X p q (i + 1) (if nib t i != 0 && r32 X (p + (i <<< 2)) != r32 X (q + (i <<< 2)) then clr t i else t) else t
termination_by 11 - i.toNat
decreasing_by exact up_one (n := 11) ‹_›

def agree2 (X : ByteArray) (p q i : UInt32) (t : UInt64) : UInt64 :=
  if i < 16 then agree2 X p q (i + 1) (if nib t i != 0 && r16 X (p + (i <<< 1)) != r16 X (q + (i <<< 1)) then clr t i else t) else t
termination_by 16 - i.toNat
decreasing_by exact up_one (n := 16) ‹_›

@[inline] def same (a b : UInt64) : UInt64 := a &&& zeros (a ^^^ b)

/-! What a block leaves is appended to `X`: the four words, then the rows of those that are not 0. -/

@[inline] def add (X : ByteArray) (v : UInt64) : ByteArray := Trjitt.Backend.X64CodeBuf.pushLe64Fast X v
@[noinline] def leave (X F : ByteArray) (c o l k : UInt64) : ByteArray :=
  let X := add (add (add (add X c) o) l) k
  let X := if o == 0 then X else add (add (add (add (add (add X (r64 F 32)) (r64 F 40)) (r64 F 48)) (r64 F 56)) (r64 F 64)) (r64 F 72)
  let X := if l == 0 then X else add (add (add (add X (r64 F 80)) (r64 F 88)) (r64 F 96)) (r64 F 104)
  if k == 0 then X else add (add (add (add X (r64 F 112)) (r64 F 120)) (r64 F 128)) (r64 F 136)
@[inline] def rowL (p : UInt32) (o : UInt64) : UInt32 := if o == 0 then p + 32 else p + 80
@[inline] def rowK (q : UInt32) (l : UInt64) : UInt32 := if l == 0 then q else q + 32
@[inline] def four (F X : ByteArray) (at_ p : UInt32) : ByteArray :=
  w64 (w64 (w64 (w64 F at_ (r64 X p)) (at_ + 8) (r64 X (p + 8))) (at_ + 16) (r64 X (p + 16))) (at_ + 24) (r64 X (p + 24))
/-- The facts `c`, `o`, `l`, `k` with the rows of the record at `p`, whose own words are `o0` and `l0`. -/
@[inline] def rows (F X : ByteArray) (p : UInt32) (o0 l0 c o l k : UInt64) : ByteArray :=
  let F := w64 (w64 (w64 (w64 F 0 c) 8 o) 16 l) 24 k
  let F := if o == 0 then F else w64 (w64 (four F X 32 (p + 32)) 64 (r64 X (p + 64))) 72 (r64 X (p + 72))
  let pl := rowL p o0
  let F := if l == 0 then F else four F X 80 pl
  if k == 0 then F else four F X 112 (rowK pl l0)

/-- The facts at the start of a block with predecessors that left `p` and `q`. -/
@[noinline] def join (F X : ByteArray) (p q : UInt32) : ByteArray :=
  let o0 := r64 X (p + 8)
  let o1 := r64 X (q + 8)
  let l0 := r64 X (p + 16)
  let l1 := r64 X (q + 16)
  let c := same (r64 X p) (r64 X q)
  let o := same o0 o1
  let l := same l0 l1
  let k := same (r64 X (p + 24)) (r64 X (q + 24))
  let o := if o == 0 then 0 else agree4 X (p + 32) (q + 32) 0 o
  let l := if l == 0 then 0 else agree2 X (rowL p o0) (rowL q o1) 0 l
  let k := if k == 0 then 0 else agree2 X (rowK (rowL p o0) l0) (rowK (rowL q o1) l1) 0 k
  rows F X p o0 l0 c o l k
@[noinline] def carry (F X : ByteArray) (p : UInt32) : ByteArray :=
  let o := r64 X (p + 8)
  let l := r64 X (p + 16)
  rows F X p o l (r64 X p) o l (r64 X (p + 24))

/-- 0: starts with nothing; 1: goes on from its one predecessor; 2: from both. -/
@[inline] def entry (C : Ctx) (B : ByteArray) (b w : UInt32) : UInt32 :=
  if C.callx && w &&& 4 != 0 then 0 else
    let d := w &&& 3
    if d == 1 then if fld B (fld B b 20) 28 &&& 48 == 48 then 1 else 0
    else if d == 2 then if fld B (fld B b 20) 28 &&& 48 == 48 && fld B (fld B b 24) 28 &&& 48 == 48 then 2 else 0
    else 0

@[inline] def withOff (lo : UInt64) (off : UInt32) : UInt64 := (lo &&& 0xFFFF0000FFFFFFFF) ||| ((off &&& 0xFFFF).toUInt64 <<< 32)
@[inline] def withDst (lo : UInt64) (r : UInt32) : UInt64 := (lo &&& 0xFFFFFFFFFF00FFFF) ||| (r.toUInt64 <<< 16)
@[inline] def withSrc (lo : UInt64) (r : UInt32) : UInt64 := (lo &&& 0xFFFFFFFF00FFFFFF) ||| (r.toUInt64 <<< 24)
@[inline] def fits16 (d : UInt32) : Bool := d + 32768 < 65536
@[inline] def bitR (r : UInt32) : UInt32 := (1 : UInt32) <<< r

/-- An access at `off` that ends in the frame. `least` is -4096, say; with frames moved by hand it is 32767, and nothing is inside. -/
@[inline] def inFrame (C : Ctx) (base off bytes : UInt32) : Bool := base == 10 && C.least.toInt32 ≤ off.toInt32 && off.toInt32 ≤ (0 - bytes).toInt32

structure Walked where
  s : ByteArray
  B : ByteArray
  deriving Inhabited, DecidableEq

/-- Where the record of block `b` begins. -/
@[inline] def recOf (B : ByteArray) (b : UInt32) : UInt32 := fld B b 16

/-- The slots of block `b` from `pc` on, then the blocks from place `i` of the order on. `live` has a bit for each register with an open run. -/
def forward (C : Ctx) (i b pc e : UInt32) (c o l k : UInt64) (live : UInt32) (s F X T B : ByteArray) : Walked :=
  if pc < e then
    let p := pc <<< 4
    let lo := r64 s p
    let tag := tagOf lo
    let d := dstOf lo
    if tag - 1 < 6 then
      if tag == 2 || tag == 4 then
        let r := srcOf lo
        let r' := copyOf c r
        let s := if r' == r then s else w64 s p (withSrc lo r')
        if keyOf lo == 0x0B02 && d < 11 && r < 11 then
          -- mov d, r
          let c' := if d == r then c else
            let x := copyOf c r
            ins (killReg c d) d ((if x != d then x else r) + 1)
          let (o', dist) : UInt64 × UInt32 :=
            if d == r' then (o, r32 F (32 + (d <<< 2)))
            else
              let v := if o == 0 then 0 else nib o r'
              if v != 0 && v != d + 1 then (ins (killReg o d) d v, r32 F (32 + (r' <<< 2)))
              else (ins (killReg o d) d (r' + 1), 0)
          forward C i b (pc + 1) e c' o' (killIn l d) (killIn k d) (live &&& ~~~(bitR d)) s (w32 F (32 + (d <<< 2)) dist) X T B
        else forward C i b (pc + 1) e (killReg c d) (killReg o d) (killIn l d) (killIn k d) (live &&& ~~~(bitR d)) s F X T B
      else if tag == 1 then
        let op := opOf lo
        if op < 2 then
          if d == 10 && C.manual && op == 0 then
            -- the frame moves by hand
            let s := w64 s p 20
            let v := if o == 0 then 0 else nib o d
            if v != 0 && v != d + 1 then
              let a := (r32 F (32 + (d <<< 2))).toInt32.toInt64 + (r64 s (p + 8)).toUInt32.toInt32.toInt64
              if a == a.toInt32.toInt64 then
                forward C i b (pc + 1) e (killReg c d) (ins (killReg o d) d v) 0 0 (live &&& ~~~(bitR d)) s (w32 F (32 + (d <<< 2)) a.toInt32.toUInt32) X T B
              else forward C i b (pc + 1) e (killReg c d) (killReg o d) 0 0 (live &&& ~~~(bitR d)) s F X T B
            else forward C i b (pc + 1) e (killReg c d) (killReg o d) 0 0 (live &&& ~~~(bitR d)) s F X T B
          else
            let v := if o == 0 || (op == 1 && C.swap) then 0 else nib o d
            if v != 0 && v != d + 1 then
              let x := (r64 s (p + 8)).toUInt32.toInt32.toInt64
              let y := (r32 F (32 + (d <<< 2))).toInt32.toInt64
              let a := if op == 0 then y + x else y - x
              if a == a.toInt32.toInt64 then
                forward C i b (pc + 1) e (killReg c d) (ins (killReg o d) d v) (killIn l d) (killIn k d) (live &&& ~~~(bitR d)) s (w32 F (32 + (d <<< 2)) a.toInt32.toUInt32) X T B
              else forward C i b (pc + 1) e (killReg c d) (killReg o d) (killIn l d) (killIn k d) (live &&& ~~~(bitR d)) s F X T B
            else forward C i b (pc + 1) e (killReg c d) (killReg o d) (killIn l d) (killIn k d) (live &&& ~~~(bitR d)) s F X T B
        else forward C i b (pc + 1) e (killReg c d) (killReg o d) (killIn l d) (killIn k d) (live &&& ~~~(bitR d)) s F X T B
      else forward C i b (if tag == 6 && pc + 1 < e then pc + 2 else pc + 1) e (killReg c d) (killReg o d) (killIn l d) (killIn k d) (live &&& ~~~(bitR d)) s F X T B
    else if tag == 7 then
      let r0 := srcOf lo
      let r1 := copyOf c r0
      let off0 := offOf lo
      let v := if o == 0 then 0 else nib o r1
      let off1 := off0 + r32 F (32 + (r1 <<< 2))
      let moved := v != 0 && fits16 off1
      let base := if moved then v - 1 else r1
      let off := if moved then off1 else off0
      let w := opOf lo
      let c' := killReg c d
      let o' := killReg o d
      let k' := killIn k d
      let gone := ~~~(bitR d)
      if base == 10 && w == 3 then
        let hit := lookup F 80 l off
        let l1 := killIn l d
        let ix := frameIdx off
        let l' := if d < 10 then ins l1 ix (d + 1) else l1
        let F := if d < 10 then w16 F (80 + (ix <<< 1)) off.toUInt16 else F
        if hit != 0 then
          forward C i b (pc + 1) e c' o' l' k' (live &&& gone) (w64 s p (0x0B02 ||| (d <<< 16).toUInt64 ||| ((hit - 1) <<< 24).toUInt64)) F X T B
        else if inFrame C 10 off 8 then
          forward C i b (pc + 1) e c' o' l' k' (live &&& gone) (w64 s p (21 ||| (0x0300 ||| (d <<< 16)).toUInt64 ||| ((off &&& 0xFFFF).toUInt64 <<< 32))) F X T B
        else
          let s := if base == r0 && off == off0 then s else w64 s p (withOff (withSrc lo base) off)
          if C.r10Win then forward C i b (pc + 1) e c' o' l' k' ((live ||| 1024) &&& gone) s F X (access T (live &&& 1024 != 0) pc 10 off 8) B
          else forward C i b (pc + 1) e c' o' l' k' (live &&& gone) s F X T B
      else
        let bytes := (1 : UInt32) <<< w
        let l' := killIn l d
        if inFrame C base off bytes then
          forward C i b (pc + 1) e c' o' l' k' (live &&& gone) (w64 s p (21 ||| ((w <<< 8) ||| (d <<< 16)).toUInt64 ||| ((off &&& 0xFFFF).toUInt64 <<< 32))) F X T B
        else
          let s := if base == r0 && off == off0 then s else w64 s p (withOff (withSrc lo base) off)
          if base < 10 || (base == 10 && C.r10Win) then
            forward C i b (pc + 1) e c' o' l' k' ((live ||| bitR base) &&& gone) s F X (access T (live &&& bitR base != 0) pc base off bytes) B
          else forward C i b (pc + 1) e c' o' l' k' (live &&& gone) s F X T B
    else if tag - 8 < 2 then
      let d1 := copyOf c d
      let off0 := offOf lo
      let v := if o == 0 then 0 else nib o d1
      let off1 := off0 + r32 F (32 + (d1 <<< 2))
      let moved := v != 0 && fits16 off1
      let base := if moved then v - 1 else d1
      let off := if moved then off1 else off0
      let w := opOf lo
      let bytes := (1 : UInt32) <<< w
      let r0 := srcOf lo
      let r := if tag == 8 then copyOf c r0 else 0
      if base == 10 then
        let l1 := overlap F 80 l off bytes
        let k1 := overlap F 112 k off bytes
        let ix := frameIdx off
        let keep := tag == 8 && w == 3 && r < 11
        let known := keep && lookup F 112 k off == r + 1
        let l' := if keep then ins l1 ix (r + 1) else l1
        let k' := if keep then ins k1 ix (r + 1) else k1
        let F := if keep then w16 (w16 F (80 + (ix <<< 1)) off.toUInt16) (112 + (ix <<< 1)) off.toUInt16 else F
        if known then forward C i b (pc + 1) e c o l' k' live (w64 (w64 s p 0x0113) (p + 8) 0) F X T B
        else if inFrame C 10 off bytes then
          forward C i b (pc + 1) e c o l' k' live (w64 s p ((tag + 14).toUInt64 ||| ((w <<< 8) ||| (r <<< 16)).toUInt64 ||| ((off &&& 0xFFFF).toUInt64 <<< 32))) F X T B
        else
          let s := w64 s p (withOff (withDst (if tag == 8 then withSrc lo r else lo) base) off)
          if C.r10Win then forward C i b (pc + 1) e c o l' k' (live ||| 1024) s F X (access T (live &&& 1024 != 0) pc 10 off bytes) B
          else forward C i b (pc + 1) e c o l' k' live s F X T B
      else
        let s := if base == d && off == off0 && (tag == 9 || r == r0) then s else w64 s p (withOff (withDst (if tag == 8 then withSrc lo r else lo) base) off)
        if base < 10 then forward C i b (pc + 1) e c o 0 0 (live ||| bitR base) s F X (access T (live &&& bitR base != 0) pc base off bytes) B
        else forward C i b (pc + 1) e c o 0 0 live s F X T B
    else if tag - 11 < 4 then
      if c == 0 then forward C i b (pc + 1) e c o l k live s F X T B else
        let d' := copyOf c d
        let lo' := if d' == d then lo else withDst lo d'
        let lo' := if tag &&& 1 == 1 then lo' else let r := srcOf lo; let r' := copyOf c r; if r' == r then lo' else withSrc lo' r'
        forward C i b (pc + 1) e c o l k live (if lo' == lo then s else w64 s p lo') F X T B
    else if tag == 10 || tag == 19 then forward C i b (pc + 1) e c o l k live s F X T B
    else -- a call or a return
      forward C i b (pc + 1) e 0 0 0 0 live s F X T B
  else
    -- the run table, then the block's facts, then the next block of the order that has not been walked
    let nc := r32 T 4
    let T := if nc == 0 then T else assign (r32 T 0) 0 none32 none32 T
    let s := if nc == 0 then s else windows T nc 0 s
    let T := if nc == 0 then T else w64 T 0 0
    let some_ := (c ||| o ||| l ||| k) != 0
    let p := X.size.toUInt32
    let X := if some_ then leave X F c o l k else X
    let B := if e == 0 then B else
      let x := fld B b 28
      if some_ then put (put B b 16 p) b 28 (x ||| 48) else put B b 28 (x ||| 16)
    if i < C.nb then
      let b := r32 C.order (i <<< 2)
      let w := fld B b 28
      if b < C.nb && w &&& 16 == 0 then
        let how := entry C B b w
        if how == 0 then forward C (i + 1) b (fld B b 0) (fld B b 4) 0 0 0 0 0 s F X T B
        else
          let p := recOf B (fld B b 20)
          let F := if how == 1 then carry F X p else join F X p (recOf B (fld B b 24))
          forward C (i + 1) b (fld B b 0) (fld B b 4) (r64 F 0) (r64 F 8) (r64 F 16) (r64 F 24) 0 s F X T B
      else forward C (i + 1) b 0 0 0 0 0 0 0 s F X T B
    else ⟨s, B⟩
termination_by outIn (C.nb.toNat - i.toNat) (e.toNat - pc.toNat)
decreasing_by
  all_goals first
    | with_reducible exact in_lt (up_one ‹pc < e›)
    | with_reducible exact out_lt (up_one ‹i < C.nb›) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (UInt32.toNat_lt _))
    | with_reducible exact in_lt (up_wide ‹pc < e›)

/-! ## 4. Liveness -/

/-- What an operation does to registers: 1 reads `dst`, 2 reads `src`, 4 writes `dst`, 8 has no other effect, 16 reads r10, 32 the rest of the walk has to look. -/
def effectOf (tag op : Nat) : UInt8 :=
  match tag with
  | 0 => 0      -- the second half of an `lddw`: what is live behind it is live in front of it
  | 1 => if op == 11 then 12 else if op == 3 || op == 9 || op == 13 || op == 14 then 5 else 13
  | 2 => if op == 11 then 14 else if op == 8 then 13 else if op == 3 || op == 9 || op == 13 || op == 14 then 7 else 15
  | 3 => if op == 11 then 12 else if op == 3 || op == 9 || (13 ≤ op && op ≤ 17) then 5 else 13
  | 4 => if op == 11 then 14 else if op == 8 then 13 else if op == 3 || op == 9 || (13 ≤ op && op ≤ 17) then 7 else 15
  | 5 => 13
  | 6 => 4
  | 7 | 25 => 6
  | 8 | 26 => 3
  | 9 | 27 => 1
  | 19 => 0
  | 20 => 16
  | 21 => 20
  | 22 => 17
  | 23 => 16
  | 24 => 1
  | _ => 32
def effects : ByteArray := ByteArray.mk (tableOf 1024 fun i => effectOf (i % 32) (i / 32))
theorem effects_eq : effects = ByteArray.mk (Array.ofFn (n := 1024) fun i => effectOf (i.val % 32) (i.val / 32)) := congrArg ByteArray.mk (tableOf_eq ..)

/-- 0 behind the last slot: the table ends in a few words that nobody writes, and a read behind its end is 0. -/
@[inline] def liveAt (L : ByteArray) (q : UInt32) : UInt32 := (r16 L (q <<< 1)).toUInt32

/-- What is live in front of the branch, call or return at `pc`. -/
@[inline] def atEnd (s E L : ByteArray) (pc out : UInt32) (lo : UInt64) : UInt32 :=
  let tag := tagOf lo
  if tag == 10 then liveAt L (target pc lo)
  else if tag - 11 < 4 then
    (liveAt L (target pc lo) ||| out ||| bitR (dstOf lo) ||| (if tag &&& 1 == 1 then 0 else bitR (srcOf lo))) &&& 0x7FF
  else if tag == 15 then
    let c := (r64 s ((pc <<< 4) + 8)).toUInt32
    -- no block starts at the second half of an `lddw`, so nobody would tell of a change there
    if (c <<< 4).toNat < s.size && tagOf (r64 s (c <<< 4)) == 0 then 0x7FF else 0x7C0 ||| liveAt L c
  else if tag == 18 then (r8 E 1024).toUInt32
  else 0x7FF

/-- Every place whose liveness the last slot `q` of a block reads has something live. Such a place is in a block that has been walked, or in no block at all: no other
    walk of `backward` changes it. -/
@[inline] def ready (s L : ByteArray) (q out : UInt32) : Bool :=
  let lo := r64 s (q <<< 4)
  let tag := tagOf lo
  if tag - 11 < 4 then out != 0 && liveAt L (target q lo) != 0
  else if tag == 10 then liveAt L (target q lo) != 0
  else if tag == 15 then liveAt L (r64 s ((q <<< 4) + 8)).toUInt32 != 0
  else tag - 16 < 3 || out != 0

@[inline] def through (e : UInt8) (lo : UInt64) (out : UInt32) : UInt32 :=
  let d := bitR (dstOf lo)
  let e := e.toUInt32
  ((out &&& ~~~(if e &&& 4 != 0 then d else 0)) ||| (if e &&& 1 != 0 then d else 0) ||| (if e &&& 2 != 0 then bitR (srcOf lo) else 0) ||| ((e &&& 16) <<< 6)) &&& 0x7FF

structure Lives where
  L : ByteArray
  dead : ByteArray
  B : ByteArray
  wait : UInt32     -- the first block that read what was not known yet, plus one; the next one is in its word 24
  deriving Inhabited, DecidableEq

/-- The slots of a block in front of `pc`, last first, down to `first`; then the blocks in front of place `i` of the order. So a block comes behind all it goes to and calls,
    but for cycles; one that goes to a place where nothing is live yet waits. `out` is live in front of `pc`. -/
def backward (s E order : ByteArray) (nb i first pc out : UInt32) (L dead B : ByteArray) (wait : UInt32) : Lives :=
  if hp : pc ≤ first then
    if hi : i = 0 then ⟨L, dead, B, wait⟩ else
      let i := i - 1
      let b := r32 order (i <<< 2)
      let x := fld B b 28
      if b ≥ nb || x &&& 128 != 0 then backward s E order nb i 0 0 0 L dead B wait else
      let se := ends B b
      let e := hi32 se
      let first := se.toUInt32
      let out := liveAt L e
      if ready s L (e - 1) out then backward s E order nb i first e out L dead (put B b 28 (x ||| 128)) wait
      else backward s E order nb i first e out L dead (w64 B ((b <<< 5) + 24) (wait.toUInt64 ||| ((x ||| 192).toUInt64 <<< 32))) (b + 1)
  else
    let pc := pc - 1
    let lo := r64 s (pc <<< 4)
    let e := r8 E (((lo.toUInt32 >>> 3) &&& 0x3E0) ||| (lo.toUInt32 &&& 31))
    if e < 32 then
      if e &&& 8 != 0 && out &&& bitR (dstOf lo) == 0 && dstOf lo < 10 then
        backward s E order nb i first pc out (w16 L (pc <<< 1) out.toUInt16) (Trjitt.Backend.X64CodeBuf.pushLe64Fast dead pc.toUInt64) B wait
      else
        let v := through e lo out
        backward s E order nb i first pc v (w16 L (pc <<< 1) v.toUInt16) dead B wait
    else
      let v := atEnd s E L pc out lo
      backward s E order nb i first pc v (w16 L (pc <<< 1) v.toUInt16) dead B wait
termination_by outIn i.toNat pc.toNat
decreasing_by all_goals first | exact out_lt (down_one hi) (UInt32.toNat_lt _) | exact in_lt (down_past hp)

/-- A block whose end changed, from `pc` back to its start or to where nothing changes. -/
def again (s E : ByteArray) (start pc out : UInt32) (L : ByteArray) : ByteArray :=
  if hp : pc ≤ start then L else
    let pc := pc - 1
    let lo := r64 s (pc <<< 4)
    let e := r8 E (((lo.toUInt32 >>> 3) &&& 0x3E0) ||| (lo.toUInt32 &&& 31))
    let v := if e &&& 8 != 0 && out &&& bitR (dstOf lo) == 0 && dstOf lo < 10 then out else through e lo out
    if v == (r16 L (pc <<< 1)).toUInt32 then L else again s E start pc v (w16 L (pc <<< 1) v.toUInt16)
termination_by pc.toNat
decreasing_by all_goals exact down_past ‹_›

/-- Block `b` looks again, unless it is about to. -/
@[inline] def look (B : ByteArray) (wait b : UInt32) (k : ByteArray → UInt32 → ByteArray) : ByteArray :=
  let x := fld B b 28
  if x &&& 64 != 0 then k B wait else k (w64 B ((b <<< 5) + 24) (wait.toUInt64 ||| ((x ||| 64).toUInt64 <<< 32))) (b + 1)

/-- A table of the size of `L` in which every register is live at every slot; the words behind the last slot stay 0. -/
@[noinline] def allLive (L : ByteArray) : ByteArray := ByteArray.mk (Array.ofFn (n := L.size) fun i => if L.size ≤ i.val + 48 then 0 else if i.val % 2 = 0 then 255 else 7)

/-- Takes blocks that wait until there is none. `h`: one more than a block that branches to one whose start has changed, 0 for none. Each start changes at most eleven times, so `fuel`
    is there for the proof that this ends; if it did not last, everything would count as live. -/
def settle (s E H : ByteArray) (nb fuel h wait : UInt32) (B L : ByteArray) : ByteArray :=
  if hf : fuel = 0 then allLive L
  else if h - 1 < nb then look B wait (h - 1) fun B wait => settle s E H nb (fuel - 1) (r32 H (((h - 1) <<< 3) + 4)) wait B L
  else if h != 0 then allLive L
  else if wait == 0 then L else
    let b := wait - 1
    let x := fld B b 28
    let wait := fld B b 24
    let B := put B b 28 (x &&& 0xFFFFFFBF)
    let e := fld B b 4
    let first := fld B b 0
    let q := e - 1
    let lo := r64 s (q <<< 4)
    let out := liveAt L e
    let f := r8 E (((lo.toUInt32 >>> 3) &&& 0x3E0) ||| (lo.toUInt32 &&& 31))
    let v := if f ≥ 32 then atEnd s E L q out lo else
      if f &&& 8 != 0 && out &&& bitR (dstOf lo) == 0 && dstOf lo < 10 then out else through f lo out
    if v == (r16 L (q <<< 1)).toUInt32 then settle s E H nb (fuel - 1) 0 wait B L
    else
      let old := r16 L (first <<< 1)
      let L := again s E first q v (w16 L (q <<< 1) v.toUInt16)
      if r16 L (first <<< 1) == old then settle s E H nb (fuel - 1) 0 wait B L
      else
        let h := r32 H (b <<< 3)
        if b == 0 then settle s E H nb (fuel - 1) h wait B L else
          let t := fld B (b - 1) 28 >>> 16
          -- a jump to the slot behind it is in no list
          if t - 15 < 4 || (t == 10 && off16 (r64 s ((first - 1) <<< 4)) != 0) then settle s E H nb (fuel - 1) h wait B L
          else look B wait (b - 1) fun B wait => settle s E H nb (fuel - 1) h wait B L
termination_by fuel.toNat
decreasing_by all_goals exact down_one ‹_›

/-- The first `k` definitions of the list go, where nothing reads them. -/
def bury (dead L : ByteArray) (k : UInt32) (s : ByteArray) : ByteArray :=
  if h : k = 0 then s
  else
    let q := r32 dead ((k - 1) <<< 3)
    if liveAt L (q + 1) &&& bitR (dstOf (r64 s (q <<< 4))) == 0 then bury dead L (k - 1) (w64 (w64 s (q <<< 4) 0x0113) ((q <<< 4) + 8) 0)
    else bury dead L (k - 1) s
termination_by k.toNat
decreasing_by all_goals exact down_one h

/-! ## 5. Chains of compared loads -/

/-- The load at slot `q`: 0 if it is none for a chain, else base and offset with bit 63. -/
@[inline] def loadAt (s : ByteArray) (q : UInt32) : UInt64 :=
  let lo := r64 s (q <<< 4)
  if lo &&& 0xFFFF0000000000FF == 25 then (1 <<< 63) ||| ((srcOf lo).toUInt64 <<< 32) ||| (offOf lo).toUInt64 else 0
@[inline] def fitsG (a b : UInt64) : Bool := (a >>> 32) == (b >>> 32) && (b.toUInt32 - a.toUInt32) ≤ 120
@[inline] def rebase (s : ByteArray) (q : UInt32) (first : UInt64) (ws : UInt32) : ByteArray :=
  let lo := r64 s (q <<< 4)
  let delta := (offOf lo - first.toUInt32) &&& 0xFFFF
  w64 s (q <<< 4) ((lo &&& 0x0000FFFFFFFFFEFF) ||| (ws <<< 8).toUInt64 ||| (delta.toUInt64 <<< 48))
@[inline] def rebase2 (s : ByteArray) (q : UInt32) (a b : UInt64) : ByteArray := let s := rebase s q a 0; if b == 0 then s else rebase s (q + 1) b 1

/-- Blocks from `b` on. The last group began at `gpc` with loads `ga` and `gb`, and a branch at `next - 1` ended it (0: there is none); `linked`: it has been rewritten. -/
def chains (B : ByteArray) (nb b next gpc : UInt32) (ga gb : UInt64) (linked : Bool) (s : ByteArray) : ByteArray :=
  if b < nb then
    let tag := fld B b 28 >>> 16
    if tag - 11 < 4 || tag == 18 then
      let q := fld B b 4 - 1
      let y := if q == 0 then 0 else loadAt s (q - 1)
      if y == 0 then chains B nb (b + 1) next gpc ga gb linked s else
        let x := if q < 2 then 0 else loadAt s (q - 2)
        let two := x != 0 && (x >>> 32) != (y >>> 32)
        let pc := if two then q - 2 else q - 1
        let a := if two then x else y
        let c := if two then y else 0
        if next != 0 && pc == next && fitsG ga a && (if gb == 0 then c == 0 else c != 0 && fitsG gb c) then
          let s := if linked then s else rebase2 s gpc ga gb
          let delta := rebase2 s pc ga gb
          chains B nb (b + 1) (if tag == 18 then 0 else q + 1) gpc ga gb true delta
        else chains B nb (b + 1) (if tag == 18 then 0 else q + 1) pc a c false s
    else chains B nb (b + 1) next gpc ga gb linked s
  else s
termination_by nb.toNat - b.toNat
decreasing_by all_goals exact up_one ‹_›

/-! ## 6. Macros -/

/-- By tag and operation of the first slot: 0 opens nothing, else an arm of `pick`. -/
def armOf (tag op : Nat) : UInt8 :=
  match tag with
  | 25 => 1
  | 26 => 2
  | 2 => if op == 11 then 3 else if op == 0 then 6 else if op == 1 then 7 else if op == 4 || op == 5 || op == 10 then 12 else 0
  | 4 => if op == 11 then 4 else if op == 0 || op == 1 || op == 4 || op == 5 || op == 10 then 12 else 0
  | 1 => if op == 11 then 5 else if op == 6 then 8 else if op == 7 then 9 else if op == 3 || op == 9 then 10
         else if op == 0 || op == 1 || op == 4 || op == 5 || op == 10 then 12 else 0
  | 3 => if op == 11 then 5 else if op == 3 || op == 9 then 11 else if op == 0 || op == 1 || op == 4 || op == 5 || op == 10 then 12 else 0
  | 12 => 13
  | 11 => 14
  | _ => 0
def arms : ByteArray := ByteArray.mk (tableOf 1024 fun i => armOf (i % 32) (i / 32))
theorem arms_eq : arms = ByteArray.mk (Array.ofFn (n := 1024) fun i => armOf (i.val % 32) (i.val / 32)) := congrArg ByteArray.mk (tableOf_eq ..)

/-- What the macros read. `D`: a byte a slot, 0 where one edge leads in and nothing else; else bits 0 to 1 the degree with its lowest bit turned round, 4 a public start. -/
structure Env where
  L     : ByteArray
  D     : ByteArray
  n     : UInt32
  swap  : Bool
  pqr   : Bool
  callx : Bool

@[inline] def slot (s : ByteArray) (q : UInt32) : UInt64 := r64 s (q <<< 4)
@[inline] def immOf (s : ByteArray) (q : UInt32) : UInt32 := (r64 s ((q <<< 4) + 8)).toUInt32
@[inline] def dead (E : Env) (q r : UInt32) : Bool := liveAt E.L q &&& bitR r == 0
/-- One edge leads to each of the `m` slots behind `pc` (at most 8), and no public start is among them. -/
@[inline] def inner (E : Env) (pc m : UInt32) : UInt64 := r64 E.D (pc + 1) &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> (64 - 8 * m).toUInt64)
@[inline] def plain (E : Env) (pc m : UInt32) : Bool := inner E pc m == 0
/-- The same where branches inside the span are part of it: a public start matters only to `callx`. `at2`: the slot with two edges, 0 for none. -/
@[inline] def fork (E : Env) (pc m at2 : UInt32) : Bool :=
  (inner E pc m &&& (if E.callx then 0x0707070707070707 else 0x0303030303030303)) == (if at2 == 0 then 0 else (3 : UInt64) <<< ((at2 - 1) <<< 3).toUInt64)

@[inline] def macro_ (kind span cu : UInt32) (r0 r1 r2 r3 : UInt32) : UInt64 :=
  (29 ||| (kind <<< 8) ||| (span <<< 16) ||| (cu <<< 24)).toUInt64 ||| ((r0 ||| (r1 <<< 8) ||| (r2 <<< 16) ||| (r3 <<< 24)).toUInt64 <<< 32)
@[inline] def sh (k : UInt32) : Bool := k == 32 || k == 48 || k == 56
@[inline] def isMask (m : UInt32) : Bool := m != 0 && m < 0x80000000 && m &&& (m + 1) == 0
@[inline] def between (x lo hi : UInt32) : Bool := x - lo ≤ hi - lo

-- `a <|| b`: the first that is not 0
local macro a:term:51 " <|| " b:term:50 : term => `(let x := $a; if x != 0 then x else $b)

/-- `rot64Imm`, `rot32Imm`. `mov` accepts the copies, `K` is 0 for 64 bits and 2 for 32 (added to the tags). -/
@[noinline] def rot (E : Env) (s : ByteArray) (pc : UInt32) (a b : UInt64) (K : UInt32) : UInt64 :=
  let bits := if K == 0 then (64 : UInt32) else 32
  let kind := if K == 0 then (0 : UInt32) else 1
  let isMov := fun (x : UInt64) => keyOf x == 0x0B02 || (K == 2 && keyOf x == 0x0B04)
  let t := dstOf a
  let r := srcOf a
  let kb := keyOf b - K
  if !(isMov a && (kb == 0x0601 || kb == 0x0701) && dstOf b == t && t < 10) then 0 else
    let c := slot s (pc + 2)
    let other := if kb == 0x0601 then (0x0701 : UInt32) else 0x0601
    let i1 := immOf s (pc + 1)
    if isMov c then
      let d := slot s (pc + 3)
      let f := slot s (pc + 4)
      let i2 := immOf s (pc + 3)
      let kf := keyOf f - K
      if pc + 5 ≤ E.n && plain E pc 4 && srcOf c == r && r < 11 && dstOf c < 10 && keyOf d - K == other && dstOf d == dstOf c && (kf == 0x0402 || kf == 0x0A02) && dstOf f == dstOf c &&
          srcOf f == t && t != r && t != dstOf c && between i1 1 (bits - 1) && between i2 1 (bits - 1) && i1 + i2 == bits && dead E (pc + 5) t then
        macro_ kind 5 0x55 (dstOf c) r 0 0
      else 0
    else
      let f := slot s (pc + 3)
      let i2 := immOf s (pc + 2)
      let kf := keyOf f - K
      if pc + 4 ≤ E.n && plain E pc 3 && keyOf c - K == other && dstOf c == r && r < 10 && (kf == 0x0402 || kf == 0x0A02) && dstOf f == r && srcOf f == t && t != r &&
          between i1 1 (bits - 1) && between i2 1 (bits - 1) && i1 + i2 == bits && dead E (pc + 4) t then
        macro_ kind 4 0x44 r r 0 0
      else 0

/-- What starts with `mov d, r` and goes on with an operation on a constant. -/
@[noinline] def movThenImm (E : Env) (s : ByteArray) (pc : UInt32) (a b : UInt64) : UInt64 :=
  let d := dstOf a
  let r := srcOf a
  let kb := keyOf b
  if dstOf b != d || d ≥ 10 || r ≥ 11 then 0 else
  if kb == 0x0601 || kb == 0x0701 then
    rot E s pc a b 0 <||
    (let c := slot s (pc + 2)
     let kc := keyOf c
     let i1 := immOf s (pc + 1)
     if !(pc + 3 ≤ E.n && plain E pc 2) then 0
     else if kb == 0x0601 then
       if (kc == 0x0701 || kc == 0x0C01) && dstOf c == d && immOf s (pc + 2) == i1 && sh i1 then macro_ (if kc == 0x0701 then 7 else 8) 3 0x33 d r 0 0
       else if kc == 0x0002 && between i1 1 3 then
         if srcOf c == d && dstOf c != d && dstOf c < 10 && dead E (pc + 3) d then macro_ 10 3 0x33 (dstOf c) (dstOf c) r 0
         else if dstOf c == d && srcOf c != d && srcOf c < 11 then macro_ 10 3 0x33 d (srcOf c) r 0
         else 0
       else 0
     else
       let m := immOf s (pc + 2)
       if kc == 0x0501 && dstOf c == d && isMask m && between i1 1 63 && m.toUInt64 ≤ (0xFFFFFFFFFFFFFFFF : UInt64) >>> i1.toUInt64 then macro_ 9 3 0x33 d r 0 0 else 0)
  else if pc + 2 ≤ E.n && plain E pc 1 && d != r && (kb == 0x0001 || (kb == 0x0101 && !E.swap && immOf s (pc + 1) != 0x80000000)) then macro_ 11 2 0x22 d r 0 0
  else 0

@[noinline] def shl (E : Env) (s : ByteArray) (pc : UInt32) (a b : UInt64) : UInt64 :=
  let d := dstOf a
  let i1 := immOf s pc
  if !(pc + 2 ≤ E.n && plain E pc 1 && d < 10) then 0
  else if tagOf b == 1 then
    if (keyOf b == 0x0701 || keyOf b == 0x0C01) && dstOf b == d && immOf s (pc + 1) == i1 && sh i1 then macro_ (if keyOf b == 0x0701 then 7 else 8) 2 0x22 d d 0 0 else 0
  else if keyOf b == 0x0002 && srcOf b == d && dstOf b != d && dstOf b < 10 && between i1 1 3 && dead E (pc + 2) d then macro_ 10 2 0x22 (dstOf b) (dstOf b) d 0
  else 0

@[noinline] def shr (E : Env) (s : ByteArray) (pc : UInt32) (a b : UInt64) : UInt64 :=
  let d := dstOf a
  let i1 := immOf s pc
  let m := immOf s (pc + 1)
  if keyOf b == 0x0501 && dstOf b == d && d < 10 && pc + 2 ≤ E.n && plain E pc 1 && isMask m && between i1 1 63 && m.toUInt64 ≤ (0xFFFFFFFFFFFFFFFF : UInt64) >>> i1.toUInt64 then
    macro_ 9 2 0x22 d d 0 0 else 0

@[inline] def isZero (s : ByteArray) (x : UInt64) (q d : UInt32) : Bool := (keyOf x == 0x0B01 || keyOf x == 0x0B03) && dstOf x == d && immOf s q == 0
@[inline] def isBool (s : ByteArray) (x : UInt64) (q d : UInt32) : Bool := (keyOf x == 0x0B01 || keyOf x == 0x0B03) && dstOf x == d && immOf s q < 2
/-- `minus 1` as `viewDec1` takes it. -/
@[inline] def isDec (E : Env) (s : ByteArray) (x : UInt64) (q d : UInt32) : Bool :=
  dstOf x == d && ((keyOf x == 0x0001 && immOf s q == 0xFFFFFFFF) || (keyOf x == 0x0101 && immOf s q == 1 && !E.swap))
/-- A 64-bit compare and branch over `off` slots. -/
@[inline] def jumps (x : UInt64) (off : UInt32) : Bool := (tagOf x == 11 || tagOf x == 12) && off16 x == off
@[inline] def rhsOf (x : UInt64) : UInt32 := if tagOf x == 12 then srcOf x else 0
/-- `x` is `if p < q goto +off`. -/
@[inline] def below (x : UInt64) (p q off : UInt32) : Bool :=
  off16 x == off && ((keyOf x == 0x070C && dstOf x == p && srcOf x == q) || (keyOf x == 0x010C && dstOf x == q && srcOf x == p))
abbrev MOV : UInt32 := 0x0B02
abbrev SKIP1 : UInt64 := 0x000000010000000A

/-- `mov d, r; if .. goto +1; mov d, x`: minimum, maximum, select. -/
@[noinline] def movBranch (E : Env) (s : ByteArray) (pc : UInt32) (a b : UInt64) : UInt64 :=
  let c := slot s (pc + 2)
  let d := dstOf a
  let r := srcOf a
  let x := srcOf c
  if !(pc + 3 ≤ E.n && keyOf c == MOV && dstOf c == d && jumps b 1 && d < 10 && r < 11 && x < 11 && fork E pc 2 0) then 0
  else if d != x && below b r x 1 then macro_ 5 3 0x32 d r x 0
  else if d != x && below b x r 1 then macro_ 6 3 0x32 d r x 0
  else
    let lhs := dstOf b
    let rhs := rhsOf b
    if lhs < 11 && rhs < 11 && (d == r || (d != lhs && (tagOf b == 11 || d != rhs) && d != x)) then macro_ 2 3 0x32 d lhs r x else 0

/-- Saturating subtraction that starts with `mov d, a; sub d, b; if a >= b goto +1; mov d, 0`. -/
@[noinline] def satMov (E : Env) (s : ByteArray) (pc : UInt32) (a b : UInt64) : UInt64 :=
  let c := slot s (pc + 2)
  let d := dstOf a
  if keyOf b == 0x0102 && dstOf b == d && keyOf c == 0x020C && off16 c == 1 && dstOf c == srcOf a && srcOf c == srcOf b && pc + 4 ≤ E.n && fork E pc 3 0 &&
      isZero s (slot s (pc + 3)) (pc + 3) d && d < 10 && srcOf a < 11 && srcOf b < 11 && d != srcOf a && d != srcOf b then
    macro_ 4 4 0x43 d (srcOf a) (srcOf b) 0
  else 0

/-- `mov d, const` and a branch: saturating subtraction and a truth value. -/
@[noinline] def constBranch (E : Env) (s : ByteArray) (pc : UInt32) (a b : UInt64) : UInt64 :=
  let d := dstOf a
  let c := slot s (pc + 2)
  if d ≥ 10 then 0 else
  (if keyOf b == 0x070C && off16 b == 2 && keyOf c == MOV && pc + 4 ≤ E.n && immOf s pc == 0 then
     let f := slot s (pc + 3)
     if dstOf c == d && srcOf c == dstOf b && keyOf f == 0x0102 && dstOf f == d && srcOf f == srcOf b && dstOf b < 11 && srcOf b < 11 && d != dstOf b && d != srcOf b &&
        fork E pc 3 0 then macro_ 4 4 0x24 d (dstOf b) (srcOf b) 0 else 0
   else 0) <||
  (if jumps b 1 && pc + 3 ≤ E.n && isBool s a pc d && isBool s c (pc + 2) d && immOf s pc != immOf s (pc + 2) && dstOf b < 11 && rhsOf b < 11 && d != dstOf b &&
      (tagOf b == 11 || d != srcOf b) && fork E pc 2 0 then macro_ 3 3 0x32 d (dstOf b) (rhsOf b) 0 else 0)

@[noinline] def addCarry (E : Env) (s : ByteArray) (pc : UInt32) (a b : UInt64) : UInt64 :=
  let x := dstOf a
  let y := srcOf a
  if !(pc + 4 ≤ E.n && x < 10 && y < 11 && x != y) then 0 else
  let c := slot s (pc + 2)
  let f := slot s (pc + 3)
  if tagOf b == 12 then
    let hi := dstOf c
    let hs := srcOf f
    if keyOf b == 0x020C && off16 b == 1 && dstOf b == x && srcOf b == y && keyOf c == 0x0001 && immOf s (pc + 2) == 1 && keyOf f == 0x0002 && dstOf f == hi && hi < 10 && hs < 11 &&
        x != hi && x != hs && hi != hs && fork E pc 3 3 then macro_ 12 4 0x43 x hi y hs else 0
  else
    let hi := dstOf b
    let hs := srcOf b
    if keyOf b == 0x0002 && keyOf c == 0x020C && off16 c == 1 && dstOf c == x && srcOf c == y && keyOf f == 0x0001 && immOf s (pc + 3) == 1 && dstOf f == hi && hi < 10 && hs < 11 &&
        x != hi && x != hs && hi != y && fork E pc 3 0 then macro_ 12 4 0x43 x hi y hs else 0

@[noinline] def subBorrow (E : Env) (s : ByteArray) (pc : UInt32) (a b : UInt64) : UInt64 :=
  let hi := dstOf a
  let hs := srcOf a
  let x := dstOf b
  let y := srcOf b
  let f := slot s (pc + 3)
  if keyOf b == 0x020C && off16 b == 1 && pc + 4 ≤ E.n && isDec E s (slot s (pc + 2)) (pc + 2) hi && keyOf f == 0x0102 && dstOf f == x && srcOf f == y && x < 10 && hi < 10 && y < 11 &&
      hs < 11 && x != hi && hi != y && fork E pc 3 3 then macro_ 13 4 0x43 x hi y hs else 0

/-- A flag operation and a compare of its result with 0, where the result dies. -/
@[noinline] def flagBranch (E : Env) (s : ByteArray) (pc : UInt32) (a b : UInt64) : UInt64 :=
  let d := dstOf a
  let ta := tagOf a
  let r := if ta &&& 1 == 1 then 0 else srcOf a
  if tagOf b == (if ta ≤ 2 then 11 else 13) && dstOf b == d && immOf s (pc + 1) == 0 && opOf b != 3 && d < 10 && r < 11 && pc + 2 ≤ E.n && plain E pc 1 &&
      dead E (target (pc + 1) b) d && dead E (pc + 2) d then
    let flags := (if ta ≤ 2 then 0 else 1) ||| (if ta &&& 1 == 1 then 2 else 0) ||| (opOf b <<< 2)
    (28 ||| (opOf a <<< 8) ||| (flags <<< 16)).toUInt64 ||| ((off16 b ||| (d <<< 16) ||| (r <<< 24)).toUInt64 <<< 32)
  else 0

/-- What starts with a 64-bit compare and branch. -/
@[noinline] def branch (E : Env) (s : ByteArray) (pc : UInt32) (a b : UInt64) : UInt64 :=
  let lhs := dstOf a
  let rhs := rhsOf a
  let c := slot s (pc + 2)
  let kb := keyOf b
  if off16 a == 2 then
    if !(pc + 4 ≤ E.n && c == SKIP1 && fork E pc 3 0) then 0 else
    let f := slot s (pc + 3)
    let d := dstOf b
    if kb == MOV then
      if !(keyOf f == MOV && dstOf f == d && d < 10 && lhs < 11 && rhs < 11 && srcOf b < 11 && srcOf f < 11) then 0
      else if below a (srcOf f) (srcOf b) 2 then macro_ 5 4 0x32 d (srcOf f) (srcOf b) 0
      else if below a (srcOf b) (srcOf f) 2 then macro_ 6 4 0x32 d (srcOf f) (srcOf b) 0
      else macro_ 2 4 0x32 d lhs (srcOf f) (srcOf b)
    else if kb == 0x0B01 || kb == 0x0B03 then
      if keyOf a == 0x020C && immOf s (pc + 1) == 0 && d == lhs && keyOf f == 0x0102 && dstOf f == lhs && srcOf f == rhs && lhs < 10 && rhs < 11 then macro_ 4 4 0x32 lhs lhs rhs 0
      else if isBool s b (pc + 1) d && isBool s f (pc + 3) d && immOf s (pc + 1) != immOf s (pc + 3) && d < 10 && lhs < 11 && rhs < 11 then macro_ 3 4 0x32 d lhs rhs 0
      else 0
    else 0
  else if off16 a == 1 then
    if kb == MOV then
      let d := dstOf b
      let r := srcOf b
      if !(pc + 2 ≤ E.n && fork E pc 1 0 && d < 10 && lhs < 11 && rhs < 11 && r < 11) then 0
      else if below a d r 1 then macro_ 5 2 0x21 d d r 0
      else if below a r d 1 then macro_ 6 2 0x21 d d r 0
      else macro_ 2 2 0x21 d lhs d r
    else if keyOf a == 0x020C && pc + 4 ≤ E.n && keyOf c == 0x0102 && dstOf c == lhs && srcOf c == rhs then
      let f := slot s (pc + 3)
      let hi := dstOf f
      let hs := srcOf f
      if keyOf f == 0x0102 && isDec E s b (pc + 1) hi && lhs < 10 && hi < 10 && rhs < 11 && hs < 11 && lhs != hi && lhs != hs && hi != rhs && hi != hs && fork E pc 3 2 then
        macro_ 13 4 0x43 lhs hi rhs hs else 0
    else 0
  else 0

@[inline] def either (a b x : UInt64) : Bool := (dstOf x == dstOf a && srcOf x == dstOf b) || (dstOf x == dstOf b && srcOf x == dstOf a)
@[inline] def joinsTo (x y : UInt32) (z : UInt64) : Bool := (dstOf z == x && srcOf z == y) || (dstOf z == y && srcOf z == x)

/-- Two loads of eight bytes from one base, eight bytes apart in both offsets, through one window. -/
@[inline] def nextTo (a b : UInt64) : Bool :=
  opOf b == opOf a && opOf a >>> 1 == 3 && offOf b == offOf a + 8 && (b >>> 48) == (a >>> 48) + 8

/-- Thirty-two bytes compared at once. Slots `pc + 3 j ..`: two loads and their difference, gathered with `or`. -/
@[noinline] def key (E : Env) (s : ByteArray) (pc : UInt32) (a0 b0 : UInt64) : UInt64 :=
  let x0 := slot s (pc + 2)
  let a1 := slot s (pc + 3)
  if !(keyOf x0 == 0x0A02 && pc + 16 ≤ E.n && nextTo a0 a1 && srcOf a1 == srcOf a0 && opOf b0 >>> 1 == 3 && opOf b0 != opOf a0) then 0 else
  let b1 := slot s (pc + 4)
  let x1 := slot s (pc + 5)
  let o1 := slot s (pc + 6)
  let a2 := slot s (pc + 7)
  let b2 := slot s (pc + 8)
  let x2 := slot s (pc + 9)
  let o2 := slot s (pc + 10)
  let a3 := slot s (pc + 11)
  let b3 := slot s (pc + 12)
  let x3 := slot s (pc + 13)
  let o3 := slot s (pc + 14)
  let j := slot s (pc + 15)
  let ba := srcOf a0
  let bb := srcOf b0
  let ld := fun (x y : UInt64) => tagOf y == 25 && nextTo x y && srcOf y == srcOf x
  let ok := fun (ta tb acc : UInt32) => ta != ba && ta != bb && tb != ba && tb != bb && ta != tb && ta != acc && tb != acc && ta < 10 && tb < 10
  let off := pc + 16 + offOf j
  let to := if off ≥ 0x80000000 then 0 else off
  let regs := bitR (dstOf a0) ||| bitR (dstOf b0) ||| bitR (dstOf a1) ||| bitR (dstOf b1) ||| bitR (dstOf a2) ||| bitR (dstOf b2) ||| bitR (dstOf a3) ||| bitR (dstOf b3)
  if ld a0 a1 && ld a1 a2 && ld a2 a3 && ld b0 b1 && ld b1 b2 && ld b2 b3 && keyOf x1 == 0x0A02 && keyOf x2 == 0x0A02 && keyOf x3 == 0x0A02 && keyOf o1 == 0x0402 && keyOf o2 == 0x0402 && keyOf o3 == 0x0402 &&
      (keyOf j == 0x000B || keyOf j == 0x040B) && immOf s (pc + 15) == 0 && dstOf j == dstOf o3 && either a0 b0 x0 && either a1 b1 x1 && joinsTo (dstOf x0) (dstOf x1) o1 &&
      either a2 b2 x2 && joinsTo (dstOf o1) (dstOf x2) o2 && either a3 b3 x3 && joinsTo (dstOf o2) (dstOf x3) o3 && ba < 11 && bb < 11 &&
      ok (dstOf a0) (dstOf b0) 255 && ok (dstOf a1) (dstOf b1) (dstOf x0) && ok (dstOf a2) (dstOf b2) (dstOf o1) && ok (dstOf a3) (dstOf b3) (dstOf o2) &&
      inner E pc 8 == 0 && inner E (pc + 8) 7 == 0 && liveAt E.L to &&& regs == 0 && liveAt E.L (pc + 16) &&& regs == 0 then
    0xFF
  else 0

@[inline] def pair (E : Env) (pc : UInt32) (a b : UInt64) (load : Bool) : UInt64 :=
  if load then
    if nextTo a b && srcOf b == srcOf a && dstOf a != srcOf a && dstOf a != dstOf b && dstOf a < 10 && dstOf b < 10 && srcOf a < 11 && pc + 2 ≤ E.n && plain E pc 1 then
      macro_ 17 2 0x22 (opOf a &&& 1) (dstOf a) (dstOf b) 0 else 0
  else
    if nextTo a b && dstOf b == dstOf a && dstOf a < 11 && srcOf a < 11 && srcOf b < 11 && pc + 2 ≤ E.n && plain E pc 1 then macro_ 18 2 0x22 (opOf a &&& 1) (srcOf a) (srcOf b) 0 else 0

/-- The low word of the operation that goes to `pc`, or 0. The slots behind it stay as they are. -/
@[noinline] def pick (E : Env) (s : ByteArray) (pc arm : UInt32) (a b : UInt64) : UInt64 :=
  let tb := tagOf b
  if arm == 3 then
    if tb == 1 then movThenImm E s pc a b
    else if tb == 2 then satMov E s pc a b
    else if tb == 3 then rot E s pc a b 2
    else if tb - 11 < 2 then movBranch E s pc a b
    else 0
  else if arm == 14 then if tb - 1 < 3 then branch E s pc a b else 0
  else if arm == 13 then if tb - 1 < 3 then branch E s pc a b else 0
  else if arm == 12 then if tb == 11 || tb == 13 then flagBranch E s pc a b else 0
  else if arm == 5 then if tb - 11 < 2 then constBranch E s pc a b else 0
  else if arm == 1 then if tb == 25 then key E s pc a b <|| pair E pc a b true else 0
  else if arm == 2 then if tb == 26 then pair E pc a b false else 0
  else if arm == 6 then if tb == 11 || tb == 13 then flagBranch E s pc a b else if tb == 12 || tb == 2 then addCarry E s pc a b else 0
  else if arm == 7 then if tb == 11 || tb == 13 then flagBranch E s pc a b else if tb == 12 then subBorrow E s pc a b else 0
  else if arm == 8 then if tb - 1 < 2 then shl E s pc a b else 0
  else if arm == 9 then if tb == 1 then shr E s pc a b else 0
  else if arm == 4 then if tb == 3 then rot E s pc a b 2 else 0
  else -- a quotient or a remainder by a constant
    if dstOf a < 10 && immOf s pc != 0 then macro_ (if arm == 10 then 14 else 15) 1 0x11 (dstOf a) 0 0 0 else 0

@[inline] def two (a b : UInt32) : UInt64 := a.toUInt64 ||| (b.toUInt64 <<< 32)
def ones32 (m k : UInt32) : UInt32 := if h : m = 0 then k else ones32 (m >>> 1) (k + 1)
termination_by m.toNat
decreasing_by exact half_lt h
/-- The high word that goes with it. -/
@[noinline] def high (E : Env) (s : ByteArray) (pc : UInt32) (a m : UInt64) : UInt64 :=
  if tagOf m == 28 then two (if tagOf a &&& 1 == 1 then immOf s pc else 0) 0 else
  let kind := opOf m
  let span := dstOf m
  if kind == 11 then let b := slot s (pc + 1); two (if keyOf b == 0x0001 then immOf s (pc + 1) else 0 - immOf s (pc + 1)) 0
  else if kind == 17 || kind == 18 then two (a >>> 48).toUInt32 0
  else if kind == 7 || kind == 8 then two (64 - immOf s (pc + span - 1)) 0
  else if kind == 10 then two (immOf s (pc + span - 2)) 0
  else if kind == 9 then two (immOf s (pc + span - 2)) (ones32 (immOf s (pc + span - 1)) 0)
  else if kind == 2 || kind == 3 then
    let q := if tagOf a - 11 < 2 then pc else pc + 1
    let j := slot s q
    let isImm := tagOf j == 11
    let head := opOf j ||| (if isImm then 256 else 0)
    let rest := if kind == 2 then rhsOf j <<< 16
      else
        let yes := if q == pc then immOf s (pc + 3) else immOf s pc
        if yes == 1 then 0 else 0x10000
    two (head ||| rest) (if isImm then immOf s q else 0)
  else if kind < 2 then two (if opOf (slot s (pc + 1)) == 6 then immOf s (pc + 1) else immOf s (pc + span - 2)) 0
  else if kind == 14 then two ((if opOf a == 9 then 1 else 0) ||| (if E.pqr then 2 else 0)) (immOf s pc)
  else if kind == 15 then two (if opOf a == 9 then 1 else 0) (immOf s pc)
  else 0

@[inline] def clearBit (t : ByteArray) (i : UInt32) : ByteArray := let k := i >>> 3; w8 t k (r8 t k &&& ~~~((1 : UInt8) <<< (i &&& 7).toUInt8))
def clearSpan (entry pc m : UInt32) (t : ByteArray) : ByteArray :=
  if h : m = 0 then t else clearSpan entry pc (m - 1) (if pc + m == entry then t else clearBit t (pc + m))
termination_by m.toNat
decreasing_by exact down_one ‹_›

structure Done where
  s : ByteArray
  lead : ByteArray
  deriving Inhabited, DecidableEq

/-- A rule is asked at each slot that opens one. What a rule takes, the walk goes over. -/
def macros (E : Env) (A : ByteArray) (entry pc : UInt32) (a : UInt64) (s lead : ByteArray) : Done :=
  if hp : pc < E.n then
    let b := slot s (pc + 1)
    let arm := r8 A (((a.toUInt32 >>> 3) &&& 0x3E0) ||| (a.toUInt32 &&& 31))
    if arm == 0 then macros E A entry (pc + 1) b s lead
    else
      let m := pick E s pc arm.toUInt32 a b
      if m == 0 then macros E A entry (pc + 1) b s lead
      else if m == 0xFF then
        -- the key comparison
        let j := slot s (pc + 15)
        let m := macro_ 16 16 0 (opOf a &&& 1) (opOf b &&& 1) (if opOf j == 4 then 1 else 0) 0
        let hi := two ((a >>> 48).toUInt32 ||| ((b >>> 48).toUInt32 <<< 16)) (off16 j)
        let q := pc + 16
        let s := w64 (w64 s (pc <<< 4) m) ((pc <<< 4) + 8) hi
        if hq : pc < q then macros E A entry q (slot s q) s lead else ⟨s, lead⟩
      else
        let hi := high E s pc a m
        let span := if tagOf m == 28 then 2 else dstOf m
        let kind := opOf m
        let lead := if tagOf m == 29 && !E.callx && ((kind - 2 < 5) || kind == 12 || kind == 13) then clearSpan entry pc (span - 1) lead else lead
        let q := pc + span
        let s := w64 (w64 s (pc <<< 4) m) ((pc <<< 4) + 8) hi
        if hq : pc < q then macros E A entry q (slot s q) s lead else ⟨s, lead⟩
  else ⟨s, lead⟩
termination_by E.n.toNat - pc.toNat
decreasing_by all_goals first | exact up_to hp hq | exact up_one hp

structure Degrees where
  D    : ByteArray
  seen : UInt32      -- bit 128: liveness has been over every block
  deriving Inhabited, DecidableEq

/-- `D` of `Env`, for each start of a block. -/
def degrees (B : ByteArray) (nb b seen : UInt32) (D : ByteArray) : Degrees :=
  if b < nb then
    let w := fld B b 28
    degrees B nb (b + 1) (seen &&& w) (w8 D (fld B b 0) (((w &&& 3) ^^^ 1) ||| (w &&& 4)).toUInt8)
  else ⟨D, seen⟩
termination_by nb.toNat - b.toNat
decreasing_by exact up_one ‹_›

/-- How many bits the first `k` words of `v` have. -/
def bits (v : ByteArray) (k m : UInt32) : UInt32 :=
  if h : k = 0 then m else
    let w := r64 v ((k - 1) <<< 3)
    let a := w - ((w >>> 1) &&& 0x5555555555555555)
    let b := (a &&& 0x3333333333333333) + ((a >>> 2) &&& 0x3333333333333333)
    bits v (k - 1) (m + ((((b + (b >>> 4)) &&& 0x0F0F0F0F0F0F0F0F) * 0x0101010101010101) >>> 56).toUInt32)
termination_by k.toNat
decreasing_by exact down_one h

/-- A buffer of its own, of `size` bytes and `8 k` more: with one size for two buffers the compiler makes one and copies it. -/
@[noinline] def fresh (size k : UInt32) : ByteArray := zeroByteArray (size + (k <<< 3)).toNat

/-- Whole words, so that the bit sets are walked by eight bytes. -/
@[inline] def setSize (n : UInt32) : UInt32 := ((n + 63) >>> 6) <<< 3

structure Tables where
  lead : ByteArray   -- the public entries
  B    : ByteArray
  H    : ByteArray
  nb   : UInt32
  main : UInt32      -- the block of the entry point
  deriving DecidableEq

/-- The blocks of a program with starts `v` and public entries `lead`, and the edges between them. `own`: a block of more than 1,023 slots may be cut. -/
def tables (n : UInt32) (hn : n.toNat < 2 ^ 27) (entry : UInt32) (slots raw : ByteArray) (own : Bool) (v lead : ByteArray) : Tables :=
  let words := setSize n >>> 3
  let v := merge lead words (setBit v 0)
  let room := bits v words 0 + 1
  let ⟨lead, ⟨num, B, nb, _⟩⟩ : ByteArray × Cut :=
    let r := cut v n hn 0 0 0 false (fresh (n <<< 2) 1) (fresh (room <<< 5) 2)
    if r.long && own then
      match split slots n 0 0 v lead with
      | ⟨v, lead⟩ => let room := bits v words 0 + 1; (lead, cut v n hn 0 0 0 false (fresh (n <<< 2) 12) (fresh (room <<< 5) 13))
    else (lead, r)
  let main := blockAt num n entry
  if (nb <<< 5) ≤ B.size.toUInt32 then
    match edges slots raw num lead n nb 0 (barrier B main) (fresh (nb <<< 3) 9) with
    | ⟨B, H⟩ => ⟨lead, B, H, nb, main⟩
  else ⟨lead, B, .empty, nb, main⟩

/-- The walks behind the first. `own`: the slots are what the text says, and the public entries come from them (`first.pub`); else they are `leaders`. -/
def walks (version : Version) (cfg : AgaveConfig) (entryPc : Nat) (n : UInt32) (hn : n.toNat < 2 ^ 27) (slots leaders raw : ByteArray) (own : Bool) (first : Starts) : Done :=
  match first with
  | ⟨v, u, flags⟩ =>
    let callx := flags &&& 2 != 0
    let entry := entryPc.toUInt32
    match tables n hn entry slots raw own v (if callx && own then setBit (setBit u 0) entry else leaders.copySlice 0 (fresh (setSize n) 11) 0 leaders.size) with
    | ⟨lead, B, H, nb, main⟩ =>
      if H.size == 0 then ⟨slots, leaders⟩ else
      let ⟨B, st, sp⟩ : Order := if main == none32 then ⟨B, fresh ((nb <<< 2) + 4) 3, 0⟩ else ⟨put B main 28 (fld B main 28 ||| 8), w32 (fresh ((nb <<< 2) + 4) 3) 0 (main <<< 1), 1⟩
      match dfs nb ((nb <<< 2) + 4) 0 B st (fresh ((nb <<< 2) + 4) 4) sp nb with
      | ⟨B, order, _⟩ =>
        let C : Ctx := { order, nb, least := (FusedPipeline.frameMin version cfg).toInt32.toUInt32, manual := version.manualStackFrameBump, r10Win := !cfg.enableStackFrameGaps, swap := version.swapSubImm, callx }
        match forward C 0 0 0 0 0 0 0 0 0 slots (fresh 144 5) (ByteArray.emptyWithCapacity 65536) .empty B with
        | ⟨s, B⟩ =>
          let T := effects.push (if flags &&& 3 != 0 then 0x3F else 1)
          match backward s T order nb nb 0 0 0 (fresh (n <<< 1) 6) (ByteArray.emptyWithCapacity 4096) B 0 with
          | ⟨L, dead, B, wait⟩ =>
            match degrees B nb 0 0xFFFFFFFF (fresh (n + 16) 7) with
            | ⟨D, seen⟩ =>
              let s := chains B nb 0 0 0 0 0 false s
              let L := if seen &&& 128 == 0 then allLive L else settle s T H nb 0xFFFFFFFF 0 wait B L
              let s := bury dead L (dead.size.toUInt32 >>> 3) s
              let E : Env := { L, D, n, swap := version.swapSubImm, pqr := version.enablePqr, callx }
              macros E arms entry 0 (slot s 0) s (lead.extract 0 leaders.size)

/-- What the walks rely on. The back ends are specified below 2^23 slots. -/
def fits (p : PackedIrProg) : Bool :=
  p.numSlots < 2 ^ 24 && p.slots.size == 16 * p.numSlots && p.numSlots != 0 && p.leaders.numBits == p.numSlots && p.leaders.bytes.size == (p.numSlots + 7) / 8 && p.entryPc < p.numSlots && p.isLeader p.entryPc

/-- For a program whose slots are its text's (`own`): the public entries come from the slots. What the walks do not take comes back as it is. -/
def run (p : PackedIrProg) : PackedIrProg :=
  if h : p.numSlots < 2 ^ 27 ∧ fits p = true then
    let n := p.numSlots.toUInt32
    have hn : n.toNat < 2 ^ 27 := by rw [SlabCursor.toUInt32_toNat h.1]; exact h.1
    let first := starts p.slots p.cfg.textVaddr n 0 0 (fresh (setSize n) 0) (fresh (setSize n) 8)
    if first.flags &&& 4 != 0 then p else
      match p with
      | ⟨version, cfg, entryPc, numSlots, slots, ⟨h, bytes⟩, rawText⟩ =>
        match walks version cfg entryPc n hn slots bytes .empty true first with
        | ⟨s, lead⟩ => ⟨version, cfg, entryPc, numSlots, s, ⟨h, lead⟩, rawText⟩
  else p

/-- `starts` for a program whose slots need not be its text's: it may hold `nop`, and a block starts behind each call of the text. -/
def startsAny (s raw : ByteArray) (n pc flags : UInt32) (v : ByteArray) : Starts :=
  if pc < n then
    let lo := r64 s (pc <<< 4)
    let tag := tagOf lo
    let v := if textCall raw pc then setBit v (pc + 1) else v
    if tag - 1 < 5 || tag - 7 < 3 || tag == 19 then startsAny s raw n (pc + 1) flags v
    else if tag - 10 < 5 then startsAny s raw n (pc + 1) flags (setBit (setBit v (pc + 1)) (target pc lo))
    else if tag == 6 then if pc + 1 < n && tagOf (r64 s ((pc + 1) <<< 4)) == 0 then startsAny s raw n (pc + 2) flags v else ⟨v, .empty, 4⟩
    else if tag == 15 then
      let t := (r64 s ((pc <<< 4) + 8)).toUInt32
      startsAny s raw n (pc + 1) (flags ||| 1) (if t < n && tagOf (r64 s (t <<< 4)) != 0 then setBit (setBit v (pc + 1)) t else setBit v (pc + 1))
    else if tag - 16 < 3 then startsAny s raw n (pc + 1) (if tag == 17 then flags ||| 2 else flags) (setBit v (pc + 1))
    else ⟨v, .empty, 4⟩
  else ⟨v, .empty, flags⟩
termination_by n.toNat - pc.toNat
decreasing_by all_goals first | exact up_one ‹_› | (rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact up_two ‹_› h.1)

/-- The two words are what `encodeSlot` makes of the operation, no register is above 15 (a `callx` may name none), and the operation is one that a frontend or the specializer writes. The walks
    read raw words, and shift by a register's number. -/
def plainSlot (w : UInt64 × UInt64) : Bool :=
  (IrOpView.decodeSlot w.1 w.2).encodeSlot == w && (tagOf w.1 == 17 || (tagOf w.1 ≤ 19 && w.1 &&& 0xF0F00000 == 0))
/-- All slots below `k` are plain. -/
def plainTo (p : PackedIrProg) : Nat → Bool
  | 0 => true
  | k + 1 => if plainSlot (p.getSlotRaw k) then plainTo p k else false

/-- The optimizer for any program. The public entries stay as they are. What the walks do not take comes back as it is. -/
def runAny (p : PackedIrProg) : PackedIrProg :=
  if h : p.numSlots < 2 ^ 27 ∧ (fits p && plainTo p p.numSlots) = true then
    let n := p.numSlots.toUInt32
    have hn : n.toNat < 2 ^ 27 := by rw [SlabCursor.toUInt32_toNat h.1]; exact h.1
    let first := startsAny p.slots p.rawText n 0 0 (fresh (setSize n) 0)
    if first.flags &&& 4 != 0 then p else
      match p with
      | ⟨version, cfg, entryPc, numSlots, slots, ⟨h, bytes⟩, rawText⟩ =>
        match walks version cfg entryPc n hn slots bytes rawText false first with
        | ⟨s, lead⟩ => ⟨version, cfg, entryPc, numSlots, s, ⟨h, lead⟩, rawText⟩
  else p

/-- The slots are what the text says, word for word. No export that lifts a text runs this test: `lifted_own`. -/
def own (p : PackedIrProg) : Bool := (DirectEntries.scan p p.numSlots 0 (BitSet.empty p.numSlots)).isSome && plainTo p p.numSlots

/-- **The optimizer of `Full`.** The one place that says which of the two entries a program gets. -/
def optimize (p : PackedIrProg) : PackedIrProg := if own p then run p else runAny p

end Trjitt.Ir.FlatOptimizer
