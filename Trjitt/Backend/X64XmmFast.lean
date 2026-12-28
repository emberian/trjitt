import Trjitt.Backend.X64XmmCerts
import Trjitt.Backend.X64CodeBuf

/-!
# The vector plan over one byte slab

`X64Xmm.plan` says what to keep in terms of lists: at most six window pointers, at most three frame slots, and the marks of the whole program. This
module walks the input once and resolves the recorded reads on a single owned byte array. It proves equality of the entire plan (`plan_eq_fast`).

* The registers name the entries. A register is taken in turn, so the list from the newest entry on is the ring of registers behind the next one, less
  those that are not in use (`Rep.wins`, `ringW_next`), and one mask says which these are. A slot where nothing happens is a test of two masks (`idle`).
* Only reads take three words. A mark without a read takes one, with a run length so an unused stretch can be skipped in one step. Behind a slice or at a label where nothing is kept, nothing can be needed, and
  there is no mark (`Good.idle`).
* Backward, a mask of the registers needed takes the place of the list of certificates: a register names its certificate (`Ok.inj`).

What the words cannot hold (a slice that ends beyond `2 ^ 31`, a window slot other than 0 and 1) leaves the empty slab, and `planFast` asks `plan`.
-/

namespace Trjitt.Backend.X64Xmm
namespace Flat

open Trjitt.Ir Trjitt.Sbpf Trjitt.FastByteSlab Trjitt.Backend.X64BlockRun

/-! ## 1. The slab

One byte array holds the state of the forward pass in its first 36 words followed by the marks, one or three double words each. -/

@[inline] def rd (b : ByteArray) (k : Nat) : UInt32 := baReadU32LE b (4 * k)
@[inline] def wr (b : ByteArray) (k : Nat) (v : UInt32) : ByteArray := baWriteU32LE b (4 * k) v
@[inline] def rq (b : ByteArray) (q : Nat) : UInt64 := baReadU64LE b (8 * q)
@[inline] def push (b : ByteArray) (v : UInt64) : ByteArray := X64CodeBuf.pushLe64Fast b v

@[simp] theorem wr_size (b : ByteArray) (k : Nat) (v : UInt32) : (wr b k v).size = b.size := baWriteU32LE_size ..

@[simp] theorem push_size (b : ByteArray) (v : UInt64) : (push b v).size = b.size + 8 := by
  simp only [push, X64CodeBuf.pushLe64Fast, ByteArray.size_push]

theorem rd_wr {b : ByteArray} {k : Nat} (h : 4 * k + 4 ≤ b.size) (v : UInt32) : rd (wr b k v) k = v := baReadU32LE_write_self _ _ _ h

theorem rd_wr_ne {b : ByteArray} {j k : Nat} (h : j ≠ k) (v : UInt32) : rd (wr b j v) k = rd b k :=
  baReadU32LE_write_disjoint _ _ _ _ (by omega)

/-- A double word is what its bytes are. -/
theorem rq_congr {b c : ByteArray} {o : Nat} (hb : o + 8 ≤ b.size) (hc : o + 8 ≤ c.size) (h : ∀ k, k < 8 → b.get! (o + k) = c.get! (o + k)) :
    baReadU64LE b o = baReadU64LE c o := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  unfold baReadU64LE baReadU32LE
  simp only [hb, hc, show o + 4 ≤ b.size by omega, show o + 4 ≤ c.size by omega,
    ↓reduceIte, Nat.add_assoc, Nat.reduceAdd]
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem rd_congr {b c : ByteArray} {o : Nat} (hb : o + 4 ≤ b.size) (hc : o + 4 ≤ c.size) (h : ∀ k, k < 4 → b.get! (o + k) = c.get! (o + k)) :
    baReadU32LE b o = baReadU32LE c o := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  unfold baReadU32LE
  simp only [hb, hc, ↓reduceIte]
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3]

theorem rq_wr {b : ByteArray} {j q : Nat} (h : j < 36) (h' : 18 ≤ q) (v : UInt32) : rq (wr b j v) q = rq b q := by
  unfold rq
  by_cases hs : 8 * q + 8 ≤ b.size
  · exact rq_congr (by rw [wr_size]; exact hs) hs fun k _ => baWriteU32LE_get!_out _ _ _ _ (by omega)
  · unfold baReadU64LE; rw [wr_size, ite_eq_right hs, ite_eq_right hs]

theorem get_push_lt (b : ByteArray) (v : UInt8) {i : Nat} (hi : i < b.size) : (b.push v).get! i = b.get! i := by
  cases b with
  | mk data =>
    have hi1 : i < data.size := hi
    change (data.push v)[i]! = data[i]!
    have hi2 : i < (data.push v).size := by rw [Array.size_push]; omega
    rw [getElem!_pos _ i hi2, Array.getElem_push_lt hi1, ← getElem!_pos data i hi1]

theorem get_push_self (b : ByteArray) (v : UInt8) : (b.push v).get! b.size = v := by
  cases b with
  | mk data =>
    change (data.push v)[data.size]! = v
    rw [getElem!_pos _ data.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]

theorem push_get_lt (b : ByteArray) (v : UInt64) {i : Nat} (hi : i < b.size) : (push b v).get! i = b.get! i := by
  unfold push X64CodeBuf.pushLe64Fast
  iterate 7 rw [get_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
  exact get_push_lt _ _ hi

theorem push_get (b : ByteArray) (v : UInt64) {k : Nat} (hk : k < 8) : (push b v).get! (b.size + k) = (v >>> (8 * k).toUInt64).toUInt8 := by
  have at_ : ∀ (c : ByteArray) (x : UInt8) (i : Nat), i = c.size → (c.push x).get! i = x := fun c x i h => by rw [h]; exact get_push_self c x
  unfold push X64CodeBuf.pushLe64Fast
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · iterate 7 rw [get_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    rw [at_ _ _ _ (Nat.add_zero _)]
    simp
  · iterate 6 rw [get_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    exact at_ _ _ _ (by simp only [ByteArray.size_push])
  · iterate 5 rw [get_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    exact at_ _ _ _ (by simp only [ByteArray.size_push])
  · iterate 4 rw [get_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    exact at_ _ _ _ (by simp only [ByteArray.size_push])
  · iterate 3 rw [get_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    exact at_ _ _ _ (by simp only [ByteArray.size_push])
  · iterate 2 rw [get_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    exact at_ _ _ _ (by simp only [ByteArray.size_push])
  · rw [get_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
    exact at_ _ _ _ (by simp only [ByteArray.size_push])
  · exact at_ _ _ _ (by simp only [ByteArray.size_push])

theorem byte_and (x : UInt64) : (x &&& 0xFF).toUInt8 = x.toUInt8 := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, UInt64.toNat_and, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

/-- The bytes of a double word written in place are those pushed. -/
theorem write_get {b : ByteArray} {o : Nat} (v : UInt64) (h : o + 8 ≤ b.size) {k : Nat} (hk : k < 8) :
    (baWriteU64LE b o v).get! (o + k) = (v >>> (8 * k).toUInt64).toUInt8 := by
  have self : ∀ (c : ByteArray) (x : UInt8) (i j : Nat), i = j → i < c.size → (c.set! i x).get! j = x := fun c x i j e hi => by
    subst e
    change (c.data.setIfInBounds i x)[i]! = x
    have hi : i < c.data.size := hi
    rw [getElem!_pos _ _ (by simpa using hi), Array.getElem_setIfInBounds_self]
  have other : ∀ (c : ByteArray) (x : UInt8) (i j : Nat), i ≠ j → (c.set! i x).get! j = c.get! j := fun c x i j e => by
    change (c.data.setIfInBounds i x)[j]! = c.data[j]!
    by_cases hj : j < c.data.size
    · rw [getElem!_pos (c.data.setIfInBounds i x) j (by simpa using hj), getElem!_pos c.data j hj, Array.getElem_setIfInBounds_ne _ e]
    · rw [getElem!_neg (c.data.setIfInBounds i x) j (by simpa using hj), getElem!_neg c.data j hj]
  unfold baWriteU64LE
  rw [ite_eq_left h]
  dsimp only
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · iterate 7 rw [other _ _ _ _ (by omega)]
    rw [self _ _ _ _ (by omega) (by omega), byte_and]; simp
  · iterate 6 rw [other _ _ _ _ (by omega)]
    rw [self _ _ _ _ (by omega) (by simp only [ByteArray.size_set!]; omega), byte_and]; rfl
  · iterate 5 rw [other _ _ _ _ (by omega)]
    rw [self _ _ _ _ (by omega) (by simp only [ByteArray.size_set!]; omega), byte_and]; rfl
  · iterate 4 rw [other _ _ _ _ (by omega)]
    rw [self _ _ _ _ (by omega) (by simp only [ByteArray.size_set!]; omega), byte_and]; rfl
  · iterate 3 rw [other _ _ _ _ (by omega)]
    rw [self _ _ _ _ (by omega) (by simp only [ByteArray.size_set!]; omega), byte_and]; rfl
  · iterate 2 rw [other _ _ _ _ (by omega)]
    rw [self _ _ _ _ (by omega) (by simp only [ByteArray.size_set!]; omega), byte_and]; rfl
  · rw [other _ _ _ _ (by omega), self _ _ _ _ (by omega) (by simp only [ByteArray.size_set!]; omega), byte_and]; rfl
  · rw [self _ _ _ _ (by omega) (by simp only [ByteArray.size_set!]; omega), byte_and]; rfl

theorem rq_push_self {b : ByteArray} {q : Nat} (h : b.size = 8 * q) (v : UInt64) : rq (push b v) q = v := by
  have hp : (push b 0).size = 8 * q + 8 := by rw [push_size, h]
  refine Eq.trans ?_ (baReadU64LE_write_self (push b 0) (8 * q) v (by omega))
  refine rq_congr (by rw [push_size]; omega) (by rw [baWriteU64LE_size]; omega) fun k hk => ?_
  rw [write_get v (by omega) hk, ← h, push_get b v hk]

theorem rq_push {b : ByteArray} {q : Nat} (h : 8 * q + 8 ≤ b.size) (v : UInt64) : rq (push b v) q = rq b q :=
  rq_congr (by rw [push_size]; omega) h fun k hk => push_get_lt b v (by omega)

theorem rd_push {b : ByteArray} {k : Nat} (h : 4 * k + 4 ≤ b.size) (v : UInt64) : rd (push b v) k = rd b k :=
  rd_congr (by rw [push_size]; omega) h fun j hj => push_get_lt b v (by omega)

/-! ## 2. The planner over the slab

Words of the state: `4 (r - 7)` on, the window of register `r` (least offset, span, when it was made, base register and access); `24 + 2 (r - 13)` on, the
frame slot of register `r` (offset, slice); 30 the registers in use; 31 the base registers of the windows; 32 and 33 the next registers; 34 the count. -/

@[inline] def bit (r : UInt8) : UInt32 := 1 <<< r.toUInt32
@[inline] def has (m : UInt32) (r : UInt8) : Bool := (m >>> r.toUInt32) &&& 1 != 0
/-- `m` without register `r`. -/
@[inline] def clr (m : UInt32) (r : UInt8) : UInt32 := if has m r then m ^^^ bit r else m
@[inline] def wAt (r : UInt8) : Nat := 4 * (r.toNat - 7)
@[inline] def cAt (r : UInt8) : Nat := 24 + 2 * (r.toNat - 13)
@[inline] def prevW (r : UInt8) : UInt8 := if r == 7 then 12 else r - 1
@[inline] def prevC (r : UInt8) : UInt8 := if r == 13 then 15 else r - 1
@[inline] def nextW (r : UInt8) : UInt8 := if r == 12 then 7 else r + 1
@[inline] def nextC (r : UInt8) : UInt8 := if r == 15 then 13 else r + 1
@[inline] def cur (b : ByteArray) : UInt8 := (rd b 32).toUInt8
@[inline] def fx (b : ByteArray) : UInt8 := (rd b 33).toUInt8
/-- Base register and access right in one word. -/
@[inline] def bw (g : WindowGuardPlan) : UInt32 := g.baseReg.toUInt32 + (if g.writable then 256 else 0)
@[inline] def baseBit (b : ByteArray) (r : UInt8) : UInt16 := IrOpView.regBit (rd b (wAt r + 3)).toUInt8

/-- `covers` of the window in register `r`. -/
@[inline] def coversR (b : ByteArray) (r : UInt8) (g : WindowGuardPlan) : Bool :=
  let k := wAt r
  let min := rd b k
  let span := rd b (k + 1)
  rd b (k + 3) == bw g && g.span > 0 && g.span ≤ span && span < 0x80000000 && Int32.ofUInt32 min ≤ g.minOff &&
    (g.minOff.toUInt32 - min) ≤ span - g.span

/-- The register of the newest window among `m` that covers `g`, or 0. -/
def findW (b : ByteArray) (g : WindowGuardPlan) (m now : UInt32) : Nat → UInt8 → UInt8
  | 0, _ => 0
  | k + 1, r => if has m r && now - rd b (wAt r + 2) ≤ 32 && coversR b r g then r else findW b g m now k (prevW r)

/-- The base registers of the windows among `m`. -/
def basesFrom (b : ByteArray) (m : UInt32) : Nat → UInt8 → UInt16 → UInt16
  | 0, _, a => a
  | k + 1, r, a => basesFrom b m k (r + 1) (if has m r then a ||| baseBit b r else a)

/-- `m` without the windows whose base is in `d`. -/
def dropW (b : ByteArray) (d : UInt16) : Nat → UInt8 → UInt32 → UInt32
  | 0, _, m => m
  | k + 1, r, m => dropW b d k (r + 1) (if has m r && d &&& baseBit b r != 0 then m ^^^ bit r else m)

/-- `m` without the frame slots that `bytes` bytes at `off` touch. -/
def dropC (b : ByteArray) (off bytes : Int32) : Nat → UInt8 → UInt32 → UInt32
  | 0, _, m => m
  | k + 1, r, m =>
    let o := Int32.ofUInt32 (rd b (cAt r))
    dropC b off bytes k (r + 1) (if has m r && !(off + bytes ≤ o || o + 8 ≤ off) then m ^^^ bit r else m)

/-- `m` without the frame slots that `op` does not keep. -/
def dropOp (b : ByteArray) (op : IrOpView) : Nat → UInt8 → UInt32 → UInt32
  | 0, _, m => m
  | k + 1, r, m => dropOp b op k (r + 1) (if has m r && !keptOp (rd b (cAt r)).toUInt16.toInt16 op then m ^^^ bit r else m)

/-- The register of the newest copy of the frame slot `off`, or 0. -/
def findC (b : ByteArray) (off : Int32) (m i : UInt32) : Nat → UInt8 → UInt8
  | 0, _ => 0
  | k + 1, r => if has m r && rd b (cAt r) == off.toUInt32 && i - rd b (cAt r + 1) ≤ 32 then r else findC b off m i k (prevC r)

/-! The two register banks have fixed sizes. At their actual bounds the
    folds below expose constant slab offsets and bits, with no loop counter. -/

@[inline] def three {α : Type} (f : UInt8 → α → α) (r : UInt8) (a : α) : α :=
  f (r + 1 + 1) (f (r + 1) (f r a))

@[inline] def six {α : Type} (f : UInt8 → α → α) (r : UInt8) (a : α) : α :=
  three f (r + 1 + 1 + 1) (three f r a)

@[inline] def baseBits (b : ByteArray) (m : UInt32) (n : Nat) (r : UInt8) (a : UInt16) : UInt16 :=
  if n == 6 then six (fun s v => if has m s then v ||| baseBit b s else v) r a
  else basesFrom b m n r a

@[csimp] theorem basesFrom_eq : basesFrom = baseBits := by
  funext b m n r a
  unfold baseBits
  split
  · rename_i h; rw [beq_iff_eq.mp h]; rfl
  · rfl

@[inline] def dropBases (b : ByteArray) (d : UInt16) (n : Nat) (r : UInt8) (m : UInt32) : UInt32 :=
  if n == 6 then six (fun s v => if has v s && d &&& baseBit b s != 0 then v ^^^ bit s else v) r m
  else dropW b d n r m

@[csimp] theorem dropW_eq : dropW = dropBases := by
  funext b d n r m
  unfold dropBases
  split
  · rename_i h; rw [beq_iff_eq.mp h]; rfl
  · rfl

@[inline] def dropOverlaps (b : ByteArray) (off bytes : Int32) (n : Nat) (r : UInt8) (m : UInt32) : UInt32 :=
  if n == 3 then three (fun s v =>
    let o := Int32.ofUInt32 (rd b (cAt s))
    if has v s && !(off + bytes ≤ o || o + 8 ≤ off) then v ^^^ bit s else v) r m
  else dropC b off bytes n r m

@[csimp] theorem dropC_fixed : dropC = dropOverlaps := by
  funext b off bytes n r m
  unfold dropOverlaps
  split
  · rename_i h; rw [beq_iff_eq.mp h]; rfl
  · rfl

#trjitt_verify_axioms basesFrom_eq
#trjitt_verify_axioms dropW_eq
#trjitt_verify_axioms dropC_fixed

@[inline] def setAll (b : ByteArray) (m : UInt32) : ByteArray :=
  let s := basesFrom b m 6 7 0
  wr (wr b 30 m) 31 s.toUInt32

/-- A label, replay, store, or check with no reads is inert when nothing is
    needed. Only a register pair (the save targets), or one store register,
    need be recorded beside the kind and PC. -/
@[inline] def short (k x y : UInt8) : Bool :=
  k == 0 || k == 2 || k == 3 || (k == 1 && x == 0 && y == 0)

/-- Last word of a mark. A nonzero run counts consecutive one-word marks,
    including this one. Restart after 255, so a long run takes several skips. -/
@[inline] def footer (k a c run : UInt8) (pc : UInt32) : UInt64 :=
  IrOpView.packLo k a c run pc.toUInt16 (pc >>> 16).toUInt16

@[inline] def footerPc (t : UInt64) : UInt32 :=
  (IrOpView.half2 t).toUInt32 + ((IrOpView.half3 t).toUInt32 <<< 16)

@[inline] def extend (z : UInt8) : UInt8 := if z == 255 then 1 else z + 1

@[inline] def mark (b : ByteArray) (kind x0 x1 s0 s1 : UInt8) (d0 d1 pc : UInt32) : ByteArray :=
  if short kind x0 x1 then
    let z := IrOpView.byte3 (rq b (b.size / 8 - 1))
    push b (footer kind (if kind == 3 then x0 else s0) s1 (extend z) pc)
  else
    push (push (push b (IrOpView.packLo kind x0 x1 s0 s1.toUInt16 0)) (IrOpView.packHi d0 d1)) (footer 0 0 0 0 pc)

/-- The pointer of guard `g` goes to the next register, beside the windows among `m`. -/
@[inline] def keep (b : ByteArray) (g : WindowGuardPlan) (m : UInt32) : ByteArray :=
  let c := cur b
  let k := wAt c
  let now := rd b 34
  let b := wr (wr (wr (wr b k g.minOff.toUInt32) (k + 1) g.span) (k + 2) now) (k + 3) (bw g)
  wr (setAll b (m ||| bit c)) 32 (nextW c).toUInt32

@[inline] def saveOf (b : ByteArray) (g : WindowGuardPlan) (ws : UInt8) : UInt8 := if g.winSlot == ws then cur b else 0

/-- The offset of guard `g` in the window of register `r`. -/
@[inline] def deltaOf (b : ByteArray) (g : WindowGuardPlan) (r : UInt8) : UInt32 := g.minOff.toUInt32 - rd b (wAt r)

/-- The base mask rules out the entire ring on a miss. A register without a
    mask bit still takes the general path, even in an ill-formed guard. -/
@[inline] def lookupW (b : ByteArray) (g : WindowGuardPlan) (m now : UInt32) : UInt8 :=
  let d := IrOpView.regBit g.baseReg
  if d != 0 && (rd b 31).toUInt16 &&& d == 0 then 0
  else findW b g m now 6 (prevW (cur b))

def head1 (b : ByteArray) (g : WindowGuardPlan) (pc : UInt32) (single one fits : Bool) : ByteArray :=
  let m := rd b 30
  let now := rd b 34
  let x := lookupW b g m now
  if x != 0 then
    let d := deltaOf b g x
    mark (wr (if single then wr b 30 (m &&& 0x1fff) else b) 34 (now + 1)) 1 x 0 0 0 d 0 pc
  else
    let s0 := saveOf b g 0
    let s1 := saveOf b g 1
    let m := if g.writable then m &&& 0xe000 else m
    let m := if single && !fits then m &&& 0x1fff else m
    let b := keep b g m
    mark (if one && fits then b else wr b 34 (now + 1)) 1 0 0 s0 s1 0 0 pc

def head2 (b : ByteArray) (g h : WindowGuardPlan) (pc : UInt32) : ByteArray :=
  let m := rd b 30
  let now := rd b 34
  let c := cur b
  let x := lookupW b g m now
  if x != 0 then
    let d := deltaOf b g x
    let y := lookupW b h m now
    if y != 0 then
      let e := deltaOf b h y
      mark (wr b 34 (now + 1)) 1 x y 0 0 d e pc
    else
      let s0 := saveOf b h 0
      let s1 := saveOf b h 1
      mark (wr (keep b h m) 34 (now + 1)) 1 x 0 s0 s1 d 0 pc
  else
    let y := lookupW b h (clr m c) now
    let s0 := saveOf b g 0
    let s1 := saveOf b g 1
    if y != 0 then
      let e := deltaOf b h y
      mark (wr (keep b g m) 34 (now + 1)) 1 0 y s0 s1 0 e pc
    else
      let b := keep b g m
      let t0 := saveOf b h 0
      let t1 := saveOf b h 1
      mark (wr (keep b h (rd b 30)) 34 (now + 1)) 1 0 0 (s0 ||| t0) (s1 ||| t1) 0 0 pc

/-! ### Slots -/

@[inline] def loU (slots : ByteArray) (pc : UInt32) : UInt64 := baReadU64LE slots (pc.toUInt64 <<< 4).toNat

@[inline] def stride (lo : UInt64) : UInt32 :=
  let tag := IrOpView.byte0 lo
  if tag < 29 then (if tag == 6 || tag == 28 then 2 else 1) else
  let s := IrOpView.byte2 lo
  if s == 0 then 1 else s.toUInt32

/-- Nothing happens at the slot with first word `lo`. By tag: 1 to 7 and 25 write their destination and leave frame slots alone, as 21 does; 11 to 14 and
    19 write nothing. -/
@[inline] def idle (lo : UInt64) (m bases : UInt32) : Bool :=
  let tag := IrOpView.byte0 lo
  if m == 0 then tag != 22 else
  if tag ≥ 32 then false else
  if (0x020000fe >>> tag.toUInt32) &&& 1 != 0 || (tag == 21 && m < 0x2000) then
    let d := IrOpView.byte2 lo
    d < 10 && (bases >>> d.toUInt32) &&& 1 == 0
  else (0x00087800 >>> tag.toUInt32) &&& 1 != 0

theorem stride_pos (lo : UInt64) : 1 ≤ (stride lo).toNat ∧ (stride lo).toNat < 256 := by
  unfold stride
  dsimp only
  split
  · split <;> decide
  · split
    · decide
    · rename_i h
      have h0 : (IrOpView.byte2 lo).toNat ≠ 0 := fun e => h (beq_iff_eq.mpr (UInt8.toNat_inj.mp e))
      have := (IrOpView.byte2 lo).toNat_lt
      rw [UInt8.toNat_toUInt32]; omega

theorem add_stride {stop pc : UInt32} (hs : stop.toNat ≤ 2 ^ 31) (h : pc < stop) (lo : UInt64) : (pc + stride lo).toNat = pc.toNat + (stride lo).toNat := by
  have h := UInt32.lt_iff_toNat_lt.mp h
  have := stride_pos lo
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]

@[inline] def clear (b : ByteArray) : ByteArray := wr (wr b 30 0) 31 0

/-- The windows with a base in `d` end. -/
@[inline] def endW (b : ByteArray) (d : UInt16) : ByteArray :=
  if (rd b 31).toUInt16 &&& d == 0 then b else setAll b (dropW b d 6 7 (rd b 30))

/-- The operations that need taking apart. -/
@[noinline] def rare (ir : PackedIrProg) (pc : UInt32) (b : ByteArray) : ByteArray :=
  let op := ir.getSlot pc.toNat
  if !carries op then clear b else
  let b := endW b op.defRegMask
  wr b 30 (dropOp b op 3 13 (rd b 30))

@[inline] def widthOf (w : UInt8) : Int32 := match w with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 8

/-- Tag 28 spans two slots. The fused bit test leaves the destination
    alone. For a real write below r10, only a window can be lost. -/
@[inline] def fusedMask (lo : UInt64) : UInt16 :=
  if fusedWritesDst (aluOpOfU8 (IrOpView.byte1 lo)) then IrOpView.regBit (IrOpView.half3 lo).toUInt8 else 0

/-- Over the slot `pc` with first word `lo`, in slice `i`. -/
def event (ir : PackedIrProg) (lo : UInt64) (pc i : UInt32) (b : ByteArray) : ByteArray :=
  let tag := IrOpView.byte0 lo
  if tag == 22 then
    let off := (Int16.ofUInt16 (IrOpView.half2 lo)).toInt32
    let w := IrOpView.byte1 lo
    let m := dropC b off (widthOf w) 3 13 (rd b 30)
    if w ≥ 3 && IrOpView.byte2 lo < 10 then
      let f := fx b
      let b := wr (wr (wr (wr b (cAt f) off.toUInt32) (cAt f + 1) i) 30 (m ||| bit f)) 33 (nextC f).toUInt32
      mark b 3 f 0 0 0 0 0 pc
    else wr b 30 m
  else if tag == 23 then wr b 30 (dropC b (Int16.ofUInt16 (IrOpView.half2 lo)).toInt32 (widthOf (IrOpView.byte1 lo)) 3 13 (rd b 30))
  else if tag == 26 || tag == 27 then wr b 30 (rd b 30 &&& 0x1fff)
  else if tag == 21 && IrOpView.byte2 lo < 10 then
    let b := endW b (IrOpView.regBit (IrOpView.byte2 lo))
    if IrOpView.byte1 lo ≥ 3 then
      let off := (Int16.ofUInt16 (IrOpView.half2 lo)).toInt32.toUInt32
      let x := findC b off.toInt32 (rd b 30) i 3 (prevC (fx b))
      if x != 0 then mark b 4 x 0 0 0 off 0 pc else b
    else b
  else if tag < 32 && (0x020000fe >>> tag.toUInt32) &&& 1 != 0 && IrOpView.byte2 lo < 10 then endW b (IrOpView.regBit (IrOpView.byte2 lo))
  else if tag < 32 && (0x01178701 >>> tag.toUInt32) &&& 1 != 0 then clear b
  else if tag == 28 && (IrOpView.half3 lo).toUInt8 < 10 then endW b (fusedMask lo)
  else rare ir pc b

/-- Carry the two hot masks across ordinary slots. One low-word load gives
    both the event and the stride, even at a slot that changes the state. -/
def scan (ir : PackedIrProg) (stop : UInt32) (hs : stop.toNat ≤ 2 ^ 31) (i pc m bases : UInt32) (b : ByteArray) : ByteArray :=
  if _h : pc < stop then
    let lo := loU ir.slots pc
    let next := pc + stride lo
    if idle lo m bases then scan ir stop hs i next m bases b
    else
      let b := event ir lo pc i b
      scan ir stop hs i next (rd b 30) (rd b 31) b
  else b
termination_by stop.toNat - pc.toNat
decreasing_by
  all_goals
    have h1 := UInt32.lt_iff_toNat_lt.mp _h
    have h2 := stride_pos lo
    have h3 := add_stride hs _h lo
    exact Nat.sub_lt_sub_left h1 (by change pc.toNat < (pc + stride lo).toNat; omega)

@[inline] def slots (ir : PackedIrProg) (stop : UInt32) (hs : stop.toNat ≤ 2 ^ 31) (i pc : UInt32) (b : ByteArray) : ByteArray :=
  scan ir stop hs i pc (rd b 30) (rd b 31) b

/-! ### Slices and blocks. The empty slab says that something was out of range. -/

@[inline] def small (x : UInt32) : Bool := x ≤ 0x7fffffff
theorem small_le {x : UInt32} (h : small x = true) : x.toNat ≤ 2 ^ 31 := by
  have := UInt32.le_iff_toNat_le.mp (of_decide_eq_true h)
  exact Nat.le_trans this (by decide)

@[inline] def fitsG (g : WindowGuardPlan) : Bool := g.winSlot ≤ 1

def head (ir : PackedIrProg) (blk : MachBlock) (sl : MachSlice) (b : ByteArray) : ByteArray :=
  match sl.kind with
  | .plain => b
  | .guarded1 g =>
    if fitsG g then
      let s := sl.startPc.toNat
      let copies := decide (rd b 30 ≥ 0x2000)
      let one := s + 1 == sl.endPc.toNat
      head1 b g sl.startPc (copies && singletonHead ir s sl.endPc.toNat) one ((one || copies) && singletonHeadFits ir blk sl g)
    else .empty
  | .guarded2 g h => if fitsG g && fitsG h && g.winSlot != h.winSlot then head2 b g h sl.startPc else .empty

/-- Behind a slice. Nothing can be needed where nothing is kept, so there the mark says nothing. -/
@[inline] def endS (b : ByteArray) (kind : SliceKind) (pc : UInt32) : ByteArray :=
  match kind with
  | .plain => b
  | _ => if rd b 30 == 0 then b else mark b 2 0 0 0 0 0 0 pc

def slices (ir : PackedIrProg) (blk : MachBlock) : Nat → Nat → UInt32 → ByteArray → ByteArray
  | 0, _, _, b => b
  | k + 1, j, i, b =>
    if h : j < blk.slices.size then
      let sl := blk.slices[j]
      if hs : small sl.endPc then
        if rd b 34 ≥ 0xfffffff0 then .empty else
        let b := head ir blk sl b
        if b.size == 0 then b else
        slices ir blk k (j + 1) (i + 1) (endS (slots ir sl.endPc (small_le hs) i sl.startPc b) sl.kind sl.startPc)
      else .empty
    else b

/-- At a label. -/
@[inline] def door (b : ByteArray) (falls : Bool) (pc : UInt32) : ByteArray :=
  if falls then
    -- read in front of the writes, or the slab is copied
    let now := rd b 34
    let m := rd b 30
    mark (wr (wr (wr b 30 (m &&& 0x1fff)) 33 13) 34 (now + 1)) 0 0 0 0 0 0 0 pc
  else wr (clear b) 33 13

def blocks (ir : PackedIrProg) (getBlock : Nat → MachBlock) (edges : Array WindowEdges.Entry) (hasPro : Nat → Bool) : Nat → Nat → UInt32 → ByteArray → ByteArray
  | 0, _, _, b => b
  | k + 1, i, e, b =>
    let blk := getBlock i
    if apart edges i then blocks ir getBlock edges hasPro k (i + 1) blk.endPc (clear b) else
    if rd b 34 ≥ 0xfffffff0 then .empty else
    let falls := rd b 30 &&& 0x1fff != 0 && e == blk.startPc && !returnsTo ir blk.startPc.toNat && !hasPro blk.startPc.toNat
    let b := door b falls blk.startPc
    let n := blk.slices.size
    if n == 0 then
      if hs : small blk.endPc then blocks ir getBlock edges hasPro k (i + 1) blk.endPc (slots ir blk.endPc (small_le hs) 0 blk.startPc b) else .empty
    else if n < 0x7fffffff then
      let b := slices ir blk n 0 0 b
      if b.size == 0 then b else blocks ir getBlock edges hasPro k (i + 1) blk.endPc b
    else .empty

/-! ### Backward -/

/-- Without the entry of register `x`. -/
def without (x : UInt8) : List Frame → List Frame
  | [] => []
  | f :: fs => if f.xmm == x then without x fs else f :: without x fs

@[inline] def useAt (x : UInt8) (d : UInt32) : Use := if x == 0 then {} else ⟨x, Int32.ofUInt32 d⟩
@[inline] def want (m : UInt32) (x : UInt8) : UInt8 := if has m x then x else 0
@[inline] def add (m : UInt32) (x : UInt8) : UInt32 := if x == 0 then m else m ||| bit x

/-- Over one mark, from behind. `m` are the registers needed behind it, `fs` the frame slots among them. -/
@[inline] def step {α : Type} (w d pc : UInt64) (m : UInt32) (fs : List Frame) (p : Plan) (go : UInt32 → List Frame → Plan → α) : α :=
  let kind := IrOpView.byte0 w
  let x := IrOpView.byte1 w
  if m == 0 && (kind == 0 || kind == 2 || kind == 3) then go m fs p else
  let pc := pc.toUInt32.toNat
  if kind == 0 then go m fs (p.modify pc fun h => { h with incoming := (m &&& 0x1fff).toUInt16 })
  else if kind == 2 then go m fs (p.modify pc fun h => { h with invalidate := (m &&& 0x1fff).toUInt16, repair := fs })
  else if kind == 3 then
    if has m x then go (m ^^^ bit x) (without x fs) (p.modify pc fun h => { h with frame := x })
    else go m fs (p.modify pc fun h => { h with frame := 0 })
  else if kind == 1 then
    let y := IrOpView.byte2 w
    let s0 := IrOpView.byte3 w
    let s1 := (IrOpView.half2 w).toUInt8
    if m == 0 && x == 0 && y == 0 then go m fs p else
    let p := p.modify pc fun h => { h with first := useAt x (IrOpView.word0 d), second := useAt y (IrOpView.word1 d), save0 := want m s0, save1 := want m s1 }
    go (add (add (clr (clr m s0) s1) x) y) fs p
  else
    let p := p.modify pc fun h => { h with frame := x }
    if has m x then go m fs p else go (m ||| bit x) (⟨(IrOpView.word0 d).toUInt16.toInt16, x⟩ :: fs) p

@[inline] def expand (k a c : UInt8) : UInt64 :=
  IrOpView.packLo k (if k == 3 then a else 0) 0 a c.toUInt16 0

/-- Resolve the reads in the first `n` words. Jump over a run of producers
    and boundaries at once unless a consumer still needs a register. -/
def backward (b : ByteArray) : Nat → UInt32 → List Frame → Plan → Plan
  | 0, _, _, p => p
  | n + 1, m, fs, p =>
    let t := rq b (18 + n)
    let z := IrOpView.byte3 t
    if z == 0 then
      step (rq b (18 + (n - 2))) (rq b (18 + (n - 1))) (footerPc t).toUInt64 m fs p (backward b (n - 2))
    else if m == 0 then backward b (n - (z.toNat - 1)) m fs p
    else
      step (expand (IrOpView.byte0 t) (IrOpView.byte1 t) (IrOpView.byte2 t)) 0 (footerPc t).toUInt64 m fs p (backward b n)
termination_by n _ _ _ => n
decreasing_by all_goals omega

def start (n numSlots : Nat) : ByteArray :=
  let rec go : Nat → ByteArray → ByteArray
    | 0, b => b
    | k + 1, b => go k (push b 0)
  let b := go 18 (ByteArray.emptyWithCapacity (144 + 8 * (2 * n + numSlots / 16)))
  wr (wr b 32 7) 33 13


/-! ## 3. Masks -/

theorem bit_toNat {r : UInt8} (h : r.toNat < 32) : (bit r).toNat = 2 ^ r.toNat := by
  unfold bit
  rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt h, Nat.one_shiftLeft,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]

theorem has_eq (m : UInt32) {r : UInt8} (h : r.toNat < 32) : has m r = m.toNat.testBit r.toNat := by
  unfold has Nat.testBit
  have e : ((m >>> r.toUInt32) &&& 1).toNat = 1 &&& (m.toNat >>> r.toNat) := by
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt8.toNat_toUInt32, Nat.mod_eq_of_lt h, Nat.and_comm]; rfl
  rw [← e]
  by_cases h0 : (m >>> r.toUInt32) &&& 1 = 0
  · rw [h0]; rfl
  · have h1 : ((m >>> r.toUInt32) &&& 1).toNat ≠ 0 := fun e => h0 (UInt32.toNat_inj.mp e)
    rw [bne_iff_ne.mpr h0, bne_iff_ne.mpr h1]

theorem has_or {m n : UInt32} {r : UInt8} (h : r.toNat < 32) : has (m ||| n) r = (has m r || has n r) := by
  rw [has_eq _ h, has_eq _ h, has_eq _ h, UInt32.toNat_or, Nat.testBit_or]

theorem has_and {m n : UInt32} {r : UInt8} (h : r.toNat < 32) : has (m &&& n) r = (has m r && has n r) := by
  rw [has_eq _ h, has_eq _ h, has_eq _ h, UInt32.toNat_and, Nat.testBit_and]

theorem has_xor {m n : UInt32} {r : UInt8} (h : r.toNat < 32) : has (m ^^^ n) r = (has m r ^^ has n r) := by
  rw [has_eq _ h, has_eq _ h, has_eq _ h, UInt32.toNat_xor, Nat.testBit_xor]

theorem has_bit {r s : UInt8} (hr : r.toNat < 32) (hs : s.toNat < 32) : has (bit r) s = (r == s) := by
  rw [has_eq _ hs, bit_toNat hr, Nat.testBit_two_pow]
  by_cases e : r = s
  · subst e; simp
  · rw [beq_eq_false_iff_ne.mpr e, decide_eq_false fun h => e (UInt8.toNat_inj.mp h)]

theorem has_set {m : UInt32} {r s : UInt8} (hr : r.toNat < 32) (hs : s.toNat < 32) : has (m ||| bit r) s = (has m s || r == s) := by
  rw [has_or hs, has_bit hr hs]

theorem has_flip {m : UInt32} {r s : UInt8} (hr : r.toNat < 32) (hs : s.toNat < 32) (h : has m r = true) : has (m ^^^ bit r) s = (has m s && r != s) := by
  rw [has_xor hs, has_bit hr hs]
  by_cases e : r = s
  · subst e; simp [h]
  · simp [bne, beq_eq_false_iff_ne.mpr e]

theorem has_clr {m : UInt32} {r s : UInt8} (hr : r.toNat < 32) (hs : s.toNat < 32) : has (clr m r) s = (has m s && r != s) := by
  unfold clr
  split
  · rename_i h; exact has_flip hr hs h
  · rename_i h
    by_cases e : r = s
    · subst e; simp [h]
    · simp [bne, beq_eq_false_iff_ne.mpr e]

theorem has_zero {r : UInt8} (h : r.toNat < 32) : has 0 r = false := by rw [has_eq _ h]; exact Nat.zero_testBit _

theorem mask_zero {m : UInt32} (h : ∀ r : UInt8, r.toNat < 32 → has m r = false) : m = 0 := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (0 : UInt32).toNat = 0 from rfl, Nat.zero_testBit]
  by_cases hi : i < 32
  · have e : (UInt8.ofNat i).toNat = i := by rw [UInt8.toNat_ofNat']; omega
    have := h (UInt8.ofNat i) (by rw [e]; exact hi)
    rwa [has_eq _ (by rw [e]; exact hi), e] at this
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le m.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))

theorem u8_all {p : UInt8 → Prop} (n : Nat) (_ : n ≤ 256) (h : ∀ i : Fin n, p (UInt8.ofNat i.val)) (r : UInt8) (hr : r.toNat < n) : p r := by
  have := h ⟨r.toNat, hr⟩
  rwa [show UInt8.ofNat r.toNat = r from UInt8.ofNat_toNat] at this

theorem has_low {m : UInt32} {r : UInt8} (h : r.toNat < 32) : has (m &&& 0x1fff) r = (has m r && decide (r < 13)) := by
  rw [has_and h]; congr 1
  exact u8_all (p := fun r => has 0x1fff r = decide (r < 13)) 32 (by decide) (by decide) r h

theorem has_high {m : UInt32} {r : UInt8} (h : r.toNat < 32) : has (m &&& 0xe000) r = (has m r && (decide (13 ≤ r) && decide (r ≤ 15))) := by
  rw [has_and h]; congr 1
  exact u8_all (p := fun r => has 0xe000 r = (decide (13 ≤ r) && decide (r ≤ 15))) 32 (by decide) (by decide) r h

/-! ### The registers from the newest on -/

def ring (f : UInt8 → UInt8) : Nat → UInt8 → List UInt8
  | 0, _ => []
  | k + 1, r => r :: ring f k (f r)

abbrev ringW (c : UInt8) : List UInt8 := ring prevW 6 (prevW c)
abbrev ringC (c : UInt8) : List UInt8 := ring prevC 3 (prevC c)

theorem u8_mid {p : UInt8 → Prop} (a n : Nat) (_ : a + n ≤ 256) (h : ∀ i : Fin n, p (UInt8.ofNat (a + i.val))) (r : UInt8) (h1 : a ≤ r.toNat) (h2 : r.toNat < a + n) : p r := by
  have := h ⟨r.toNat - a, by omega⟩
  rwa [show a + (r.toNat - a) = r.toNat by omega, show UInt8.ofNat r.toNat = r from UInt8.ofNat_toNat] at this

theorem ringW_next (c : UInt8) (h : 7 ≤ c.toNat ∧ c.toNat ≤ 12) : ringW (nextW c) = c :: (ringW c).filter (· != c) :=
  u8_mid (p := fun c => ringW (nextW c) = c :: (ringW c).filter (· != c)) 7 6 (by decide) (by decide) c h.1 (by omega)

theorem ringC_next (c : UInt8) (h : 13 ≤ c.toNat ∧ c.toNat ≤ 15) : ringC (nextC c) = c :: (ringC c).filter (· != c) :=
  u8_mid (p := fun c => ringC (nextC c) = c :: (ringC c).filter (· != c)) 13 3 (by decide) (by decide) c h.1 (by omega)

theorem mem_ringW (c : UInt8) (h : 7 ≤ c.toNat ∧ c.toNat ≤ 12) (r : UInt8) : r ∈ ringW c ↔ 7 ≤ r.toNat ∧ r.toNat ≤ 12 := by
  constructor
  · intro hr
    have := u8_mid (p := fun c => ∀ r ∈ ringW c, 7 ≤ r.toNat ∧ r.toNat ≤ 12) 7 6 (by decide) (by decide) c h.1 (by omega)
    exact this r hr
  · intro hr
    have := u8_mid (p := fun c => ∀ i : Fin 6, UInt8.ofNat (7 + i.val) ∈ ringW c) 7 6 (by decide) (by decide) c h.1 (by omega)
    exact u8_mid (p := fun r => r ∈ ringW c) 7 6 (by decide) this r hr.1 (by omega)

theorem mem_ringC (c : UInt8) (h : 13 ≤ c.toNat ∧ c.toNat ≤ 15) (r : UInt8) : r ∈ ringC c ↔ 13 ≤ r.toNat ∧ r.toNat ≤ 15 := by
  constructor
  · intro hr
    have := u8_mid (p := fun c => ∀ r ∈ ringC c, 13 ≤ r.toNat ∧ r.toNat ≤ 15) 13 3 (by decide) (by decide) c h.1 (by omega)
    exact this r hr
  · intro hr
    have := u8_mid (p := fun c => ∀ i : Fin 3, UInt8.ofNat (13 + i.val) ∈ ringC c) 13 3 (by decide) (by decide) c h.1 (by omega)
    exact u8_mid (p := fun r => r ∈ ringC c) 13 3 (by decide) this r hr.1 (by omega)

section lists
variable {α : Type} {x : α → UInt8}

theorem filter_regs {h h' : UInt8 → Bool} {k : α → Bool} : ∀ {l : List UInt8} {ws : List α}, ws.map x = l.filter h → (∀ w ∈ ws, h' (x w) = k w) →
    (∀ r ∈ l, h' r = true → h r = true) → (ws.filter k).map x = l.filter h'
  | [], ws, e, _, _ => by
    cases ws with
    | nil => rfl
    | cons => cases e
  | r :: l, ws, e, hk, hs => by
    by_cases hr : h r = true
    · rw [List.filter_cons_of_pos hr] at e
      cases ws with
      | nil => cases e
      | cons w ws =>
        rw [List.map_cons, List.cons.injEq] at e
        have ih := filter_regs (l := l) e.2 (fun v hv => hk v (List.mem_cons_of_mem _ hv)) fun s hs' => hs s (List.mem_cons_of_mem _ hs')
        have hw := hk w List.mem_cons_self
        rw [e.1] at hw
        by_cases hkw : k w = true
        · rw [List.filter_cons_of_pos hkw, List.filter_cons_of_pos (by rw [hw, hkw]), List.map_cons, e.1, ih]
        · rw [List.filter_cons_of_neg hkw, List.filter_cons_of_neg (by rw [hw]; exact hkw), ih]
    · rw [List.filter_cons_of_neg hr] at e
      rw [List.filter_cons_of_neg fun h1 => hr (hs r List.mem_cons_self h1)]
      exact filter_regs e hk fun s hs' => hs s (List.mem_cons_of_mem _ hs')

/-- A search of the registers is a search of the list. -/
theorem find_regs {h q : UInt8 → Bool} {p : α → Bool} : ∀ {l : List UInt8} {ws : List α}, ws.map x = l.filter h → (∀ w ∈ ws, p w = q (x w)) →
    (∃ w, ws.find? p = some w ∧ l.find? (fun r => h r && q r) = some (x w)) ∨ (ws.find? p = none ∧ l.find? (fun r => h r && q r) = none)
  | [], ws, e, _ => by
    cases ws with
    | nil => exact .inr ⟨rfl, rfl⟩
    | cons => cases e
  | r :: l, ws, e, hp => by
    by_cases hr : h r = true
    · rw [List.filter_cons_of_pos hr] at e
      cases ws with
      | nil => cases e
      | cons w ws =>
        rw [List.map_cons, List.cons.injEq] at e
        have hw := hp w List.mem_cons_self
        rw [e.1] at hw
        by_cases hq : q r = true
        · exact .inl ⟨w, by rw [List.find?_cons_of_pos (by rw [hw]; exact hq)], by rw [List.find?_cons_of_pos (by rw [hr, hq]; rfl), e.1]⟩
        · rw [List.find?_cons_of_neg (by rw [hw]; exact hq), List.find?_cons_of_neg (by rw [hr]; simpa using hq)]
          exact find_regs e.2 fun v hv => hp v (List.mem_cons_of_mem _ hv)
    · rw [List.filter_cons_of_neg hr] at e
      rw [List.find?_cons_of_neg (by simp [hr])]
      exact find_regs e hp

theorem mem_regs {h : UInt8 → Bool} {l : List UInt8} {ws : List α} (e : ws.map x = l.filter h) {r : UInt8} : (r ∈ l ∧ h r = true) ↔ ∃ w ∈ ws, x w = r := by
  rw [← List.mem_filter, ← e, List.mem_map]

end lists

/-! ## 4. What the slab stands for -/

/-- The words of register `w.x` are window `w`. -/
structure WinAt (b : ByteArray) (w : Window) : Prop where
  min  : rd b (wAt w.x) = w.g.minOff.toUInt32
  span : rd b (wAt w.x + 1) = w.g.span
  made : (rd b (wAt w.x + 2)).toNat = w.made
  bw   : rd b (wAt w.x + 3) = bw w.g

structure CopAt (b : ByteArray) (c : Copy) : Prop where
  off   : rd b (cAt c.x) = c.off.toInt32.toUInt32
  slice : (rd b (cAt c.x + 1)).toNat = c.slice

/-- `s` has the base registers of `ws` and no other. -/
def Bases (s : UInt32) (ws : List Window) : Prop := ∃ a : UInt16, s = a.toUInt32 ∧ ∀ d : UInt16, d &&& a = 0 ↔ ∀ w ∈ ws, d &&& IrOpView.regBit w.g.baseReg = 0

/-- **The slab `b` is the state `L`**, in slice `i` of a block. -/
structure Rep (b : ByteArray) (i : Nat) (L : Live) : Prop where
  size   : 144 ≤ b.size
  cursor : rd b 32 = L.cursor.toUInt32
  fx     : rd b 33 = L.fx.toUInt32
  count  : (rd b 34).toNat = L.count
  slice  : L.slice = i
  wins   : L.wins.map (·.x) = (ringW L.cursor).filter (has (rd b 30))
  cops   : L.copies.map (·.x) = (ringC L.fx).filter (has (rd b 30))
  win    : ∀ w ∈ L.wins, WinAt b w ∧ w.made ≤ L.count
  cop    : ∀ c ∈ L.copies, CopAt b c ∧ c.slice ≤ i
  bases  : Bases (rd b 31) L.wins
  range  : ∀ r : UInt8, r.toNat < 32 → has (rd b 30) r = true → 7 ≤ r.toNat ∧ r.toNat ≤ 15
  ok     : Ok (fun _ => True) L

theorem winAt_congr {b b' : ByteArray} {w : Window} (hx : 7 ≤ w.x.toNat ∧ w.x.toNat ≤ 12) (h : ∀ k, k < 24 → rd b' k = rd b k) (H : WinAt b w) : WinAt b' w := by
  have e : wAt w.x + 3 < 24 := by unfold wAt; omega
  exact ⟨by rw [h _ (by omega)]; exact H.min, by rw [h _ (by omega)]; exact H.span, by rw [h _ (by omega)]; exact H.made, by rw [h _ (by omega)]; exact H.bw⟩

theorem copAt_congr {b b' : ByteArray} {c : Copy} (hx : 13 ≤ c.x.toNat ∧ c.x.toNat ≤ 15) (h : ∀ k, 24 ≤ k → k < 30 → rd b' k = rd b k) (H : CopAt b c) : CopAt b' c := by
  have e : 24 ≤ cAt c.x ∧ cAt c.x + 1 < 30 := by unfold cAt; omega
  exact ⟨by rw [h _ (by omega) (by omega)]; exact H.off, by rw [h _ (by omega) (by omega)]; exact H.slice⟩

namespace Rep
variable {b : ByteArray} {i : Nat} {L : Live}

theorem cur_eq (h : Rep b i L) : cur b = L.cursor := by unfold cur; rw [h.cursor]; exact UInt8.toUInt8_toUInt32 _
theorem fx_eq (h : Rep b i L) : Flat.fx b = L.fx := by unfold Flat.fx; rw [h.fx]; exact UInt8.toUInt8_toUInt32 _

theorem win_iff (h : Rep b i L) {r : UInt8} (hr : 7 ≤ r.toNat ∧ r.toNat ≤ 12) : has (rd b 30) r = true ↔ ∃ w ∈ L.wins, w.x = r := by
  rw [← mem_regs h.wins, mem_ringW _ h.ok.cursor]; exact ⟨fun e => ⟨hr, e⟩, fun e => e.2⟩

theorem cop_iff (h : Rep b i L) {r : UInt8} (hr : 13 ≤ r.toNat ∧ r.toNat ≤ 15) : has (rd b 30) r = true ↔ ∃ c ∈ L.copies, c.x = r := by
  rw [← mem_regs h.cops, mem_ringC _ h.ok.fx]; exact ⟨fun e => ⟨hr, e⟩, fun e => e.2⟩

theorem zero_iff (h : Rep b i L) : rd b 30 = 0 ↔ L.wins = [] ∧ L.copies = [] := by
  constructor
  · intro e
    constructor
    · cases hw : L.wins with
      | nil => rfl
      | cons w ws =>
        have hx := h.ok.wins w (by rw [hw]; exact List.mem_cons_self)
        have := (h.win_iff hx).mpr ⟨w, by rw [hw]; exact List.mem_cons_self, rfl⟩
        rw [e, has_zero (by omega)] at this; cases this
    · cases hw : L.copies with
      | nil => rfl
      | cons w ws =>
        have hx := (h.ok.copies w (by rw [hw]; exact List.mem_cons_self)).1
        have := (h.cop_iff hx).mpr ⟨w, by rw [hw]; exact List.mem_cons_self, rfl⟩
        rw [e, has_zero (by omega)] at this; cases this
  · rintro ⟨e1, e2⟩
    refine mask_zero fun r hr => ?_
    by_cases hh : has (rd b 30) r = true
    · have := h.range r hr hh
      by_cases h12 : r.toNat ≤ 12
      · obtain ⟨w, hw, -⟩ := (h.win_iff ⟨this.1, h12⟩).mp hh; rw [e1] at hw; cases hw
      · obtain ⟨w, hw, -⟩ := (h.cop_iff ⟨by omega, this.2⟩).mp hh; rw [e2] at hw; cases hw
    · exact Bool.eq_false_iff.mpr hh

/-- Fewer windows and copies: the mask says which. -/
theorem mask (h : Rep b i L) {b' : ByteArray} {kw : Window → Bool} {kc : Copy → Bool} (hs : b'.size = b.size)
    (hb : ∀ k, k ≠ 30 → k ≠ 31 → k < 36 → rd b' k = rd b k)
    (hw : ∀ w ∈ L.wins, has (rd b' 30) w.x = kw w) (hc : ∀ c ∈ L.copies, has (rd b' 30) c.x = kc c)
    (sub : ∀ r : UInt8, r.toNat < 32 → has (rd b' 30) r = true → has (rd b 30) r = true)
    (h31 : Bases (rd b' 31) (L.wins.filter kw)) : Rep b' i { L with wins := L.wins.filter kw, copies := L.copies.filter kc } where
  size := by rw [hs]; exact h.size
  cursor := by rw [hb _ (by decide) (by decide) (by decide)]; exact h.cursor
  fx := by rw [hb _ (by decide) (by decide) (by decide)]; exact h.fx
  count := by rw [hb _ (by decide) (by decide) (by decide)]; exact h.count
  slice := h.slice
  wins := filter_regs h.wins hw fun r hr => sub r (by have := (mem_ringW _ h.ok.cursor r).mp hr; omega)
  cops := filter_regs h.cops hc fun r hr => sub r (by have := (mem_ringC _ h.ok.fx r).mp hr; omega)
  win w hw := by
    have hw := (List.mem_filter.mp hw).1
    exact ⟨winAt_congr (h.ok.wins w hw) (fun k hk => hb k (by omega) (by omega) (by omega)) (h.win w hw).1, (h.win w hw).2⟩
  cop c hc := by
    have hc := (List.mem_filter.mp hc).1
    exact ⟨copAt_congr (h.ok.copies c hc).1 (fun k _ hk => hb k (by omega) (by omega) (by omega)) (h.cop c hc).1, (h.cop c hc).2⟩
  bases := h31
  range r hr hh := h.range r hr (sub r hr hh)
  ok := h.ok.sub List.filter_sublist List.filter_sublist rfl rfl

end Rep

/-! ### The base registers -/

theorem u16_and_or (d a b : UInt16) : d &&& (a ||| b) = 0 ↔ d &&& a = 0 ∧ d &&& b = 0 := by
  rw [← UInt16.toNat_inj, ← UInt16.toNat_inj, ← UInt16.toNat_inj, UInt16.toNat_and, UInt16.toNat_and, UInt16.toNat_and, UInt16.toNat_or, Nat.and_or_distrib_left]
  exact Nat.or_eq_zero_iff

theorem basesFrom_spec (b : ByteArray) (m : UInt32) (d : UInt16) : ∀ (k : Nat) (r : UInt8) (a : UInt16), r.toNat + k ≤ 32 →
    (d &&& basesFrom b m k r a = 0 ↔ d &&& a = 0 ∧ ∀ s : UInt8, r.toNat ≤ s.toNat → s.toNat < r.toNat + k → has m s = true → d &&& baseBit b s = 0)
  | 0, r, a, _ => ⟨fun h => ⟨h, fun s h1 h2 => by omega⟩, fun h => h.1⟩
  | k + 1, r, a, hk => by
    have h1 : (r + 1).toNat = r.toNat + 1 := by rw [UInt8.toNat_add]; exact Nat.mod_eq_of_lt (by change r.toNat + 1 < 256; omega)
    unfold basesFrom
    rw [basesFrom_spec b m d k (r + 1) _ (by omega), h1]
    have split_ : (∀ s : UInt8, r.toNat ≤ s.toNat → s.toNat < r.toNat + (k + 1) → has m s = true → d &&& baseBit b s = 0) ↔
        (has m r = true → d &&& baseBit b r = 0) ∧ ∀ s : UInt8, r.toNat + 1 ≤ s.toNat → s.toNat < r.toNat + 1 + k → has m s = true → d &&& baseBit b s = 0 := by
      constructor
      · exact fun h => ⟨h r (Nat.le_refl _) (by omega), fun s h2 h3 => h s (by omega) (by omega)⟩
      · rintro ⟨h2, h3⟩ s h4 h5
        by_cases e : s.toNat = r.toNat
        · rw [UInt8.toNat_inj.mp e]; exact h2
        · exact h3 s (by omega) (by omega)
    rw [split_]
    split
    · rename_i hr
      rw [u16_and_or]
      exact ⟨fun ⟨⟨h2, h3⟩, h4⟩ => ⟨h2, fun _ => h3, h4⟩, fun ⟨h2, h3, h4⟩ => ⟨⟨h2, h3 hr⟩, h4⟩⟩
    · rename_i hr
      exact ⟨fun ⟨h2, h4⟩ => ⟨h2, fun h => absurd h hr, h4⟩, fun ⟨h2, _, h4⟩ => ⟨h2, h4⟩⟩

theorem bw_base (g : WindowGuardPlan) : (bw g).toUInt8 = g.baseReg := by
  apply UInt8.toNat_inj.mp
  have h := g.baseReg.toNat_lt
  unfold bw
  rw [UInt32.toNat_toUInt8, UInt32.toNat_add, UInt8.toNat_toUInt32]
  split
  · rw [show (256 : UInt32).toNat = 256 from rfl]; omega
  · rw [show (0 : UInt32).toNat = 0 from rfl]; omega

theorem WinAt.baseBit {b : ByteArray} {w : Window} (h : WinAt b w) : baseBit b w.x = IrOpView.regBit w.g.baseReg := by
  unfold Flat.baseBit; rw [h.bw, bw_base]

theorem basesFrom_ok {b : ByteArray} {m : UInt32} {ws : List Window} (hm : ∀ r : UInt8, 7 ≤ r.toNat → r.toNat ≤ 12 → (has m r = true ↔ ∃ w ∈ ws, w.x = r))
    (hx : ∀ w ∈ ws, 7 ≤ w.x.toNat ∧ w.x.toNat ≤ 12) (hw : ∀ w ∈ ws, WinAt b w) : Bases (basesFrom b m 6 7 0).toUInt32 ws := by
  refine ⟨_, rfl, fun d => ?_⟩
  rw [basesFrom_spec b m d 6 7 0 (by decide)]
  constructor
  · intro h w hw'
    have := hx w hw'
    rw [← (hw w hw').baseBit]
    exact h.2 w.x this.1 (by change w.x.toNat < 7 + 6; omega) ((hm _ this.1 this.2).mpr ⟨w, hw', rfl⟩)
  · intro h
    refine ⟨by simp, fun s h1 h2 h3 => ?_⟩
    obtain ⟨w, hw', rfl⟩ := (hm s h1 (by change s.toNat < 7 + 6 at h2; omega)).mp h3
    rw [(hw w hw').baseBit]; exact h w hw'

theorem winsKept_iff (d : UInt16) : ∀ ws : List Window, winsKept d ws = true ↔ ∀ w ∈ ws, d &&& IrOpView.regBit w.g.baseReg = 0
  | [] => ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | w :: ws => by
    rw [winsKept, Bool.and_eq_true, beq_iff_eq, winsKept_iff d ws]
    exact ⟨fun ⟨h1, h2⟩ v hv => (List.mem_cons.mp hv).elim (fun e => by rw [e]; exact h1) (h2 v),
      fun h => ⟨h w List.mem_cons_self, fun v hv => h v (List.mem_cons_of_mem _ hv)⟩⟩

theorem Bases.kept {s : UInt32} {ws : List Window} (h : Bases s ws) (d : UInt16) : (s.toUInt16 &&& d == 0) = winsKept d ws := by
  obtain ⟨a, rfl, h⟩ := h
  have e : a.toUInt32.toUInt16 = a := by simp
  rw [e, UInt16.and_comm]
  have := (h d).trans (winsKept_iff d ws).symm
  by_cases hd : d &&& a = 0
  · rw [this.mp hd, hd]; rfl
  · rw [beq_eq_false_iff_ne.mpr hd]; exact (Bool.eq_false_iff.mpr fun e => hd (this.mpr e)).symm

theorem bases_nil : Bases 0 [] := ⟨0, rfl, fun d => ⟨fun _ _ h => (by cases h), fun _ => UInt16.and_zero⟩⟩

theorem all_filter_nil {α : Type} (l : List α) : l.filter (fun _ => false) = [] := by induction l <;> simp_all

theorem Rep.clear {b : ByteArray} {i : Nat} {L : Live} (h : Rep b i L) : Rep (clear b) i { L with wins := [], copies := [] } := by
  have hs := h.size
  have e30 : rd (Flat.clear b) 30 = 0 := by unfold Flat.clear; rw [rd_wr_ne (by decide), rd_wr (by omega)]
  have e31 : rd (Flat.clear b) 31 = 0 := by unfold Flat.clear; rw [rd_wr (by rw [wr_size]; omega)]
  have := h.mask (b' := Flat.clear b) (kw := fun _ => false) (kc := fun _ => false) (by unfold Flat.clear; simp)
    (fun k h1 h2 _ => by unfold Flat.clear; rw [rd_wr_ne (Ne.symm h2), rd_wr_ne (Ne.symm h1)])
    (fun w hw => by rw [e30]; exact has_zero (by have := h.ok.wins w hw; omega))
    (fun w hw => by rw [e30]; exact has_zero (by have := (h.ok.copies w hw).1; omega))
    (fun r hr hh => by rw [e30, has_zero hr] at hh; cases hh) (by rw [e31, all_filter_nil]; exact bases_nil)
  rwa [all_filter_nil, all_filter_nil] at this

/-! ### Dropping -/

theorem dropW_spec (b : ByteArray) (d : UInt16) : ∀ (k : Nat) (r : UInt8) (m : UInt32), r.toNat + k ≤ 32 → ∀ s : UInt8, s.toNat < 32 →
    has (dropW b d k r m) s = (has m s && !(decide (r.toNat ≤ s.toNat ∧ s.toNat < r.toNat + k) && d &&& baseBit b s != 0))
  | 0, r, m, _, s, _ => by
    rw [show decide (r.toNat ≤ s.toNat ∧ s.toNat < r.toNat + 0) = false from decide_eq_false (by omega)]
    simp [dropW]
  | k + 1, r, m, hk, s, hs => by
    have h1 : (r + 1).toNat = r.toNat + 1 := by rw [UInt8.toNat_add]; exact Nat.mod_eq_of_lt (by change r.toNat + 1 < 256; omega)
    unfold dropW
    rw [dropW_spec b d k (r + 1) _ (by omega) s hs, h1]
    by_cases e : r = s
    · subst e
      rw [show decide (r.toNat + 1 ≤ r.toNat ∧ r.toNat < r.toNat + 1 + k) = false from decide_eq_false (by omega),
        show decide (r.toNat ≤ r.toNat ∧ r.toNat < r.toNat + (k + 1)) = true from decide_eq_true (by omega)]
      split
      · rename_i h
        rw [Bool.and_eq_true] at h
        rw [has_flip hs hs h.1, h.1, h.2]; simp
      · rename_i h
        cases h2 : has m r
        · simp
        · rw [h2, Bool.true_and] at h; simp only [Bool.not_eq_true] at h; rw [h]; simp
    · have e' : r.toNat ≠ s.toNat := fun h => e (UInt8.toNat_inj.mp h)
      rw [show decide (r.toNat + 1 ≤ s.toNat ∧ s.toNat < r.toNat + 1 + k) = decide (r.toNat ≤ s.toNat ∧ s.toNat < r.toNat + (k + 1)) from
        decide_eq_decide.mpr (by omega)]
      congr 1
      split
      · rename_i h
        rw [Bool.and_eq_true] at h
        rw [has_flip (by omega) hs h.1, bne_iff_ne.mpr e, Bool.and_true]
      · rfl

theorem dropOp_spec (b : ByteArray) (op : IrOpView) : ∀ (k : Nat) (r : UInt8) (m : UInt32), r.toNat + k ≤ 32 → ∀ s : UInt8, s.toNat < 32 →
    has (dropOp b op k r m) s = (has m s && !(decide (r.toNat ≤ s.toNat ∧ s.toNat < r.toNat + k) && !keptOp (rd b (cAt s)).toUInt16.toInt16 op))
  | 0, r, m, _, s, _ => by
    rw [show decide (r.toNat ≤ s.toNat ∧ s.toNat < r.toNat + 0) = false from decide_eq_false (by omega)]
    simp [dropOp]
  | k + 1, r, m, hk, s, hs => by
    have h1 : (r + 1).toNat = r.toNat + 1 := by rw [UInt8.toNat_add]; exact Nat.mod_eq_of_lt (by change r.toNat + 1 < 256; omega)
    unfold dropOp
    rw [dropOp_spec b op k (r + 1) _ (by omega) s hs, h1]
    by_cases e : r = s
    · subst e
      rw [show decide (r.toNat + 1 ≤ r.toNat ∧ r.toNat < r.toNat + 1 + k) = false from decide_eq_false (by omega),
        show decide (r.toNat ≤ r.toNat ∧ r.toNat < r.toNat + (k + 1)) = true from decide_eq_true (by omega)]
      split
      · rename_i h
        rw [Bool.and_eq_true] at h
        rw [has_flip hs hs h.1, h.1, h.2]; simp
      · rename_i h
        cases h2 : has m r
        · simp
        · rw [h2, Bool.true_and] at h; simp only [Bool.not_eq_true] at h; rw [h]; simp
    · have e' : r.toNat ≠ s.toNat := fun h => e (UInt8.toNat_inj.mp h)
      rw [show decide (r.toNat + 1 ≤ s.toNat ∧ s.toNat < r.toNat + 1 + k) = decide (r.toNat ≤ s.toNat ∧ s.toNat < r.toNat + (k + 1)) from
        decide_eq_decide.mpr (by omega)]
      congr 1
      split
      · rename_i h
        rw [Bool.and_eq_true] at h
        rw [has_flip (by omega) hs h.1, bne_iff_ne.mpr e, Bool.and_true]
      · rfl

theorem dropC_eq (b : ByteArray) (off bytes : Int32) (op : IrOpView) (M : UInt32)
    (he : ∀ r : UInt8, 13 ≤ r.toNat → r.toNat ≤ 15 → has M r = true →
      (off + bytes ≤ Int32.ofUInt32 (rd b (cAt r)) || Int32.ofUInt32 (rd b (cAt r)) + 8 ≤ off) = keptOp (rd b (cAt r)).toUInt16.toInt16 op) :
    ∀ (k : Nat) (r : UInt8) (m : UInt32), 13 ≤ r.toNat → r.toNat + k ≤ 16 → (∀ s : UInt8, s.toNat < 32 → has m s = true → has M s = true) →
      dropC b off bytes k r m = dropOp b op k r m
  | 0, _, _, _, _, _ => rfl
  | k + 1, r, m, h1, h2, hm => by
    have h3 : (r + 1).toNat = r.toNat + 1 := by rw [UInt8.toNat_add]; exact Nat.mod_eq_of_lt (by change r.toNat + 1 < 256; omega)
    unfold dropC dropOp
    dsimp only
    have e : (has m r && !(off + bytes ≤ Int32.ofUInt32 (rd b (cAt r)) || Int32.ofUInt32 (rd b (cAt r)) + 8 ≤ off)) =
        (has m r && !keptOp (rd b (cAt r)).toUInt16.toInt16 op) := by
      cases h : has m r
      · rfl
      · rw [he r h1 (by omega) (hm r (by omega) h)]
    rw [e]
    refine dropC_eq b off bytes op M he k (r + 1) _ (by omega) (by omega) fun s hs hh => hm s hs ?_
    split at hh
    · rename_i h
      rw [Bool.and_eq_true] at h
      rw [has_flip (by omega) hs h.1, Bool.and_eq_true] at hh; exact hh.1
    · exact hh

/-! ## 5. A slot -/

theorem off_back (off : Int16) : off.toInt32.toUInt32.toUInt16.toInt16 = off := by
  apply Int16.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((off.toBitVec.signExtend 32).setWidth 16).getLsbD i = _
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 32 by omega]

theorem off_ofInt (off : Int16) : Int32.ofInt off.toInt = off.toInt32 := by simp

theorem off_word (off : Int16) : Int32.ofUInt32 off.toInt32.toUInt32 = off.toInt32 := rfl

namespace Rep
variable {b : ByteArray} {i : Nat} {L : Live}

theorem setAll_get {b : ByteArray} (hs : 144 ≤ b.size) (m : UInt32) : (setAll b m).size = b.size ∧ rd (setAll b m) 30 = m ∧
    rd (setAll b m) 31 = (basesFrom b m 6 7 0).toUInt32 ∧ ∀ k, k ≠ 30 → k ≠ 31 → rd (setAll b m) k = rd b k := by
  unfold setAll
  dsimp only
  exact ⟨by simp, by rw [rd_wr_ne (by decide), rd_wr (by omega)], by rw [rd_wr (by rw [wr_size]; omega)],
    fun k h1 h2 => by rw [rd_wr_ne (Ne.symm h2), rd_wr_ne (Ne.symm h1)]⟩

theorem filter_true {α : Type} (l : List α) : l.filter (fun _ => true) = l := List.filter_eq_self.mpr fun _ _ => rfl

theorem endW (h : Rep b i L) (d : UInt16) : Rep (endW b d) i { L with wins := L.wins.filter fun w => d &&& IrOpView.regBit w.g.baseReg == 0 } := by
  unfold Flat.endW
  split
  · rename_i hd
    rw [h.bases.kept] at hd
    have e : (L.wins.filter fun w => d &&& IrOpView.regBit w.g.baseReg == 0) = L.wins :=
      List.filter_eq_self.mpr fun w hw => beq_iff_eq.mpr ((winsKept_iff d _).mp hd w hw)
    rw [e]; exact h
  · obtain ⟨g1, g2, g3, g4⟩ := setAll_get h.size (dropW b d 6 7 (rd b 30))
    have hw : ∀ w ∈ L.wins, has (dropW b d 6 7 (rd b 30)) w.x = (d &&& IrOpView.regBit w.g.baseReg == 0) := fun w hw => by
      have hx := h.ok.wins w hw
      rw [dropW_spec b d 6 7 _ (by decide) _ (by omega), (h.win_iff hx).mpr ⟨w, hw, rfl⟩, (h.win w hw).1.baseBit,
        show decide ((7 : UInt8).toNat ≤ w.x.toNat ∧ w.x.toNat < (7 : UInt8).toNat + 6) = true from decide_eq_true (by change 7 ≤ _ ∧ _ < 7 + 6; omega)]
      cases hz : d &&& IrOpView.regBit w.g.baseReg == 0 <;> simp [bne, hz]
    have hc : ∀ c ∈ L.copies, has (dropW b d 6 7 (rd b 30)) c.x = true := fun c hc => by
      have hx := (h.ok.copies c hc).1
      rw [dropW_spec b d 6 7 _ (by decide) _ (by omega), (h.cop_iff hx).mpr ⟨c, hc, rfl⟩,
        show decide ((7 : UInt8).toNat ≤ c.x.toNat ∧ c.x.toNat < (7 : UInt8).toNat + 6) = false from decide_eq_false (by change ¬ (7 ≤ _ ∧ _ < 7 + 6); omega)]
      rfl
    have sub : ∀ r : UInt8, r.toNat < 32 → has (dropW b d 6 7 (rd b 30)) r = true → has (rd b 30) r = true := fun r hr hh => by
      rw [dropW_spec b d 6 7 _ (by decide) _ hr, Bool.and_eq_true] at hh; exact hh.1
    have h' := h.mask (b' := setAll b (dropW b d 6 7 (rd b 30))) (kw := fun w => d &&& IrOpView.regBit w.g.baseReg == 0) (kc := fun _ => true) g1
      (fun k h1 h2 _ => g4 k h1 h2) (fun w hw' => by rw [g2]; exact hw w hw') (fun c hc' => by rw [g2]; exact hc c hc') (fun r hr => by rw [g2]; exact sub r hr) ?_
    · rwa [filter_true] at h'
    · rw [g3]
      refine basesFrom_ok (fun r h1 h2 => ?_) (fun w hw' => h.ok.wins w (List.mem_filter.mp hw').1) fun w hw' => (h.win w (List.mem_filter.mp hw').1).1
      constructor
      · intro hh
        obtain ⟨w, hw', rfl⟩ := (h.win_iff ⟨h1, h2⟩).mp (sub r (by omega) hh)
        exact ⟨w, List.mem_filter.mpr ⟨hw', by rw [← hw w hw']; exact hh⟩, rfl⟩
      · rintro ⟨w, hw', rfl⟩
        obtain ⟨h3, h4⟩ := List.mem_filter.mp hw'
        rw [hw w h3]; exact h4

/-- Only frame slots end. -/
theorem maskC (h : Rep b i L) {m : UInt32} {kc : Copy → Bool} (hw : ∀ r : UInt8, r.toNat ≤ 12 → has m r = has (rd b 30) r)
    (hc : ∀ c ∈ L.copies, has m c.x = kc c) (sub : ∀ r : UInt8, r.toNat < 32 → has m r = true → has (rd b 30) r = true) :
    Rep (wr b 30 m) i { L with copies := L.copies.filter kc } := by
  have hs := h.size
  have g2 : rd (wr b 30 m) 30 = m := rd_wr (by omega) _
  have h' := h.mask (b' := wr b 30 m) (kw := fun _ => true) (kc := kc) (wr_size ..) (fun k h1 _ _ => rd_wr_ne (Ne.symm h1) _)
    (fun w hw' => by
      have hx := h.ok.wins w hw'
      rw [g2, hw _ hx.2, (h.win_iff hx).mpr ⟨w, hw', rfl⟩]) (fun c hc' => by rw [g2]; exact hc c hc') (fun r hr => by rw [g2]; exact sub r hr)
    (by rw [rd_wr_ne (by decide), filter_true]; exact h.bases)
  rwa [filter_true] at h'

theorem cop_off (h : Rep b i L) {c : Copy} (hc : c ∈ L.copies) : (rd b (cAt c.x)).toUInt16.toInt16 = c.off := by rw [(h.cop c hc).1.off, off_back]

theorem dropOp (h : Rep b i L) (op : IrOpView) : Rep (wr b 30 (dropOp b op 3 13 (rd b 30))) i { L with copies := L.copies.filter fun c => keptOp c.off op } := by
  refine h.maskC (fun r hr => ?_) (fun c hc => ?_) fun r hr hh => ?_
  · rw [dropOp_spec b op 3 13 _ (by decide) _ (by omega),
      show decide ((13 : UInt8).toNat ≤ r.toNat ∧ r.toNat < (13 : UInt8).toNat + 3) = false from decide_eq_false (by change ¬ (13 ≤ _ ∧ _); omega)]
    simp
  · have hx := (h.ok.copies c hc).1
    rw [dropOp_spec b op 3 13 _ (by decide) _ (by omega), (h.cop_iff hx).mpr ⟨c, hc, rfl⟩, h.cop_off hc,
      show decide ((13 : UInt8).toNat ≤ c.x.toNat ∧ c.x.toNat < (13 : UInt8).toNat + 3) = true from decide_eq_true (by change 13 ≤ _ ∧ _ < 13 + 3; omega)]
    cases keptOp c.off op <;> rfl
  · rw [dropOp_spec b op 3 13 _ (by decide) _ hr, Bool.and_eq_true] at hh; exact hh.1

theorem over_eq {op : IrOpView} (hc : carries op = true) (L : Live) :
    L.over op = { L with wins := L.wins.filter fun w => op.defRegMask &&& IrOpView.regBit w.g.baseReg == 0, copies := L.copies.filter fun c => keptOp c.off op } := by
  unfold Live.over; rw [ite_eq_left hc]; rfl

theorem over_clear {op : IrOpView} (hc : carries op = false) (L : Live) : L.over op = { L with wins := [], copies := [] } := by
  unfold Live.over; rw [ite_eq_right (by rw [hc]; exact Bool.false_ne_true)]

/-- An operation taken apart. -/
theorem rare (h : Rep b i L) (ir : PackedIrProg) (pc : UInt32) : Rep (rare ir pc b) i (L.over (ir.getSlot pc.toNat)) := by
  unfold Flat.rare
  dsimp only
  cases hc : carries (ir.getSlot pc.toNat)
  · rw [over_clear hc]; exact h.clear
  · rw [over_eq hc]
    exact (h.endW _).dropOp _

/-- A store to the frame. -/
theorem store (h : Rep b i L) {op : IrOpView} {off : Int16} {w : UInt8} (hd : op.defRegMask = 0) (hc : carries op = true)
    (hk : ∀ o, keptOp o op = disjoint off (memWidthOfU8 w) o) : Rep (wr b 30 (dropC b off.toInt32 (widthOf w) 3 13 (rd b 30))) i (L.over op) := by
  have hw : widthOf w = Int32.ofUInt32 (memWidthOfU8 w).bytes.toUInt32 := by
    unfold widthOf memWidthOfU8; split <;> first | rfl | (split <;> first | rfl | contradiction)
  rw [dropC_eq b off.toInt32 (widthOf w) op (rd b 30) (fun r h1 h2 hr => ?_) 3 13 _ (by decide) (by decide) fun _ _ h => h, over_eq hc, hd]
  · have h0 : (L.wins.filter fun w => (0 : UInt16) &&& IrOpView.regBit w.g.baseReg == 0) = L.wins :=
      List.filter_eq_self.mpr fun w _ => by rw [UInt16.zero_and]; rfl
    rw [h0]; exact h.dropOp op
  · obtain ⟨c, hc', rfl⟩ := (h.cop_iff ⟨h1, h2⟩).mp hr
    rw [h.cop_off hc', (h.cop c hc').1.off, off_word, hk]
    unfold disjoint
    dsimp only
    rw [off_ofInt, off_ofInt, hw]

/-- The copy a store makes. -/
theorem made (h : Rep b i L) (off : Int16) {j : UInt32} (hj : j.toNat = i) :
    Rep (wr (wr (wr (wr b (cAt (Flat.fx b)) off.toInt32.toUInt32) (cAt (Flat.fx b) + 1) j) 30 (rd b 30 ||| bit (Flat.fx b))) 33 (nextC (Flat.fx b)).toUInt32) i
      (L.made off) := by
  have hs := h.size
  have hf := h.ok.fx
  rw [h.fx_eq]
  have hr : 24 ≤ cAt L.fx ∧ cAt L.fx + 1 < 30 := by unfold cAt; omega
  have hset : ∀ r : UInt8, r.toNat < 32 → has (rd b 30 ||| bit L.fx) r = (has (rd b 30) r || L.fx == r) := fun r hr => has_set (by omega) hr
  have other : ∀ k, k ≠ cAt L.fx → k ≠ cAt L.fx + 1 → k ≠ 30 → k ≠ 33 →
      rd (wr (wr (wr (wr b (cAt L.fx) off.toInt32.toUInt32) (cAt L.fx + 1) j) 30 (rd b 30 ||| bit L.fx)) 33 (nextC L.fx).toUInt32) k = rd b k := fun k h1 h2 h3 h4 => by
    rw [rd_wr_ne (Ne.symm h4), rd_wr_ne (Ne.symm h3), rd_wr_ne (Ne.symm h2), rd_wr_ne (Ne.symm h1)]
  have e30 : rd (wr (wr (wr (wr b (cAt L.fx) off.toInt32.toUInt32) (cAt L.fx + 1) j) 30 (rd b 30 ||| bit L.fx)) 33 (nextC L.fx).toUInt32) 30 = rd b 30 ||| bit L.fx := by
    rw [rd_wr_ne (by decide), rd_wr (by simp only [wr_size]; omega)]
  have en : (nextC L.fx) = (if L.fx == 15 then 13 else L.fx + 1) := rfl
  refine ⟨by simpa using hs, by rw [other _ (by omega) (by omega) (by decide) (by decide)]; exact h.cursor, by rw [rd_wr (by simp only [wr_size]; omega)]; rfl,
    by rw [other _ (by omega) (by omega) (by decide) (by decide)]; exact h.count, h.slice, ?_, ?_, fun w hw => ?_, fun c hc => ?_, ?_, fun r hr' hh => ?_, h.ok.made trivial⟩
  · rw [e30]
    show L.wins.map (·.x) = _
    rw [h.wins]
    refine List.filter_congr fun r hr => ?_
    have := (mem_ringW _ h.ok.cursor r).mp hr
    rw [hset r (by omega), beq_eq_false_iff_ne.mpr (fun e => by rw [← e] at this; omega), Bool.or_false]
  · rw [e30]
    show L.fx :: (L.copies.filter (·.x != L.fx)).map (·.x) = (ringC (nextC L.fx)).filter _
    rw [ringC_next _ hf, List.filter_cons_of_pos (by rw [hset _ (by omega)]; simp)]
    congr 1
    rw [filter_regs (h' := fun r => has (rd b 30) r && r != L.fx) h.cops (fun c hc => by rw [(h.cop_iff (h.ok.copies c hc).1).mpr ⟨c, hc, rfl⟩, Bool.true_and])
      (fun r _ h => by rw [Bool.and_eq_true] at h; exact h.1), List.filter_filter]
    refine List.filter_congr fun r hr => ?_
    have := (mem_ringC _ hf r).mp hr
    rw [hset r (by omega)]
    by_cases e : L.fx = r
    · subst e; simp
    · rw [beq_eq_false_iff_ne.mpr e, Bool.or_false]
  · have hx := h.ok.wins w hw
    exact ⟨winAt_congr hx (fun k hk => other k (by omega) (by omega) (by omega) (by omega)) (h.win w hw).1, (h.win w hw).2⟩
  · rcases List.mem_cons.mp hc with rfl | hc
    · refine ⟨⟨?_, ?_⟩, Nat.le_of_eq h.slice⟩
      · show rd _ (cAt L.fx) = _
        rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr (by omega)]
      · show (rd _ (cAt L.fx + 1)).toNat = L.slice
        rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr (by rw [wr_size]; omega), hj, h.slice]
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp hc
      have hx := (h.ok.copies c h1).1
      have ne : c.x.toNat ≠ L.fx.toNat := fun e => (bne_iff_ne.mp h2) (UInt8.toNat_inj.mp e)
      have a1 : cAt c.x ≠ cAt L.fx ∧ cAt c.x ≠ cAt L.fx + 1 ∧ cAt c.x + 1 ≠ cAt L.fx ∧ cAt c.x + 1 ≠ cAt L.fx + 1 ∧ cAt c.x + 1 < 30 := by unfold cAt; omega
      exact ⟨⟨by rw [other _ a1.1 a1.2.1 (by omega) (by omega)]; exact (h.cop c h1).1.off,
        by rw [other _ a1.2.2.1 a1.2.2.2.1 (by omega) (by omega)]; exact (h.cop c h1).1.slice⟩, (h.cop c h1).2⟩
  · rw [other _ (by omega) (by omega) (by decide) (by decide)]; exact h.bases
  · rw [e30, hset r hr', Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact h.range r hr' hh
    · rw [← beq_iff_eq.mp hh]; omega

end Rep

/-- The forward pass over an operation, without its shortcuts. `M` is what the operation leaves. -/
def slotOver (pc : Nat) (op : IrOpView) (M : Live) : Live × Option Mark :=
  match op with
  | .fastFrameStoreReg .b8 src off => if src < 10 then (M.made off, some (.store pc M.fx)) else (M, none)
  | .fastFrameLoad .b8 dst off => if dst < 10 then match M.copies.find? fun c => c.off == off && M.slice - c.slice ≤ 32 with
      | some c => (M, some (.load pc c.cert))
      | none => (M, none)
    else (M, none)
  | _ => (M, none)

theorem slot_eq (pc : Nat) (op : IrOpView) (L : Live) : L.slot pc op = slotOver pc op (L.over op) := by
  unfold Live.slot
  split
  · rename_i h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    have e0 : L.over op = L := by
      unfold Live.over; rw [h.1, h.2]
      obtain ⟨w, c, x, f, n, k⟩ := L
      obtain ⟨rfl, rfl⟩ := h
      split <;> rfl
    rw [e0]
    unfold slotOver Live.made
    rw [h.2]
    cases op with
    | fastFrameStoreReg w s o => cases w <;> rfl
    | fastFrameLoad w s o =>
      cases w <;> first | rfl | (dsimp only [List.find?]; split <;> rfl)
    | _ => rfl
  split
  · rename_i h
    have hc : carries op = false := by simpa using h
    rw [Rep.over_clear hc]
    cases op with
    | fastFrameStoreReg w s o => cases hc
    | fastFrameLoad w s o => cases hc
    | _ => rfl
  · rename_i h
    have hc : carries op = true := by simpa using h
    rw [drop_over hc]
    rfl

/-! ## 6. The marks -/

/-- The registers `m` and the frame slots `fs` are those of the certificates `cs`. -/
def Need (cs : List Cert) (m : UInt32) (fs : List Frame) : Prop := (∀ r : UInt8, r.toNat < 32 → has m r = cs.any (·.reg == r)) ∧ fs = framesOf cs

theorem step_go {α : Type} (w d pc : UInt64) (m : UInt32) (fs : List Frame) (p : Plan) (go : UInt32 → List Frame → Plan → α) :
    step w d pc m fs p go = let r := step w d pc m fs p (fun a b c => (a, b, c)); go r.1 r.2.1 r.2.2 := by
  unfold step
  dsimp only
  repeat' split
  all_goals first | rfl | contradiction

theorem backward_congr {b b' : ByteArray} : ∀ {n : Nat}, (∀ q, 18 ≤ q → q < 18 + n → rq b' q = rq b q) → ∀ m fs p, backward b' n m fs p = backward b n m fs p
  | 0, _, _, _, _ => by rw [backward, backward]
  | n + 1, h, m, fs, p => by
    conv => lhs; rw [backward]
    conv => rhs; rw [backward]
    dsimp only
    rw [h _ (by omega) (by omega)]
    split
    · rw [step_go, step_go (go := backward b (n - 2)), h _ (by omega) (by omega), h _ (by omega) (by omega)]
      exact backward_congr (fun q h1 h2 => h q h1 (by omega)) _ _ _
    split
    · exact backward_congr (fun q h1 h2 => h q h1 (by omega)) _ _ _
    · rw [step_go, step_go (go := backward b n)]
      exact backward_congr (fun q h1 h2 => h q h1 (by omega)) _ _ _
termination_by n _ _ _ _ => n
decreasing_by all_goals omega

/-- **The `n` words of the slab represent `ms`**, for whatever is needed behind the state `L`. -/
def Good (b : ByteArray) (n : Nat) (L : Live) (ms : List Mark) : Prop :=
  b.size = 144 + 8 * n ∧ ∀ cs m fs p, (∀ c ∈ cs, c ∈ L.avail) → Need cs m fs → backward b n m fs p = (ms.foldl back (cs, p)).2

/-- The marks are not touched. -/
def Same (b b' : ByteArray) : Prop := b'.size = b.size ∧ ∀ q, 18 ≤ q → rq b' q = rq b q

theorem Same.refl (b : ByteArray) : Same b b := ⟨rfl, fun _ _ => rfl⟩
theorem Same.wr {b b' : ByteArray} (h : Same b b') {j : Nat} (hj : j < 36) (v : UInt32) : Same b (wr b' j v) :=
  ⟨by rw [wr_size, h.1], fun q hq => by rw [rq_wr hj hq, h.2 q hq]⟩
theorem Same.setAll {b b' : ByteArray} (h : Same b b') (m : UInt32) : Same b (setAll b' m) := (h.wr (by decide) _).wr (by decide) _
theorem Same.clear {b b' : ByteArray} (h : Same b b') : Same b (clear b') := (h.wr (by decide) _).wr (by decide) _
theorem Same.endW {b b' : ByteArray} (h : Same b b') (d : UInt16) : Same b (endW b' d) := by
  unfold Flat.endW; split
  · exact h
  · exact h.setAll _

theorem Good.same {b b' : ByteArray} {n : Nat} {L L' : Live} {ms : List Mark} (h : Good b n L ms) (hs : Same b b') (hL : ∀ c ∈ L'.avail, c ∈ L.avail) : Good b' n L' ms :=
  ⟨by rw [hs.1, h.1], fun cs m fs p hc hn => by
    rw [backward_congr (b := b) fun q h1 _ => hs.2 q h1]; exact h.2 cs m fs p (fun c h' => hL c (hc c h')) hn⟩

/-- One step over the words of a mark is a step over the mark `M`. -/
def StepOk (M : Mark) (w d pc : UInt64) (L L' : Live) : Prop := ∀ cs m fs p, (∀ c ∈ cs, c ∈ L'.avail) → Need cs m fs →
  ∃ cs', (∀ c ∈ cs', c ∈ L.avail) ∧ let r := step w d pc m fs p (fun a b c => (a, b, c)); Need cs' r.1 r.2.1 ∧ back (cs, p) M = (cs', r.2.2)

theorem footer_pc (k a c z : UInt8) (pc : UInt32) : footerPc (footer k a c z pc) = pc := by
  unfold footerPc footer
  rw [IrOpView.half2_packLo, IrOpView.half3_packLo]
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_add, UInt16.toNat_toUInt32, UInt32.toNat_toUInt16, UInt32.toNat_shiftLeft,
    UInt32.toNat_shiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show (16 : UInt32).toNat % 32 = 16 from rfl]
  have := pc.toNat_lt
  omega

theorem extend_spec (z : UInt8) :
    (extend z == 0) = false ∧ ((extend z).toNat - 1 = z.toNat ∨ (extend z).toNat - 1 = 0) :=
  u8_all (p := fun z => (extend z == 0) = false ∧ ((extend z).toNat - 1 = z.toNat ∨ (extend z).toNat - 1 = 0))
    256 (by decide) (by decide +kernel) z z.toNat_lt

/-- With no demand, the last word gives a suffix that can be skipped.
    This also holds at the beginning, regardless of the last state word. -/
theorem jump (b : ByteArray) (n : Nat) (fs : List Frame) (p : Plan) :
    backward b (n - (IrOpView.byte3 (rq b (18 + n - 1))).toNat) 0 fs p = backward b n 0 fs p := by
  cases n with
  | zero => rw [Nat.zero_sub]
  | succ n =>
    rw [show 18 + (n + 1) - 1 = 18 + n by omega]
    generalize hz : IrOpView.byte3 (rq b (18 + n)) = z
    by_cases h : z = 0
    · rw [h]; rfl
    have hpos : 0 < z.toNat := Nat.pos_of_ne_zero (fun he => h (UInt8.toNat_inj.mp he))
    conv => rhs; rw [backward]
    dsimp only
    rw [hz, ite_eq_right (by simpa using h), ite_eq_left (beq_self_eq_true _),
      show n + 1 - z.toNat = n - (z.toNat - 1) by omega]

theorem short_step {α : Type} {k x y : UInt8} (h : short k x y = true) (a c : UInt8) (d : UInt64) (pc : UInt32)
    (m : UInt32) (fs : List Frame) (p : Plan) (go : UInt32 → List Frame → Plan → α) :
    step (IrOpView.packLo k x y a c.toUInt16 0) d pc.toUInt64 m fs p go =
      if m == 0 then go m fs p else step (expand k (if k == 3 then x else a) c) 0 pc.toUInt64 m fs p go := by
  simp only [short, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | ⟨⟨rfl, rfl⟩, rfl⟩ <;>
    by_cases hm : m = 0 <;> simp [step, expand, useAt, hm]

theorem mark_size (b : ByteArray) (k x0 x1 s0 s1 : UInt8) (d0 d1 pc : UInt32) :
    (mark b k x0 x1 s0 s1 d0 d1 pc).size = b.size + 8 * (if short k x0 x1 then 1 else 3) := by
  unfold mark
  split <;> simp only [push_size] <;> omega

theorem mark_rd {b : ByteArray} (hs : 144 ≤ b.size) (k x0 x1 s0 s1 : UInt8) (d0 d1 pc : UInt32) {j : Nat} (hj : j < 36) :
    rd (mark b k x0 x1 s0 s1 d0 d1 pc) j = rd b j := by
  unfold mark
  split
  · exact rd_push (by omega) _
  · rw [rd_push (by simp only [push_size]; omega), rd_push (by simp only [push_size]; omega), rd_push (by omega)]

theorem backward_mark {b : ByteArray} {n : Nat} (hz : b.size = 144 + 8 * n)
    (k x y a c : UInt8) (d0 d1 pc : UInt32) (m : UInt32) (fs : List Frame) (p : Plan) :
    backward (mark b k x y a c d0 d1 pc) (n + if short k x y then 1 else 3) m fs p =
      step (IrOpView.packLo k x y a c.toUInt16 0) (IrOpView.packHi d0 d1) pc.toUInt64 m fs p (backward b n) := by
  unfold mark
  split
  · rename_i hs
    let z := IrOpView.byte3 (rq b (18 + n - 1))
    let t := footer k (if k == 3 then x else a) c (extend z) pc
    rw [show b.size / 8 - 1 = 18 + n - 1 by omega, short_step hs, backward]
    dsimp only
    rw [rq_push_self (show b.size = 8 * (18 + n) by omega), footer_pc]
    simp only [footer, IrOpView.byte3_packLo, IrOpView.byte0_packLo, IrOpView.byte1_packLo,
      IrOpView.byte2_packLo, (extend_spec _).1, Bool.false_eq_true, ↓reduceIte]
    have old : ∀ q, 18 ≤ q → q < 18 + n → rq (push b t) q = rq b q := fun _ _ _ => rq_push (by omega) _
    split
    · rename_i hm
      rw [beq_iff_eq] at hm
      subst m
      change backward (push b t) (n - ((extend z).toNat - 1)) 0 fs p = _
      rw [backward_congr (b := b) (n := n - ((extend z).toNat - 1)) (fun q h1 h2 => old q h1 (by omega))]
      rcases (extend_spec z).2 with he | he
      · rw [he]; exact jump b n fs p
      · rw [he, Nat.sub_zero]
    · rw [step_go, step_go (go := backward b n)]
      exact backward_congr old _ _ _
  · have old : ∀ q, 18 ≤ q → q < 18 + n →
        rq (push (push (push b (IrOpView.packLo k x y a c.toUInt16 0)) (IrOpView.packHi d0 d1)) (footer 0 0 0 0 pc)) q = rq b q := by
      intro q _ _
      rw [rq_push (by simp only [push_size]; omega), rq_push (by simp only [push_size]; omega), rq_push (by omega)]
    rw [backward]
    dsimp only
    rw [rq_push_self (by simp only [push_size]; omega), footer_pc]
    simp only [footer, IrOpView.byte3_packLo, beq_self_eq_true, ↓reduceIte]
    rw [show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega,
      rq_push (by simp only [push_size]; omega), rq_push (by simp only [push_size]; omega), rq_push_self (by omega),
      rq_push (by simp only [push_size]; omega), rq_push_self (by simp only [push_size]; omega),
      step_go, step_go (go := backward b n)]
    exact backward_congr old _ _ _

theorem Good.mark {b b' : ByteArray} {n : Nat} {L L' : Live} {ms : List Mark} (h : Good b n L ms) (hs : Same b b') {M : Mark} {k x0 x1 s0 s1 : UInt8} {d0 d1 pc : UInt32}
    (H : StepOk M (IrOpView.packLo k x0 x1 s0 s1.toUInt16 0) (IrOpView.packHi d0 d1) pc.toUInt64 L L') :
    Good (mark b' k x0 x1 s0 s1 d0 d1 pc) (n + if short k x0 x1 then 1 else 3) L' (M :: ms) := by
  have hz : b'.size = 144 + 8 * n := by rw [hs.1, h.1]
  refine ⟨by rw [mark_size]; omega, fun cs m fs p hc hn => ?_⟩
  obtain ⟨cs', h1, h2, h3⟩ := H cs m fs p hc hn
  rw [backward_mark hz, step_go, List.foldl_cons, h3]
  exact (h.same (L' := L) hs fun _ h => h).2 cs' _ _ _ h1 h2

theorem Rep.congr {b b' : ByteArray} {i : Nat} {L : Live} (h : Rep b i L) (hs : 144 ≤ b'.size) (hb : ∀ k, k < 36 → rd b' k = rd b k) : Rep b' i L where
  size := hs
  cursor := by rw [hb _ (by decide)]; exact h.cursor
  fx := by rw [hb _ (by decide)]; exact h.fx
  count := by rw [hb _ (by decide)]; exact h.count
  slice := h.slice
  wins := by rw [hb _ (by decide)]; exact h.wins
  cops := by rw [hb _ (by decide)]; exact h.cops
  win w hw := ⟨winAt_congr (h.ok.wins w hw) (fun k hk => hb k (by omega)) (h.win w hw).1, (h.win w hw).2⟩
  cop c hc := ⟨copAt_congr (h.ok.copies c hc).1 (fun k _ hk => hb k (by omega)) (h.cop c hc).1, (h.cop c hc).2⟩
  bases := by rw [hb _ (by decide)]; exact h.bases
  range := by rw [hb _ (by decide)]; exact h.range
  ok := h.ok

theorem Rep.mark {b : ByteArray} {i : Nat} {L : Live} (h : Rep b i L) (k x0 x1 s0 s1 : UInt8) (d0 d1 pc : UInt32) : Rep (mark b k x0 x1 s0 s1 d0 d1 pc) i L :=
  h.congr (by rw [mark_size]; have := h.size; omega) fun _ hk => mark_rd h.size _ _ _ _ _ _ _ _ hk

/-! ### What each kind does -/

theorem Need.zero {cs : List Cert} {m : UInt32} {fs : List Frame} (h : Need cs m fs) (hr : ∀ c ∈ cs, c.reg.toNat < 32) : (m == 0) = cs.isEmpty := by
  cases cs with
  | nil => rw [beq_iff_eq.mpr (mask_zero fun r hr => (h.1 r hr).trans rfl)]; rfl
  | cons c cs =>
    refine beq_eq_false_iff_ne.mpr fun e => ?_
    have h0 := hr c List.mem_cons_self
    have := h.1 c.reg h0
    rw [e, has_zero h0] at this; simp at this

theorem maskOf_bit : ∀ (cs : List Cert), (∀ c ∈ cs, c.reg.toNat < 16) → ∀ r : UInt8, r.toNat < 16 →
    (maskOf cs).toNat.testBit r.toNat = cs.any fun c => match c with | .win x .. => x == r | .slot .. => false
  | [], _, _, _ => by simp [maskOf]
  | .win x _ _ _ _ :: cs, h, r, hr => by
    have hx : x.toNat < 16 := h _ List.mem_cons_self
    have e : ((1 : UInt16) <<< x.toUInt16).toNat = 2 ^ x.toNat := by
      rw [UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, show (1 : UInt16).toNat = 1 from rfl, Nat.mod_eq_of_lt hx, Nat.one_shiftLeft,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hx)]
    rw [maskOf, UInt16.toNat_or, Nat.testBit_or, maskOf_bit cs (fun c hc => h c (List.mem_cons_of_mem _ hc)) r hr, List.any_cons, e, Nat.testBit_two_pow]
    congr 1
  | .slot _ _ :: cs, h, r, hr => by
    rw [maskOf, maskOf_bit cs (fun c hc => h c (List.mem_cons_of_mem _ hc)) r hr, List.any_cons, Bool.false_or]

/-- Windows are in the registers 7 to 12, frame slots in 13 to 15. -/
def Placed : Cert → Prop
  | .win x .. => 7 ≤ x.toNat ∧ x.toNat ≤ 12
  | .slot x _ => 13 ≤ x.toNat ∧ x.toNat ≤ 15

theorem placed {P : Int16 → Prop} {L : Live} (h : Ok P L) {c : Cert} (hc : c ∈ L.avail) : Placed c := by
  rcases mem_avail.mp hc with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · exact h.wins w hw
  · exact (h.copies w hw).1

theorem Placed.lt {c : Cert} (h : Placed c) : c.reg.toNat < 16 ∧ 7 ≤ c.reg.toNat := by
  cases c with
  | win x => have : 7 ≤ x.toNat ∧ x.toNat ≤ 12 := h; show x.toNat < 16 ∧ 7 ≤ x.toNat; omega
  | slot x => have : 13 ≤ x.toNat ∧ x.toNat ≤ 15 := h; show x.toNat < 16 ∧ 7 ≤ x.toNat; omega

theorem Need.mask {cs : List Cert} {m : UInt32} {fs : List Frame} (h : Need cs m fs) (hp : ∀ c ∈ cs, Placed c) : (m &&& 0x1fff).toUInt16 = maskOf cs := by
  apply UInt16.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 16
  · have e : (UInt8.ofNat t).toNat = t := by rw [UInt8.toNat_ofNat']; omega
    have h2 := maskOf_bit cs (fun c hc => (hp c hc).lt.1) (UInt8.ofNat t) (by rw [e]; exact ht)
    rw [e] at h2
    rw [h2, UInt32.toNat_toUInt16, Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and]
    have h3 := has_eq (m &&& 0x1fff) (r := UInt8.ofNat t) (by rw [e]; omega)
    rw [e] at h3
    rw [← h3, has_low (by rw [e]; omega), h.1 _ (by rw [e]; omega)]
    clear h2 h3 h
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [List.any_cons, List.any_cons, Bool.and_or_distrib_right, ih fun c hc => hp c (List.mem_cons_of_mem _ hc)]
      congr 1
      have hc := hp c List.mem_cons_self
      by_cases e' : c.reg = UInt8.ofNat t
      · cases c with
        | win x =>
          have hc : 7 ≤ x.toNat ∧ x.toNat ≤ 12 := hc
          have e' : x = UInt8.ofNat t := e'
          show (x == _ && _) = (x == _)
          rw [← e', decide_eq_true (UInt8.lt_iff_toNat_lt.mpr (by change x.toNat < 13; omega)), Bool.and_true]
        | slot x =>
          have hc : 13 ≤ x.toNat ∧ x.toNat ≤ 15 := hc
          have e' : x = UInt8.ofNat t := e'
          show (x == _ && _) = false
          rw [← e', decide_eq_false (fun h => by have := UInt8.lt_iff_toNat_lt.mp h; change x.toNat < 13 at this; omega), Bool.and_false]
      · rw [beq_eq_false_iff_ne.mpr e', Bool.false_and]
        cases c with
        | win x => exact (beq_eq_false_iff_ne.mpr e').symm
        | slot x => rfl
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt16.toNat_lt _) (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt16.toNat_lt _) (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- What an item needs in front of it is there. -/
theorem item_need {ir : PackedIrProg} {L : Live} (h : Ok (fun _ => True) L) {it : Item} (hg : it.Good fun _ => True) {M : Mark} (hM : (it.step ir L).2 = some M) {cs : List Cert}
    (hc : ∀ c ∈ cs, c ∈ (it.step ir L).1.avail) : ∀ c ∈ M.need cs, c ∈ L.avail := by
  have := (item_sub (ir := ir) h hg).2 cs hc
  rwa [hM] at this

theorem back_eq {cs : List Cert} {p : Plan} {M : Mark} {cs' : List Cert} {p' : Plan} (h1 : cs' = M.need cs) (h2 : (cs.isEmpty && M.idle) = false → p' = p.modify M.pc fun h => M.tell cs h)
    (h3 : (cs.isEmpty && M.idle) = true → p' = p) : back (cs, p) M = (cs', p') := by
  unfold back
  cases h : cs.isEmpty && M.idle
  · rw [h1, h2 h]; rfl
  · have := Bool.and_eq_true_iff.mp h
    rw [h1, h3 h, List.isEmpty_iff.mp this.1, idle_need this.2]; rfl

@[simp] theorem word_back (x : UInt32) : x.toUInt64.toUInt32 = x := by simp

theorem stepOk_door {L L' : Live} (h' : Ok (fun _ => True) L') {pc : UInt32} (hn : ∀ cs, (∀ c ∈ cs, c ∈ L'.avail) → ∀ c ∈ (Mark.door pc.toNat).need cs, c ∈ L.avail)
    (x0 x1 s0 : UInt8) (s1 : UInt16) (d : UInt64) : StepOk (.door pc.toNat) (IrOpView.packLo 0 x0 x1 s0 s1 0) d pc.toUInt64 L L' := by
  intro cs m fs p hc hN
  have hp : ∀ c ∈ cs, Placed c := fun c h => placed h' (hc c h)
  refine ⟨cs, hn cs hc, ?_⟩
  have hz := hN.zero fun c h => by have := (hp c h).lt; omega
  unfold step
  simp only [IrOpView.byte0_packLo, hz, beq_self_eq_true, Bool.true_or, Bool.and_true, ↓reduceIte, word_back]
  cases he : cs.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hN, back_eq rfl (fun _ => by rw [hN.mask hp]; rfl) fun h => by rw [he] at h; cases h⟩
  · simp only [↓reduceIte]
    exact ⟨hN, back_eq rfl (fun h => by rw [he] at h; cases h) fun _ => rfl⟩

theorem stepOk_done {L L' : Live} (h' : Ok (fun _ => True) L') {pc : UInt32} (hn : ∀ cs, (∀ c ∈ cs, c ∈ L'.avail) → ∀ c ∈ (Mark.done pc.toNat).need cs, c ∈ L.avail)
    (x0 x1 s0 : UInt8) (s1 : UInt16) (d : UInt64) : StepOk (.done pc.toNat) (IrOpView.packLo 2 x0 x1 s0 s1 0) d pc.toUInt64 L L' := by
  intro cs m fs p hc hN
  have hp : ∀ c ∈ cs, Placed c := fun c h => placed h' (hc c h)
  refine ⟨cs, hn cs hc, ?_⟩
  have hz := hN.zero fun c h => by have := (hp c h).lt; omega
  unfold step
  simp only [IrOpView.byte0_packLo, hz, show ((2 : UInt8) == 0) = false from rfl, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte, word_back]
  cases he : cs.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hN, back_eq rfl (fun _ => by rw [hN.mask hp, hN.2]; rfl) fun h => by rw [he] at h; cases h⟩
  · simp only [↓reduceIte]
    exact ⟨hN, back_eq rfl (fun h => by rw [he] at h; cases h) fun _ => rfl⟩

theorem without_frames (x : UInt8) : ∀ cs : List Cert, without x (framesOf cs) = framesOf (cs.filter (·.reg != x))
  | [] => rfl
  | .win y a b c d :: cs => by
    have e : framesOf (.win y a b c d :: cs) = framesOf cs := rfl
    rw [e, without_frames x cs, List.filter_cons]
    split <;> rfl
  | .slot y o :: cs => by
    have e : framesOf (.slot y o :: cs) = ⟨o, y⟩ :: framesOf cs := rfl
    rw [e, without, without_frames x cs, List.filter_cons]
    show (if (y == x) = true then _ else _) = framesOf (if (y != x) = true then _ else _)
    cases h : y == x
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_left (by simp [bne, h])]; rfl
    · rw [ite_eq_left rfl, ite_eq_right (by simp [bne, h])]

theorem any_filter (x r : UInt8) : ∀ cs : List Cert, (cs.filter (·.reg != x)).any (·.reg == r) = (cs.any (·.reg == r) && x != r)
  | [] => rfl
  | c :: cs => by
    rw [List.filter_cons, List.any_cons, Bool.and_or_distrib_right, ← any_filter x r cs]
    by_cases h : c.reg = x
    · rw [ite_eq_right (by simp [h])]
      by_cases h2 : x = r
      · simp [h2]
      · rw [h, beq_eq_false_iff_ne.mpr h2]; simp
    · rw [ite_eq_left (by simpa using h), List.any_cons]
      congr 1
      by_cases h2 : c.reg = r
      · have : x ≠ r := fun e => h (by rw [h2, e])
        simp [bne_iff_ne.mpr this]
      · rw [beq_eq_false_iff_ne.mpr h2]; rfl

theorem stepOk_store {L L' : Live} (h' : Ok (fun _ => True) L') {pc : UInt32} {x : UInt8} (hx : 13 ≤ x.toNat ∧ x.toNat ≤ 15)
    (hn : ∀ cs, (∀ c ∈ cs, c ∈ L'.avail) → ∀ c ∈ (Mark.store pc.toNat x).need cs, c ∈ L.avail)
    (x1 s0 : UInt8) (s1 : UInt16) (d : UInt64) : StepOk (.store pc.toNat x) (IrOpView.packLo 3 x x1 s0 s1 0) d pc.toUInt64 L L' := by
  intro cs m fs p hc hN
  have hp : ∀ c ∈ cs, Placed c := fun c h => placed h' (hc c h)
  refine ⟨_, hn cs hc, ?_⟩
  have hz := hN.zero fun c h => by have := (hp c h).lt; omega
  have hh := hN.1 x (by omega)
  unfold step
  simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, hz, show ((3 : UInt8) == 0) = false from rfl, show ((3 : UInt8) == 2) = false from rfl, beq_self_eq_true,
    Bool.or_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte, word_back]
  cases he : cs.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hm
      refine ⟨⟨fun r hr => ?_, ?_⟩, back_eq rfl (fun _ => ?_) fun h => by rw [he] at h; cases h⟩
      · rw [has_flip (by omega) hr hm, hN.1 r hr]; exact (any_filter x r cs).symm
      · rw [hN.2]; exact without_frames x cs
      · show _ = p.modify pc.toNat fun h => { h with frame := wanted x cs }
        unfold wanted; rw [← hh, hm]; rfl
    · rename_i hm
      have hm := Bool.eq_false_iff.mpr hm
      have e : cs.filter (·.reg != x) = cs := List.filter_eq_self.mpr fun c hc' => bne_iff_ne.mpr fun e => by
        rw [hm] at hh
        exact Bool.false_ne_true (hh.trans (List.any_eq_true.mpr ⟨c, hc', beq_iff_eq.mpr e⟩))
      refine ⟨?_, back_eq rfl (fun _ => ?_) fun h => by rw [he] at h; cases h⟩
      · show Need (cs.filter (·.reg != x)) m fs
        rw [e]; exact hN
      · show _ = p.modify pc.toNat fun h => { h with frame := wanted x cs }
        unfold wanted; rw [← hh, hm]; rfl
  · simp only [↓reduceIte]
    refine ⟨?_, back_eq rfl (fun h => by rw [he] at h; cases h) fun _ => rfl⟩
    rw [List.isEmpty_iff.mp he] at hN ⊢; exact hN

theorem stepOk_load {L L' : Live} (h' : Ok (fun _ => True) L') {pc : UInt32} {c : Copy} (hx : c ∈ L'.copies)
    (hn : ∀ cs, (∀ c ∈ cs, c ∈ L'.avail) → ∀ d ∈ (Mark.load pc.toNat c.cert).need cs, d ∈ L.avail)
    (x1 s0 : UInt8) (s1 : UInt16) (d1 : UInt32) :
    StepOk (.load pc.toNat c.cert) (IrOpView.packLo 4 c.x x1 s0 s1 0) (IrOpView.packHi c.off.toInt32.toUInt32 d1) pc.toUInt64 L L' := by
  intro cs m fs p hc hN
  have hr := (h'.copies c hx).1
  have hca : c.cert ∈ L'.avail := mem_avail.mpr (.inr ⟨c, hx, rfl⟩)
  refine ⟨_, hn cs hc, ?_⟩
  have hh := hN.1 c.x (by omega)
  have same : cs.contains c.cert = cs.any (·.reg == c.x) := by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.any_eq_true]
    constructor
    · exact fun h => ⟨_, h, beq_iff_eq.mpr rfl⟩
    · rintro ⟨d, h1, h2⟩
      have := h'.inj (hc d h1) hca (beq_iff_eq.mp h2)
      rwa [← this]
  unfold step
  simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.word0_packHi, show ((4 : UInt8) == 0) = false from rfl, show ((4 : UInt8) == 2) = false from rfl,
    show ((4 : UInt8) == 3) = false from rfl, show ((4 : UInt8) == 1) = false from rfl, Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, word_back, off_back]
  have bk : ∀ cs', cs' = (Mark.load pc.toNat c.cert).need cs → back (cs, p) (.load pc.toNat c.cert) = (cs', p.modify pc.toNat fun h => { h with frame := c.x }) := fun cs' e =>
    back_eq e (fun _ => rfl) fun h => by rw [Bool.and_eq_true] at h; exact absurd h.2 Bool.false_ne_true
  split
  · rename_i hm
    have e : (Mark.load pc.toNat c.cert).need cs = cs := by
      show (if _ then _ else _) = _
      rw [ite_eq_left (by rw [same, ← hh]; exact hm)]
    refine ⟨?_, bk _ rfl⟩
    rw [e]; exact hN
  · rename_i hm
    have e : (Mark.load pc.toNat c.cert).need cs = c.cert :: cs := by
      show (if _ then _ else _) = _
      rw [ite_eq_right (by rw [same, ← hh]; exact hm)]
    refine ⟨?_, bk _ rfl⟩
    rw [e]
    refine ⟨fun r hr' => ?_, by rw [hN.2]; rfl⟩
    rw [has_set (by omega) hr', hN.1 r hr', List.any_cons, Bool.or_comm]; rfl

/-! ## 7. Over the slots -/

variable {ir : PackedIrProg}

theorem over_avail (op : IrOpView) (L : Live) : ∀ c ∈ (L.over op).avail, c ∈ L.avail := fun _ h => (over_mem h).1

theorem ring_find {f : UInt8 → UInt8} {p : UInt8 → Bool} {F : Nat → UInt8 → UInt8} (h0 : ∀ r, F 0 r = 0) (h1 : ∀ k r, F (k + 1) r = if p r then r else F k (f r)) :
    ∀ k r, F k r = ((ring f k r).find? p).getD 0
  | 0, r => h0 r
  | k + 1, r => by
    rw [h1, ring, List.find?_cons]
    cases p r
    · exact ring_find h0 h1 k (f r)
    · rfl

theorem findC_eq (b : ByteArray) (off : Int32) (m i : UInt32) (k : Nat) (r : UInt8) :
    findC b off m i k r = ((ring prevC k r).find? fun r => has m r && (rd b (cAt r) == off.toUInt32 && i - rd b (cAt r + 1) ≤ 32)).getD 0 :=
  ring_find (F := findC b off m i) (fun _ => rfl) (fun k r => by rw [findC]; simp only [Bool.and_assoc]) k r

theorem findW_eq (b : ByteArray) (g : WindowGuardPlan) (m now : UInt32) (k : Nat) (r : UInt8) :
    findW b g m now k r = ((ring prevW k r).find? fun r => has m r && (now - rd b (wAt r + 2) ≤ 32 && coversR b r g)).getD 0 :=
  ring_find (F := findW b g m now) (fun _ => rfl) (fun k r => by rw [findW]; simp only [Bool.and_assoc]) k r

theorem age_eq {x y : UInt32} {a c : Nat} (hx : x.toNat = a) (hy : y.toNat = c) (h : c ≤ a) : decide (x - y ≤ 32) = decide (a - c ≤ 32) := by
  refine decide_eq_decide.mpr ?_
  rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), hx, hy]; rfl

theorem off_inj {a c : Int16} : (a.toInt32.toUInt32 == c.toInt32.toUInt32) = (a == c) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => by rw [← off_back a, h, off_back], fun h => by rw [h]⟩

/-- The search of the frame slots. -/
theorem findC_spec {b : ByteArray} {i : Nat} {L : Live} (h : Rep b i L) {j : UInt32} (hj : j.toNat = i) (off : Int16) :
    let x := findC b off.toInt32.toUInt32.toInt32 (rd b 30) j 3 (prevC (fx b))
    (∃ c ∈ L.copies, L.copies.find? (fun c => c.off == off && L.slice - c.slice ≤ 32) = some c ∧ x = c.x ∧ c.off = off ∧ x ≠ 0) ∨
      (L.copies.find? (fun c => c.off == off && L.slice - c.slice ≤ 32) = none ∧ x = 0) := by
  dsimp only
  rw [h.fx_eq, findC_eq]
  have key := find_regs (p := fun c : Copy => c.off == off && L.slice - c.slice ≤ 32)
    (q := fun r => rd b (cAt r) == off.toInt32.toUInt32.toInt32.toUInt32 && j - rd b (cAt r + 1) ≤ 32) h.cops fun c hc => by
      have hc := h.cop c hc
      rw [hc.1.off, show off.toInt32.toUInt32.toInt32.toUInt32 = off.toInt32.toUInt32 from rfl, off_inj, age_eq (hj.trans h.slice.symm) hc.1.slice (by rw [h.slice]; exact hc.2)]
  rcases key with ⟨c, h1, h2⟩ | ⟨h1, h2⟩
  · have hc := List.mem_of_find?_eq_some h1
    have h3 := List.find?_some h1
    rw [Bool.and_eq_true, beq_iff_eq] at h3
    refine .inl ⟨c, hc, h1, by rw [h2]; rfl, h3.1, ?_⟩
    rw [h2]
    intro e
    have := (h.ok.copies c hc).1
    rw [show c.x = 0 from e] at this; exact absurd this.1 (by decide)
  · exact .inr ⟨h1, by rw [h2]; rfl⟩

theorem width8 (w : UInt8) : (decide (w ≥ 3) = true → memWidthOfU8 w = .b8) ∧ (¬ decide (w ≥ 3) = true → memWidthOfU8 w ≠ .b8) :=
  u8_all (p := fun w => (decide (w ≥ 3) = true → memWidthOfU8 w = .b8) ∧ (¬ decide (w ≥ 3) = true → memWidthOfU8 w ≠ .b8)) 256 (by decide) (by decide +kernel) w w.toNat_lt

theorem writes_tags (t : UInt8) : (decide (t < 32) && (0x020000fe >>> t.toUInt32) &&& 1 != 0) = (t == 1 || t == 2 || t == 3 || t == 4 || t == 5 || t == 6 || t == 7 || t == 25) :=
  u8_all (p := fun t => (decide (t < 32) && (0x020000fe >>> t.toUInt32) &&& 1 != 0) = (t == 1 || t == 2 || t == 3 || t == 4 || t == 5 || t == 6 || t == 7 || t == 25))
    256 (by decide) (by decide +kernel) t t.toNat_lt

theorem clears_tags (t : UInt8) : (decide (t < 32) && (0x01178701 >>> t.toUInt32) &&& 1 != 0) =
    (t == 0 || t == 8 || t == 9 || t == 10 || t == 15 || t == 16 || t == 17 || t == 18 || t == 20 || t == 24) :=
  u8_all (p := fun t => (decide (t < 32) && (0x01178701 >>> t.toUInt32) &&& 1 != 0) =
    (t == 0 || t == 8 || t == 9 || t == 10 || t == 15 || t == 16 || t == 17 || t == 18 || t == 20 || t == 24)) 256 (by decide) (by decide +kernel) t t.toNat_lt

theorem rests_tags (t : UInt8) (h : t < 32) : ((0x00087800 >>> t.toUInt32) &&& 1 != 0) = (t == 11 || t == 12 || t == 13 || t == 14 || t == 19) :=
  u8_all (p := fun t => t < 32 → ((0x00087800 >>> t.toUInt32) &&& 1 != 0) = (t == 11 || t == 12 || t == 13 || t == 14 || t == 19))
    256 (by decide) (by decide +kernel) t t.toNat_lt h

theorem low_reg {d : UInt8} (h : d < 10) : (IrOpView.regBit d &&& IrOpView.regBit 10 == 0) = true ∧ (d != 10) = true :=
  u8_all (p := fun d => (IrOpView.regBit d &&& IrOpView.regBit 10 == 0) = true ∧ (d != 10) = true) 10 (by decide) (by decide) d (UInt8.lt_iff_toNat_lt.mp h)

/-- An operation that writes one register below `r10` and leaves the frame alone. -/
structure Plain (op : IrOpView) (d : UInt8) : Prop where
  mask    : op.defRegMask = IrOpView.regBit d
  carries : carries op = true
  kept    : ∀ o, keptOp o op = true

theorem plain_tag {lo hi : UInt64} (hd : IrOpView.byte2 lo < 10)
    (ht : (let t := IrOpView.byte0 lo; t == 1 || t == 2 || t == 3 || t == 4 || t == 5 || t == 6 || t == 7 || t == 25) = true ∨ IrOpView.byte0 lo = 21) :
    Plain (IrOpView.decodeSlot lo hi) (IrOpView.byte2 lo) := by
  obtain ⟨h1, h2⟩ := low_reg hd
  dsimp only at ht
  simp only [Bool.or_eq_true, beq_iff_eq] at ht
  rcases ht with (((((((ht | ht) | ht) | ht) | ht) | ht) | ht) | ht) | ht
  all_goals
    unfold IrOpView.decodeSlot
    rw [ht]
    refine ⟨rfl, ?_, fun o => ?_⟩
    · first | rfl | exact h2
    · show (IrOpView.regBit (IrOpView.byte2 lo) &&& IrOpView.regBit 10 == 0 && true) = true
      rw [h1]; rfl

theorem Plain.over {op : IrOpView} {d : UInt8} (H : Plain op d) (L : Live) :
    L.over op = { L with wins := L.wins.filter fun w => IrOpView.regBit d &&& IrOpView.regBit w.g.baseReg == 0 } := by
  rw [Rep.over_eq H.carries, H.mask]
  have : (L.copies.filter fun c => keptOp c.off op) = L.copies := List.filter_eq_self.mpr fun c _ => H.kept _
  rw [this]

theorem slotOver_none {pc : Nat} {op : IrOpView} {M : Live} (h1 : ∀ s o, op = .fastFrameStoreReg .b8 s o → ¬ s < 10) (h2 : ∀ d o, op = .fastFrameLoad .b8 d o → ¬ d < 10) :
    slotOver pc op M = (M, none) := by
  cases op with
  | fastFrameStoreReg w s o =>
    cases w <;> first | rfl | (show (if _ then _ else _) = _; rw [ite_eq_right (h1 s o rfl)])
  | fastFrameLoad w s o =>
    cases w <;> first | rfl | (show (if _ then _ else _) = _; rw [ite_eq_right (h2 s o rfl)])
  | _ => rfl

/-- `op` at the head of the marks. -/
def Did (b' : ByteArray) (i : Nat) (r : Live × Option Mark) (ms : List Mark) : Prop := Rep b' i r.1 ∧ ∃ n, Good b' n r.1 (emit r ms).2

theorem tag_store {lo hi : UInt64} (h : IrOpView.byte0 lo ≠ 22) (w : MemWidth) (s : UInt8) (o : Int16) : IrOpView.decodeSlot lo hi ≠ .fastFrameStoreReg w s o := by
  unfold IrOpView.decodeSlot
  generalize IrOpView.byte0 lo = t at h
  split <;> intro e <;> first | exact h rfl | cases e

theorem tag_load {lo hi : UInt64} (h : IrOpView.byte0 lo ≠ 21) (w : MemWidth) (s : UInt8) (o : Int16) : IrOpView.decodeSlot lo hi ≠ .fastFrameLoad w s o := by
  unfold IrOpView.decodeSlot
  generalize IrOpView.byte0 lo = t at h
  split <;> intro e <;> first | exact h rfl | cases e

theorem fused_over {lo hi : UInt64} {op : IrOpView} (hop : op = IrOpView.decodeSlot lo hi)
    (ht : (IrOpView.byte0 lo == 28 && decide ((IrOpView.half3 lo).toUInt8 < 10)) = true) (L : Live) :
    L.over op = { L with wins := L.wins.filter fun w => fusedMask lo &&& IrOpView.regBit w.g.baseReg == 0 } := by
  rw [Bool.and_eq_true, beq_iff_eq] at ht
  have hc : carries op = true := by rw [hop]; unfold IrOpView.decodeSlot; rw [ht.1]; rfl
  have hm : op.defRegMask = fusedMask lo := by rw [hop]; unfold IrOpView.decodeSlot; rw [ht.1]; rfl
  have hk : ∀ off, keptOp off op = true := fun off => by
    unfold keptOp
    rw [hm, hop]
    unfold IrOpView.decodeSlot
    rw [ht.1]
    change (fusedMask lo &&& IrOpView.regBit 10 == 0 && true) = true
    unfold fusedMask
    split
    · rw [(low_reg (of_decide_eq_true ht.2)).1]; rfl
    · rfl
  have e : (L.copies.filter fun c => keptOp c.off op) = L.copies := List.filter_eq_self.mpr fun c _ => hk c.off
  rw [Rep.over_eq hc, hm, e]

theorem event_spec {b : ByteArray} {i n : Nat} {L : Live} {ms : List Mark} (h : Rep b i L) (G : Good b n L ms) {j : UInt32} (hj : j.toNat = i) {lo hi : UInt64} {pc : UInt32}
    (hop : ir.getSlot pc.toNat = IrOpView.decodeSlot lo hi) : Did (event ir lo pc j b) i (L.slot pc.toNat (ir.getSlot pc.toNat)) ms := by
  have need : ∀ {M : Mark}, (L.slot pc.toNat (ir.getSlot pc.toNat)).2 = some M → ∀ cs, (∀ c ∈ cs, c ∈ (L.slot pc.toNat (ir.getSlot pc.toNat)).1.avail) → ∀ c ∈ M.need cs, c ∈ L.avail :=
    fun hM cs hc => item_need (ir := ir) h.ok (it := .slot pc.toNat (ir.getSlot pc.toNat)) (fun _ _ _ => trivial) hM hc
  -- a slot without a mark
  have quiet : ∀ {b' : ByteArray}, Rep b' i (L.over (ir.getSlot pc.toNat)) → Same b b' →
      slotOver pc.toNat (ir.getSlot pc.toNat) (L.over (ir.getSlot pc.toNat)) = (L.over (ir.getSlot pc.toNat), none) → Did b' i (L.slot pc.toNat (ir.getSlot pc.toNat)) ms :=
    fun h1 h2 h3 => by rw [slot_eq, h3]; exact ⟨h1, n, G.same h2 (over_avail _ _)⟩
  unfold event
  dsimp only
  by_cases t22 : IrOpView.byte0 lo = 22
  · have e : ir.getSlot pc.toNat = .fastFrameStoreReg (memWidthOfU8 (IrOpView.byte1 lo)) (IrOpView.byte2 lo) (Int16.ofUInt16 (IrOpView.half2 lo)) := by
      rw [hop]; unfold IrOpView.decodeSlot; rw [t22]; rfl
    have hr : Rep (wr b 30 (dropC b (Int16.ofUInt16 (IrOpView.half2 lo)).toInt32 (widthOf (IrOpView.byte1 lo)) 3 13 (rd b 30))) i (L.over (ir.getSlot pc.toNat)) :=
      h.store (by rw [e]; rfl) (by rw [e]; rfl) fun o => by
        rw [e]; show (IrOpView.regBit 11 &&& _ == 0 && _) = _
        rfl
    rw [ite_eq_left (beq_iff_eq.mpr t22)]
    split
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      have w8 := (width8 _).1 hc.1
      have hlt := of_decide_eq_true hc.2
      have hsz := h.size
      have g30 : rd (wr b 30 (dropC b (Int16.ofUInt16 (IrOpView.half2 lo)).toInt32 (widthOf (IrOpView.byte1 lo)) 3 13 (rd b 30))) 30 = _ := rd_wr (by omega) _
      have gfx : fx (wr b 30 (dropC b (Int16.ofUInt16 (IrOpView.half2 lo)).toInt32 (widthOf (IrOpView.byte1 lo)) 3 13 (rd b 30))) = fx b := by
        unfold fx; rw [rd_wr_ne (by decide)]
      have hm := hr.made (Int16.ofUInt16 (IrOpView.half2 lo)) hj
      rw [g30, gfx] at hm
      have hf : 24 ≤ cAt (fx b) ∧ cAt (fx b) + 1 < 30 := by rw [h.fx_eq]; have := h.ok.fx; unfold cAt; omega
      have hm' := hm.congr (b' := wr (wr (wr (wr b (cAt (fx b)) (Int16.ofUInt16 (IrOpView.half2 lo)).toInt32.toUInt32) (cAt (fx b) + 1) j) 30
        (dropC b (Int16.ofUInt16 (IrOpView.half2 lo)).toInt32 (widthOf (IrOpView.byte1 lo)) 3 13 (rd b 30) ||| bit (fx b))) 33 (nextC (fx b)).toUInt32) (by simpa using hsz) fun k _ => by
          by_cases k33 : k = 33
          · subst k33; rw [rd_wr (by simp only [wr_size]; omega), rd_wr (by simp only [wr_size]; omega)]
          rw [rd_wr_ne (Ne.symm k33), rd_wr_ne (Ne.symm k33)]
          by_cases k30 : k = 30
          · subst k30; rw [rd_wr (by simp only [wr_size]; omega), rd_wr (by simp only [wr_size]; omega)]
          rw [rd_wr_ne (Ne.symm k30), rd_wr_ne (Ne.symm k30)]
          by_cases k1 : k = cAt (fx b) + 1
          · subst k1; rw [rd_wr (by simp only [wr_size]; omega), rd_wr (by simp only [wr_size]; omega)]
          rw [rd_wr_ne (Ne.symm k1), rd_wr_ne (Ne.symm k1)]
          by_cases k0 : k = cAt (fx b)
          · subst k0; rw [rd_wr (by omega), rd_wr (by simp only [wr_size]; omega)]
          rw [rd_wr_ne (Ne.symm k0), rd_wr_ne (Ne.symm k0), rd_wr_ne (Ne.symm k30)]
      have hsl : L.slot pc.toNat (ir.getSlot pc.toNat) = ((L.over (ir.getSlot pc.toNat)).made (Int16.ofUInt16 (IrOpView.half2 lo)), some (.store pc.toNat L.fx)) := by
        rw [slot_eq]
        have hfx : (L.over (ir.getSlot pc.toNat)).fx = L.fx := (over_sub _ L).2.2.2
        generalize L.over (ir.getSlot pc.toNat) = M at hfx ⊢
        rw [e, w8, ← hfx]
        show (if _ then _ else _) = _
        rw [ite_eq_left hlt]
      rw [hsl]
      rw [hsl] at need
      refine ⟨hm'.mark .., n + 1, ?_⟩
      have sm : Same b (wr (wr (wr (wr b (cAt (fx b)) (Int16.ofUInt16 (IrOpView.half2 lo)).toInt32.toUInt32) (cAt (fx b) + 1) j) 30
        (dropC b (Int16.ofUInt16 (IrOpView.half2 lo)).toInt32 (widthOf (IrOpView.byte1 lo)) 3 13 (rd b 30) ||| bit (fx b))) 33 (nextC (fx b)).toUInt32) :=
        ((((Same.refl b).wr (by omega) _).wr (by omega) _).wr (by decide) _).wr (by decide) _
      refine G.mark sm ?_
      rw [h.fx_eq]
      exact stepOk_store hm.ok h.ok.fx (need rfl) _ _ _ _
    · rename_i hc
      refine quiet hr ((Same.refl b).wr (by decide) _) (slotOver_none (fun s o e' => ?_) fun s o e' => ?_)
      · rw [e] at e'
        injection e' with e1 e2
        intro hlt
        exact hc (by rw [Bool.and_eq_true]; exact ⟨Decidable.byContradiction fun hn => (width8 _).2 hn e1, by rw [e2]; exact decide_eq_true hlt⟩)
      · rw [e] at e'; cases e'
  rw [ite_eq_right (by rw [beq_iff_eq]; exact t22)]
  have ns : ∀ w s o, ir.getSlot pc.toNat ≠ .fastFrameStoreReg w s o := fun w s o => by rw [hop]; exact tag_store t22 w s o
  by_cases t23 : IrOpView.byte0 lo = 23
  · rw [ite_eq_left (beq_iff_eq.mpr t23)]
    have e : ir.getSlot pc.toNat = .fastFrameStoreImm (memWidthOfU8 (IrOpView.byte1 lo)) (Int16.ofUInt16 (IrOpView.half2 lo)) (Int32.ofUInt32 (IrOpView.word0 hi)) := by
      rw [hop]; unfold IrOpView.decodeSlot; rw [t23]; rfl
    refine quiet (h.store (by rw [e]; rfl) (by rw [e]; rfl) fun o => by rw [e]; simp [keptOp, IrOpView.defRegMask]) ((Same.refl b).wr (by decide) _) (slotOver_none (fun s o e' => absurd e' (ns _ _ _)) fun s o e' => ?_)
    rw [e] at e'; cases e'
  rw [ite_eq_right (by rw [beq_iff_eq]; exact t23)]
  by_cases t26 : (IrOpView.byte0 lo == 26 || IrOpView.byte0 lo == 27) = true
  · rw [ite_eq_left t26]
    have e : (ir.getSlot pc.toNat).defRegMask = 0 ∧ carries (ir.getSlot pc.toNat) = true ∧ (∀ o, keptOp o (ir.getSlot pc.toNat) = false) ∧
        ∀ w d o, ir.getSlot pc.toNat ≠ .fastFrameLoad w d o := by
      rw [hop]; unfold IrOpView.decodeSlot
      rcases Bool.or_eq_true_iff.mp t26 with t | t <;> rw [beq_iff_eq.mp t]
      · exact ⟨rfl, rfl, fun o => (by simp [keptOp] : keptOp o (.fastWinStoreReg _ _ _ _ _ _) = false), fun _ _ _ e => by cases e⟩
      · exact ⟨rfl, rfl, fun o => (by simp [keptOp] : keptOp o (.fastWinStoreImm _ _ _ _ _ _) = false), fun _ _ _ e => by cases e⟩
    have hr : Rep (wr b 30 (rd b 30 &&& 0x1fff)) i (L.over (ir.getSlot pc.toNat)) := by
      have := h.maskC (m := rd b 30 &&& 0x1fff) (kc := fun _ => false)
        (fun r hr => by rw [has_low (by omega), decide_eq_true (UInt8.lt_iff_toNat_lt.mpr (by change r.toNat < 13; omega)), Bool.and_true])
        (fun c hc => by
          have hx := (h.ok.copies c hc).1
          rw [has_low (by omega), decide_eq_false (fun h => by have := UInt8.lt_iff_toNat_lt.mp h; change c.x.toNat < 13 at this; omega), Bool.and_false])
        (fun r hr hh => by rw [has_low hr, Bool.and_eq_true] at hh; exact hh.1)
      rw [Rep.over_eq e.2.1, e.1]
      have h0 : (L.wins.filter fun w => (0 : UInt16) &&& IrOpView.regBit w.g.baseReg == 0) = L.wins :=
        List.filter_eq_self.mpr fun w _ => by rw [UInt16.zero_and]; rfl
      have h1 : (L.copies.filter fun c => keptOp c.off (ir.getSlot pc.toNat)) = L.copies.filter fun _ => false := List.filter_congr fun c _ => e.2.2.1 _
      rw [h0, h1]; exact this
    exact quiet hr ((Same.refl b).wr (by decide) _) (slotOver_none (fun s o e' => absurd e' (ns _ _ _)) fun s o e' => absurd e' (e.2.2.2 _ _ _))
  rw [ite_eq_right t26]
  by_cases t21 : (IrOpView.byte0 lo == 21 && decide (IrOpView.byte2 lo < 10)) = true
  · rw [ite_eq_left t21]
    rw [Bool.and_eq_true] at t21
    have t := beq_iff_eq.mp t21.1
    have hlt := of_decide_eq_true t21.2
    have H := plain_tag (hi := hi) hlt (.inr t)
    rw [← hop] at H
    have e : ir.getSlot pc.toNat = .fastFrameLoad (memWidthOfU8 (IrOpView.byte1 lo)) (IrOpView.byte2 lo) (Int16.ofUInt16 (IrOpView.half2 lo)) := by
      rw [hop]; unfold IrOpView.decodeSlot; rw [t]; rfl
    have hr : Rep (endW b (IrOpView.regBit (IrOpView.byte2 lo))) i (L.over (ir.getSlot pc.toNat)) := by rw [H.over]; exact h.endW _
    have sm : Same b (endW b (IrOpView.regBit (IrOpView.byte2 lo))) := (Same.refl b).endW _
    split
    · rename_i hw
      have w8 := (width8 _).1 (decide_eq_true hw)
      have sl : ∀ M : Live, slotOver pc.toNat (ir.getSlot pc.toNat) M = match M.copies.find? fun c => c.off == Int16.ofUInt16 (IrOpView.half2 lo) && M.slice - c.slice ≤ 32 with
          | some c => (M, some (.load pc.toNat c.cert))
          | none => (M, none) := fun M => by
        rw [e, w8]
        show (if _ then _ else _) = _
        rw [ite_eq_left hlt]
        try rfl
      rcases findC_spec hr hj (Int16.ofUInt16 (IrOpView.half2 lo)) with ⟨c, h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
      · rw [ite_eq_left (bne_iff_ne.mpr h5)]
        have hsl : L.slot pc.toNat (ir.getSlot pc.toNat) = (L.over (ir.getSlot pc.toNat), some (.load pc.toNat c.cert)) := by rw [slot_eq, sl, h2]
        rw [hsl]
        rw [hsl] at need
        refine ⟨hr.mark .., _, G.mark sm ?_⟩
        rw [h3, ← h4]
        exact stepOk_load hr.ok h1 (need rfl) _ _ _ _
      · rw [ite_eq_right (by rw [h2]; decide)]
        exact quiet hr sm (by rw [sl, h1])
    · rename_i hw
      refine quiet hr sm (slotOver_none (fun s o e' => absurd e' (ns _ _ _)) fun s o e' => ?_)
      rw [e] at e'
      injection e' with e1
      exact absurd e1 ((width8 _).2 fun h => hw (of_decide_eq_true h))
  rw [ite_eq_right t21]
  have nl : ∀ d o, ir.getSlot pc.toNat = .fastFrameLoad .b8 d o → ¬ d < 10 := fun d o e hlt => by
    rw [hop] at e
    by_cases t : IrOpView.byte0 lo = 21
    · unfold IrOpView.decodeSlot at e
      rw [t] at e
      injection e with e1 e2
      exact t21 (by rw [t, e2]; exact decide_eq_true hlt)
    · exact tag_load t _ _ _ e
  split
  · rename_i tw
    rw [Bool.and_eq_true, writes_tags] at tw
    have H := plain_tag (hi := hi) (of_decide_eq_true tw.2) (.inl tw.1)
    rw [← hop] at H
    exact quiet (by rw [H.over]; exact h.endW _) ((Same.refl b).endW _) (slotOver_none (fun s o e' => absurd e' (ns _ _ _)) nl)
  split
  · rename_i tc
    rw [clears_tags] at tc
    have hc : carries (ir.getSlot pc.toNat) = false := by
      rw [hop]; unfold IrOpView.decodeSlot
      simp only [Bool.or_eq_true, beq_iff_eq] at tc
      rcases tc with ((((((((t | t) | t) | t) | t) | t) | t) | t) | t) | t <;> rw [t] <;> rfl
    exact quiet (by rw [Rep.over_clear hc]; exact h.clear) (Same.refl b).clear (slotOver_none (fun s o e' => absurd e' (ns _ _ _)) nl)
  split
  · rename_i tf
    exact quiet (by rw [fused_over hop tf]; exact h.endW _) ((Same.refl b).endW _) (slotOver_none (fun s o e' => absurd e' (ns _ _ _)) nl)
  · refine quiet (h.rare ir pc) ?_ (slotOver_none (fun s o e' => absurd e' (ns _ _ _)) nl)
    unfold rare
    dsimp only
    split
    · exact (Same.refl b).clear
    · exact ((Same.refl b).endW _).wr (by decide) _

/-! ## 8. The slot loop -/


theorem lo_slot (hz : ir.slots.size % 16 = 0) (pc : UInt32) : ∃ hi, ir.getSlot pc.toNat = IrOpView.decodeSlot (loU ir.slots pc) hi := by
  have e : (pc.toUInt64 <<< 4).toNat = 16 * pc.toNat := by
    have := pc.toNat_lt
    rw [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, show (4 : UInt64).toNat % 64 = 4 from rfl, Nat.shiftLeft_eq]
    omega
  rw [Reach.getSlot_eq_words]
  unfold loU
  rw [e]
  split
  · exact ⟨_, rfl⟩
  · rename_i h
    refine ⟨0, ?_⟩
    have : baReadU64LE ir.slots (16 * pc.toNat) = 0 := by unfold baReadU64LE; rw [ite_eq_right (by omega)]
    rw [this]; rfl

theorem stride_eq (lo hi : UInt64) : (stride lo).toNat = (IrOpView.decodeSlot lo hi).slotStride := by
  rw [← rawStrideOf_decodeSlot]
  unfold stride rawStrideOf
  dsimp only
  by_cases h : IrOpView.byte0 lo < 29
  · rw [ite_eq_left h]
    have h' : ¬ IrOpView.byte0 lo ≥ 29 := fun h2 => absurd (UInt8.lt_iff_toNat_lt.mp h) (Nat.not_lt.mpr (UInt8.le_iff_toNat_le.mp h2))
    rw [ite_eq_right h']
    split <;> rfl
  · rw [ite_eq_right h]
    have h2 : 29 ≤ (IrOpView.byte0 lo).toNat := Nat.not_lt.mp fun h2 => h (UInt8.lt_iff_toNat_lt.mpr h2)
    have h' : IrOpView.byte0 lo ≥ 29 := UInt8.le_iff_toNat_le.mpr h2
    have hn : ¬ (IrOpView.byte0 lo == 6 || IrOpView.byte0 lo == 28) = true := by
      rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
      rintro (e | e) <;> rw [e] at h2 <;> exact absurd h2 (by decide)
    rw [ite_eq_right hn, ite_eq_left h']
    by_cases h0 : IrOpView.byte2 lo = 0
    · rw [h0]; rfl
    · have h1 : (IrOpView.byte2 lo).toNat ≠ 0 := fun e => h0 (UInt8.toNat_inj.mp e)
      rw [ite_eq_right (by simpa using h0), ite_eq_right (by simpa using h1)]
      exact UInt8.toNat_toUInt32 _

/-- The walk over the slots from `pc` to `stop`, with as much fuel as it takes. -/
def W (ir : PackedIrProg) (stop pc : Nat) (L : Live) (ms : List Mark) : Live × List Mark := walkSlots ir stop (stop - pc) pc L ms

theorem walk_fuel {stop : Nat} : ∀ {k k' pc : Nat} {L : Live} {ms : List Mark}, stop - pc ≤ k → stop - pc ≤ k' → walkSlots ir stop k pc L ms = walkSlots ir stop k' pc L ms
  | 0, 0, _, _, _, _, _ => rfl
  | 0, k' + 1, pc, L, ms, h, _ => by unfold walkSlots; rw [ite_eq_left (by omega)]
  | k + 1, 0, pc, L, ms, _, h => by unfold walkSlots; rw [ite_eq_left (by omega)]
  | k + 1, k' + 1, pc, L, ms, h, h' => by
    unfold walkSlots
    have := IrOpView.slotStride_pos (ir.getSlot pc)
    split
    · rfl
    · dsimp only
      split <;> exact walk_fuel (by omega) (by omega)

theorem W_done {stop pc : Nat} {L : Live} {ms : List Mark} (h : stop ≤ pc) : W ir stop pc L ms = (L, ms) := by
  unfold W; rw [show stop - pc = 0 by omega]; rfl

theorem W_step {stop pc : Nat} {L : Live} {ms : List Mark} (h : pc < stop) :
    W ir stop pc L ms = W ir stop (pc + (ir.getSlot pc).slotStride) (L.slot pc (ir.getSlot pc)).1 (emit (L.slot pc (ir.getSlot pc)) ms).2 := by
  have := IrOpView.slotStride_pos (ir.getSlot pc)
  unfold W
  obtain ⟨k, hk⟩ : ∃ k, stop - pc = k + 1 := ⟨stop - pc - 1, by omega⟩
  rw [hk, walkSlots, ite_eq_right (by omega)]
  dsimp only
  generalize L.slot pc (ir.getSlot pc) = r
  obtain ⟨M, _ | m⟩ := r <;> exact walk_fuel (by omega) (by omega)

theorem low_bit {d : UInt8} (h : d < 10) : (IrOpView.regBit d).toNat = 2 ^ d.toNat :=
  u8_all (p := fun d => (IrOpView.regBit d).toNat = 2 ^ d.toNat) 10 (by decide) (by decide) d (UInt8.lt_iff_toNat_lt.mp h)

theorem has_low_bit {a : UInt16} {d : UInt8} (h : d < 10) (h0 : has a.toUInt32 d = false) : IrOpView.regBit d &&& a = 0 := by
  have hd := UInt8.lt_iff_toNat_lt.mp h
  change d.toNat < 10 at hd
  rw [has_eq _ (by omega), UInt16.toNat_toUInt32] at h0
  apply UInt16.toNat_inj.mp
  rw [UInt16.toNat_and, low_bit h]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, Nat.testBit_two_pow, show (0 : UInt16).toNat = 0 from rfl, Nat.zero_testBit]
  by_cases e : d.toNat = t
  · rw [← e, h0, Bool.and_false]
  · rw [decide_eq_false e, Bool.false_and]

theorem Rep.no_copies {b : ByteArray} {i : Nat} {L : Live} (h : Rep b i L) (hm : (rd b 30).toNat < 8192) : L.copies = [] := by
  cases hc : L.copies with
  | nil => rfl
  | cons c cs =>
    have hx := (h.ok.copies c (by rw [hc]; exact List.mem_cons_self)).1
    have := (h.cop_iff hx).mpr ⟨c, by rw [hc]; exact List.mem_cons_self, rfl⟩
    rw [has_eq _ (by omega)] at this
    have h1 := Nat.ge_two_pow_of_testBit this
    have h2 : 2 ^ 13 ≤ 2 ^ c.x.toNat := Nat.pow_le_pow_right (by decide) hx.1
    change (rd b 30).toNat < 2 ^ 13 at hm
    omega

theorem idle_slot {b : ByteArray} {i : Nat} {L : Live} (h : Rep b i L) {lo hi : UInt64} {pc : Nat} (hop : ir.getSlot pc = IrOpView.decodeSlot lo hi)
    (hi' : idle lo (rd b 30) (rd b 31) = true) : L.slot pc (ir.getSlot pc) = (L, none) := by
  rw [slot_eq]
  have over_all : ∀ {op : IrOpView}, carries op = true → (∀ w ∈ L.wins, op.defRegMask &&& IrOpView.regBit w.g.baseReg = 0) → (∀ c ∈ L.copies, keptOp c.off op = true) → L.over op = L := fun hc h1 h2 => by
    rw [Rep.over_eq hc]
    have e1 := List.filter_eq_self (p := fun w : Window => _ &&& IrOpView.regBit w.g.baseReg == 0) |>.mpr fun w hw => beq_iff_eq.mpr (h1 w hw)
    have e2 := List.filter_eq_self (p := fun c : Copy => keptOp c.off _) |>.mpr h2
    rw [e1, e2]
  have empty_load : L.copies = [] → ∀ w d o, slotOver pc (.fastFrameLoad w d o) L = (L, none) := fun h0 w d o => by
    cases w <;> first | rfl | (show (if _ then (match L.copies.find? _ with | some c => _ | none => _) else _) = _; rw [h0]; split <;> rfl)
  unfold idle at hi'
  dsimp only at hi'
  split at hi'
  · rename_i h0
    obtain ⟨e1, e2⟩ := h.zero_iff.mp (beq_iff_eq.mp h0)
    have e : L.over (ir.getSlot pc) = L := by
      cases hc : carries (ir.getSlot pc)
      · rw [Rep.over_clear hc]
        obtain ⟨w, c, x, f, n, k⟩ := L
        cases e1; cases e2; rfl
      · exact over_all hc (fun w hw => by rw [e1] at hw; cases hw) fun c hc => by rw [e2] at hc; cases hc
    rw [e]
    by_cases hl : ∃ w d o, ir.getSlot pc = .fastFrameLoad w d o
    · obtain ⟨w, d, o, hl⟩ := hl; rw [hl]; exact empty_load e2 w d o
    · exact slotOver_none (fun s o e' => absurd e' (by rw [hop]; exact tag_store (bne_iff_ne.mp hi') _ _ _)) fun d o e' => absurd ⟨_, d, o, e'⟩ hl
  split at hi'
  · cases hi'
  rename_i h32
  have h32 : IrOpView.byte0 lo < 32 := UInt8.not_le.mp h32
  split at hi'
  · rename_i ht
    rw [Bool.and_eq_true] at hi'
    have hd := of_decide_eq_true hi'.1
    have hd' := UInt8.lt_iff_toNat_lt.mp hd
    change (IrOpView.byte2 lo).toNat < 10 at hd'
    have hb : has (rd b 31) (IrOpView.byte2 lo) = false := by
      have := beq_iff_eq.mp hi'.2
      unfold has; rw [this]; rfl
    have wt := writes_tags (IrOpView.byte0 lo)
    rw [decide_eq_true h32, Bool.true_and] at wt
    rw [Bool.or_eq_true] at ht
    have H : Plain (ir.getSlot pc) (IrOpView.byte2 lo) := by
      rw [hop]
      rcases ht with ht | ht
      · rw [wt] at ht; exact plain_tag hd (.inl ht)
      · rw [Bool.and_eq_true, beq_iff_eq] at ht; exact plain_tag hd (.inr ht.1)
    obtain ⟨a, ha, hk⟩ := h.bases
    have e : L.over (ir.getSlot pc) = L := over_all H.carries (fun w hw => by
      rw [H.mask]; exact (hk _).mp (has_low_bit hd (by rw [← ha]; exact hb)) w hw) fun c _ => H.kept _
    rw [e]
    by_cases t21 : IrOpView.byte0 lo = 21
    · have ht : (IrOpView.byte0 lo == 21 && decide (rd b 30 < 0x2000)) = true := by
        rcases ht with ht | ht
        · rw [wt, t21] at ht; exact absurd ht (by decide)
        · exact ht
      rw [Bool.and_eq_true] at ht
      have hm := UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true ht.2)
      have e2 := h.no_copies hm
      have e' : ir.getSlot pc = .fastFrameLoad (memWidthOfU8 (IrOpView.byte1 lo)) (IrOpView.byte2 lo) (Int16.ofUInt16 (IrOpView.half2 lo)) := by
        rw [hop]; unfold IrOpView.decodeSlot; rw [t21]; rfl
      rw [e']; exact empty_load e2 _ _ _
    · have t22 : IrOpView.byte0 lo ≠ 22 := fun t => by
        rcases ht with ht | ht
        · rw [wt, t] at ht; exact absurd ht (by decide)
        · rw [t] at ht; exact absurd ht (by simp)
      exact slotOver_none (fun s o e' => absurd e' (by rw [hop]; exact tag_store t22 _ _ _)) fun s o e' => absurd e' (by rw [hop]; exact tag_load t21 _ _ _)
  · rw [rests_tags _ h32] at hi'
    simp only [Bool.or_eq_true, beq_iff_eq] at hi'
    have H : (ir.getSlot pc).defRegMask = 0 ∧ carries (ir.getSlot pc) = true ∧ (∀ o, keptOp o (ir.getSlot pc) = true) ∧ ∀ M, slotOver pc (ir.getSlot pc) M = (M, none) := by
      rw [hop]; unfold IrOpView.decodeSlot
      rcases hi' with (((t | t) | t) | t) | t <;> rw [t] <;> exact ⟨rfl, rfl, fun o => by simp [keptOp, IrOpView.defRegMask], fun _ => rfl⟩
    rw [over_all H.2.1 (fun w _ => by rw [H.1, UInt16.zero_and]) fun c _ => H.2.2.1 _]
    exact H.2.2.2 _

theorem slots_spec (hz : ir.slots.size % 16 = 0) (stop : UInt32) (hs : stop.toNat ≤ 2 ^ 31) {i : Nat} {j : UInt32} (hj : j.toNat = i) :
    ∀ (n : Nat) (pc : UInt32) (b : ByteArray) (L : Live) (ms : List Mark) (k : Nat), stop.toNat - pc.toNat ≤ n → Rep b i L → Good b k L ms →
      Rep (slots ir stop hs j pc b) i (W ir stop.toNat pc.toNat L ms).1 ∧ ∃ k, Good (slots ir stop hs j pc b) k (W ir stop.toNat pc.toNat L ms).1 (W ir stop.toNat pc.toNat L ms).2 := by
  intro n
  unfold slots
  induction n with
  | zero =>
    intro pc b L ms k hn h G
    rw [scan, dite_eq_right (fun h => by have := UInt32.lt_iff_toNat_lt.mp h; omega), W_done (by omega)]
    exact ⟨h, k, G⟩
  | succ n ih =>
    intro pc b L ms k hn h G
    rw [scan]
    split
    · rename_i hlt
      have hlt' := UInt32.lt_iff_toNat_lt.mp hlt
      obtain ⟨hi, hop⟩ := lo_slot hz pc
      have := stride_pos (loU ir.slots pc)
      have e := add_stride hs hlt (loU ir.slots pc)
      dsimp only
      rw [W_step hlt']
      split
      · rename_i hid
        have H := ih (pc + stride (loU ir.slots pc)) _ _ _ k (by omega) h G
        rw [e, stride_eq _ hi, ← hop] at H
        rw [idle_slot h hop hid]
        exact H
      · obtain ⟨h1, k', h2⟩ := event_spec h G hj hop
        have H := ih (pc + stride (loU ir.slots pc)) _ _ _ k' (by omega) h1 h2
        rw [e, stride_eq _ hi, ← hop] at H
        exact H
    · rename_i hge
      rw [W_done (Nat.not_lt.mp fun h => hge (UInt32.lt_iff_toNat_lt.mpr h))]
      exact ⟨h, k, G⟩

/-! ## 9. The guards of a slice -/


theorem bw_inj {g g' : WindowGuardPlan} : (bw g == bw g') = (g.baseReg == g'.baseReg && g.writable == g'.writable) := by
  have n : ∀ g : WindowGuardPlan, (bw g).toNat = g.baseReg.toNat + if g.writable then 256 else 0 := fun g => by
    have := g.baseReg.toNat_lt
    unfold bw
    rw [UInt32.toNat_add, UInt8.toNat_toUInt32]
    split
    · rw [show (256 : UInt32).toNat = 256 from rfl]; omega
    · rw [show (0 : UInt32).toNat = 0 from rfl]; omega
  have h1 := g.baseReg.toNat_lt
  have h2 := g'.baseReg.toNat_lt
  rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, ← UInt32.toNat_inj, ← UInt8.toNat_inj, n, n]
  constructor
  · intro h
    cases h3 : g.writable <;> cases h4 : g'.writable <;> rw [h3, h4] at h <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> first | (exfalso; omega) | exact ⟨by omega, rfl⟩
  · rintro ⟨h3, h4⟩; rw [h3, h4]

theorem WinAt.covers {b : ByteArray} {w : Window} (h : WinAt b w) (g : WindowGuardPlan) : coversR b w.x g = X64Xmm.covers w.g g := by
  unfold coversR X64Xmm.covers
  dsimp only
  rw [h.min, h.span, h.bw, bw_inj]

/-- The search of the windows `ws`, those among `m`. -/
theorem findW_spec {b : ByteArray} {i : Nat} {L : Live} (h : Rep b i L) (g : WindowGuardPlan) {m : UInt32} {ws : List Window}
    (hm : ws.map (·.x) = (ringW L.cursor).filter (has m)) (hs : ∀ w ∈ ws, w ∈ L.wins) :
    let x := findW b g m (rd b 34) 6 (prevW (cur b))
    (∃ w ∈ L.wins, L.find ws g = some w ∧ x = w.x ∧ x ≠ 0) ∨ (L.find ws g = none ∧ x = 0) := by
  dsimp only
  rw [h.cur_eq, findW_eq]
  have key := find_regs (p := fun w : Window => L.count - w.made ≤ 32 && X64Xmm.covers w.g g)
    (q := fun r => rd b 34 - rd b (wAt r + 2) ≤ 32 && coversR b r g) hm fun w hw => by
      have hw := h.win w (hs w hw)
      rw [hw.1.covers, age_eq h.count hw.1.made hw.2]
  rcases key with ⟨w, h1, h2⟩ | ⟨h1, h2⟩
  · have hw := hs w (List.mem_of_find?_eq_some h1)
    refine .inl ⟨w, hw, h1, by rw [h2]; rfl, ?_⟩
    rw [h2]
    intro e
    have := h.ok.wins w hw
    rw [show w.x = 0 from e] at this; exact absurd this.1 (by decide)
  · exact .inr ⟨h1, by rw [h2]; rfl⟩

theorem lookupW_spec {b : ByteArray} {i : Nat} {L : Live} (h : Rep b i L) (g : WindowGuardPlan) {m : UInt32} {ws : List Window}
    (hm : ws.map (·.x) = (ringW L.cursor).filter (has m)) (hs : ∀ w ∈ ws, w ∈ L.wins) :
    let x := lookupW b g m (rd b 34)
    (∃ w ∈ L.wins, L.find ws g = some w ∧ x = w.x ∧ x ≠ 0) ∨ (L.find ws g = none ∧ x = 0) := by
  unfold lookupW
  dsimp only
  split
  · rename_i hz
    rw [Bool.and_eq_true, bne_iff_ne, h.bases.kept] at hz
    refine .inr ⟨?_, rfl⟩
    cases he : L.find ws g with
    | none => rfl
    | some w =>
      obtain ⟨hw, hc⟩ := find_spec he
      have := (winsKept_iff _ _).mp hz.2 w (hs w hw)
      rw [(covers_spec hc).1, UInt16.and_self] at this
      exact absurd this hz.1
  · exact findW_spec h g hm hs

/-- Part of the state, with the base registers counted again. -/
theorem Rep.sub {b : ByteArray} {i : Nat} {L : Live} (h : Rep b i L) {m : UInt32} {kw : Window → Bool} {kc : Copy → Bool}
    (hw : ∀ w ∈ L.wins, has m w.x = kw w) (hc : ∀ c ∈ L.copies, has m c.x = kc c) (sub : ∀ r : UInt8, r.toNat < 32 → has m r = true → has (rd b 30) r = true) :
    Rep (setAll b m) i { L with wins := L.wins.filter kw, copies := L.copies.filter kc } := by
  obtain ⟨g1, g2, g3, g4⟩ := Rep.setAll_get h.size m
  refine h.mask g1 (fun k h1 h2 _ => g4 k h1 h2) (fun w hw' => by rw [g2]; exact hw w hw') (fun c hc' => by rw [g2]; exact hc c hc') (fun r hr => by rw [g2]; exact sub r hr) ?_
  rw [g3]
  refine basesFrom_ok (fun r h1 h2 => ?_) (fun w hw' => h.ok.wins w (List.mem_filter.mp hw').1) fun w hw' => (h.win w (List.mem_filter.mp hw').1).1
  constructor
  · intro hh
    obtain ⟨w, hw', rfl⟩ := (h.win_iff ⟨h1, h2⟩).mp (sub r (by omega) hh)
    exact ⟨w, List.mem_filter.mpr ⟨hw', by rw [← hw w hw']; exact hh⟩, rfl⟩
  · rintro ⟨w, hw', rfl⟩
    obtain ⟨h3, h4⟩ := List.mem_filter.mp hw'
    rw [hw w h3]; exact h4

theorem Ok.keep {L : Live} (h : Ok (fun _ => True) L) (g : WindowGuardPlan) : Ok (fun _ => True) (L.keep g) :=
  ⟨fun w hw => (List.mem_cons.mp hw).elim (fun e => by rw [e]; exact h.cursor) fun hw => h.wins w (List.mem_filter.mp hw).1, h.copies, keep_one h.one g, h.one',
    bump_window h.cursor, h.fx⟩

/-- A new window beside those among `m`. -/
theorem Rep.keep {b b' : ByteArray} {i : Nat} {L : Live} (h : Rep b' i L) (hs : b'.size = b.size) (hb : ∀ k, k ≠ 30 → k ≠ 31 → k < 36 → rd b' k = rd b k) (g : WindowGuardPlan) :
    Rep (keep b g (rd b' 30)) i (L.keep g) := by
  have hz : 144 ≤ b.size := by rw [← hs]; exact h.size
  have hx := h.ok.cursor
  have ec : cur b = L.cursor := by rw [← h.cur_eq]; unfold cur; rw [hb _ (by decide) (by decide) (by decide)]
  have en : (rd b 34).toNat = L.count := by rw [← hb _ (by decide) (by decide) (by decide)]; exact h.count
  unfold Flat.keep
  dsimp only
  rw [ec]
  generalize hv : wr (wr (wr (wr b (wAt L.cursor) g.minOff.toUInt32) (wAt L.cursor + 1) g.span) (wAt L.cursor + 2) (rd b 34)) (wAt L.cursor + 3) (bw g) = v
  have hk : wAt L.cursor + 3 < 24 := by unfold wAt; omega
  have vs : v.size = b.size := by rw [← hv]; simp only [wr_size]
  have vo : ∀ k, k ≠ wAt L.cursor → k ≠ wAt L.cursor + 1 → k ≠ wAt L.cursor + 2 → k ≠ wAt L.cursor + 3 → rd v k = rd b k := fun k h1 h2 h3 h4 => by
    rw [← hv, rd_wr_ne (Ne.symm h4), rd_wr_ne (Ne.symm h3), rd_wr_ne (Ne.symm h2), rd_wr_ne (Ne.symm h1)]
  have v0 : WinAt v ⟨L.cursor, g, L.count⟩ := ⟨by
      show rd v (wAt L.cursor) = _
      rw [← hv, rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr (by omega)], by
      show rd v (wAt L.cursor + 1) = _
      rw [← hv, rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr (by simp only [wr_size]; omega)], by
      show (rd v (wAt L.cursor + 2)).toNat = _
      rw [← hv, rd_wr_ne (by omega), rd_wr (by simp only [wr_size]; omega)]; exact en, by
      show rd v (wAt L.cursor + 3) = _
      rw [← hv, rd_wr (by simp only [wr_size]; omega)]⟩
  obtain ⟨g1, g2, g3, g4⟩ := Rep.setAll_get (b := v) (by omega) (rd b' 30 ||| bit L.cursor)
  have uo : ∀ k, k ≠ 30 → k ≠ 31 → k ≠ 32 → rd (wr (setAll v (rd b' 30 ||| bit L.cursor)) 32 (nextW L.cursor).toUInt32) k = rd v k := fun k h1 h2 h3 => by
    rw [rd_wr_ne (Ne.symm h3), g4 k h1 h2]
  have u30 : rd (wr (setAll v (rd b' 30 ||| bit L.cursor)) 32 (nextW L.cursor).toUInt32) 30 = rd b' 30 ||| bit L.cursor := by rw [rd_wr_ne (by decide), g2]
  have hset : ∀ r : UInt8, r.toNat < 32 → has (rd b' 30 ||| bit L.cursor) r = (has (rd b' 30) r || L.cursor == r) := fun r hr => has_set (by omega) hr
  have low : ∀ k, 24 ≤ k → k < 36 → k ≠ 30 → k ≠ 31 → rd v k = rd b' k := fun k h1 h2 h3 h4 => by rw [vo k (by omega) (by omega) (by omega) (by omega), hb k h3 h4 h2]
  -- the windows of the new state
  have vw : ∀ w ∈ (L.keep g).wins, WinAt v w := fun w hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact v0
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp hw
      have hx' := h.ok.wins w h1
      have ne : w.x.toNat ≠ L.cursor.toNat := fun e => (bne_iff_ne.mp h2) (UInt8.toNat_inj.mp e)
      have a : ∀ t, t < 4 → rd v (wAt w.x + t) = rd b' (wAt w.x + t) := fun t ht => by
        rw [vo _ (by unfold wAt; omega) (by unfold wAt; omega) (by unfold wAt; omega) (by unfold wAt; omega), hb _ (by unfold wAt; omega) (by unfold wAt; omega) (by unfold wAt; omega)]
      have H := (h.win w h1).1
      exact ⟨(a 0 (by decide)).trans H.min, (a 1 (by decide)).trans H.span, by rw [a 2 (by decide)]; exact H.made, (a 3 (by decide)).trans H.bw⟩
  have wi : ∀ r : UInt8, 7 ≤ r.toNat → r.toNat ≤ 12 → (has (rd b' 30 ||| bit L.cursor) r = true ↔ ∃ w ∈ (L.keep g).wins, w.x = r) := fun r h1 h2 => by
    rw [hset r (by omega), Bool.or_eq_true, h.win_iff ⟨h1, h2⟩, beq_iff_eq]
    constructor
    · intro hh
      by_cases e : L.cursor = r
      · exact ⟨_, List.mem_cons_self, e⟩
      · obtain ⟨w, hw, e'⟩ := hh.resolve_right e
        exact ⟨w, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hw, bne_iff_ne.mpr fun e2 => e (by rw [← e2, e'])⟩), e'⟩
    · rintro ⟨w, hw, e⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .inr e
      · exact .inl ⟨w, (List.mem_filter.mp hw).1, e⟩
  refine ⟨by rw [wr_size, g1, vs]; exact hz, by rw [rd_wr (by rw [g1, vs]; omega)]; rfl, ?_, ?_, h.slice, ?_, ?_, fun w hw => ?_, fun c hc => ?_, ?_, fun r hr hh => ?_, Ok.keep h.ok g⟩
  · rw [uo _ (by decide) (by decide) (by decide), low _ (by decide) (by decide) (by decide) (by decide)]; exact h.fx
  · rw [uo _ (by decide) (by decide) (by decide), low _ (by decide) (by decide) (by decide) (by decide)]; exact h.count
  · rw [u30]
    show L.cursor :: (L.wins.filter (·.x != L.cursor)).map (·.x) = (ringW (nextW L.cursor)).filter _
    rw [ringW_next _ hx, List.filter_cons_of_pos (by rw [hset _ (by omega)]; simp)]
    congr 1
    rw [filter_regs (h' := fun r => has (rd b' 30) r && r != L.cursor) h.wins (fun w hw => by rw [(h.win_iff (h.ok.wins w hw)).mpr ⟨w, hw, rfl⟩, Bool.true_and])
      (fun r _ h => by rw [Bool.and_eq_true] at h; exact h.1), List.filter_filter]
    refine List.filter_congr fun r hr => ?_
    have := (mem_ringW _ hx r).mp hr
    rw [hset r (by omega)]
    by_cases e : L.cursor = r
    · subst e; simp
    · rw [beq_eq_false_iff_ne.mpr e, Bool.or_false]
  · rw [u30]
    show L.copies.map (·.x) = _
    rw [h.cops]
    refine List.filter_congr fun r hr => ?_
    have := (mem_ringC _ h.ok.fx r).mp hr
    rw [hset r (by omega), beq_eq_false_iff_ne.mpr (fun e => by rw [← e] at this; omega), Bool.or_false]
  · refine ⟨winAt_congr ((Ok.keep h.ok g).wins w hw) (fun k hk => uo k (by omega) (by omega) (by omega)) (vw w hw), ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Nat.le_refl _
    · exact (h.win w (List.mem_filter.mp hw).1).2
  · exact ⟨copAt_congr (h.ok.copies c hc).1 (fun k h1 h2 => by rw [uo k (by omega) (by omega) (by omega), low k h1 (by omega) (by omega) (by omega)]) (h.cop c hc).1, (h.cop c hc).2⟩
  · rw [rd_wr_ne (by decide), g3]
    exact basesFrom_ok wi (Ok.keep h.ok g).wins vw
  · rw [u30, hset r hr, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact h.range r hr hh
    · rw [← beq_iff_eq.mp hh]; omega

theorem Same.keep {b b' : ByteArray} (h : Same b b') (hx : 7 ≤ (cur b').toNat ∧ (cur b').toNat ≤ 12) (g : WindowGuardPlan) (m : UInt32) : Same b (keep b' g m) := by
  unfold Flat.keep
  have hk : wAt (cur b') + 3 < 24 := by unfold wAt; omega
  exact ((((((h.wr (by omega) _).wr (by omega) _).wr (by omega) _).wr (by omega) _).setAll _).wr (by decide) _)

theorem keep_count {b : ByteArray} (hx : 7 ≤ (cur b).toNat ∧ (cur b).toNat ≤ 12) (hs : 144 ≤ b.size) (g : WindowGuardPlan) (m : UInt32) : rd (Flat.keep b g m) 34 = rd b 34 := by
  unfold Flat.keep
  have hk : wAt (cur b) + 3 < 24 := by unfold wAt; omega
  dsimp only
  rw [rd_wr_ne (by decide), (Rep.setAll_get (by simp only [wr_size]; omega) _).2.2.2 _ (by decide) (by decide), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega)]

/-- One more replay. -/
theorem Rep.next {b : ByteArray} {i : Nat} {L : Live} (h : Rep b i L) {now : UInt32} (hn : now = rd b 34) (ht : (rd b 34).toNat < 2 ^ 32 - 1) :
    Rep (wr b 34 (now + 1)) i { L with count := L.count + 1 } := by
  subst hn
  have hs := h.size
  have o : ∀ k, k ≠ 34 → rd (wr b 34 (rd b 34 + 1)) k = rd b k := fun k hk => rd_wr_ne (Ne.symm hk) _
  refine ⟨by rw [wr_size]; exact hs, by rw [o _ (by decide)]; exact h.cursor, by rw [o _ (by decide)]; exact h.fx, ?_, h.slice, by rw [o _ (by decide)]; exact h.wins,
    by rw [o _ (by decide)]; exact h.cops, fun w hw => ⟨winAt_congr (h.ok.wins w hw) (fun k hk => o k (by omega)) (h.win w hw).1, Nat.le_succ_of_le (h.win w hw).2⟩,
    fun c hc => ⟨copAt_congr (h.ok.copies c hc).1 (fun k _ hk => o k (by omega)) (h.cop c hc).1, (h.cop c hc).2⟩, by rw [o _ (by decide)]; exact h.bases,
    by rw [o _ (by decide)]; exact h.range, ⟨h.ok.wins, h.ok.copies, h.ok.one, h.ok.one', h.ok.cursor, h.ok.fx⟩⟩
  rw [rd_wr (by omega), UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega), h.count]

/-! ### The mark of a head -/

/-- What a mark says of the pointer a check takes. -/
def Reads (u : Option (Use × Cert)) (x : UInt8) (d : UInt32) : Prop :=
  (u = none ∧ x = 0) ∨ ∃ a m s w, (7 ≤ x.toNat ∧ x.toNat ≤ 12) ∧ u = some (⟨x, Int32.ofUInt32 d⟩, .win x a m s w)

theorem Reads.use {u : Option (Use × Cert)} {x : UInt8} {d : UInt32} (h : Reads u x d) : useAt x d = useOf u ∧ (x == 0) = u.isNone := by
  rcases h with ⟨rfl, rfl⟩ | ⟨a, m, s, w, hx, rfl⟩
  · exact ⟨rfl, rfl⟩
  · have : (x == 0) = false := beq_eq_false_iff_ne.mpr fun e => by rw [e] at hx; exact absurd hx.1 (by decide)
    refine ⟨?_, this⟩
    unfold useAt; rw [this]; rfl

theorem Reads.need {u : Option (Use × Cert)} {x : UInt8} {d : UInt32} (h : Reads u x d) {cs : List Cert} {m : UInt32} {fs : List Frame} (hN : Need cs m fs) :
    Need (reads cs u) (add m x) fs := by
  rcases h with ⟨rfl, rfl⟩ | ⟨a, mo, s, w, hx, rfl⟩
  · exact hN
  · have h0 : (x == 0) = false := beq_eq_false_iff_ne.mpr fun e => by rw [e] at hx; exact absurd hx.1 (by decide)
    unfold add
    rw [ite_eq_right (by rw [h0]; exact Bool.false_ne_true)]
    unfold reads
    dsimp only
    refine ⟨fun r hr => ?_, ?_⟩
    · rw [has_set (by omega) hr, hN.1 r hr]
      split
      · rename_i hc
        by_cases e : x = r
        · subst e
          rw [show (cs.any fun c => c.reg == x) = true from List.any_eq_true.mpr ⟨_, List.contains_iff_mem.mp hc, beq_iff_eq.mpr rfl⟩]; rfl
        · rw [beq_eq_false_iff_ne.mpr e, Bool.or_false]
      · rw [List.any_cons, Bool.or_comm]; rfl
    · rw [hN.2]; split <;> rfl

theorem frames_filter {s : UInt8} (hs : s.toNat ≤ 12) : ∀ {cs : List Cert}, (∀ c ∈ cs, Placed c) → framesOf (cs.filter (·.reg != s)) = framesOf cs
  | [], _ => rfl
  | .win y a b c d :: cs, h => by
    have ih := frames_filter hs fun c hc => h c (List.mem_cons_of_mem _ hc)
    rw [List.filter_cons]
    split
    · exact ih
    · exact ih
  | .slot y o :: cs, h => by
    have ih := frames_filter hs fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hy : 13 ≤ y.toNat ∧ y.toNat ≤ 15 := h _ List.mem_cons_self
    rw [List.filter_cons, ite_eq_left (bne_iff_ne.mpr fun e => by have e : y = s := e; rw [e] at hy; omega)]
    show _ :: framesOf _ = _ :: framesOf _
    rw [ih]

theorem want_eq {cs : List Cert} {m : UInt32} {fs : List Frame} (hN : Need cs m fs) {s : UInt8} (hs : s.toNat ≤ 12) : want m s = wanted s cs := by
  unfold want wanted; rw [hN.1 s (by omega)]

theorem stepOk_head {L L' : Live} (h' : Ok (fun _ => True) L') {pc : UInt32} {u0 u1 : Option (Use × Cert)} {x y s0 s1 : UInt8} {d0 d1 : UInt32}
    (hx : Reads u0 x d0) (hy : Reads u1 y d1) (h0 : s0.toNat ≤ 12) (h1 : s1.toNat ≤ 12)
    (hn : ∀ cs, (∀ c ∈ cs, c ∈ L'.avail) → ∀ c ∈ (Mark.head pc.toNat u0 u1 s0 s1).need cs, c ∈ L.avail) :
    StepOk (.head pc.toNat u0 u1 s0 s1) (IrOpView.packLo 1 x y s0 s1.toUInt16 0) (IrOpView.packHi d0 d1) pc.toUInt64 L L' := by
  intro cs m fs p hc hN
  have hp : ∀ c ∈ cs, Placed c := fun c h => placed h' (hc c h)
  refine ⟨_, hn cs hc, ?_⟩
  have hz := hN.zero fun c h => by have := (hp c h).lt; omega
  have s1' : s1.toUInt16.toUInt8 = s1 := by simp
  unfold step
  simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, IrOpView.byte3_packLo, IrOpView.half2_packLo, IrOpView.word0_packHi, IrOpView.word1_packHi,
    show ((1 : UInt8) == 0) = false from rfl, show ((1 : UInt8) == 2) = false from rfl, show ((1 : UInt8) == 3) = false from rfl, beq_self_eq_true, Bool.or_false, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, word_back, s1', hz, hx.use.1, hx.use.2, hy.use.1, hy.use.2]
  have idl : (cs.isEmpty && u0.isNone && u1.isNone) = (cs.isEmpty && (Mark.head pc.toNat u0 u1 s0 s1).idle) := by rw [Bool.and_assoc]; rfl
  split
  · rename_i hi
    rw [idl] at hi
    have := Bool.and_eq_true_iff.mp hi
    refine ⟨?_, back_eq rfl (fun h => by rw [hi] at h; cases h) fun _ => rfl⟩
    rw [List.isEmpty_iff.mp this.1] at hN ⊢
    rw [idle_need this.2]; exact hN
  · rename_i hi
    rw [idl] at hi
    refine ⟨?_, back_eq rfl (fun _ => ?_) fun h => absurd h hi⟩
    · show Need (reads (reads (cs.filter fun c => c.reg != s0 && c.reg != s1) u0) u1) _ _
      refine hy.need (hx.need ?_)
      have ef : (cs.filter fun c => c.reg != s0 && c.reg != s1) = (cs.filter (·.reg != s0)).filter (·.reg != s1) := by
        rw [List.filter_filter]; exact List.filter_congr fun c _ => Bool.and_comm _ _
      rw [ef]
      refine ⟨fun r hr => ?_, ?_⟩
      · rw [has_clr (by omega) hr, has_clr (by omega) hr, hN.1 r hr, any_filter, any_filter]
      · rw [frames_filter h1 fun c hc => hp c (List.mem_filter.mp hc).1, frames_filter h0 hp]; exact hN.2
    · rw [want_eq hN h0, want_eq hN h1]; rfl

theorem use_reads {b : ByteArray} {i : Nat} {L : Live} (h : Rep b i L) {w : Window} (hw : w ∈ L.wins) (g : WindowGuardPlan) : Reads (some (w.use g)) w.x (deltaOf b g w.x) :=
  .inr ⟨_, _, _, _, h.ok.wins w hw, by unfold deltaOf; rw [(h.win w hw).1.min]; rfl⟩

theorem none_reads (d : UInt32) : Reads none 0 d := .inl ⟨rfl, rfl⟩

theorem save_eq {b : ByteArray} {i : Nat} {L : Live} (h : Rep b i L) (g : WindowGuardPlan) (ws : UInt8) : saveOf b g ws = L.saves g ws ∧ (L.saves g ws).toNat ≤ 12 := by
  unfold saveOf Live.saves
  rw [h.cur_eq]
  refine ⟨rfl, ?_⟩
  split
  · exact h.ok.cursor.2
  · decide

theorem Rep.self {b : ByteArray} {i : Nat} {L : Live} (h : Rep b i L) (g : WindowGuardPlan) : Rep (Flat.keep b g (rd b 30)) i (L.keep g) :=
  h.keep rfl (fun _ _ _ _ => rfl) g

theorem fits_iff {g : WindowGuardPlan} (h : fitsG g = true) : Fits g := by
  have h : g.winSlot ≤ 1 := of_decide_eq_true h
  have h := UInt8.le_iff_toNat_le.mp h
  change g.winSlot.toNat ≤ 1 at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with e | e
  · exact .inl (UInt8.toNat_inj.mp e)
  · exact .inr (UInt8.toNat_inj.mp e)

theorem head1_spec {b : ByteArray} {i n : Nat} {L : Live} {ms : List Mark} (h : Rep b i L) (G : Good b n L ms) (ht : (rd b 34).toNat < 2 ^ 32 - 1) {g : WindowGuardPlan} {pc : UInt32}
    {single one fits : Bool}
    (need : ∀ cs, (∀ c ∈ cs, c ∈ (L.head1 g pc.toNat single one fits).1.avail) → ∀ c ∈ ((L.head1 g pc.toNat single one fits).2).need cs, c ∈ L.avail) :
    Did (head1 b g pc single one fits) i ((L.head1 g pc.toNat single one fits).1, some (L.head1 g pc.toNat single one fits).2) ms := by
  have hs := h.size
  unfold head1
  dsimp only
  rcases lookupW_spec h g h.wins fun _ h => h with ⟨w, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left (bne_iff_ne.mpr h4)]
    have e : L.head1 g pc.toNat single one fits = ({ L with copies := if single then [] else L.copies, count := L.count + 1 }, .head pc.toNat (some (w.use g)) none 0 0) := by
      unfold Live.head1; rw [h2]
    rw [e] at need ⊢
    have hr : Rep (if single then wr b 30 (rd b 30 &&& 0x1fff) else b) i { L with copies := if single then [] else L.copies } ∧
        Same b (if single then wr b 30 (rd b 30 &&& 0x1fff) else b) ∧ rd (if single then wr b 30 (rd b 30 &&& 0x1fff) else b) 34 = rd b 34 := by
      split
      · refine ⟨?_, (Same.refl b).wr (by decide) _, rd_wr_ne (by decide) _⟩
        have := h.maskC (m := rd b 30 &&& 0x1fff) (kc := fun _ => false)
          (fun r hr => by rw [has_low (by omega), decide_eq_true (UInt8.lt_iff_toNat_lt.mpr (by change r.toNat < 13; omega)), Bool.and_true])
          (fun c hc => by
            have hx := (h.ok.copies c hc).1
            rw [has_low (by omega), decide_eq_false (fun h => by have := UInt8.lt_iff_toNat_lt.mp h; change c.x.toNat < 13 at this; omega), Bool.and_false])
          (fun r hr hh => by rw [has_low hr, Bool.and_eq_true] at hh; exact hh.1)
        rwa [all_filter_nil] at this
      · exact ⟨h, Same.refl b, rfl⟩
    have hr' := hr.1.next (now := rd b 34) hr.2.2.symm (by rw [hr.2.2]; exact ht)
    refine ⟨hr'.mark .., _, G.mark (hr.2.1.wr (by decide) _) ?_⟩
    rw [h3]
    exact stepOk_head hr'.ok (use_reads h h1 g) (none_reads 0) (by decide) (by decide) need
  · rw [ite_eq_right (by rw [h2]; decide)]
    have e : L.head1 g pc.toNat single one fits = ({ L.keep g with
        wins := if g.writable then (L.keep g).wins.take 1 else (L.keep g).wins
        copies := if single && !fits then [] else L.copies
        count := if one && fits then L.count else L.count + 1 }, .head pc.toNat none none (L.saves g 0) (L.saves g 1)) := by
      unfold Live.head1; rw [h1]
    rw [e] at need ⊢
    generalize hm : (if (single && !fits) = true then (if g.writable = true then rd b 30 &&& 0xe000 else rd b 30) &&& 0x1fff else if g.writable = true then rd b 30 &&& 0xe000 else rd b 30) = m
    have hsm : ∀ r : UInt8, r.toNat < 32 → 7 ≤ r.toNat → r.toNat ≤ 15 → has m r = (has (rd b 30) r && (if r.toNat ≤ 12 then !g.writable else !(single && !fits))) := fun r h1 h2 h3 => by
      have l12 : decide (r < 13) = decide (r.toNat ≤ 12) := decide_eq_decide.mpr (UInt8.lt_iff_toNat_lt.trans (by change r.toNat < 13 ↔ _; omega))
      have l13 : (decide (13 ≤ r) && decide (r ≤ 15)) = !decide (r.toNat ≤ 12) := by
        rw [decide_eq_decide.mpr (UInt8.le_iff_toNat_le (a := 13) (b := r)), decide_eq_decide.mpr (UInt8.le_iff_toNat_le (a := r) (b := 15))]
        change (decide (13 ≤ r.toNat) && decide (r.toNat ≤ 15)) = _
        by_cases h : r.toNat ≤ 12
        · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
        · rw [decide_eq_false h, decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
      rw [← hm]
      cases g.writable <;> cases (single && !fits) <;> by_cases h : r.toNat ≤ 12 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, has_low h1, has_high h1, l12, l13, h, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_and]
    have subm : ∀ r : UInt8, r.toNat < 32 → has m r = true → has (rd b 30) r = true := fun r hr hh => by
      rw [← hm] at hh
      revert hh
      cases g.writable <;> cases (single && !fits) <;> simp only [Bool.false_eq_true, ↓reduceIte, has_low hr, has_high hr, Bool.and_eq_true] <;> intro hh <;>
        first | exact hh | exact hh.1 | exact hh.1.1
    have hr := h.sub (m := m) (kw := fun _ => !g.writable) (kc := fun _ => !(single && !fits))
      (fun w hw => by have := h.ok.wins w hw; rw [hsm _ (by omega) this.1 (by omega), (h.win_iff this).mpr ⟨w, hw, rfl⟩, ite_eq_left this.2]; rfl)
      (fun c hc => by have := (h.ok.copies c hc).1; rw [hsm _ (by omega) (by omega) this.2, (h.cop_iff this).mpr ⟨c, hc, rfl⟩, ite_eq_right (by omega)]; rfl) subm
    obtain ⟨g1, g2, g3, g4⟩ := Rep.setAll_get h.size m
    have hk := hr.keep g1 (fun k h1 h2 _ => g4 k h1 h2) g
    rw [g2] at hk
    have hx : 7 ≤ (cur b).toNat ∧ (cur b).toNat ≤ 12 := by rw [h.cur_eq]; exact h.ok.cursor
    have ec := keep_count hx hs g m
    have ek : ({ L with wins := L.wins.filter fun _ => !g.writable, copies := L.copies.filter fun _ => !(single && !fits) } : Live).keep g =
        { L.keep g with wins := if g.writable then (L.keep g).wins.take 1 else (L.keep g).wins, copies := if single && !fits then [] else L.copies } := by
      have a1 : (L.wins.filter fun _ => !g.writable) = if g.writable then [] else L.wins := by
        cases g.writable
        · exact Rep.filter_true _
        · exact all_filter_nil _
      have a2 : (L.copies.filter fun _ => !(single && !fits)) = if single && !fits then [] else L.copies := by
        cases (single && !fits)
        · exact Rep.filter_true _
        · exact all_filter_nil _
      rw [a1, a2]
      unfold Live.keep
      dsimp only
      cases g.writable <;> rfl
    rw [ek] at hk
    have hf : Rep (if (one && fits) = true then Flat.keep b g m else wr (Flat.keep b g m) 34 (rd b 34 + 1)) i { L.keep g with
        wins := if g.writable then (L.keep g).wins.take 1 else (L.keep g).wins
        copies := if single && !fits then [] else L.copies
        count := if one && fits then L.count else L.count + 1 } := by
      have hnx := hk.next (now := rd b 34) ec.symm (by rw [ec]; exact ht)
      by_cases hof : (one && fits) = true
      · simp only [hof, ↓reduceIte]; exact hk
      · simp only [hof, Bool.false_eq_true, ↓reduceIte]; exact hnx
    have sm : Same b (if (one && fits) = true then Flat.keep b g m else wr (Flat.keep b g m) 34 (rd b 34 + 1)) := by
      split
      · exact (Same.refl b).keep hx g m
      · exact ((Same.refl b).keep hx g m).wr (by decide) _
    refine ⟨hf.mark .., _, G.mark sm ?_⟩
    rw [(save_eq h g 0).1, (save_eq h g 1).1]
    exact stepOk_head hf.ok (none_reads 0) (none_reads 0) (save_eq h g 0).2 (save_eq h g 1).2 need

theorem or_le12 {x y : UInt8} (h : x = 0 ∨ y = 0) (hx : x.toNat ≤ 12) (hy : y.toNat ≤ 12) : (x ||| y).toNat ≤ 12 := by
  rcases h with rfl | rfl
  · rw [(or_zero8 y).2]; exact hy
  · rw [(or_zero8 x).1]; exact hx

theorem head2_spec {b : ByteArray} {i n : Nat} {L : Live} {ms : List Mark} (h : Rep b i L) (G : Good b n L ms) (ht : (rd b 34).toNat < 2 ^ 32 - 1) {g g' : WindowGuardPlan} {pc : UInt32}
    (hne : g.winSlot ≠ g'.winSlot)
    (need : ∀ cs, (∀ c ∈ cs, c ∈ (L.head2 g g' pc.toNat).1.avail) → ∀ c ∈ ((L.head2 g g' pc.toNat).2).need cs, c ∈ L.avail) :
    Did (head2 b g g' pc) i ((L.head2 g g' pc.toNat).1, some (L.head2 g g' pc.toNat).2) ms := by
  have hs := h.size
  have hx : 7 ≤ (cur b).toNat ∧ (cur b).toNat ≤ 12 := by rw [h.cur_eq]; exact h.ok.cursor
  unfold head2
  dsimp only
  rcases lookupW_spec h g h.wins fun _ h => h with ⟨w, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left (bne_iff_ne.mpr h4)]
    rcases lookupW_spec h g' h.wins fun _ h => h with ⟨v, k1, k2, k3, k4⟩ | ⟨k1, k2⟩
    · rw [ite_eq_left (bne_iff_ne.mpr k4)]
      have e : L.head2 g g' pc.toNat = ({ L with count := L.count + 1 }, .head pc.toNat (some (w.use g)) (some (v.use g')) 0 0) := by unfold Live.head2; rw [h2]; dsimp only; rw [k2]
      rw [e] at need ⊢
      have hr := h.next rfl ht
      refine ⟨hr.mark .., _, G.mark ((Same.refl b).wr (by decide) _) ?_⟩
      rw [h3, k3]
      exact stepOk_head hr.ok (use_reads h h1 g) (use_reads h k1 g') (by decide) (by decide) need
    · rw [ite_eq_right (by rw [k2]; decide)]
      have e : L.head2 g g' pc.toNat = ({ L.keep g' with count := L.count + 1 }, .head pc.toNat (some (w.use g)) none (L.saves g' 0) (L.saves g' 1)) := by
        unfold Live.head2; rw [h2]; dsimp only; rw [k1]
      rw [e] at need ⊢
      have ec := keep_count hx hs g' (rd b 30)
      have hr := (h.self g').next (now := rd b 34) ec.symm (by rw [ec]; exact ht)
      refine ⟨hr.mark .., _, G.mark (((Same.refl b).keep hx _ _).wr (by decide) _) ?_⟩
      rw [h3, (save_eq h g' 0).1, (save_eq h g' 1).1]
      exact stepOk_head hr.ok (use_reads h h1 g) (none_reads 0) (save_eq h g' 0).2 (save_eq h g' 1).2 need
  · rw [ite_eq_right (by rw [h2]; decide)]
    have hm : (L.wins.filter (·.x != L.cursor)).map (·.x) = (ringW L.cursor).filter (has (clr (rd b 30) (cur b))) := by
      have := h.ok.cursor
      refine filter_regs h.wins (fun w hw => ?_) fun r hr hh => ?_
      · have := h.ok.wins w hw
        rw [has_clr (by omega) (by omega), (h.win_iff this).mpr ⟨w, hw, rfl⟩, h.cur_eq, Bool.true_and]
        exact bne_comm
      · have := (mem_ringW _ h.ok.cursor r).mp hr
        rw [has_clr (by omega) (by omega), Bool.and_eq_true] at hh; exact hh.1
    rcases lookupW_spec h g' hm fun _ h => (List.mem_filter.mp h).1 with ⟨v, k1, k2, k3, k4⟩ | ⟨k1, k2⟩
    · rw [ite_eq_left (bne_iff_ne.mpr k4)]
      have e : L.head2 g g' pc.toNat = ({ L.keep g with count := L.count + 1 }, .head pc.toNat none (some (v.use g')) (L.saves g 0) (L.saves g 1)) := by
        unfold Live.head2; rw [h1]; dsimp only; rw [k2]
      rw [e] at need ⊢
      have ec := keep_count hx hs g (rd b 30)
      have hr := (h.self g).next (now := rd b 34) ec.symm (by rw [ec]; exact ht)
      refine ⟨hr.mark .., _, G.mark (((Same.refl b).keep hx _ _).wr (by decide) _) ?_⟩
      rw [k3, (save_eq h g 0).1, (save_eq h g 1).1]
      exact stepOk_head hr.ok (none_reads 0) (use_reads h k1 g') (save_eq h g 0).2 (save_eq h g 1).2 need
    · rw [ite_eq_right (by rw [k2]; decide)]
      have e : L.head2 g g' pc.toNat = ({ (L.keep g).keep g' with count := L.count + 1 },
          .head pc.toNat none none (L.saves g 0 ||| (L.keep g).saves g' 0) (L.saves g 1 ||| (L.keep g).saves g' 1)) := by
        unfold Live.head2; rw [h1]; dsimp only; rw [k1]
      rw [e] at need ⊢
      have ec := keep_count hx hs g (rd b 30)
      have hM := h.self g
      have hx' : 7 ≤ (cur (Flat.keep b g (rd b 30))).toNat ∧ (cur (Flat.keep b g (rd b 30))).toNat ≤ 12 := by rw [hM.cur_eq]; exact hM.ok.cursor
      have ec' := (keep_count hx' hM.size g' (rd (Flat.keep b g (rd b 30)) 30)).trans ec
      have hr := (hM.self g').next (now := rd b 34) ec'.symm (by rw [ec']; exact ht)
      refine ⟨hr.mark .., _, G.mark ((((Same.refl b).keep hx _ _).keep hx' _ _).wr (by decide) _) ?_⟩
      rw [(save_eq h g 0).1, (save_eq h g 1).1, (save_eq hM g' 0).1, (save_eq hM g' 1).1]
      have ap : ∀ ws : UInt8, L.saves g ws = 0 ∨ (L.keep g).saves g' ws = 0 := fun ws => by
        unfold Live.saves
        by_cases e1 : g.winSlot = ws
        · right; rw [ite_eq_right (by rw [beq_iff_eq]; exact fun e2 => hne (e1.trans e2.symm))]
        · left; rw [ite_eq_right (by rw [beq_iff_eq]; exact e1)]
      exact stepOk_head hr.ok (none_reads 0) (none_reads 0) (or_le12 (ap 0) (save_eq h g 0).2 (save_eq hM g' 0).2) (or_le12 (ap 1) (save_eq h g 1).2 (save_eq hM g' 1).2) need

/-! ## 10. Slices and blocks -/


/-- A mark that says nothing where nothing is needed need not be made where nothing is kept. -/
theorem Good.idle {b : ByteArray} {n : Nat} {L L' : Live} {ms : List Mark} (h : Good b n L ms) (h0 : L'.wins = [] ∧ L'.copies = []) {M : Mark} (hM : M.idle = true) :
    Good b n L' (M :: ms) := by
  refine ⟨h.1, fun cs m fs p hc hN => ?_⟩
  have e : cs = [] := by
    cases cs with
    | nil => rfl
    | cons c cs =>
      have := hc c List.mem_cons_self
      rw [mem_avail, h0.1, h0.2] at this
      rcases this with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
  subst e
  rw [List.foldl_cons, show back ([], p) M = ([], p) by unfold back; rw [ite_eq_left (by rw [hM]; rfl)]]
  exact h.2 [] m fs p (fun _ h => by cases h) hN

/-- The state `r`, unless something was out of range. -/
def Runs (b : ByteArray) (i : Nat) (r : Live × List Mark) : Prop := b.size = 0 ∨ Rep b i r.1 ∧ ∃ n, Good b n r.1 r.2

theorem not_empty {b : ByteArray} {i : Nat} {L : Live} (h : Rep b i L) : (b.size == 0) = false := beq_eq_false_iff_ne.mpr (by have := h.size; omega)

theorem now_lt {b : ByteArray} (h : ¬ rd b 34 ≥ 0xfffffff0) : (rd b 34).toNat < 2 ^ 32 - 1 := by
  have := UInt32.lt_iff_toNat_lt.mp (UInt32.not_le.mp h)
  change (rd b 34).toNat < 4294967280 at this
  omega

/-- A singleton with a trailing plain suffix only affects outstanding
    frame copies. With none, only an exact one-slot probe can affect count. -/
theorem head1_lazy {L : Live} (g : WindowGuardPlan) (pc : Nat) (single one fits copies : Bool)
    (hc : copies = false → L.copies = []) :
    L.head1 g pc (copies && single) one ((one || copies) && fits) = L.head1 g pc single one fits := by
  cases copies with
  | true => simp
  | false =>
    have h := hc rfl
    unfold Live.head1
    cases L.find L.wins g <;> cases one <;> simp [h]

theorem head_spec {b : ByteArray} {i n : Nat} {L : Live} {ms : List Mark} (h : Rep b i L) (G : Good b n L ms) (ht : (rd b 34).toNat < 2 ^ 32 - 1) (blk : MachBlock) (sl : MachSlice) :
    Runs (head ir blk sl b) i (emit (L.head ir blk sl) ms) := by
  have need : KindFits sl.kind → ∀ {M : Mark}, (L.head ir blk sl).2 = some M → ∀ cs, (∀ c ∈ cs, c ∈ (L.head ir blk sl).1.avail) → ∀ c ∈ M.need cs, c ∈ L.avail :=
    fun hk _ hM _ hc => item_need (ir := ir) h.ok (it := .head blk sl) hk hM hc
  unfold head
  unfold Live.head at need ⊢
  dsimp only at need ⊢
  cases hk : sl.kind with
  | plain => exact .inr ⟨h, n, G⟩
  | guarded1 g =>
    rw [hk] at need
    dsimp only
    split
    · rename_i hf
      have e := head1_lazy (L := L) g sl.startPc.toNat (singletonHead ir sl.startPc.toNat sl.endPc.toNat)
        (sl.startPc.toNat + 1 == sl.endPc.toNat) (singletonHeadFits ir blk sl g) (decide (rd b 30 ≥ 0x2000))
        (fun he => h.no_copies (UInt32.lt_iff_toNat_lt.mp (UInt32.not_le.mp (of_decide_eq_false he))))
      dsimp only at need
      rw [← e] at need ⊢
      exact .inr (head1_spec h G ht (need (fits_iff hf) rfl))
    · exact .inl rfl
  | guarded2 g g' =>
    rw [hk] at need
    dsimp only
    split
    · rename_i hf
      rw [Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne] at hf
      exact .inr (head2_spec h G ht hf.2 (need ⟨fits_iff hf.1.1, fits_iff hf.1.2, hf.2⟩ rfl))
    · exact .inl rfl

theorem Rep.after {b : ByteArray} {i : Nat} {L : Live} (h : Rep b i L) : Rep b (i + 1) { L with slice := L.slice + 1 } :=
  ⟨h.size, h.cursor, h.fx, h.count, congrArg (· + 1) h.slice, h.wins, h.cops, h.win, fun c hc => ⟨(h.cop c hc).1, Nat.le_succ_of_le (h.cop c hc).2⟩, h.bases, h.range,
    ⟨h.ok.wins, h.ok.copies, h.ok.one, h.ok.one', h.ok.cursor, h.ok.fx⟩⟩

theorem kind_ne {k : SliceKind} (h : k ≠ .plain) : (k == SliceKind.plain) = false := Bool.eq_false_iff.mpr fun e => h (WindowEdges.kind_plain e)

theorem slice_spec (hz : ir.slots.size % 16 = 0) {b : ByteArray} {i n : Nat} {L : Live} {ms : List Mark} (h : Rep b i L) (G : Good b n L ms) (ht : (rd b 34).toNat < 2 ^ 32 - 1)
    (blk : MachBlock) (sl : MachSlice) (hs : sl.endPc.toNat ≤ 2 ^ 31) {j : UInt32} (hj : j.toNat = i) :
    (head ir blk sl b).size = 0 ∨ Rep (endS (slots ir sl.endPc hs j sl.startPc (head ir blk sl b)) sl.kind sl.startPc) (i + 1) (walkSlice ir blk (L, ms) sl).1 ∧
      ∃ n, Good (endS (slots ir sl.endPc hs j sl.startPc (head ir blk sl b)) sl.kind sl.startPc) n (walkSlice ir blk (L, ms) sl).1 (walkSlice ir blk (L, ms) sl).2 := by
  rcases head_spec (ir := ir) h G ht blk sl with h0 | ⟨h1, n1, G1⟩
  · exact .inl h0
  right
  obtain ⟨h2, n2, G2⟩ := slots_spec hz sl.endPc hs hj _ sl.startPc _ _ _ n1 (Nat.le_refl _) h1 G1
  have ew : walkSlice ir blk (L, ms) sl = ({ (W ir sl.endPc.toNat sl.startPc.toNat (emit (L.head ir blk sl) ms).1 (emit (L.head ir blk sl) ms).2).1 with
        slice := (W ir sl.endPc.toNat sl.startPc.toNat (emit (L.head ir blk sl) ms).1 (emit (L.head ir blk sl) ms).2).1.slice + 1 },
      if sl.kind == .plain then (W ir sl.endPc.toNat sl.startPc.toNat (emit (L.head ir blk sl) ms).1 (emit (L.head ir blk sl) ms).2).2
      else .done sl.startPc.toNat :: (W ir sl.endPc.toNat sl.startPc.toNat (emit (L.head ir blk sl) ms).1 (emit (L.head ir blk sl) ms).2).2) := rfl
  rw [ew]
  generalize W ir sl.endPc.toNat sl.startPc.toNat (emit (L.head ir blk sl) ms).1 (emit (L.head ir blk sl) ms).2 = r at h2 G2 ⊢
  generalize slots ir sl.endPc hs j sl.startPc (head ir blk sl b) = c at h2 G2 ⊢
  have h3 := h2.after
  have sub : ∀ c ∈ ({ r.1 with slice := r.1.slice + 1 } : Live).avail, c ∈ r.1.avail := fun _ h => h
  have other : sl.kind ≠ .plain → Rep (if rd c 30 == 0 then c else mark c 2 0 0 0 0 0 0 sl.startPc) (i + 1) { r.1 with slice := r.1.slice + 1 } ∧
      ∃ n, Good (if rd c 30 == 0 then c else mark c 2 0 0 0 0 0 0 sl.startPc) n { r.1 with slice := r.1.slice + 1 } (.done sl.startPc.toNat :: r.2) := fun _ => by
    split
    · rename_i hm
      exact ⟨h3, n2, G2.idle (h3.zero_iff.mp (beq_iff_eq.mp hm)) rfl⟩
    · exact ⟨h3.mark .., _, G2.mark (Same.refl c) (stepOk_done h3.ok (fun cs hc c hc' => hc c hc') _ _ _ _ _)⟩
  unfold endS
  cases hk : sl.kind with
  | plain => exact ⟨h3, n2, G2.same (Same.refl c) sub⟩
  | guarded1 g => rw [kind_ne (by simp)]; exact other (by rw [hk]; simp)
  | guarded2 g g' => rw [kind_ne (by simp)]; exact other (by rw [hk]; simp)

theorem slices_spec (hz : ir.slots.size % 16 = 0) (blk : MachBlock) : ∀ (k j : Nat) (b : ByteArray) (i : UInt32) (L : Live) (ms : List Mark) (n : Nat), k + j = blk.slices.size →
    i.toNat = j → blk.slices.size < 2 ^ 32 → Rep b j L → Good b n L ms → Runs (slices ir blk k j i b) blk.slices.size ((blk.slices.toList.drop j).foldl (walkSlice ir blk) (L, ms))
  | 0, j, b, i, L, ms, n, hk, _, _, h, G => by
    have : blk.slices.size = j := by omega
    rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; omega), this]
    exact .inr ⟨h, n, G⟩
  | k + 1, j, b, i, L, ms, n, hk, hi, hb, h, G => by
    have hlt : j < blk.slices.size := by omega
    unfold slices
    rw [dite_eq_left hlt]
    dsimp only
    split
    · rename_i hs
      split
      · exact .inl rfl
      · rename_i ht
        have key := slice_spec (ir := ir) hz h G (now_lt ht) blk blk.slices[j] (small_le hs) hi
        rcases key with h0 | ⟨h1, n1, G1⟩
        · rw [ite_eq_left (beq_iff_eq.mpr h0)]; exact .inl h0
        · split
          · rename_i h0; exact .inl (beq_iff_eq.mp h0)
          · have := slices_spec hz blk k (j + 1) _ (i + 1) _ _ n1 (by omega) (by
              rw [UInt32.toNat_add, hi, show (1 : UInt32).toNat = 1 from rfl]; exact Nat.mod_eq_of_lt (by omega)) hb h1 G1
            rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hlt), List.foldl_cons, Array.getElem_toList]
            exact this
    · exact .inl rfl

theorem door_spec {b : ByteArray} {i n : Nat} {L : Live} {ms : List Mark} (h : Rep b i L) (G : Good b n L ms) (ht : (rd b 34).toNat < 2 ^ 32 - 1) {falls : Bool} (hf : falls = true → L.wins ≠ [])
    (pc : UInt32) : Rep (door b falls pc) 0 (L.door falls) ∧ ∃ n, Good (door b falls pc) n (L.door falls) (.door pc.toNat :: ms) := by
  have hs := h.size
  have reset : ∀ {c : ByteArray} {M : Live}, Rep c i M → M.copies = [] → Rep (wr c 33 13) 0 { M with fx := 13, slice := 0 } := fun {c M} hc h0 => by
    have hs := hc.size
    have o : ∀ k, k ≠ 33 → rd (wr c 33 13) k = rd c k := fun k hk => rd_wr_ne (Ne.symm hk) _
    refine ⟨by rw [wr_size]; exact hs, by rw [o _ (by decide)]; exact hc.cursor, by rw [rd_wr (by omega)]; rfl, by rw [o _ (by decide)]; exact hc.count, rfl,
      by rw [o _ (by decide)]; exact hc.wins, ?_, fun w hw => ⟨winAt_congr (hc.ok.wins w hw) (fun k hk => o k (by omega)) (hc.win w hw).1, (hc.win w hw).2⟩,
      fun c hc' => ?_, by rw [o _ (by decide)]; exact hc.bases, by rw [o _ (by decide)]; exact hc.range,
      ⟨hc.ok.wins, hc.ok.copies, hc.ok.one, hc.ok.one', hc.ok.cursor, (by decide : 13 ≤ (13 : UInt8).toNat ∧ (13 : UInt8).toNat ≤ 15)⟩⟩
    · rw [o _ (by decide)]
      show M.copies.map (·.x) = _
      rw [h0]
      refine (List.filter_eq_nil_iff.mpr fun r hr hh => ?_).symm
      have := (mem_ringC 13 (by decide) r).mp hr
      obtain ⟨c', hc', -⟩ := (hc.cop_iff this).mp hh
      rw [h0] at hc'; cases hc'
    · have hc' : c ∈ M.copies := hc'
      rw [h0] at hc'; cases hc'
  unfold door
  cases falls
  · rw [ite_eq_right Bool.false_ne_true]
    have e : L.door false = { L with wins := [], copies := [], fx := 13, slice := 0 } := rfl
    rw [e]
    have hr := reset h.clear rfl
    exact ⟨hr, n, (G.same (((Same.refl b).clear).wr (by decide) _) (L' := { L with wins := [], copies := [], fx := 13, slice := 0 }) (fun _ h => by cases h)).idle ⟨rfl, rfl⟩ rfl⟩
  · rw [ite_eq_left rfl]
    have hr := h.maskC (m := rd b 30 &&& 0x1fff) (kc := fun _ => false)
      (fun r hr => by rw [has_low (by omega), decide_eq_true (UInt8.lt_iff_toNat_lt.mpr (by change r.toNat < 13; omega)), Bool.and_true])
      (fun c hc => by
        have hx := (h.ok.copies c hc).1
        rw [has_low (by omega), decide_eq_false (fun h => by have := UInt8.lt_iff_toNat_lt.mp h; change c.x.toNat < 13 at this; omega), Bool.and_false])
      (fun r hr hh => by rw [has_low hr, Bool.and_eq_true] at hh; exact hh.1)
    rw [all_filter_nil] at hr
    have e34 : rd (wr (wr b 30 (rd b 30 &&& 0x1fff)) 33 13) 34 = rd b 34 := by rw [rd_wr_ne (by decide), rd_wr_ne (by decide)]
    have hr' := (reset hr rfl).next (now := rd b 34) e34.symm (by rw [e34]; exact ht)
    have e : L.door true = { L with copies := [], fx := 13, slice := 0, count := L.count + 1 } := by
      unfold Live.door
      have hf := hf rfl
      cases hw : L.wins with
      | nil => exact absurd hw hf
      | cons w ws => rfl
    rw [e]
    refine ⟨hr'.mark .., _, G.mark ((((Same.refl b).wr (by decide) _).wr (by decide) _).wr (by decide) _) (stepOk_door hr'.ok (fun cs hc c hc' => ?_) _ _ _ _ _)⟩
    rcases mem_avail.mp (hc c hc') with ⟨w, hw, e⟩ | ⟨f, hf, -⟩
    · exact mem_avail.mpr (.inl ⟨w, hw, e⟩)
    · cases hf

theorem falls_eq {b : ByteArray} {i : Nat} {L : Live} (h : Rep b i L) (e pc : UInt32) (hasPro : Nat → Bool) :
    (rd b 30 &&& 0x1fff != 0 && e == pc && !returnsTo ir pc.toNat && !hasPro pc.toNat) = L.falls ir e pc hasPro := by
  unfold Live.falls
  have hw : (rd b 30 &&& 0x1fff != 0) = !L.wins.isEmpty := by
    cases hw : L.wins with
    | nil =>
      have : rd b 30 &&& 0x1fff = 0 := mask_zero fun r hr => by
        rw [has_low hr]
        cases hh : has (rd b 30) r
        · rfl
        · rw [Bool.true_and]
          refine decide_eq_false fun hlt => ?_
          have h13 := UInt8.lt_iff_toNat_lt.mp hlt
          change r.toNat < 13 at h13
          obtain ⟨w, hw', -⟩ := (h.win_iff ⟨(h.range r hr hh).1, by omega⟩).mp hh
          rw [hw] at hw'; cases hw'
      rw [this]; rfl
    | cons w ws =>
      have hx := h.ok.wins w (by rw [hw]; exact List.mem_cons_self)
      refine bne_iff_ne.mpr fun e => ?_
      have := (h.win_iff hx).mpr ⟨w, by rw [hw]; exact List.mem_cons_self, rfl⟩
      have h2 := has_low (m := rd b 30) (r := w.x) (by omega)
      rw [e, has_zero (by omega), this, decide_eq_true (UInt8.lt_iff_toNat_lt.mpr (by change w.x.toNat < 13; omega))] at h2
      cases h2
  rw [hw, Bool.and_assoc, Bool.and_assoc]

theorem block_spec (hz : ir.slots.size % 16 = 0) (edges : Array WindowEdges.Entry) (hasPro : Nat → Bool) (getBlock : Nat → MachBlock) :
    ∀ (k i : Nat) (e : UInt32) (b : ByteArray) (s n : Nat) (L : Live) (ms : List Mark), Rep b s L → Good b n L ms →
      (blocks ir getBlock edges hasPro k i e b).size = 0 ∨ ∃ s, Rep (blocks ir getBlock edges hasPro k i e b) s (walk ir getBlock edges hasPro k i e (L, ms)).1 ∧
        ∃ n, Good (blocks ir getBlock edges hasPro k i e b) n (walk ir getBlock edges hasPro k i e (L, ms)).1 (walk ir getBlock edges hasPro k i e (L, ms)).2
  | 0, _, _, _, s, n, _, _, h, G => .inr ⟨s, h, n, G⟩
  | k + 1, i, e, b, s, n, L, ms, h, G => by
    have ih := block_spec hz edges hasPro getBlock k (i + 1) (getBlock i).endPc
    rw [walk]
    unfold blocks
    dsimp only
    unfold walkBlock
    dsimp only
    split
    · exact ih _ s n _ _ h.clear (G.same (Same.refl b).clear fun _ h => by cases h)
    split
    · exact .inl rfl
    rename_i ht
    rw [falls_eq (ir := ir) h]
    obtain ⟨h1, n1, G1⟩ := door_spec h G (now_lt ht) (falls := L.falls ir e (getBlock i).startPc hasPro) (fun hf hw => by
      unfold Live.falls at hf; rw [hw] at hf; cases hf) (getBlock i).startPc
    unfold slicesOf
    split
    · rename_i h0
      have h0' : (getBlock i).slices.isEmpty = true := by rw [Array.isEmpty_iff_size_eq_zero]; exact beq_iff_eq.mp h0
      rw [ite_eq_left h0']
      split
      · rename_i hs
        obtain ⟨h2, n2, G2⟩ := slots_spec hz (getBlock i).endPc (small_le hs) (j := 0) rfl _ (getBlock i).startPc _ _ _ n1 (Nat.le_refl _) h1 G1
        exact ih _ 1 n2 _ _ h2.after (G2.same (Same.refl _) fun _ h => h)
      · exact .inl rfl
    · rename_i h0
      have h0' : ¬ (getBlock i).slices.isEmpty = true := by rw [Array.isEmpty_iff_size_eq_zero]; exact fun e => h0 (beq_iff_eq.mpr e)
      rw [ite_eq_right h0']
      split
      · rename_i hn
        rcases slices_spec hz (getBlock i) (getBlock i).slices.size 0 _ 0 _ _ n1 rfl rfl (by omega) h1 G1 with h2 | ⟨h2, n2, G2⟩
        · rw [ite_eq_left (beq_iff_eq.mpr h2)]; exact .inl h2
        · rw [not_empty h2, ite_eq_right Bool.false_ne_true]
          rw [List.drop_zero] at h2 G2
          exact ih _ _ n2 _ _ h2 G2
      · exact .inl rfl

/-! ### The beginning -/

theorem go_zero : ∀ (k : Nat) (b : ByteArray), (∀ i, i < b.size → b.get! i = 0) → (start.go k b).size = b.size + 8 * k ∧ ∀ i, i < (start.go k b).size → (start.go k b).get! i = 0
  | 0, b, h => ⟨rfl, h⟩
  | k + 1, b, h => by
    have := go_zero k (push b 0) fun i hi => by
      rw [push_size] at hi
      by_cases h' : i < b.size
      · rw [push_get_lt _ _ h']; exact h i h'
      · obtain ⟨t, rfl⟩ : ∃ t, i = b.size + t := ⟨i - b.size, by omega⟩
        rw [push_get _ _ (by omega)]
        simp
    rw [push_size] at this
    exact ⟨by rw [start.go, this.1]; omega, this.2⟩

theorem start_spec (n numSlots : Nat) : Rep (start n numSlots) 0 {} ∧ Good (start n numSlots) 0 {} [] := by
  obtain ⟨h1, h2⟩ := go_zero 18 (ByteArray.emptyWithCapacity (144 + 8 * (2 * n + numSlots / 16))) fun i hi => absurd hi (Nat.not_lt_zero i)
  have h1 : (start.go 18 (ByteArray.emptyWithCapacity (144 + 8 * (2 * n + numSlots / 16)))).size = 144 := h1
  unfold start
  dsimp only
  generalize start.go 18 (ByteArray.emptyWithCapacity (144 + 8 * (2 * n + numSlots / 16))) = b at h1 h2 ⊢
  have z : ∀ k, k < 36 → rd b k = 0 := fun k hk => by
    unfold rd baReadU32LE
    rw [ite_eq_left (by omega), h2 _ (by omega), h2 _ (by omega), h2 _ (by omega), h2 _ (by omega)]; rfl
  have o : ∀ k, k ≠ 32 → k ≠ 33 → k < 36 → rd (wr (wr b 32 7) 33 13) k = 0 := fun k h3 h4 hk => by rw [rd_wr_ne (Ne.symm h4), rd_wr_ne (Ne.symm h3), z k hk]
  have none_ : ∀ l : List UInt8, (∀ r ∈ l, r.toNat < 32) → l.filter (has 0) = [] := fun l hl => List.filter_eq_nil_iff.mpr fun r hr => by rw [has_zero (hl r hr)]; exact Bool.false_ne_true
  refine ⟨⟨by simp only [wr_size]; omega, by rw [rd_wr_ne (by decide), rd_wr (by omega)]; rfl, by rw [rd_wr (by rw [wr_size]; omega)]; rfl, by rw [o _ (by decide) (by decide) (by decide)]; rfl, rfl,
    ?_, ?_, fun _ h => (by cases h), fun _ h => (by cases h), by rw [o _ (by decide) (by decide) (by decide)]; exact bases_nil,
    fun r hr hh => (by rw [o _ (by decide) (by decide) (by decide), has_zero hr] at hh; cases hh), ok_init⟩, by simp only [wr_size]; omega, fun _ _ _ _ hc hN => ?_⟩
  · rw [o _ (by decide) (by decide) (by decide)]
    exact (none_ _ fun r hr => by have := (mem_ringW 7 (by decide) r).mp hr; omega).symm
  · rw [o _ (by decide) (by decide) (by decide)]
    exact (none_ _ fun r hr => by have := (mem_ringC 13 (by decide) r).mp hr; omega).symm
  · rw [backward]; rfl


end Flat

open Trjitt.Ir Trjitt.Sbpf Trjitt.FastByteSlab Trjitt.Backend.X64BlockRun

/-- `plan` over the slab. Where something is out of its range the lists do. -/
def planFast (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock) (edges : Array WindowEdges.Entry)
    (hasPro : Nat → Bool := fun _ => false) : Plan :=
  if ir.slots.size % 16 != 0 then plan ir n getBlock edges hasPro else
  let b := Flat.blocks ir getBlock edges hasPro n 0 0xffffffff (Flat.start n ir.numSlots)
  if b.size == 0 then plan ir n getBlock edges hasPro
  else Flat.backward b ((b.size - 144) / 8) 0 [] (Array.replicate ir.numSlots {})

open Flat in
@[csimp] theorem plan_eq_fast : @plan = @planFast := by
  funext ir n getBlock edges hasPro
  unfold planFast
  split
  · rfl
  rename_i hz
  have hz : ir.slots.size % 16 = 0 := by simpa using hz
  dsimp only
  split
  · rfl
  rename_i h0
  obtain ⟨h1, h2⟩ := start_spec n ir.numSlots
  rcases block_spec hz edges hasPro getBlock n 0 0xffffffff _ 0 0 {} [] h1 h2 with h | ⟨s, h, k, G⟩
  · exact absurd (beq_iff_eq.mpr h) h0
  · rw [G.1, show (144 + 8 * k - 144) / 8 = k by omega]
    exact (G.2 [] 0 [] _ (fun _ h => by cases h) ⟨fun r hr => has_zero hr, rfl⟩).symm

#trjitt_verify_axioms plan_eq_fast

end Trjitt.Backend.X64Xmm
