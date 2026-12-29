-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatCut

/-!
# The number of set bits of a word

`bits` counts the bits of eight bytes at once. Each stage works on the bytes side by side: `pop8` is the count of one byte, `spread` puts bytes into a word.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab

/-! ## Masks and shifts of numbers, byte by byte -/

/-- `m` in each of `k` bytes. -/
def rep (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => 256 * rep m k + m

theorem and_bytes (x M m : Nat) (hm : m < 256) : x &&& (256 * M + m) = 256 * (x / 256 &&& M) + (x % 256 &&& m) := by
  have h1 : (x &&& (256 * M + m)) / 2 ^ 8 = x / 256 &&& M := by rw [Nat.and_div_two_pow, show (256 * M + m) / 2 ^ 8 = M by omega]
  have h2 : (x &&& (256 * M + m)) % 2 ^ 8 = x % 256 &&& m := by rw [Nat.and_mod_two_pow, show (256 * M + m) % 2 ^ 8 = m by omega]
  omega

def stA (k x : Nat) : Nat := x - (x / 2 &&& rep 0x55 k)
def stB (k x : Nat) : Nat := (x &&& rep 0x33 k) + (x / 4 &&& rep 0x33 k)
def stC (k x : Nat) : Nat := (x + x / 16) &&& rep 0x0F k
def byA (b : Nat) : Nat := b - (b / 2 &&& 0x55)
def byB (b : Nat) : Nat := (b &&& 0x33) + (b / 4 &&& 0x33)

theorem stA_step (k x : Nat) : stA (k + 1) x = 256 * stA k (x / 256) + byA (x % 256) := by
  unfold stA byA
  rw [show rep 0x55 (k + 1) = 256 * rep 0x55 k + 0x55 from rfl, and_bytes _ _ _ (by decide)]
  have e : x / 2 % 256 &&& 0x55 = x % 256 / 2 &&& 0x55 := by
    have all : ∀ y : Fin 512, y.val / 2 % 256 &&& 0x55 = y.val % 256 / 2 &&& 0x55 := by decide +kernel
    have := all ⟨x % 512, by omega⟩; dsimp only at this
    rwa [show x % 512 / 2 % 256 = x / 2 % 256 by omega, show x % 512 % 256 / 2 = x % 256 / 2 by omega] at this
  rw [e, show x / 2 / 256 = x / 256 / 2 by omega]
  have h1 : x / 256 / 2 &&& rep 0x55 k ≤ x / 256 / 2 := Nat.and_le_left
  have h2 : x % 256 / 2 &&& 0x55 ≤ x % 256 / 2 := Nat.and_le_left
  omega
theorem stB_step (k x : Nat) : stB (k + 1) x = 256 * stB k (x / 256) + byB (x % 256) := by
  unfold stB byB
  rw [show rep 0x33 (k + 1) = 256 * rep 0x33 k + 0x33 from rfl, and_bytes _ _ _ (by decide), and_bytes _ _ _ (by decide)]
  have e : x / 4 % 256 &&& 0x33 = x % 256 / 4 &&& 0x33 := by
    have all : ∀ y : Fin 1024, y.val / 4 % 256 &&& 0x33 = y.val % 256 / 4 &&& 0x33 := by decide +kernel
    have := all ⟨x % 1024, by omega⟩; dsimp only at this
    rwa [show x % 1024 / 4 % 256 = x / 4 % 256 by omega, show x % 1024 % 256 / 4 = x % 256 / 4 by omega] at this
  rw [e, show x / 4 / 256 = x / 256 / 4 by omega]; omega

/-- Two nibbles of at most 4 each. -/
def Nibs (b : Nat) : Prop := b % 16 ≤ 4 ∧ b / 16 ≤ 4
theorem stC_step (k x : Nat) (h0 : Nibs (x % 256)) (h1 : x / 256 % 16 ≤ 4) : stC (k + 1) x = 256 * stC k (x / 256) + (x % 16 + x % 256 / 16) := by
  unfold stC Nibs at *
  rw [show rep 0x0F (k + 1) = 256 * rep 0x0F k + 0x0F from rfl, and_bytes _ _ _ (by decide), show (x + x / 16) / 256 = x / 256 + x / 256 / 16 by omega]
  rw [show (0x0F : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

/-- The bits of a byte. -/
def pop8 (b : Nat) : Nat := b % 2 + b / 2 % 2 + b / 4 % 2 + b / 8 % 2 + b / 16 % 2 + b / 32 % 2 + b / 64 % 2 + b / 128 % 2
theorem byte_pop (b : Nat) (h : b < 256) : byA b < 256 ∧ byB (byA b) < 256 ∧ Nibs (byB (byA b)) ∧ byB (byA b) % 16 + byB (byA b) / 16 = pop8 b ∧ pop8 b ≤ 8 := by
  have all : ∀ b : Fin 256, byA b.val < 256 ∧ byB (byA b.val) < 256 ∧ (byB (byA b.val) % 16 ≤ 4 ∧ byB (byA b.val) / 16 ≤ 4) ∧ byB (byA b.val) % 16 + byB (byA b.val) / 16 = pop8 b.val ∧ pop8 b.val ≤ 8 := by
    decide +kernel
  exact all ⟨b, h⟩

/-- Each byte of the result counts the byte of the same place. -/
theorem stages (k : Nat) : ∀ x, stC (k + 1) (stB (k + 1) (stA (k + 1) x)) = 256 * stC k (stB k (stA k (x / 256))) + pop8 (x % 256) ∧ (stB k (stA k x) % 16 ≤ 4) := by
  intro x
  have low : ∀ k y, stB k (stA k y) % 16 ≤ 4 := fun k y => by
    cases k with
    | zero => unfold stB rep; simp
    | succ k =>
      obtain ⟨p1, p2, p3, -⟩ := byte_pop (y % 256) (Nat.mod_lt _ (by decide))
      unfold Nibs at p3
      rw [stA_step, stB_step, show (256 * stA k (y / 256) + byA (y % 256)) % 256 = byA (y % 256) by omega]; omega
  refine ⟨?_, low k x⟩
  obtain ⟨p1, p2, p3, p4, -⟩ := byte_pop (x % 256) (Nat.mod_lt _ (by decide))
  have eB : stB (k + 1) (stA (k + 1) x) = 256 * stB k (stA k (x / 256)) + byB (byA (x % 256)) := by
    rw [stA_step, stB_step, show (256 * stA k (x / 256) + byA (x % 256)) % 256 = byA (x % 256) by omega, show (256 * stA k (x / 256) + byA (x % 256)) / 256 = stA k (x / 256) by omega]
  have l := low k (x / 256)
  rw [eB, stC_step _ _ (by rw [show (256 * stB k (stA k (x / 256)) + byB (byA (x % 256))) % 256 = byB (byA (x % 256)) by omega]; exact p3)
    (by rw [show (256 * stB k (stA k (x / 256)) + byB (byA (x % 256))) / 256 = stB k (stA k (x / 256)) by omega]; exact l)]
  rw [show (256 * stB k (stA k (x / 256)) + byB (byA (x % 256))) / 256 = stB k (stA k (x / 256)) by omega]
  omega

/-- Eight bytes as a number, the first one lowest. -/
def word8 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat := b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))))))

theorem stages8 {b0 b1 b2 b3 b4 b5 b6 b7 : Nat} (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    stC 8 (stB 8 (stA 8 (word8 b0 b1 b2 b3 b4 b5 b6 b7))) = word8 (pop8 b0) (pop8 b1) (pop8 b2) (pop8 b3) (pop8 b4) (pop8 b5) (pop8 b6) (pop8 b7) := by
  have st : ∀ k b r, b < 256 → stC (k + 1) (stB (k + 1) (stA (k + 1) (b + 256 * r))) = 256 * stC k (stB k (stA k r)) + pop8 b := fun k b r h => by
    rw [(stages k _).1, show (b + 256 * r) / 256 = r by omega, show (b + 256 * r) % 256 = b by omega]
  have z : stC 0 (stB 0 (stA 0 0)) = 0 := rfl
  have e7 : b7 = b7 + 256 * 0 := by omega
  unfold word8
  rw [st 7 _ _ h0, st 6 _ _ h1, st 5 _ _ h2, st 4 _ _ h3, st 3 _ _ h4, st 2 _ _ h5, st 1 _ _ h6, e7, st 0 _ _ h7, z, Nat.add_zero]; omega

/-- The product with `0x0101..` has the sum of the bytes on top. -/
theorem sum_top {c0 c1 c2 c3 c4 c5 c6 c7 : Nat} (h0 : c0 ≤ 8) (h1 : c1 ≤ 8) (h2 : c2 ≤ 8) (h3 : c3 ≤ 8) (h4 : c4 ≤ 8) (h5 : c5 ≤ 8) (h6 : c6 ≤ 8) (h7 : c7 ≤ 8) :
    word8 c0 c1 c2 c3 c4 c5 c6 c7 * 0x0101010101010101 % 2 ^ 64 / 2 ^ 56 = c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 := by
  have e : word8 c0 c1 c2 c3 c4 c5 c6 c7 * 0x0101010101010101 =
      2 ^ 64 * word8 (c1 + c2 + c3 + c4 + c5 + c6 + c7) (c2 + c3 + c4 + c5 + c6 + c7) (c3 + c4 + c5 + c6 + c7) (c4 + c5 + c6 + c7) (c5 + c6 + c7) (c6 + c7) c7 0 +
      (2 ^ 56 * (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) +
        word8 c0 (c0 + c1) (c0 + c1 + c2) (c0 + c1 + c2 + c3) (c0 + c1 + c2 + c3 + c4) (c0 + c1 + c2 + c3 + c4 + c5) (c0 + c1 + c2 + c3 + c4 + c5 + c6) 0) := by unfold word8; omega
  have l : word8 c0 (c0 + c1) (c0 + c1 + c2) (c0 + c1 + c2 + c3) (c0 + c1 + c2 + c3 + c4) (c0 + c1 + c2 + c3 + c4 + c5) (c0 + c1 + c2 + c3 + c4 + c5 + c6) 0 < 2 ^ 56 := by unfold word8; omega
  rw [e]; generalize word8 c0 (c0 + c1) (c0 + c1 + c2) (c0 + c1 + c2 + c3) (c0 + c1 + c2 + c3 + c4) (c0 + c1 + c2 + c3 + c4 + c5) (c0 + c1 + c2 + c3 + c4 + c5 + c6) 0 = L at l ⊢
  generalize word8 _ _ _ _ _ _ _ _ = Q; omega

/-! ## The word of a table -/

theorem read32_bytes (t : ByteArray) (o : Nat) (h : o + 4 ≤ t.size) :
    (baReadU32LE t o).toNat = (t.get! o).toNat + 256 * ((t.get! (o + 1)).toNat + 256 * ((t.get! (o + 2)).toNat + 256 * (t.get! (o + 3)).toNat)) := by
  unfold baReadU32LE; rw [ite_eq_left h]
  have h0 := (t.get! o).toNat_lt; have h1 := (t.get! (o + 1)).toNat_lt; have h2 := (t.get! (o + 2)).toNat_lt; have h3 := (t.get! (o + 3)).toNat_lt
  have sh : ∀ (b : UInt8) (k : UInt32) (s : Nat), k.toNat % 32 = s → s ≤ 24 → (b.toUInt32 <<< k).toNat = b.toNat <<< s := fun b k s e hs => by
    have := b.toNat_lt
    have p := Nat.pow_le_pow_right (n := 2) (by decide) hs
    rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, e, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    calc b.toNat * 2 ^ s ≤ 255 * 2 ^ 24 := Nat.mul_le_mul (by omega) p
      _ < 2 ^ 32 := by decide
  rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or, sh _ 8 8 rfl (by decide), sh _ 16 16 rfl (by decide), sh _ 24 24 rfl (by decide), UInt8.toNat_toUInt32]
  have add : ∀ x y s : Nat, x < 2 ^ s → x ||| y <<< s = x + 2 ^ s * y := fun x y s hx => by rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, Nat.mul_comm]; omega
  rw [add _ _ 8 (by omega), add _ _ 16 (by omega), add _ _ 24 (by omega)]; omega
theorem read64_bytes (t : ByteArray) (o : Nat) (h : o + 8 ≤ t.size) : (baReadU64LE t o).toNat =
    word8 (t.get! o).toNat (t.get! (o + 1)).toNat (t.get! (o + 2)).toNat (t.get! (o + 3)).toNat (t.get! (o + 4)).toNat (t.get! (o + 5)).toNat (t.get! (o + 6)).toNat (t.get! (o + 7)).toNat := by
  unfold baReadU64LE; rw [ite_eq_left h, pack_nat, read32_bytes t o (by omega), read32_bytes t (o + 4) (by omega)]
  unfold word8
  rw [show o + 4 + 1 = o + 5 from rfl, show o + 4 + 2 = o + 6 from rfl, show o + 4 + 3 = o + 7 from rfl]; omega

/-- What `bits` adds for the word `w`. -/
def popW (w : UInt64) : UInt32 :=
  let a := w - ((ShiftRight.shiftRight w (1 : UInt64)) &&& 0x5555555555555555)
  let b := (a &&& 0x3333333333333333) + ((ShiftRight.shiftRight a (2 : UInt64)) &&& 0x3333333333333333)
  (ShiftRight.shiftRight (((b + (ShiftRight.shiftRight b (4 : UInt64))) &&& 0x0F0F0F0F0F0F0F0F) * 0x0101010101010101) (56 : UInt64)).toUInt32

theorem popW_nat {w : UInt64} {b0 b1 b2 b3 b4 b5 b6 b7 : Nat} (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256)
    (hw : w.toNat = word8 b0 b1 b2 b3 b4 b5 b6 b7) : (popW w).toNat = pop8 b0 + pop8 b1 + pop8 b2 + pop8 b3 + pop8 b4 + pop8 b5 + pop8 b6 + pop8 b7 := by
  have shr : ∀ (x k : UInt64) (s : Nat), k.toNat = s → s < 64 → (ShiftRight.shiftRight x k).toNat = x.toNat / 2 ^ s := fun x k s e hs => by
    show (x >>> k).toNat = _; rw [UInt64.toNat_shiftRight, e, Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]
  have hwl := w.toNat_lt
  unfold popW; dsimp only
  have eA : (w - ((ShiftRight.shiftRight w (1 : UInt64)) &&& 0x5555555555555555)).toNat = stA 8 w.toNat := by
    have e : ((ShiftRight.shiftRight w (1 : UInt64)) &&& 0x5555555555555555).toNat = w.toNat / 2 &&& rep 0x55 8 := by rw [UInt64.toNat_and, shr _ _ 1 rfl (by decide)]; rfl
    have l : w.toNat / 2 &&& rep 0x55 8 ≤ w.toNat / 2 := Nat.and_le_left
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e]; rfl
  generalize w - ((ShiftRight.shiftRight w (1 : UInt64)) &&& 0x5555555555555555) = a at eA ⊢
  have hal := a.toNat_lt
  have eB : ((a &&& 0x3333333333333333) + ((ShiftRight.shiftRight a (2 : UInt64)) &&& 0x3333333333333333)).toNat = stB 8 a.toNat := by
    have e : ((ShiftRight.shiftRight a (2 : UInt64)) &&& 0x3333333333333333).toNat = a.toNat / 4 &&& rep 0x33 8 := by rw [UInt64.toNat_and, shr _ _ 2 rfl (by decide)]; rfl
    have e2 : (a &&& 0x3333333333333333).toNat = a.toNat &&& rep 0x33 8 := UInt64.toNat_and ..
    have l1 : a.toNat &&& rep 0x33 8 ≤ rep 0x33 8 := Nat.and_le_right
    have l2 : a.toNat / 4 &&& rep 0x33 8 ≤ rep 0x33 8 := Nat.and_le_right
    have l3 : rep 0x33 8 = 0x3333333333333333 := rfl
    rw [UInt64.toNat_add, e, e2, Nat.mod_eq_of_lt (by omega)]; rfl
  have hB : stB 8 a.toNat ≤ 0x6666666666666666 := by
    have l1 : a.toNat &&& rep 0x33 8 ≤ rep 0x33 8 := Nat.and_le_right
    have l2 : a.toNat / 4 &&& rep 0x33 8 ≤ rep 0x33 8 := Nat.and_le_right
    have l3 : rep 0x33 8 = 0x3333333333333333 := rfl
    unfold stB; omega
  generalize (a &&& 0x3333333333333333) + ((ShiftRight.shiftRight a (2 : UInt64)) &&& 0x3333333333333333) = b at eB ⊢
  have eC : ((b + (ShiftRight.shiftRight b (4 : UInt64))) &&& 0x0F0F0F0F0F0F0F0F).toNat = stC 8 b.toNat := by
    rw [UInt64.toNat_and, UInt64.toNat_add, shr _ _ 4 rfl (by decide), Nat.mod_eq_of_lt (by omega)]; rfl
  rw [UInt64.toNat_toUInt32, shr _ _ 56 rfl (by decide), UInt64.toNat_mul, eC, eB, eA, hw, stages8 h0 h1 h2 h3 h4 h5 h6 h7]
  have p := fun b (h : b < 256) => (byte_pop b h).2.2.2.2
  rw [show (0x0101010101010101 : UInt64).toNat = 0x0101010101010101 from rfl, sum_top (p _ h0) (p _ h1) (p _ h2) (p _ h3) (p _ h4) (p _ h5) (p _ h6) (p _ h7)]
  have := p _ h0; have := p _ h1; have := p _ h2; have := p _ h3; have := p _ h4; have := p _ h5; have := p _ h6; have := p _ h7
  omega

/-! ## Counting a table -/

theorem tst_byte (t : ByteArray) (m r : Nat) (hr : r < 8) (h : m < t.size) : (if tst t (8 * m + r) then 1 else 0) = (t.get! m).toNat / 2 ^ r % 2 := by
  unfold tst BitSet.test; dsimp only
  rw [show (8 * m + r) / 8 = m by omega, show (8 * m + r) % 8 = r by omega, ite_eq_left h]
  generalize t.get! m = x
  have all : ∀ r : Fin 8, ∀ x : Fin 256, (if ((x.val.toUInt8 >>> r.val.toUInt8) &&& 1) == 1 then 1 else 0) = x.val / 2 ^ r.val % 2 := by decide +kernel
  have := all ⟨r, hr⟩ ⟨x.toNat, x.toNat_lt⟩
  dsimp only at this; rwa [show x.toNat.toUInt8 = x from UInt8.toNat_inj.mp (UInt8.toNat_ofNat_of_lt x.toNat_lt)] at this
theorem cnt_byte (t : ByteArray) (m : Nat) (h : m < t.size) : cnt t (8 * (m + 1)) = cnt t (8 * m) + pop8 (t.get! m).toNat := by
  have e := fun r hr => tst_byte t m r hr h
  rw [show 8 * (m + 1) = 8 * m + 7 + 1 by omega, cnt_succ, show 8 * m + 7 = 8 * m + 6 + 1 by omega, cnt_succ, show 8 * m + 6 = 8 * m + 5 + 1 by omega, cnt_succ, show 8 * m + 5 = 8 * m + 4 + 1 by omega, cnt_succ,
    show 8 * m + 4 = 8 * m + 3 + 1 by omega, cnt_succ, show 8 * m + 3 = 8 * m + 2 + 1 by omega, cnt_succ, show 8 * m + 2 = 8 * m + 1 + 1 by omega, cnt_succ, cnt_succ]
  have e0 := e 0 (by decide); rw [Nat.add_zero] at e0
  rw [e0, e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide)]
  unfold pop8; omega
theorem cnt_word (t : ByteArray) (k : Nat) (h : 8 * k + 8 ≤ t.size) : cnt t (64 * (k + 1)) = cnt t (64 * k) + (popW (baReadU64LE t (8 * k))).toNat := by
  have l := fun i => (t.get! i).toNat_lt
  rw [popW_nat (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _) (read64_bytes t (8 * k) h)]
  rw [show 64 * (k + 1) = 8 * (8 * k + 7 + 1) by omega, cnt_byte _ _ (by omega), show 8 * (8 * k + 7) = 8 * (8 * k + 6 + 1) by omega, cnt_byte _ _ (by omega), show 8 * (8 * k + 6) = 8 * (8 * k + 5 + 1) by omega,
    cnt_byte _ _ (by omega), show 8 * (8 * k + 5) = 8 * (8 * k + 4 + 1) by omega, cnt_byte _ _ (by omega), show 8 * (8 * k + 4) = 8 * (8 * k + 3 + 1) by omega, cnt_byte _ _ (by omega),
    show 8 * (8 * k + 3) = 8 * (8 * k + 2 + 1) by omega, cnt_byte _ _ (by omega), show 8 * (8 * k + 2) = 8 * (8 * k + 1 + 1) by omega, cnt_byte _ _ (by omega), show 8 * (8 * k + 1) = 8 * (8 * k + 0 + 1) by omega,
    cnt_byte _ _ (by omega), show 8 * (8 * k) = 64 * k by omega]; omega
theorem cnt_le (t : ByteArray) (k : Nat) : cnt t k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [cnt_succ]; split <;> omega

theorem bits_eq (v : ByteArray) (f : Nat) : ∀ (k m : UInt32), k.toNat = f → 8 * k.toNat ≤ v.size → m.toNat + 64 * k.toNat < 2 ^ 32 → (bits v k m).toNat = m.toNat + cnt v (64 * k.toNat) := by
  induction f with
  | zero =>
    intro k m hk _ _
    rw [bits, dite_eq_left (UInt32.toNat_inj.mp hk), hk]; rfl
  | succ f ih =>
    intro k m hk hs hl
    have e1 := pred_nat (x := k) (by omega)
    have h0 : ¬ k = 0 := fun e => by rw [e] at hk; exact absurd hk.symm (Nat.succ_ne_zero f)
    rw [bits, dite_eq_right h0]
    show (bits v (k - 1) (m + popW (r64 v (ShiftLeft.shiftLeft (k - 1) (3 : UInt32))))).toNat = _
    have er : r64 v (ShiftLeft.shiftLeft (k - 1) (3 : UInt32)) = baReadU64LE v (8 * f) := by unfold r64; rw [shl3 (by omega), e1, hk]; rfl
    have c := cnt_word v f (by omega)
    have l1 := cnt_le v (64 * f)
    have lp : (popW (baReadU64LE v (8 * f))).toNat ≤ 64 := by
      have l := fun i => (v.get! i).toNat_lt
      have p := fun i => (byte_pop _ (l i)).2.2.2.2
      rw [popW_nat (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _) (read64_bytes v (8 * f) (by omega))]
      have := p (8 * f); have := p (8 * f + 1); have := p (8 * f + 2); have := p (8 * f + 3); have := p (8 * f + 4); have := p (8 * f + 5); have := p (8 * f + 6); have := p (8 * f + 7); omega
    have ea : (m + popW (baReadU64LE v (8 * f))).toNat = m.toNat + (popW (baReadU64LE v (8 * f))).toNat := SlabCursor.u32_add_toNat (by omega)
    rw [er, ih (k - 1) _ (by omega) (by omega) (by omega), ea, show (k - 1).toNat = f by omega, hk, c]; omega

end Trjitt.Ir.FlatOptimizer
