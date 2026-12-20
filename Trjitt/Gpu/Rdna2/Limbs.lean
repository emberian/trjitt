import Trjitt.Gpu.Rdna2.Decode

namespace Trjitt.Gpu.Rdna2

def lo (x : UInt64) := x.toUInt32
def hi (x : UInt64) := (x >>> 32).toUInt32
def join64 (a b : UInt32) := UInt64.ofNat (a.toNat + 4294967296 * b.toNat)

def addCi (a b : UInt32) (c : Bool) : UInt32 × Bool :=
  (UInt32.ofNat (a.toNat + b.toNat + c.toNat), decide (4294967296 ≤ a.toNat + b.toNat + c.toNat))
def subCi (a b : UInt32) (c : Bool) : UInt32 × Bool :=
  (UInt32.ofNat (4294967296 + a.toNat - b.toNat - c.toNat), decide (a.toNat < b.toNat + c.toNat))
def addCo (a b : UInt32) := addCi a b false
def subCo (a b : UInt32) := subCi a b false
def mulLo (a b : UInt32) := a * b
def mulHi (a b : UInt32) := UInt32.ofNat (a.toNat * b.toNat / 4294967296)

theorem lo_nat (x : UInt64) : (lo x).toNat = x.toNat % 4294967296 := rfl
theorem hi_nat (x : UInt64) : (hi x).toNat = x.toNat / 4294967296 := by
  rw [hi, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have := x.toNat_lt
  change x.toNat / 4294967296 % 4294967296 = _
  omega

@[simp] theorem join_split (x : UInt64) : join64 (lo x) (hi x) = x := by
  apply UInt64.toNat_inj.mp
  have := x.toNat_lt
  simp only [join64, UInt64.toNat_ofNat', lo_nat, hi_nat]
  omega

@[simp] theorem lo_join (x y : UInt32) : lo (join64 x y) = x := by
  have := x.toNat_lt
  have := y.toNat_lt
  apply UInt32.toNat_inj.mp
  simp only [lo_nat, join64, UInt64.toNat_ofNat']
  omega

@[simp] theorem hi_join (x y : UInt32) : hi (join64 x y) = y := by
  have := x.toNat_lt
  have := y.toNat_lt
  apply UInt32.toNat_inj.mp
  simp only [hi_nat, join64, UInt64.toNat_ofNat']
  omega

private theorem scale_mod (a b : Nat) :
    (a + 4294967296 * (b % 4294967296)) % 18446744073709551616 =
    (a + 4294967296 * b) % 18446744073709551616 := by
  conv => rhs; rw [← Nat.mod_add_div b 4294967296, Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
  exact (Nat.add_mul_mod_self_left _ _ _).symm

theorem add_limbs (x y : UInt64) :
    join64 (addCo (lo x) (lo y)).1
      (addCi (hi x) (hi y) (addCo (lo x) (lo y)).2).1 = x + y := by
  apply UInt64.toNat_inj.mp
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  simp only [join64, addCo, addCi, Bool.toNat_false, Nat.add_zero,
    UInt64.toNat_ofNat', UInt32.toNat_ofNat', UInt64.toNat_add, lo_nat, hi_nat]
  rw [scale_mod]
  by_cases h : 4294967296 ≤ (lo x).toNat + (lo y).toNat <;>
    simp only [lo_nat] at h <;> simp only [h, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;>
    congr 1 <;> omega

theorem sub_limbs (x y : UInt64) :
    join64 (subCo (lo x) (lo y)).1
      (subCi (hi x) (hi y) (subCo (lo x) (lo y)).2).1 = x - y := by
  apply UInt64.toNat_inj.mp
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  simp only [join64, subCo, subCi, Bool.toNat_false, Nat.add_zero, Nat.sub_zero,
    UInt64.toNat_ofNat', UInt32.toNat_ofNat', UInt64.toNat_sub, lo_nat, hi_nat]
  rw [scale_mod]
  by_cases h : (lo x).toNat < (lo y).toNat <;>
    simp only [lo_nat] at h <;> simp only [h, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;>
    congr 1 <;> omega

def Logic.eval (op : Logic) (x y : UInt32) : UInt32 :=
  match op with
  | .band => x &&& y | .bor => x ||| y | .xor => x ^^^ y | .andn2 => x &&& ~~~y

def Logic.wide (op : Logic) (x y : UInt64) : UInt64 :=
  match op with
  | .band => x &&& y | .bor => x ||| y | .xor => x ^^^ y | .andn2 => x &&& ~~~y

theorem logic_limbs (op : Logic) (x y : UInt64) :
    join64 (op.eval (lo x) (lo y)) (op.eval (hi x) (hi y)) = op.wide x y := by
  conv => rhs; rw [← join_split (op.wide x y)]
  congr 1 <;> cases op <;> apply UInt32.toBitVec_inj.mp <;>
    ext i h <;> simp [lo, hi, Logic.wide, Logic.eval, BitVec.getLsbD_ushiftRight,
      show 32 + i < 64 by omega]

def shift (left : Bool) (x n : UInt64) :=
  if left then x <<< (n &&& 63) else x >>> (n &&& 63)

def ashr32 (x sh : UInt32) : UInt32 :=
  let s : Nat := (sh &&& 31).toNat
  let hi : UInt32 := x >>> s.toUInt32
  if (x &&& 0x80000000) != 0 && s > 0 then
    hi ||| ((0xFFFFFFFF : UInt32) <<< (32 - s).toUInt32)
  else hi

def ashr64 (x sh : UInt64) : UInt64 :=
  let s : Nat := (sh &&& 63).toNat
  let hi : UInt64 := x >>> s.toUInt64
  if (x &&& 0x8000000000000000) != 0 && s > 0 then
    hi ||| ((0xFFFFFFFFFFFFFFFF : UInt64) <<< (64 - s).toUInt64)
  else hi

theorem ashr64_lo (x n : UInt64) :
    ashr64 (join64 (lo x) (hi x)) (lo n).toUInt64 = ashr64 x n := by
  have h : (lo n).toUInt64 &&& 63 = n &&& 63 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_and, UInt32.toNat_toUInt64, lo_nat]
    change n.toNat % 4294967296 &&& (2^6-1) = n.toNat &&& (2^6-1)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [ashr64, join_split, h]

def Cmp.testSigned64 (c : Cmp) (a b : UInt64) : Bool :=
  match c with
  | .lt => decide (Int64.ofUInt64 a < Int64.ofUInt64 b)
  | .le => decide (Int64.ofUInt64 a ≤ Int64.ofUInt64 b)
  | .eq => a == b
  | .ge => decide (Int64.ofUInt64 a ≥ Int64.ofUInt64 b)
  | .gt => decide (Int64.ofUInt64 a > Int64.ofUInt64 b)
  | .ne => a != b

def Cmp.testSigned32 (c : Cmp) (a b : UInt32) : Bool :=
  match c with
  | .lt => decide (Int32.ofUInt32 a < Int32.ofUInt32 b)
  | .le => decide (Int32.ofUInt32 a ≤ Int32.ofUInt32 b)
  | .eq => a == b
  | .ge => decide (Int32.ofUInt32 a ≥ Int32.ofUInt32 b)
  | .gt => decide (Int32.ofUInt32 a > Int32.ofUInt32 b)
  | .ne => a != b

def Cmp.testUnsigned32 (c : Cmp) (a b : UInt32) : Bool :=
  match c with
  | .lt => a < b
  | .le => a ≤ b
  | .eq => a == b
  | .ge => a ≥ b
  | .gt => a > b
  | .ne => a != b

theorem shift_lo (left : Bool) (x n : UInt64) :
    shift left (join64 (lo x) (hi x)) (lo n).toUInt64 = shift left x n := by
  have h : (lo n).toUInt64 &&& 63 = n &&& 63 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_and, UInt32.toNat_toUInt64, lo_nat]
    change n.toNat % 4294967296 &&& (2^6-1) = n.toNat &&& (2^6-1)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [shift, join_split, h]

end Trjitt.Gpu.Rdna2
