import Trjitt.AxiomGate

/-!
# Fixed-Width Arithmetic Without Bignums (`Trjitt.FastBitVec`)

Lean's runtime represents `BitVec w` as a `Nat`, and every core `BitVec` operation reduces modulo
`2 ^ w`. The core implementations compute that modulus with `Nat.pow` at every call, and both
`Nat.pow` (`lean_nat_pow`) and `Nat.shiftLeft` (`lean_nat_shiftl`) go through GMP even when every
operand and the result are small scalars. In the code emitters this is the dominant cost: one
`encodeAddImm64` word costs about 370 ns with the core operations and about 10 ns without them.

This module gives each such operation a `@[csimp]` replacement that reads `2 ^ w` from a table of
the first 65 powers of two (built once, at initialization) and multiplies instead of shifting. Each
replacement is proved equal to the core definition, so the generated code computes exactly the same
values. A `@[csimp]` lemma only affects code compiled while it is in scope: modules that emit
machine code import this one directly.
-/

namespace Trjitt.FastBitVec

/-- `2 ^ i` for `i < 65`, computed once. -/
def twoPowTable : Array Nat := Array.ofFn (n := 65) fun i => 2 ^ i.val

theorem twoPowTable_size : twoPowTable.size = 65 := by simp [twoPowTable]

/-- `2 ^ w`, by table lookup when `w ≤ 64`. -/
@[inline] def twoPow (w : Nat) : Nat :=
  if h : w < 65 then twoPowTable[w]'(by rw [twoPowTable_size]; exact h) else 2 ^ w

@[simp] theorem twoPow_eq (w : Nat) : twoPow w = 2 ^ w := by
  unfold twoPow
  split <;> simp [twoPowTable]

/-! ## `Nat` primitives -/

def fastPow (m n : Nat) : Nat := if m = 2 then twoPow n else Nat.pow m n

@[csimp] theorem pow_eq_fastPow : @Nat.pow = @fastPow := by
  funext m n
  unfold fastPow
  split
  · subst m; simp
  · rfl

def fastShiftLeft (a b : Nat) : Nat := if b < 65 then a * twoPow b else Nat.shiftLeft a b

@[csimp] theorem shiftLeft_eq_fastShiftLeft : @Nat.shiftLeft = @fastShiftLeft := by
  funext a b
  unfold fastShiftLeft
  split
  · rw [twoPow_eq]; exact Nat.shiftLeft_eq a b
  · rfl

/-! ## `BitVec` primitives -/

def fastOfNat (n x : Nat) : BitVec n :=
  BitVec.ofNatLT (x % twoPow n) (by simp only [twoPow_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos n))

@[csimp] theorem ofNat_eq_fastOfNat : @BitVec.ofNat = @fastOfNat := by
  funext n x
  apply BitVec.eq_of_toNat_eq
  simp [fastOfNat]

def fastOfInt (n : Nat) (i : Int) : BitVec n :=
  BitVec.ofNatLT (i % (twoPow n : Int)).toNat (by
    rw [twoPow_eq]
    have hp : (0 : Int) < (2 ^ n : Nat) := by exact_mod_cast Nat.two_pow_pos n
    have h0 := Int.emod_nonneg i (Int.ne_of_gt hp)
    have h1 := Int.emod_lt_of_pos i hp
    omega)

@[csimp] theorem ofInt_eq_fastOfInt : @BitVec.ofInt = @fastOfInt := by
  funext n i
  apply BitVec.eq_of_toNat_eq
  simp [fastOfInt, BitVec.toNat_ofInt]

def fastShiftLeftBV {n : Nat} (x : BitVec n) (s : Nat) : BitVec n :=
  BitVec.ofNatLT ((x.toNat * twoPow s) % twoPow n)
    (by simp only [twoPow_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos n))

@[csimp] theorem shiftLeft_eq_fastShiftLeftBV : @BitVec.shiftLeft = @fastShiftLeftBV := by
  funext n x s
  apply BitVec.eq_of_toNat_eq
  simp [fastShiftLeftBV, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

def fastSetWidth {w : Nat} (v : Nat) (x : BitVec w) : BitVec v :=
  BitVec.ofNatLT (x.toNat % twoPow v)
    (by rw [twoPow_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos v))

@[csimp] theorem setWidth_eq_fastSetWidth : @BitVec.setWidth = @fastSetWidth := by
  funext w v x
  apply BitVec.eq_of_toNat_eq
  simp [fastSetWidth]

def fastAdd {n : Nat} (x y : BitVec n) : BitVec n :=
  BitVec.ofNatLT ((x.toNat + y.toNat) % twoPow n)
    (by simp only [twoPow_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos n))

@[csimp] theorem add_eq_fastAdd : @BitVec.add = @fastAdd := by
  funext n x y
  apply BitVec.eq_of_toNat_eq
  simp [fastAdd, BitVec.add_def]

def fastSub {n : Nat} (x y : BitVec n) : BitVec n :=
  BitVec.ofNatLT ((twoPow n - y.toNat + x.toNat) % twoPow n)
    (by simp only [twoPow_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos n))

@[csimp] theorem sub_eq_fastSub : @BitVec.sub = @fastSub := by
  funext n x y
  apply BitVec.eq_of_toNat_eq
  simp [fastSub, BitVec.sub_def]

def fastMul {n : Nat} (x y : BitVec n) : BitVec n :=
  BitVec.ofNatLT ((x.toNat * y.toNat) % twoPow n)
    (by simp only [twoPow_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos n))

@[csimp] theorem mul_eq_fastMul : @BitVec.mul = @fastMul := by
  funext n x y
  apply BitVec.eq_of_toNat_eq
  simp [fastMul, BitVec.toNat_mul]

def fastNeg {n : Nat} (x : BitVec n) : BitVec n :=
  BitVec.ofNatLT ((twoPow n - x.toNat) % twoPow n)
    (by simp only [twoPow_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos n))

@[csimp] theorem neg_eq_fastNeg : @BitVec.neg = @fastNeg := by
  funext n x
  apply BitVec.eq_of_toNat_eq
  simp [fastNeg, BitVec.toNat_neg]

def fastExtractLsb' {n : Nat} (start len : Nat) (x : BitVec n) : BitVec len :=
  BitVec.ofNatLT ((x.toNat >>> start) % twoPow len)
    (by rw [twoPow_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos len))

@[csimp] theorem extractLsb'_eq_fastExtractLsb' : @BitVec.extractLsb' = @fastExtractLsb' := by
  funext n start len x
  apply BitVec.eq_of_toNat_eq
  simp [fastExtractLsb', BitVec.extractLsb'_toNat]

def fastToInt {n : Nat} (x : BitVec n) : Int :=
  if 2 * x.toNat < twoPow n then (x.toNat : Int) else (x.toNat : Int) - (twoPow n : Int)

@[csimp] theorem toInt_eq_fastToInt : @BitVec.toInt = @fastToInt := by
  funext n x
  simp only [fastToInt, twoPow_eq, BitVec.toInt]

def fastSignExtend {w : Nat} (v : Nat) (x : BitVec w) : BitVec v :=
  fastOfInt v (fastToInt x)

@[csimp] theorem signExtend_eq_fastSignExtend : @BitVec.signExtend = @fastSignExtend := by
  funext w v x
  rw [fastSignExtend, ← toInt_eq_fastToInt, ← ofInt_eq_fastOfInt]
  rfl

/-! ## Instances

Operator syntax (`x <<< s`, `x + y`, `2 ^ w`, numeric literals) elaborates to the instance
constants, and the compiler inlines the instance body that core compiled against the core
operations, so the instances need their own replacements. -/

@[inline, instance_reducible] def fastInstNatPowNat : NatPow Nat := ⟨fastPow⟩

@[csimp] theorem instNatPowNat_eq_fast : @instNatPowNat = @fastInstNatPowNat := by
  unfold fastInstNatPowNat; rw [← pow_eq_fastPow]; rfl

@[inline, instance_reducible] def fastNatInstShiftLeft : ShiftLeft Nat := ⟨fastShiftLeft⟩

@[csimp] theorem natInstShiftLeft_eq_fast : @Nat.instShiftLeft = @fastNatInstShiftLeft := by
  unfold fastNatInstShiftLeft; rw [← shiftLeft_eq_fastShiftLeft]; rfl

@[inline, instance_reducible] def fastInstHShiftLeftNat {n : Nat} : HShiftLeft (BitVec n) Nat (BitVec n) :=
  ⟨fastShiftLeftBV⟩

@[csimp] theorem instHShiftLeftNat_eq_fast :
    @BitVec.instHShiftLeftNat = @fastInstHShiftLeftNat := by
  funext n; unfold fastInstHShiftLeftNat; rw [← shiftLeft_eq_fastShiftLeftBV]; rfl

@[inline, instance_reducible] def fastInstAdd {n : Nat} : Add (BitVec n) := ⟨fastAdd⟩

@[csimp] theorem instAdd_eq_fast : @BitVec.instAdd = @fastInstAdd := by
  funext n; unfold fastInstAdd; rw [← add_eq_fastAdd]; rfl

@[inline, instance_reducible] def fastInstSub {n : Nat} : Sub (BitVec n) := ⟨fastSub⟩

@[csimp] theorem instSub_eq_fast : @BitVec.instSub = @fastInstSub := by
  funext n; unfold fastInstSub; rw [← sub_eq_fastSub]; rfl

@[inline, instance_reducible] def fastInstMul {n : Nat} : Mul (BitVec n) := ⟨fastMul⟩

@[csimp] theorem instMul_eq_fast : @BitVec.instMul = @fastInstMul := by
  funext n; unfold fastInstMul; rw [← mul_eq_fastMul]; rfl

@[inline, instance_reducible] def fastInstNeg {n : Nat} : Neg (BitVec n) := ⟨fastNeg⟩

@[csimp] theorem instNeg_eq_fast : @BitVec.instNeg = @fastInstNeg := by
  funext n; unfold fastInstNeg; rw [← neg_eq_fastNeg]; rfl

@[inline, instance_reducible] def fastInstOfNat {n i : Nat} : OfNat (BitVec n) i := ⟨fastOfNat n i⟩

@[csimp] theorem instOfNat_eq_fast : @BitVec.instOfNat = @fastInstOfNat := by
  funext n i; unfold fastInstOfNat; rw [← ofNat_eq_fastOfNat]; rfl

#trjitt_verify_axioms instNatPowNat_eq_fast
#trjitt_verify_axioms natInstShiftLeft_eq_fast
#trjitt_verify_axioms instHShiftLeftNat_eq_fast
#trjitt_verify_axioms instAdd_eq_fast
#trjitt_verify_axioms instSub_eq_fast
#trjitt_verify_axioms instMul_eq_fast
#trjitt_verify_axioms instNeg_eq_fast
#trjitt_verify_axioms instOfNat_eq_fast

#trjitt_verify_axioms twoPow_eq
#trjitt_verify_axioms pow_eq_fastPow
#trjitt_verify_axioms shiftLeft_eq_fastShiftLeft
#trjitt_verify_axioms ofNat_eq_fastOfNat
#trjitt_verify_axioms ofInt_eq_fastOfInt
#trjitt_verify_axioms shiftLeft_eq_fastShiftLeftBV
#trjitt_verify_axioms setWidth_eq_fastSetWidth
#trjitt_verify_axioms add_eq_fastAdd
#trjitt_verify_axioms sub_eq_fastSub
#trjitt_verify_axioms mul_eq_fastMul
#trjitt_verify_axioms neg_eq_fastNeg
#trjitt_verify_axioms extractLsb'_eq_fastExtractLsb'
#trjitt_verify_axioms toInt_eq_fastToInt
#trjitt_verify_axioms signExtend_eq_fastSignExtend

end Trjitt.FastBitVec
