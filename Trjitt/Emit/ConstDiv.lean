import Arm.Exec
import Trjitt.AxiomGate
import Trjitt.Tactics.LnsymSim
import Trjitt.Emit.Arm64Encoder

/-!
# Verified Granlund-Montgomery Unsigned Constant Division & Modulo (`Trjitt.Emit.ConstDiv`)

Compile-time magic-multiplier synthesis and universal (`∀`) `LNSym` ARMv8-A soundness proofs
eliminating hardware `UDIV` latency stalls and runtime divide-by-zero `CBZ` guards for constant
unsigned divisors `d > 0`:

1. **64-bit Unsigned Constant Division & Modulo (`chooseUdiv64Magic`):**
   - `d = 1`: 0 instructions (`div`), `MOVZ rd, #0` (`mod`).
   - `d = 2^k` (`1 ≤ k < 64`): 1-instruction `LSR rd, rd, #k` (`div`), 1-instruction
     `AND rd, rd, #(2^k - 1)` (`mod`).
   - Standard 64-bit multiplier `m < 2^64`, `sh < 64` (e.g., `d = 3, 5, 10, 10000`):
     `MOVZ/MOVK tmp1, m; UMULH rd, rd, tmp1; LSR rd, rd, #sh`.
   - 65-bit overflow-add multiplier `2^64 + mLow`, `1 ≤ sh ≤ 64` (e.g., `d = 7, 100, 1000, 10^9`):
     `MOVZ/MOVK tmp1, mLow; UMULH tmp2, rd, tmp1; SUB rd, rd, tmp2; ADD rd, tmp2, rd, LSR #1;
      LSR rd, rd, #(sh - 1)`.
   - Remainder `x % d`: computes quotient `q = x / d` into `tmp2` and emits
     `MOVZ/MOVK tmp1, d; MSUB rd, tmp2, tmp1, rd`.

2. **32-bit Unsigned Constant Division & Modulo (`chooseUdiv32Magic`):**
   - `d = 1`: `MOV Wd, Wd` (`div`), `MOVZ rd, #0` (`mod`).
   - `d = 2^k` (`1 ≤ k < 32`): 1-instruction `LSR Wd, Wd, #k` (`div`), 1-instruction
     `AND Xd, Xd, #(2^k - 1)` (`mod`).
   - All non-power-of-two `2 ≤ d < 2^32`: `m = ceil(2^64 / d) < 2^64` satisfies
     `(zext32(x) * m) / 2^64 = x / d` universally with ZERO post-shift (`UMULH` only!).

3. **Universal 32-bit Immediate Shift `LNSym.stepi` Lemmas:**
   - `stepi_encodeLsrImm32`, `stepi_encodeLslImm32`, `stepi_encodeAsrImm32`.

Strictly standard Lean kernel axioms (`[propext, Classical.choice, Quot.sound]`);
ZERO `sorry`, ZERO `bv_decide`, ZERO `native_decide`.
-/

namespace Trjitt.Emit.ConstDiv

open BitVec
open Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder

/-! ## 1. Pure-Kernel Granlund-Montgomery Magic-Multiplier Synthesis & Proofs -/

/-- Core universal inequality for multiplicative inverse division:
whenever `P ≤ d * M` and `(W - 1) * (d * M - P) < P`, every `x < W` satisfies
`(x * M) / P = x / d`. -/
theorem udiv_magic_core (W d M P x : Nat)
    (hd : 0 < d) (hP : 0 < P) (hx : x < W)
    (hlo : P ≤ d * M)
    (hhi : (W - 1) * (d * M - P) < P) :
    (x * M) / P = x / d := by
  let q := x / d
  let r := x % d
  have hdiv : d * q + r = x := Nat.div_add_mod x d
  have hr : r < d := Nat.mod_lt x hd
  have hge : q * P ≤ x * M := by
    have h1 : q * P ≤ q * (d * M) := Nat.mul_le_mul_left q hlo
    have h2 : q * (d * M) ≤ (d * q + r) * M := by
      rw [Nat.add_mul, Nat.mul_comm d q, Nat.mul_assoc]
      exact Nat.le_add_right _ _
    rw [hdiv] at h2
    exact Nat.le_trans h1 h2
  have hlt : x * M < (q + 1) * P := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    have he_eq : d * M = P + (d * M - P) := (Nat.add_sub_cancel' hlo).symm
    have hlhs : d * (x * M) = d * (q * P) + r * P + x * (d * M - P) := by
      calc d * (x * M)
          = x * (d * M) := by rw [← Nat.mul_assoc, Nat.mul_comm d x, Nat.mul_assoc]
        _ = x * (P + (d * M - P)) := congrArg (x * ·) he_eq
        _ = x * P + x * (d * M - P) := Nat.mul_add _ _ _
        _ = (d * q + r) * P + x * (d * M - P) := by rw [hdiv]
        _ = d * q * P + r * P + x * (d * M - P) := by rw [Nat.add_mul]
        _ = d * (q * P) + r * P + x * (d * M - P) := by rw [Nat.mul_assoc]
    have hx_le : x ≤ W - 1 := by omega
    have hxe : x * (d * M - P) < P :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (d * M - P) hx_le) hhi
    have hr_le : r ≤ d - 1 := by omega
    have hrP : r * P ≤ (d - 1) * P := Nat.mul_le_mul_right P hr_le
    have hdP : (d - 1) * P + P = d * P := by
      have : (d - 1) * P + 1 * P = (d - 1 + 1) * P := (Nat.add_mul (d - 1) 1 P).symm
      rw [Nat.one_mul, Nat.sub_add_cancel hd] at this
      exact this
    have hrhs : d * ((q + 1) * P) = d * (q * P) + d * P := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
    rw [hlhs, hrhs]
    omega
  have hle_div : q ≤ (x * M) / P := (Nat.le_div_iff_mul_le hP).mpr hge
  have hlt_div : (x * M) / P < q + 1 := (Nat.div_lt_iff_lt_mul hP).mpr hlt
  omega

/-- Executable compile-time validity predicate for standard 64-bit Granlund-Montgomery
magic multiplier `(m, sh)` (`m < 2^64`, `sh < 64`). -/
def checkUdiv64Magic (d m sh : Nat) : Bool :=
  decide (0 < d ∧ m < 2 ^ 64 ∧ sh < 64 ∧
    2 ^ (64 + sh) ≤ d * m ∧
    (2 ^ 64 - 1) * (d * m - 2 ^ (64 + sh)) < 2 ^ (64 + sh))

/-- **Universal (`∀ x : UInt64`) Soundness of Standard 64-Bit Magic Multiplier:**
`((x * m) >>> 64) >>> sh = x / d`. -/
theorem checkUdiv64Magic_sound (d m sh : Nat) (x : UInt64)
    (h : checkUdiv64Magic d m sh = true) :
    ((x.toNat * m) / 2 ^ 64) / 2 ^ sh = x.toNat / d := by
  unfold checkUdiv64Magic at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hd, _, _, hlo, hhi⟩ := h
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  exact udiv_magic_core (2 ^ 64) d m (2 ^ (64 + sh)) x.toNat hd (Nat.two_pow_pos _) x.toBitVec.isLt hlo hhi

/-- Executable compile-time validity predicate for 65-bit overflow-add Granlund-Montgomery
magic multiplier `2^64 + mLow` (`mLow < 2^64`, `1 ≤ sh ≤ 64`). -/
def checkUdiv64MagicAdd (d mLow sh : Nat) : Bool :=
  decide (0 < d ∧ mLow < 2 ^ 64 ∧ 1 ≤ sh ∧ sh ≤ 64 ∧
    2 ^ (64 + sh) ≤ d * (2 ^ 64 + mLow) ∧
    (2 ^ 64 - 1) * (d * (2 ^ 64 + mLow) - 2 ^ (64 + sh)) < 2 ^ (64 + sh))

/-- Helper: `UMULH(x, mLow) ≤ x` for all `mLow < 2^64`. -/
theorem umulh_le_self (x mLow : Nat) (hm : mLow < 2 ^ 64) :
    (x * mLow) / 2 ^ 64 ≤ x := by
  have h1 : x * mLow ≤ x * 2 ^ 64 := Nat.mul_le_mul_left x (Nat.le_of_lt hm)
  have h2 : (x * mLow) / 2 ^ 64 ≤ (x * 2 ^ 64) / 2 ^ 64 := Nat.div_le_div_right h1
  rwa [Nat.mul_div_cancel x (Nat.two_pow_pos 64)] at h2

/-- Helper: `t + (x - t) / 2 = (x + t) / 2` whenever `t ≤ x`. -/
theorem avg_sub_eq_avg (x t : Nat) (hle : t ≤ x) :
    t + (x - t) / 2 = (x + t) / 2 := by
  omega

/-- **Universal (`∀ x : UInt64`) Soundness of 65-Bit Overflow-Add Magic Multiplier:**
`let t := (x * mLow) >>> 64; (t + (x - t) >>> 1) >>> (sh - 1) = x / d`, with zero underflow
and zero 64-bit overflow in intermediate steps. -/
theorem checkUdiv64MagicAdd_sound (d mLow sh : Nat) (x : UInt64)
    (h : checkUdiv64MagicAdd d mLow sh = true) :
    let t := (x.toNat * mLow) / 2 ^ 64
    (t + (x.toNat - t) / 2) / 2 ^ (sh - 1) = x.toNat / d := by
  unfold checkUdiv64MagicAdd at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hd, hm, hsh1, _, hlo, hhi⟩ := h
  dsimp only
  have htle : (x.toNat * mLow) / 2 ^ 64 ≤ x.toNat := umulh_le_self x.toNat mLow hm
  rw [avg_sub_eq_avg x.toNat _ htle, Nat.div_div_eq_div_mul]
  have hpow2 : 2 * 2 ^ (sh - 1) = 2 ^ sh := by
    obtain ⟨k, rfl⟩ : ∃ k, sh = k + 1 := ⟨sh - 1, by omega⟩
    simp [Nat.pow_succ, Nat.mul_comm]
  rw [hpow2]
  have hadd_div : x.toNat + (x.toNat * mLow) / 2 ^ 64 = (x.toNat * (2 ^ 64 + mLow)) / 2 ^ 64 := by
    rw [Nat.mul_add, Nat.add_comm (x.toNat * 2 ^ 64),
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64), Nat.add_comm]
  rw [hadd_div, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  exact udiv_magic_core (2 ^ 64) d (2 ^ 64 + mLow) (2 ^ (64 + sh)) x.toNat hd
    (Nat.two_pow_pos _) x.toBitVec.isLt hlo hhi

/-- Executable compile-time validity predicate for 32-bit division via 64-bit `UMULH` (`sh = 0`). -/
def checkUdiv32Magic (d m : Nat) : Bool :=
  decide (0 < d ∧ d < 2 ^ 32 ∧ m < 2 ^ 64 ∧
    2 ^ 64 ≤ d * m ∧
    (2 ^ 32 - 1) * (d * m - 2 ^ 64) < 2 ^ 64)

/-- **Universal (`∀ x : UInt32`) Soundness of 32-Bit `UMULH` Magic Multiplier:**
`(x * m) >>> 64 = x / d` with zero post-shift! -/
theorem checkUdiv32Magic_sound (d m : Nat) (x : UInt32)
    (h : checkUdiv32Magic d m = true) :
    (x.toNat * m) / 2 ^ 64 = x.toNat / d := by
  unfold checkUdiv32Magic at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hd, _, _, hlo, hhi⟩ := h
  exact udiv_magic_core (2 ^ 32) d m (2 ^ 64) x.toNat hd (Nat.two_pow_pos 64) x.toBitVec.isLt hlo hhi

/-- Compiled strength-reduction plan for 64-bit unsigned division/modulo by constant `d > 0`. -/
inductive Udiv64Magic where
  | one
  | pow2 (k : Nat)
  | mulShift (m : UInt64) (sh : Nat)
  | mulAddShift (mLow : UInt64) (sh : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Compiled strength-reduction plan for 32-bit unsigned division/modulo by constant `d > 0`. -/
inductive Udiv32Magic where
  | one
  | pow2 (k : Nat)
  | umulh (m : UInt64)
  deriving Repr, DecidableEq, Inhabited

/-- Pure total compile-time Granlund-Montgomery magic synthesizer for 64-bit unsigned divisors. -/
def chooseUdiv64Magic (d : UInt64) : Option Udiv64Magic :=
  let dn := d.toNat
  if dn == 0 then none
  else if dn == 1 then some .one
  else
    let k := Nat.log2 dn
    if dn == 2 ^ k && decide (1 ≤ k ∧ k < 64) then
      some (.pow2 k)
    else
      let p1 := 2 ^ (64 + k)
      let m1 := (p1 + dn - 1) / dn
      if checkUdiv64Magic dn m1 k then
        some (.mulShift (UInt64.ofNat m1) k)
      else
        let sh := k + 1
        let p2 := 2 ^ (64 + sh)
        let m2 := (p2 + dn - 1) / dn
        let mLow := m2 - 2 ^ 64
        if checkUdiv64MagicAdd dn mLow sh then
          some (.mulAddShift (UInt64.ofNat mLow) sh)
        else none

/-- Both forms tried by their checks. -/
private def tryMagics (dn k : Nat) : Option Udiv64Magic :=
  let m1 := (2 ^ (64 + k) + dn - 1) / dn
  if checkUdiv64Magic dn m1 k then some (.mulShift (UInt64.ofNat m1) k)
  else
    let mLow := (2 ^ (64 + (k + 1)) + dn - 1) / dn - 2 ^ 64
    if checkUdiv64MagicAdd dn mLow (k + 1) then some (.mulAddShift (UInt64.ofNat mLow) (k + 1)) else none

/-- `chooseUdiv64Magic` with one division of `2 ^ (64 + k)`. How far the multiple of `d` lies above that power is `d` less the remainder; the first form
    holds when that is at most `2 ^ k`, and the second one always. -/
def chooseUdiv64MagicFast (d : UInt64) : Option Udiv64Magic :=
  let dn := d.toNat
  if dn == 0 then none
  else if dn == 1 then some .one
  else
    let k := Nat.log2 dn
    let one := 2 ^ k
    if dn == one && decide (1 ≤ k ∧ k < 64) then some (.pow2 k)
    else
      let p := 2 ^ (64 + k)
      let q := p / dn
      let r := p % dn
      if r == 0 || dn == one then tryMagics dn k
      else if dn ≤ one + r then some (.mulShift (UInt64.ofNat (q + 1)) k)
      else some (.mulAddShift (UInt64.ofNat (2 * q + (if dn < 2 * r then 2 else 1) - 2 ^ 64)) (k + 1))

private theorem magic_arith {P K d q r : Nat} (hP : 1 < P) (hKP : 2 * K ≤ P) (h1 : K < d) (h2 : d < 2 * K) (hr : r < d) (hr0 : 0 < r) (e : d * q + r = P * K) :
    (P * K + d - 1) / d = q + 1 ∧ (d ≤ K + r ↔ (q + 1 < P ∧ (P - 1) * (d * (q + 1) - P * K) < P * K)) ∧ d * (q + 1) = P * K + (d - r) := by
  have hd : 0 < d := by omega
  have m : d * (q + 1) = P * K + (d - r) := by rw [Nat.mul_add, Nat.mul_one]; omega
  refine ⟨?_, ?_, m⟩
  · rw [← e, show d * q + r + d - 1 = d * (q + 1) + (r - 1) by rw [Nat.mul_add]; omega, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega)]
  · rw [m, show P * K + (d - r) - P * K = d - r by omega]
    generalize hx : d - r = x at m ⊢
    have xpos : 0 < x := by omega
    have split : (P - 1) * x + x = P * x := by rw [← Nat.succ_mul]; congr 1; omega
    constructor
    · intro h
      have hxk : x ≤ K := by omega
      refine ⟨?_, ?_⟩
      · refine Nat.lt_of_not_le fun hq => ?_
        have g1 : d * P ≤ d * (q + 1) := Nat.mul_le_mul_left d hq
        have g2 : (K + 1) * P ≤ d * P := Nat.mul_le_mul_right P h1
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm K P] at g2
        omega
      · have : P * x ≤ P * K := Nat.mul_le_mul_left P hxk
        omega
    · rintro ⟨-, h⟩
      refine Nat.le_of_not_lt fun hlt => ?_
      have hxk : K + 1 ≤ x := by omega
      have : P * (K + 1) ≤ P * x := Nat.mul_le_mul_left P hxk
      rw [Nat.mul_add, Nat.mul_one] at this
      omega

private theorem second_arith {P K d q r : Nat} (hP : 1 < P) (hKP : 2 * K ≤ P) (h1 : K < d) (h2 : d < 2 * K) (hr : r < d) (hr0 : 0 < r) (e : d * q + r = P * K) :
    let m := 2 * q + (if d < 2 * r then 2 else 1)
    (P * (2 * K) + d - 1) / d = m ∧ P < m ∧ m < 2 * P ∧ P * (2 * K) ≤ d * m ∧ (P - 1) * (d * m - P * (2 * K)) < P * (2 * K) := by
  have hd : 0 < d := by omega
  have e' : d * (2 * q) + 2 * r = P * (2 * K) := by rw [Nat.mul_left_comm, Nat.mul_left_comm P]; omega
  have key : ∀ t x : Nat, 0 < t → d * t = 2 * r + x → x < d →
      (P * (2 * K) + d - 1) / d = 2 * q + t ∧ P < 2 * q + t ∧ 2 * q + t < 2 * P ∧ P * (2 * K) ≤ d * (2 * q + t) ∧ (P - 1) * (d * (2 * q + t) - P * (2 * K)) < P * (2 * K) := by
    intro t x ht hx hxd
    have m : d * (2 * q + t) = P * (2 * K) + x := by rw [Nat.mul_add]; omega
    refine ⟨?_, ?_, ?_, by omega, ?_⟩
    · rw [show P * (2 * K) + d - 1 = d * (2 * q + t) + (d - 1 - x) by omega, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega)]; rfl
    · refine Nat.lt_of_not_le fun h => ?_
      have g1 := Nat.mul_le_mul_left d h
      have g2 : (d + 1) * P ≤ 2 * K * P := Nat.mul_le_mul_right P h2
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 * K) P] at g2
      omega
    · refine Nat.lt_of_not_le fun h => ?_
      have g1 := Nat.mul_le_mul_left d h
      have g2 : (K + 1) * (2 * P) ≤ d * (2 * P) := Nat.mul_le_mul_right (2 * P) h1
      rw [Nat.add_mul, Nat.one_mul, show K * (2 * P) = P * (2 * K) by rw [Nat.mul_left_comm, Nat.mul_left_comm P, Nat.mul_comm K P]] at g2
      omega
    · rw [m, Nat.add_sub_cancel_left]
      have a : P * (x + 1) ≤ P * (2 * K) := Nat.mul_le_mul_left P (by omega)
      have b : (P - 1) * x + x = P * x := by rw [← Nat.succ_mul]; congr 1; omega
      rw [Nat.mul_add, Nat.mul_one] at a
      omega
  dsimp only
  split
  · exact key 2 (2 * d - 2 * r) (by decide) (by omega) (by omega)
  · exact key 1 (d - 2 * r) (by decide) (by omega) (by omega)

@[csimp] theorem chooseUdiv64Magic_eq_fast : @chooseUdiv64Magic = @chooseUdiv64MagicFast := by
  funext d
  unfold chooseUdiv64Magic chooseUdiv64MagicFast
  dsimp only
  have hlt : d.toNat < 2 ^ 64 := d.toNat_lt
  generalize d.toNat = n at hlt
  split
  · rfl
  rename_i n0
  split
  · rfl
  rename_i n1
  simp only [beq_iff_eq] at n0 n1
  generalize hk : Nat.log2 n = k
  have h1 : 2 ^ k ≤ n := by rw [← hk]; exact Nat.log2_self_le n0
  have h2 : n < 2 ^ (k + 1) := by rw [← hk]; exact Nat.lt_log2_self
  have k64 : k < 64 := by
    refine Nat.lt_of_not_le fun h => ?_
    have := Nat.pow_le_pow_right (n := 2) (by decide) h
    omega
  have k1 : 1 ≤ k := by
    refine Nat.pos_of_ne_zero fun h => ?_
    subst h; omega
  split
  · rfl
  rename_i np
  by_cases c : (2 ^ (64 + k) % n == 0 || n == 2 ^ k) = true
  · rw [ite_eq_left c]; rfl
  rw [ite_eq_right c]
  simp only [Bool.or_eq_true, beq_iff_eq, _root_.not_or] at c
  obtain ⟨c0, hp⟩ := c
  have dbl : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have half : 2 * 2 ^ k ≤ 2 ^ 64 := by rw [← dbl]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have e1 : 2 ^ (64 + k) = 2 ^ 64 * 2 ^ k := Nat.pow_add ..
  have e2 : 2 ^ (64 + (k + 1)) = 2 ^ 64 * 2 ^ (k + 1) := Nat.pow_add ..
  have hK : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [dbl] at h2
  have dm := Nat.div_add_mod (2 ^ (64 + k)) n
  have hr := Nat.mod_lt (2 ^ (64 + k)) (Nat.pos_of_ne_zero n0)
  have r0 : 0 < 2 ^ (64 + k) % n := Nat.pos_of_ne_zero c0
  generalize 2 ^ (64 + k) / n = q at dm ⊢
  generalize 2 ^ (64 + k) % n = r at dm hr r0 ⊢
  rw [e1] at dm
  obtain ⟨m1, m2, m3⟩ := magic_arith (P := 2 ^ 64) (K := 2 ^ k) (by decide) half (by omega) h2 hr r0 dm
  rw [e1, m1]
  have c1 : checkUdiv64Magic n (q + 1) k = decide (n ≤ 2 ^ k + r) := by
    unfold checkUdiv64Magic
    rw [e1]
    refine decide_eq_decide.mpr ⟨fun h => m2.mpr ⟨h.2.1, h.2.2.2.2⟩, fun h => ?_⟩
    obtain ⟨g1, g2⟩ := m2.mp h
    exact ⟨by omega, g1, k64, by omega, g2⟩
  rw [c1]
  simp only [decide_eq_true_eq]
  split
  · rfl
  obtain ⟨g1, g2, g3⟩ := second_arith (P := 2 ^ 64) (K := 2 ^ k) (by decide) half (by omega) h2 hr r0 dm
  rw [e2, dbl, g1]
  have c2 : checkUdiv64MagicAdd n (2 * q + (if n < 2 * r then 2 else 1) - 2 ^ 64) (k + 1) = true := by
    unfold checkUdiv64MagicAdd
    rw [e2, dbl, Nat.add_sub_cancel' (Nat.le_of_lt g2)]
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega, g3.2.1, g3.2.2⟩
  rw [ite_eq_left c2]

#trjitt_verify_axioms chooseUdiv64Magic_eq_fast

/-- Pure total compile-time magic synthesizer for 32-bit unsigned divisors. -/
def chooseUdiv32Magic (d : UInt32) : Option Udiv32Magic :=
  let dn := d.toNat
  if dn == 0 then none
  else if dn == 1 then some .one
  else
    let k := Nat.log2 dn
    if dn == 2 ^ k && decide (1 ≤ k ∧ k < 32) then
      some (.pow2 k)
    else
      let m := (2 ^ 64 + dn - 1) / dn
      if checkUdiv32Magic dn m then
        some (.umulh (UInt64.ofNat m))
      else none

/-- Semantic invariant guaranteed whenever `chooseUdiv64Magic d = some plan`. -/
def Udiv64MagicValid (d : UInt64) : Udiv64Magic → Prop
  | .one => d = 1
  | .pow2 k => 1 ≤ k ∧ k < 64 ∧ d.toNat = 2 ^ k
  | .mulShift m sh => checkUdiv64Magic d.toNat m.toNat sh = true
  | .mulAddShift mLow sh => checkUdiv64MagicAdd d.toNat mLow.toNat sh = true

/-- Semantic invariant guaranteed whenever `chooseUdiv32Magic d = some plan`. -/
def Udiv32MagicValid (d : UInt32) : Udiv32Magic → Prop
  | .one => d = 1
  | .pow2 k => 1 ≤ k ∧ k < 32 ∧ d.toNat = 2 ^ k
  | .umulh m => checkUdiv32Magic d.toNat m.toNat = true

theorem chooseUdiv64Magic_valid (d : UInt64) (plan : Udiv64Magic)
    (h : chooseUdiv64Magic d = some plan) :
    Udiv64MagicValid d plan := by
  unfold chooseUdiv64Magic at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · injection h with hp; subst hp
      rename_i h1
      simp only [beq_iff_eq] at h1
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simpa using h1
    · split at h
      · injection h with hp; subst hp
        rename_i hpow
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpow
        exact ⟨hpow.2.1, hpow.2.2, hpow.1⟩
      · split at h
        · injection h with hp; subst hp
          rename_i hchk
          have hm_lt : ((2 ^ (64 + Nat.log2 d.toNat) + d.toNat - 1) / d.toNat) < 2 ^ 64 := by
            unfold checkUdiv64Magic at hchk
            simp only [decide_eq_true_eq] at hchk
            exact hchk.2.1
          have hof : (UInt64.ofNat ((2 ^ (64 + Nat.log2 d.toNat) + d.toNat - 1) / d.toNat)).toNat =
              (2 ^ (64 + Nat.log2 d.toNat) + d.toNat - 1) / d.toNat := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm_lt]
          show checkUdiv64Magic d.toNat (UInt64.ofNat ((2 ^ (64 + Nat.log2 d.toNat) + d.toNat - 1) / d.toNat)).toNat (Nat.log2 d.toNat) = true
          rw [hof]; exact hchk
        · split at h
          · injection h with hp; subst hp
            rename_i hchk
            have hm_lt : ((2 ^ (64 + (Nat.log2 d.toNat + 1)) + d.toNat - 1) / d.toNat - 2 ^ 64) < 2 ^ 64 := by
              unfold checkUdiv64MagicAdd at hchk
              simp only [decide_eq_true_eq] at hchk
              exact hchk.2.1
            have hof : (UInt64.ofNat ((2 ^ (64 + (Nat.log2 d.toNat + 1)) + d.toNat - 1) / d.toNat - 2 ^ 64)).toNat =
                (2 ^ (64 + (Nat.log2 d.toNat + 1)) + d.toNat - 1) / d.toNat - 2 ^ 64 := by
              rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm_lt]
            show checkUdiv64MagicAdd d.toNat (UInt64.ofNat ((2 ^ (64 + (Nat.log2 d.toNat + 1)) + d.toNat - 1) / d.toNat - 2 ^ 64)).toNat (Nat.log2 d.toNat + 1) = true
            rw [hof]; exact hchk
          · cases h

theorem chooseUdiv32Magic_valid (d : UInt32) (plan : Udiv32Magic)
    (h : chooseUdiv32Magic d = some plan) :
    Udiv32MagicValid d plan := by
  unfold chooseUdiv32Magic at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · injection h with hp; subst hp
      rename_i h1
      simp only [beq_iff_eq] at h1
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simpa using h1
    · split at h
      · injection h with hp; subst hp
        rename_i hpow
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpow
        exact ⟨hpow.2.1, hpow.2.2, hpow.1⟩
      · split at h
        · injection h with hp; subst hp
          rename_i hchk
          have hm_lt : ((2 ^ 64 + d.toNat - 1) / d.toNat) < 2 ^ 64 := by
            unfold checkUdiv32Magic at hchk
            simp only [decide_eq_true_eq] at hchk
            exact hchk.2.2.1
          have hof : (UInt64.ofNat ((2 ^ 64 + d.toNat - 1) / d.toNat)).toNat =
              (2 ^ 64 + d.toNat - 1) / d.toNat := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm_lt]
          show checkUdiv32Magic d.toNat (UInt64.ofNat ((2 ^ 64 + d.toNat - 1) / d.toNat)).toNat = true
          rw [hof]; exact hchk
        · cases h

theorem udiv64MagicValid_d_ne_zero (d : UInt64) (plan : Udiv64Magic)
    (hv : Udiv64MagicValid d plan) : d ≠ 0 := by
  intro hd0; subst hd0
  cases plan with
  | one =>
    unfold Udiv64MagicValid at hv
    exact absurd hv (by decide)
  | pow2 k =>
    have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
    have : (0 : Nat) = 2 ^ k := hv.2.2
    omega
  | mulShift m sh =>
    unfold Udiv64MagicValid checkUdiv64Magic at hv
    simp only [decide_eq_true_eq] at hv
    exact Nat.lt_irrefl 0 hv.1
  | mulAddShift mLow sh =>
    unfold Udiv64MagicValid checkUdiv64MagicAdd at hv
    simp only [decide_eq_true_eq] at hv
    exact Nat.lt_irrefl 0 hv.1

theorem udiv32MagicValid_d_ne_zero (d : UInt32) (plan : Udiv32Magic)
    (hv : Udiv32MagicValid d plan) : d ≠ 0 := by
  intro hd0; subst hd0
  cases plan with
  | one =>
    unfold Udiv32MagicValid at hv
    exact absurd hv (by decide)
  | pow2 k =>
    have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
    have : (0 : Nat) = 2 ^ k := hv.2.2
    omega
  | umulh m =>
    unfold Udiv32MagicValid checkUdiv32Magic at hv
    simp only [decide_eq_true_eq] at hv
    exact Nat.lt_irrefl 0 hv.1

/-! ## 2. Kernel-Checked Unit Witnesses on Production Solana Divisors -/

theorem constDiv64_witness_10000 :
    chooseUdiv64Magic 10000 = some (.mulShift 0xd1b71758e219652c 13) := by decide

theorem constDiv64_witness_3 :
    chooseUdiv64Magic 3 = some (.mulShift 0xaaaaaaaaaaaaaaab 1) := by decide

theorem constDiv64_witness_5 :
    chooseUdiv64Magic 5 = some (.mulShift 0xcccccccccccccccd 2) := by decide

theorem constDiv64_witness_7 :
    chooseUdiv64Magic 7 = some (.mulAddShift 0x2492492492492493 3) := by decide

theorem constDiv64_witness_10 :
    chooseUdiv64Magic 10 = some (.mulShift 0xcccccccccccccccd 3) := by decide

theorem constDiv64_witness_100 :
    chooseUdiv64Magic 100 = some (.mulAddShift 0x47ae147ae147ae15 7) := by decide

theorem constDiv64_witness_lamports_per_sol :
    chooseUdiv64Magic 1000000000 = some (.mulAddShift 0x12e0be826d694b2f 30) := by decide

theorem constDiv32_witness_10000 :
    chooseUdiv32Magic 10000 = some (.umulh 0x00068db8bac710cc) := by decide

theorem constDiv32_witness_7 :
    chooseUdiv32Magic 7 = some (.umulh 0x2492492492492493) := by decide

/-! ## 3. Universal 32-Bit Immediate Shift `LNSym.stepi` Lemmas -/

section Bitfield32Stepi

private theorem bv_zero_ne_one1 : ¬ ((0#1 : BitVec 1) = 1#1) := by decide

private theorem allOnes_setWidth32_getLsbD (k i : Nat) (hi : i < 32) :
    (BitVec.setWidth 32 (BitVec.allOnes k)).getLsbD i = decide (i < k) := by
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]

private theorem getLsbD_rotateRight_32 (x : BitVec 32) (n i : Nat) (hi : i < 32) :
    (BitVec.rotateRight x n).getLsbD i = x.getLsbD ((i + n) % 32) := by
  rw [BitVec.getLsbD_rotateRight]
  have hmod : n % 32 < 32 := Nat.mod_lt n (by decide)
  by_cases h : i < 32 - n % 32
  · have heq : (i + n) % 32 = n % 32 + i := by omega
    simp [hi, h, heq]
  · have heq : (i + n) % 32 = i - (32 - n % 32) := by omega
    simp [hi, h, heq]

private theorem getLsbD_ror_32 (x : BitVec 32) (n i : Nat) (hi : i < 32) :
    (BitVec.ror x n).getLsbD i = x.getLsbD ((i + n) % 32) :=
  getLsbD_rotateRight_32 x n i hi

private theorem highest_set_bit_N0_lt32 (imms : BitVec 5) :
    highest_set_bit ((0#1 : BitVec 1) ++ ~~~(BitVec.setWidth 6 imms)) = 5 := by
  have h6 : BitVec.lsb ((0#1 : BitVec 1) ++ ~~~(BitVec.setWidth 6 imms)) 6 = 0#1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [BitVec.lsb, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_ofNat,
               show (0 : Nat) < 1 by decide, show ¬ ((6 : Nat) < 6) by decide,
               decide_true, decide_false, Bool.true_and, Nat.add_zero]
    rfl
  have h5 : BitVec.lsb ((0#1 : BitVec 1) ++ ~~~(BitVec.setWidth 6 imms)) 5 = 1#1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    have him5 : imms.getLsbD 5 = false := Trjitt.Tactics.bv_getLsbD_of_ge imms (by decide)
    simp only [BitVec.lsb, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_not,
               BitVec.getLsbD_setWidth, him5, show (0 : Nat) < 1 by decide, show (5 : Nat) < 6 by decide,
               decide_true, Bool.true_and, Bool.not_false, BitVec.getLsbD_ofNat, Nat.add_zero]
    rfl
  unfold highest_set_bit highest_set_bit.go
  simp only [h6, bv_zero_ne_one1, ↓reduceIte]
  unfold highest_set_bit.go
  simp only [h5, ↓reduceIte]
  decide

private theorem decode_bit_masks_N0_32 (imms immr : BitVec 5) :
    decode_bit_masks 0#1 (BitVec.setWidth 6 imms) (BitVec.setWidth 6 immr) false 32 =
      some (BitVec.rotateRight (BitVec.setWidth 32 (BitVec.allOnes (imms.toNat + 1))) immr.toNat,
            BitVec.setWidth 32 (BitVec.allOnes ((imms - immr).toNat + 1))) := by
  have hhsb := highest_set_bit_N0_lt32 imms
  have hlev : BitVec.setWidth 6 (BitVec.allOnes 5) = 31#6 := by decide
  have hs : (BitVec.setWidth 6 imms) &&& 31#6 = BitVec.setWidth 6 imms := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
    by_cases h5 : i < 5
    · have h31 : (31#6 : BitVec 6).getLsbD i = true := by
        simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
        rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.testBit_two_pow_sub_one]
        simp [h5]
      simp [h5, h31]
    · have him : imms.getLsbD i = false := Trjitt.Tactics.bv_getLsbD_of_ge imms (by omega)
      simp [him]
  have hr : (BitVec.setWidth 6 immr) &&& 31#6 = BitVec.setWidth 6 immr := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
    by_cases h5 : i < 5
    · have h31 : (31#6 : BitVec 6).getLsbD i = true := by
        simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
        rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.testBit_two_pow_sub_one]
        simp [h5]
      simp [h5, h31]
    · have him : immr.getLsbD i = false := Trjitt.Tactics.bv_getLsbD_of_ge immr (by omega)
      simp [him]
  have hs_nat : (BitVec.setWidth 6 imms).toNat = imms.toNat := by
    simp only [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans imms.isLt (by decide))
  have hr_nat : (BitVec.setWidth 6 immr).toNat = immr.toNat := by
    simp only [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans immr.isLt (by decide))
  have hinv : invalid_bit_masks 0#1 (BitVec.setWidth 6 imms) false 32 = false := by
    unfold invalid_bit_masks
    dsimp only
    rw [hhsb]
    have h1 : ¬ ((5 : Nat) = (0#1 ++ ~~~BitVec.setWidth 6 imms).width) := by simp [BitVec.width]
    have h2 : ¬ ((5 : Nat) < 1 ∧ 32 < (1 <<< 5)) := by decide
    have h3 : ¬ ((1 <<< 5) * (32 / (1 <<< 5)) ≠ 32) := by decide
    simp [h1, h2, h3]
  have hall : BitVec.setWidth 6 (BitVec.allOnes (highest_set_bit (0#1 ++ ~~~BitVec.setWidth 6 imms))) = 31#6 := by
    rw [hhsb]; decide
  have hd_nat : (BitVec.extractLsb' 0 (highest_set_bit (0#1 ++ ~~~BitVec.setWidth 6 imms))
      ((BitVec.setWidth 6 imms &&& 31#6) - (BitVec.setWidth 6 immr &&& 31#6))).toNat =
      (imms - immr).toNat := by
    rw [hhsb, hs, hr]
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
               BitVec.toNat_sub, hs_nat, hr_nat]
    have h1 : imms.toNat < 32 := imms.isLt
    have h2 : immr.toNat < 32 := immr.isLt
    omega
  unfold decode_bit_masks
  simp only [hinv, Bool.false_eq_true, ↓reduceDIte, Option.get!_some]
  refine congrArg some (Prod.ext ?_ ?_)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_replicate, BitVec.getLsbD_rotateRight,
               BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hall, hhsb, hs, hr, hs_nat, hr_nat,
               show (1 <<< 5 : Nat) = 32 by decide, show (32 / 32 : Nat) = 1 by decide,
               hi, decide_true, Bool.true_and, Nat.mod_eq_of_lt hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_replicate,
               BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hall, hhsb, hd_nat,
               show (1 <<< 5 : Nat) = 32 by decide, show (32 / 32 : Nat) = 1 by decide,
               hi, decide_true, Bool.true_and, Nat.mod_eq_of_lt hi]

private theorem lsb5_setWidth6_of_bv5 (x : BitVec 5) :
    BitVec.lsb (BitVec.setWidth 6 x) 5 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  have hx5 : x.getLsbD 5 = false := Trjitt.Tactics.bv_getLsbD_of_ge x (by decide)
  simp [BitVec.lsb, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hx5]

private theorem exec_ubfm_32_some (rd rn : BitVec 5) (immr imms : BitVec 5)
    (wmask tmask : BitVec 32) (s : ArmState)
    (hdm : decode_bit_masks 0#1 (BitVec.setWidth 6 imms) (BitVec.setWidth 6 immr) false
      (if (0#1 : BitVec 1) = 1#1 then 64 else 32) = some (wmask, tmask)) :
    DPI.exec_bitfield
      { sf := 0#1, opc := 0b10#2, N := 0#1, immr := BitVec.setWidth 6 immr,
        imms := BitVec.setWidth 6 imms, Rn := rn, Rd := rd } s =
      let dst : BitVec 32 := BitVec.zero 32
      let src := read_gpr_zr 32 rn s
      let bot := (dst &&& ~~~wmask) ||| ((BitVec.ror src (BitVec.setWidth 6 immr).toNat) &&& wmask)
      let res := (dst &&& ~~~tmask) ||| (bot &&& tmask)
      let s' := write_gpr_zr 32 rd res s
      write_pc (read_pc s' + 4#64) s' := by
  dsimp only [DPI.exec_bitfield]
  have hnotill : ¬ ((0#1 = 1#1 ∧ 0#1 ≠ 1#1) ∨
      (0#1 = 0#1 ∧ (0#1 ≠ 0#1 ∨ BitVec.lsb (BitVec.setWidth 6 immr) 5 ≠ 0#1 ∨
                    BitVec.lsb (BitVec.setWidth 6 imms) 5 ≠ 0#1))) := by
    rw [lsb5_setWidth6_of_bv5 immr, lsb5_setWidth6_of_bv5 imms]; decide
  rw [ite_eq_right (fun hc => absurd hc (by decide)),
      ite_eq_right (fun hc => absurd hc hnotill)]
  simp only [Bool.false_eq_true, ↓reduceIte, hdm]
  rfl

private theorem exec_sbfm_32_some (rd rn : BitVec 5) (immr imms : BitVec 5)
    (wmask tmask : BitVec 32) (s : ArmState)
    (hdm : decode_bit_masks 0#1 (BitVec.setWidth 6 imms) (BitVec.setWidth 6 immr) false
      (if (0#1 : BitVec 1) = 1#1 then 64 else 32) = some (wmask, tmask)) :
    DPI.exec_bitfield
      { sf := 0#1, opc := 0b00#2, N := 0#1, immr := BitVec.setWidth 6 immr,
        imms := BitVec.setWidth 6 imms, Rn := rn, Rd := rd } s =
      let dst : BitVec 32 := BitVec.zero 32
      let src := read_gpr_zr 32 rn s
      let bot := (dst &&& ~~~wmask) ||| ((BitVec.ror src (BitVec.setWidth 6 immr).toNat) &&& wmask)
      let top : BitVec 32 := BitVec.cast (by simp only [Nat.one_mul]) (BitVec.replicate 32 (BitVec.lsb src (BitVec.setWidth 6 imms).toNat))
      let res := (top &&& ~~~tmask) ||| (bot &&& tmask)
      let s' := write_gpr_zr 32 rd res s
      write_pc (read_pc s' + 4#64) s' := by
  dsimp only [DPI.exec_bitfield]
  have hnotill : ¬ ((0#1 = 1#1 ∧ 0#1 ≠ 1#1) ∨
      (0#1 = 0#1 ∧ (0#1 ≠ 0#1 ∨ BitVec.lsb (BitVec.setWidth 6 immr) 5 ≠ 0#1 ∨
                    BitVec.lsb (BitVec.setWidth 6 imms) 5 ≠ 0#1))) := by
    rw [lsb5_setWidth6_of_bv5 immr, lsb5_setWidth6_of_bv5 imms]; decide
  rw [ite_eq_right (fun hc => absurd hc (by decide)),
      ite_eq_right (fun hc => absurd hc hnotill)]
  simp only [↓reduceIte, hdm]
  rfl

private theorem read_gpr_zr_32 (rn : BitVec 5) (s : ArmState) (h : rn ≠ 31#5) :
    read_gpr_zr 32 rn s = BitVec.setWidth 32 (r (.GPR rn) s) :=
  read_gpr_zr_ds32 rn s h

private theorem write_gpr_zr_32 (rd : BitVec 5) (v : BitVec 32) (s : ArmState) (h : rd ≠ 31#5) :
    write_gpr_zr 32 rd v s = w (.GPR rd) (BitVec.setWidth 64 v) s :=
  write_gpr_zr_ds32 rd v s h

private theorem setWidth6_toNat_bv5 (x : BitVec 5) : (BitVec.setWidth 6 x).toNat = x.toNat := by
  simp only [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

/-- Unmodified `LNSym.stepi` execution of `LSR Wd, Wn, #sh` (`rd, rn ≠ 31#5`),
zero-extending the 32-bit shifted result to 64 bits. -/
theorem stepi_encodeLsrImm32 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (sh : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLsrImm32 rd rn sh)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (BitVec.setWidth 64 (BitVec.setWidth 32 (r (.GPR rn) s) >>> sh.toNat)) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeUbfm32 rd rn sh 31#5)]
  dsimp only [exec_inst]
  rw [exec_ubfm_32_some rd rn sh 31#5 _ _ s (decode_bit_masks_N0_32 31#5 sh)]
  dsimp only
  rw [read_gpr_zr_32 rn s h_rn, write_gpr_zr_32 rd _ s h_rd]
  simp only [write_pc, read_pc, r_pc_w_gpr, h_pc, setWidth6_toNat_bv5]
  congr 1; congr 1; congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hsh_lt : sh.toNat < 32 := sh.isLt
  have hsub : (31#5 - sh).toNat + 1 = 32 - sh.toNat := by
    have : (31#5 - sh).toNat = (32 - sh.toNat + 31) % 32 := by simp [BitVec.toNat_sub]
    omega
  have hall32 : BitVec.rotateRight (BitVec.setWidth 32 (BitVec.allOnes ((31#5 : BitVec 5).toNat + 1))) sh.toNat =
      BitVec.allOnes 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [getLsbD_rotateRight_32 _ _ j hj, BitVec.getLsbD_allOnes]
    have hmod : (j + sh.toNat) % 32 < 32 := Nat.mod_lt _ (by decide)
    rw [show (31#5 : BitVec 5).toNat + 1 = 32 from rfl, allOnes_setWidth32_getLsbD 32 _ hmod]
    simp [hj, hmod]
  rw [hall32, hsub]
  simp only [BitVec.zero_eq, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero,
             BitVec.getLsbD_allOnes, BitVec.getLsbD_ushiftRight,
             Bool.false_and, Bool.false_or, Bool.and_true, hi, decide_true,
             allOnes_setWidth32_getLsbD (32 - sh.toNat) i hi,
             getLsbD_ror_32 _ _ i hi]
  by_cases hlt : i < 32 - sh.toNat
  · have hsum : (i + sh.toNat) % 32 = sh.toNat + i := by omega
    simp [hlt, hsum]
  · have hge : 32 ≤ sh.toNat + i := by omega
    rw [Trjitt.Tactics.bv_getLsbD_of_ge _ hge]; simp [hlt]

/-- Unmodified `LNSym.stepi` execution of `LSL Wd, Wn, #sh` (`1 ≤ sh < 32`, `rd, rn ≠ 31#5`),
zero-extending the 32-bit shifted result to 64 bits. -/
theorem stepi_encodeLslImm32 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (sh : Nat) (hsh1 : 1 ≤ sh) (hsh2 : sh < 32)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLslImm32 rd rn sh)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (BitVec.setWidth 64 (BitVec.setWidth 32 (r (.GPR rn) s) <<< sh)) s) := by
  let immr : BitVec 5 := BitVec.ofNat 5 ((32 - sh) % 32)
  let imms : BitVec 5 := BitVec.ofNat 5 (31 - sh)
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeUbfm32 rd rn immr imms)]
  dsimp only [exec_inst]
  rw [exec_ubfm_32_some rd rn immr imms _ _ s (decode_bit_masks_N0_32 imms immr)]
  dsimp only
  rw [read_gpr_zr_32 rn s h_rn, write_gpr_zr_32 rd _ s h_rd]
  simp only [write_pc, read_pc, r_pc_w_gpr, h_pc, setWidth6_toNat_bv5]
  congr 1; congr 1; congr 1
  have himmr : immr.toNat = 32 - sh := by simp [immr]; omega
  have himms : imms.toNat = 31 - sh := by simp [imms]; omega
  have hdiff : (imms - immr).toNat + 1 = 32 := by
    have : (imms - immr).toNat = (32 - immr.toNat + imms.toNat) % 32 := by simp [BitVec.toNat_sub]
    omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [hdiff]
  simp only [BitVec.zero_eq, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero,
             BitVec.getLsbD_shiftLeft, Bool.false_and, Bool.false_or,
             hi, decide_true, Bool.true_and, allOnes_setWidth32_getLsbD 32 i hi, Bool.and_true,
             getLsbD_ror_32 _ _ i hi, getLsbD_rotateRight_32 _ _ i hi, himmr, himms]
  have hmod_lt : (i + (32 - sh)) % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [allOnes_setWidth32_getLsbD (imms.toNat + 1) _ hmod_lt, himms]
  by_cases hlt : i < sh
  · have hge : ¬ ((i + (32 - sh)) % 32 < 31 - sh + 1) := by
      have : (i + (32 - sh)) % 32 = i + (32 - sh) := Nat.mod_eq_of_lt (by omega)
      omega
    simp [hlt, hge]
  · have hmod : (i + (32 - sh)) % 32 = i - sh := by
      have : i + (32 - sh) = 32 + (i - sh) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hlt2 : i - sh < 31 - sh + 1 := by omega
    simp [hlt, hmod, hlt2]

/-- Unmodified `LNSym.stepi` execution of `ASR Wd, Wn, #sh` (`rd, rn ≠ 31#5`),
zero-extending the 32-bit arithmetically shifted result to 64 bits. -/
theorem stepi_encodeAsrImm32 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (sh : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAsrImm32 rd rn sh)) :
    stepi s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (BitVec.setWidth 64 (BitVec.sshiftRight (BitVec.setWidth 32 (r (.GPR rn) s)) sh.toNat)) s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch (decode_encodeSbfm32 rd rn sh 31#5)]
  dsimp only [exec_inst]
  rw [exec_sbfm_32_some rd rn sh 31#5 _ _ s (decode_bit_masks_N0_32 31#5 sh)]
  dsimp only
  rw [read_gpr_zr_32 rn s h_rn, write_gpr_zr_32 rd _ s h_rd]
  simp only [write_pc, read_pc, r_pc_w_gpr, h_pc, setWidth6_toNat_bv5]
  congr 1; congr 1; congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hsh_lt : sh.toNat < 32 := sh.isLt
  have hsub : (31#5 - sh).toNat + 1 = 32 - sh.toNat := by
    have : (31#5 - sh).toNat = (32 - sh.toNat + 31) % 32 := by simp [BitVec.toNat_sub]
    omega
  have hall32 : BitVec.rotateRight (BitVec.setWidth 32 (BitVec.allOnes ((31#5 : BitVec 5).toNat + 1))) sh.toNat =
      BitVec.allOnes 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [getLsbD_rotateRight_32 _ _ j hj, BitVec.getLsbD_allOnes]
    have hmod : (j + sh.toNat) % 32 < 32 := Nat.mod_lt _ (by decide)
    rw [show (31#5 : BitVec 5).toNat + 1 = 32 from rfl, allOnes_setWidth32_getLsbD 32 _ hmod]
    simp [hj, hmod]
  rw [hall32, hsub]
  simp only [BitVec.zero_eq, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             BitVec.getLsbD_cast, BitVec.getLsbD_replicate, BitVec.getLsbD_zero,
             BitVec.getLsbD_allOnes, BitVec.getLsbD_sshiftRight,
             Bool.false_and, Bool.false_or, Bool.and_true, hi, decide_true,
             show ¬ (32 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and,
             allOnes_setWidth32_getLsbD (32 - sh.toNat) i hi,
             getLsbD_ror_32 _ _ i hi]
  have hlsb31 : (BitVec.lsb (BitVec.setWidth 32 (r (.GPR rn) s)) 31).getLsbD (i % 1) =
      (BitVec.setWidth 32 (r (.GPR rn) s)).msb := by
    rw [BitVec.msb_eq_getLsbD_last]
    simp [BitVec.lsb, BitVec.getLsbD_extractLsb', Nat.mod_one]
  rw [show (31#5 : BitVec 5).toNat = 31 from rfl, hlsb31]
  by_cases hlt : i < 32 - sh.toNat
  · have hlt2 : sh.toNat + i < 32 := by omega
    have hmod : (i + sh.toNat) % 32 = sh.toNat + i := by omega
    simp [hlt, hlt2, hmod]
  · have hlt2 : ¬ (sh.toNat + i < 32) := by omega
    simp [hlt, hlt2]

end Bitfield32Stepi

/-! ## 4. ARMv8-A Constant-Division & Modulo Code Emitters -/

/-- Adaptive 1..4-word 64-bit constant materializer (`MOVZ` + non-zero `MOVK` chunks). -/
def emitImm64 (rd : BitVec 5) (imm : UInt64) : List (BitVec 32) :=
  let h0 : BitVec 16 := BitVec.ofNat 16 (imm.toNat % 65536)
  let h1 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 65536) % 65536)
  let h2 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536)
  let h3 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536)
  let w0 := [encodeMovz64 rd h0 0#2]
  let w1 := if h1 = 0#16 then [] else [encodeMovk64 rd h1 1#2]
  let w2 := if h2 = 0#16 then [] else [encodeMovk64 rd h2 2#2]
  let w3 := if h3 = 0#16 then [] else [encodeMovk64 rd h3 3#2]
  w0 ++ w1 ++ w2 ++ w3

/-- Emit verified constant 64-bit unsigned division `rd := rd / d` (zero `UDIV`, zero `CBZ`). -/
def emitConstUdiv64 (rd tmp1 tmp2 : BitVec 5) (plan : Udiv64Magic) : List (BitVec 32) :=
  match plan with
  | .one => []
  | .pow2 k => [encodeLsrImm64 rd rd (BitVec.ofNat 6 k)]
  | .mulShift m sh =>
    emitImm64 tmp1 m ++
    [encodeUmulh64 rd rd tmp1] ++
    (if sh == 0 then [] else [encodeLsrImm64 rd rd (BitVec.ofNat 6 sh)])
  | .mulAddShift mLow sh =>
    emitImm64 tmp1 mLow ++
    [encodeUmulh64 tmp2 rd tmp1,
     encodeSubReg64 rd rd tmp2,
     encodeAddReg64 rd tmp2 rd 1#2 1#6] ++
    (if sh ≤ 1 then [] else [encodeLsrImm64 rd rd (BitVec.ofNat 6 (sh - 1))])

/-- Emit verified constant 64-bit unsigned modulo `rd := rd % d` (zero `UDIV`, zero `CBZ`). -/
def emitConstUmod64 (rd tmp1 tmp2 tmp3 : BitVec 5) (d : UInt64) (plan : Udiv64Magic) : List (BitVec 32) :=
  match plan with
  | .one => [encodeMovz64 rd 0#16 0#2]
  | .pow2 k => [encodeAndLowBits64 rd rd k]
  | .mulShift m sh =>
    emitImm64 tmp1 m ++
    [encodeUmulh64 tmp2 rd tmp1] ++
    (if sh == 0 then [] else [encodeLsrImm64 tmp2 tmp2 (BitVec.ofNat 6 sh)]) ++
    emitImm64 tmp1 d ++
    [encodeMsub64 rd tmp2 tmp1 rd]
  | .mulAddShift mLow sh =>
    emitImm64 tmp1 mLow ++
    [encodeUmulh64 tmp2 rd tmp1,
     encodeSubReg64 tmp3 rd tmp2,
     encodeAddReg64 tmp2 tmp2 tmp3 1#2 1#6] ++
    (if sh ≤ 1 then [] else [encodeLsrImm64 tmp2 tmp2 (BitVec.ofNat 6 (sh - 1))]) ++
    emitImm64 tmp1 d ++
    [encodeMsub64 rd tmp2 tmp1 rd]

/-- Emit verified constant 32-bit unsigned division `rd := zext32(rd.toUInt32 / d)` (zero `UDIV`, zero `CBZ`). -/
def emitConstUdiv32 (rd tmp1 tmp2 : BitVec 5) (plan : Udiv32Magic) : List (BitVec 32) :=
  match plan with
  | .one => [encodeMovReg32 rd rd]
  | .pow2 k => [encodeLsrImm32 rd rd (BitVec.ofNat 5 k)]
  | .umulh m =>
    [encodeMovReg32 tmp2 rd] ++
    emitImm64 tmp1 m ++
    [encodeUmulh64 rd tmp2 tmp1]

/-- Emit verified constant 32-bit unsigned modulo `rd := zext32(rd.toUInt32 % d)` (zero `UDIV`, zero `CBZ`). -/
def emitConstUmod32 (rd tmp1 tmp2 tmp3 : BitVec 5) (d : UInt32) (plan : Udiv32Magic) : List (BitVec 32) :=
  match plan with
  | .one => [encodeMovz64 rd 0#16 0#2]
  | .pow2 k => [encodeAndLowBits64 rd rd k]
  | .umulh m =>
    [encodeMovReg32 tmp2 rd] ++
    emitImm64 tmp1 m ++
    [encodeUmulh64 tmp3 tmp2 tmp1] ++
    emitImm64 tmp1 d.toUInt64 ++
    [encodeMsub32 rd tmp3 tmp1 rd]

/-! ## 5. Universal (`∀`) `LNSym` `run_arm64` Soundness Proofs -/

section Soundness

private theorem w_mem_eq (fld : StateField) (v : state_value fld) (s : ArmState) :
    (w fld v s).mem = s.mem := by
  cases fld <;> simp [w, write_base_gpr, write_base_sfp, write_base_pc, write_base_flag, write_base_error]

private theorem bv_addr_add_mul4 (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 (4 * a) + BitVec.ofNat 64 (4 * b) =
    base + BitVec.ofNat 64 (4 * (a + b)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mul_add, ← Nat.add_mod]

private theorem step1_arm64_pc_gpr {s : ArmState} {base val : BitVec 64} {rd : BitVec 5}
    (h_err : r .ERR s = .None)
    (hstep : stepi_arm64 s = w .PC (base + 4#64) (w (.GPR rd) val s)) :
    let s' := run_arm64 1 s
    r .ERR s' = .None ∧
    r .PC s' = base + 4#64 ∧
    r (.GPR rd) s' = val ∧
    (∀ r', r' ≠ rd → r (.GPR r') s' = r (.GPR r') s) ∧
    s'.program = s.program ∧
    s'.mem = s.mem := by
  have heq : run_arm64 1 s = w .PC (base + 4#64) (w (.GPR rd) val s) := by
    simpa [run_arm64] using hstep
  dsimp only
  rw [heq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r_of_w_different (by decide), r_of_w_different (fun hc => StateField.noConfusion hc), h_err]
  · rw [r_of_w_same]
  · rw [r_of_w_different (fun hc => StateField.noConfusion hc), r_of_w_same]
  · intro r' hne
    rw [r_of_w_different (fun hc => StateField.noConfusion hc),
        r_of_w_different (fun hc => hne (StateField.GPR.inj hc))]
  · simp [w_program]
  · rw [w_mem_eq, w_mem_eq]

private theorem step1_arm64_gpr_pc {s : ArmState} {base val : BitVec 64} {rd : BitVec 5}
    (h_err : r .ERR s = .None)
    (hstep : stepi_arm64 s = w (.GPR rd) val (w .PC (base + 4#64) s)) :
    let s' := run_arm64 1 s
    r .ERR s' = .None ∧
    r .PC s' = base + 4#64 ∧
    r (.GPR rd) s' = val ∧
    (∀ r', r' ≠ rd → r (.GPR r') s' = r (.GPR r') s) ∧
    s'.program = s.program ∧
    s'.mem = s.mem := by
  have heq : run_arm64 1 s = w (.GPR rd) val (w .PC (base + 4#64) s) := by
    simpa [run_arm64] using hstep
  dsimp only
  rw [heq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r_of_w_different (fun hc => StateField.noConfusion hc), r_of_w_different (by decide), h_err]
  · rw [r_of_w_different (fun hc => StateField.noConfusion hc), r_of_w_same]
  · rw [r_of_w_same]
  · intro r' hne
    rw [r_of_w_different (fun hc => hne (StateField.GPR.inj hc)),
        r_of_w_different (fun hc => StateField.noConfusion hc)]
  · simp [w_program]
  · rw [w_mem_eq, w_mem_eq]

private theorem stepi_arm64_encodeMovz64 (s : ArmState) (addr : BitVec 64)
    (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeMovz64 rd imm16 hw)) :
    stepi_arm64 s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (BitVec.partInstall (hw ++ 0b0000#4).toNat 16 imm16 0#64) s) := by
  rw [stepi_arm64_eq_lnsym s addr _ _ h_err h_pc h_fetch (decode_encodeMovz64 rd imm16 hw) trivial]
  simpa [BitVec.zero_eq] using stepi_encodeMovz64 s addr rd imm16 hw h_rd h_err h_pc h_fetch

private theorem stepi_arm64_encodeMovk64 (s : ArmState) (addr : BitVec 64)
    (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeMovk64 rd imm16 hw)) :
    stepi_arm64 s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (BitVec.partInstall (hw ++ 0b0000#4).toNat 16 imm16 (r (.GPR rd) s)) s) := by
  rw [stepi_arm64_eq_lnsym s addr _ _ h_err h_pc h_fetch (decode_encodeMovk64 rd imm16 hw) trivial]
  exact stepi_encodeMovk64 s addr rd imm16 hw h_rd h_err h_pc h_fetch

private theorem stepi_arm64_encodeLsrImm64 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (sh : BitVec 6)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLsrImm64 rd rn sh)) :
    stepi_arm64 s =
      w .PC (addr + 4#64) (w (.GPR rd) (r (.GPR rn) s >>> sh.toNat) s) := by
  rw [stepi_arm64_eq_lnsym s addr _ _ h_err h_pc h_fetch (decode_encodeUbfm64 rd rn sh 63#6) trivial]
  exact stepi_encodeLsrImm64 s addr rd rn sh h_rd h_rn h_err h_pc h_fetch

private theorem stepi_arm64_encodeLsrImm32 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (sh : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLsrImm32 rd rn sh)) :
    stepi_arm64 s =
      w .PC (addr + 4#64)
        (w (.GPR rd) (BitVec.setWidth 64 (BitVec.setWidth 32 (r (.GPR rn) s) >>> sh.toNat)) s) := by
  rw [stepi_arm64_eq_lnsym s addr _ _ h_err h_pc h_fetch (decode_encodeUbfm32 rd rn sh 31#5) trivial]
  exact stepi_encodeLsrImm32 s addr rd rn sh h_rd h_rn h_err h_pc h_fetch

private theorem stepi_arm64_encodeAndLowBits64 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 63)
    (h_rn : rn ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAndLowBits64 rd rn k)) :
    stepi_arm64 s =
      w (.GPR rd) (r (.GPR rn) s &&& BitVec.ofNat 64 (2 ^ k - 1)) (w .PC (addr + 4#64) s) := by
  rw [stepi_arm64_eq_lnsym s addr _ _ h_err h_pc h_fetch
      (decode_encodeAndImm64 rd rn 0#6 (BitVec.ofNat 6 (k - 1))) trivial]
  exact stepi_encodeAndLowBits64 s addr rd rn k hk1 hk2 h_rn h_err h_pc h_fetch

private theorem stepi_arm64_encodeSubReg64 (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSubReg64 rd rn rm)) :
    stepi_arm64 s =
      w (.GPR rd) (r (.GPR rn) s - r (.GPR rm) s) (w .PC (addr + 4#64) s) := by
  rw [stepi_arm64_eq_lnsym s addr _ _ h_err h_pc h_fetch (decode_encodeSubReg64 rd rn rm 0#2 0#6) trivial]
  exact stepi_encodeSubReg64 s addr rd rn rm h_rd h_rn h_rm h_err h_pc h_fetch

private theorem stepi_arm64_encodeAddReg64Lsr (s : ArmState) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (imm6 : BitVec 6)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeAddReg64 rd rn rm 1#2 imm6)) :
    stepi_arm64 s =
      w (.GPR rd) (r (.GPR rn) s + (r (.GPR rm) s >>> imm6.toNat)) (w .PC (addr + 4#64) s) := by
  rw [stepi_arm64_eq_lnsym s addr _ _ h_err h_pc h_fetch (decode_encodeAddReg64 rd rn rm 1#2 imm6) trivial]
  exact stepi_encodeAddReg64Lsr s addr rd rn rm imm6 h_rd h_rn h_rm h_err h_pc h_fetch

private theorem stepi_arm64_encodeMovReg32 (s : ArmState) (addr : BitVec 64)
    (rd rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeMovReg32 rd rm)) :
    stepi_arm64 s =
      w (.GPR rd) (BitVec.setWidth 64 (BitVec.setWidth 32 (r (.GPR rm) s))) (w .PC (addr + 4#64) s) := by
  rw [stepi_arm64_eq_lnsym s addr _ _ h_err h_pc h_fetch (decode_encodeOrrReg32 rd 31#5 rm 0#2 0#6) trivial]
  exact stepi_encodeMovReg32 s addr rd rm h_rd h_rm h_err h_pc h_fetch

private theorem stepi_arm64_encodeMsub32_local (s : ArmState) (addr : BitVec 64)
    (rd rn rm ra : BitVec 5)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) (h_ra : ra ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeMsub32 rd rn rm ra)) :
    stepi_arm64 s =
      w .PC (addr + 4#64)
        (w (.GPR rd)
          (BitVec.setWidth 64
            (BitVec.setWidth 32 (r (.GPR ra) s) -
              BitVec.setWidth 32 (r (.GPR rn) s) * BitVec.setWidth 32 (r (.GPR rm) s))) s) := by
  rw [stepi_arm64_eq_of_fetch_decode s addr _ _ h_err h_pc h_fetch (decode_encodeMsub32 rd rn rm ra)]
  dsimp only [exec_inst_arm64]
  simp only [_root_.and_self, ↓reduceIte,
             read_gpr_zr_ds32 rn s h_rn, read_gpr_zr_ds32 rm s h_rm, read_gpr_zr_ds32 ra s h_ra,
             write_gpr_zr_ds32 rd _ s h_rd, write_pc, read_pc, r_pc_w_gpr, h_pc]

/-! ### 5.1 Immediate Materialization Soundness Over `run_arm64` -/

private theorem allOnes_16_getLsbD (k : Nat) :
    (BitVec.allOnes 16).getLsbD k = decide (k < 16) := by
  change (BitVec.ofNat 16 (2 ^ 16 - 1)).getLsbD k = decide (k < 16)
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp

private theorem partInstall_zero_eq_self (pos : Nat) (x : BitVec 64)
    (hclear : ∀ i, i < 16 → x.getLsbD (pos + i) = false) :
    BitVec.partInstall pos 16 0#16 x = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.partInstall, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
             Bool.and_false, Bool.or_false, hj, decide_true, Bool.true_and]
  by_cases h1 : j < pos
  · simp [h1]
  · by_cases h2 : j - pos < 16
    · have hjpos : pos + (j - pos) = j := by omega
      have hclr := hclear (j - pos) h2
      rw [hjpos] at hclr; simp [h1, h2, hclr]
    · have hmask : (BitVec.allOnes 16).getLsbD (j - pos) = false := by
        rw [allOnes_16_getLsbD]; simp [h2]
      rw [hmask]; simp [h1]

private theorem partInstall_upper_clear (pos hi : Nat) (val : BitVec 16) (acc : BitVec 64)
    (hdisj : pos + 16 ≤ hi)
    (hacc : ∀ i, i < 16 → acc.getLsbD (hi + i) = false) :
    ∀ i, i < 16 → (BitVec.partInstall pos 16 val acc).getLsbD (hi + i) = false := by
  intro i hi_lt
  simp only [BitVec.partInstall, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have hge1 : ¬ (hi + i < pos) := by omega
  have hge2 : 16 ≤ hi + i - pos := by omega
  have hval : val.getLsbD (hi + i - pos) = false := Trjitt.Tactics.bv_getLsbD_of_ge val hge2
  simp [hge1, hval, hacc i hi_lt]

private theorem partInstall_4chunks_eq (imm : UInt64) :
    let h0 : BitVec 16 := BitVec.ofNat 16 (imm.toNat % 65536)
    let h1 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 65536) % 65536)
    let h2 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536)
    let h3 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536)
    BitVec.partInstall 48 16 h3
      (BitVec.partInstall 32 16 h2
        (BitVec.partInstall 16 16 h1
          (BitVec.partInstall 0 16 h0 0#64))) =
    BitVec.ofNat 64 imm.toNat := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hchunk : ∀ (k : Nat) (_ : k < 4) (off : Nat), off < 16 →
      (BitVec.ofNat 16 ((imm.toNat / 2 ^ (16 * k)) % 65536)).getLsbD off =
      (BitVec.ofNat 64 imm.toNat).getLsbD (16 * k + off) := by
    intro k hk off hoff
    simp only [BitVec.getLsbD_ofNat, hoff, decide_true, Bool.true_and, show 16 * k + off < 64 by omega]
    rw [show (65536 : Nat) = 2 ^ 16 from rfl, Nat.testBit_mod_two_pow]
    simp only [hoff, decide_true, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]
  have hpi : ∀ (pos : Nat) (val : BitVec 16) (acc : BitVec 64),
      (BitVec.partInstall pos 16 val acc).getLsbD j =
        if pos ≤ j ∧ j < pos + 16 then val.getLsbD (j - pos) else acc.getLsbD j := by
    intro pos val acc
    simp only [BitVec.partInstall, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
               BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
    by_cases hlo : j < pos
    · have hnot : ¬ (pos ≤ j ∧ j < pos + 16) := by omega
      simp [hlo, hnot]
    · by_cases hhi : j - pos < 16
      · have hin : pos ≤ j ∧ j < pos + 16 := by omega
        have hlt64 : j - pos < 64 := by omega
        have hall : (BitVec.allOnes 16).getLsbD (j - pos) = true := by
          rw [allOnes_16_getLsbD]; simp [hhi]
        simp only [hlo, hlt64, decide_true, decide_false, Bool.not_false, Bool.true_and, hall,
                   Bool.not_true, Bool.and_false, Bool.false_or, hin, _root_.and_self, ↓reduceIte]
      · have hnot : ¬ (pos ≤ j ∧ j < pos + 16) := by omega
        have hall : (BitVec.allOnes 16).getLsbD (j - pos) = false := by
          rw [allOnes_16_getLsbD]; simp [hhi]
        have hval : val.getLsbD (j - pos) = false := Trjitt.Tactics.bv_getLsbD_of_ge val (by omega)
        simp only [hlo, hall, hval, Bool.not_false, Bool.and_false, Bool.or_false,
                   Bool.and_true, hnot, ↓reduceIte]
  rw [hpi 48, hpi 32, hpi 16, hpi 0]
  by_cases c3 : 48 ≤ j ∧ j < 64
  · simp only [c3, _root_.and_self, ↓reduceIte]
    have h3 := hchunk 3 (by decide) (j - 48) (by omega)
    rw [show 16 * 3 + (j - 48) = j by omega] at h3; simpa using h3
  · by_cases c2 : 32 ≤ j ∧ j < 48
    · simp only [c3, c2, _root_.and_self, ↓reduceIte]
      have h2 := hchunk 2 (by decide) (j - 32) (by omega)
      rw [show 16 * 2 + (j - 32) = j by omega] at h2; simpa using h2
    · by_cases c1 : 16 ≤ j ∧ j < 32
      · simp only [c3, c2, c1, _root_.and_self, ↓reduceIte]
        have h1 := hchunk 1 (by decide) (j - 16) (by omega)
        rw [show 16 * 1 + (j - 16) = j by omega] at h1; simpa using h1
      · have c0 : 0 ≤ j ∧ j < 16 := by omega
        simp only [c3, c2, c1, c0, _root_.and_self, ↓reduceIte]
        simpa using hchunk 0 (by decide) j (by omega)

private theorem movk_opt_arm64 (rd : BitVec 5) (h : BitVec 16) (hw : BitVec 2)
    (s : ArmState) (base : BitVec 64)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = base)
    (hclear : ∀ i, i < 16 → (r (.GPR rd) s).getLsbD ((hw ++ 0b0000#4).toNat + i) = false)
    (h_prog : ProgramLoadedAt s base (if h = 0#16 then [] else [encodeMovk64 rd h hw])) :
    let w := if h = 0#16 then [] else [encodeMovk64 rd h hw]
    let s' := run_arm64 w.length s
    r .ERR s' = .None ∧
    r .PC s' = base + BitVec.ofNat 64 (4 * w.length) ∧
    r (.GPR rd) s' = BitVec.partInstall (hw ++ 0b0000#4).toNat 16 h (r (.GPR rd) s) ∧
    (∀ r' : BitVec 5, r' ≠ rd → r (.GPR r') s' = r (.GPR r') s) ∧
    s'.program = s.program ∧
    s'.mem = s.mem := by
  by_cases hz : h = 0#16
  · subst hz; dsimp only
    simp only [↓reduceIte, List.length_nil, Nat.mul_zero, run_arm64_zero, BitVec.add_zero]
    exact ⟨h_err, h_pc, (partInstall_zero_eq_self _ _ hclear).symm, fun _ _ => trivial, trivial, trivial⟩
  · dsimp only; simp only [hz, ↓reduceIte] at h_prog ⊢
    exact step1_arm64_pc_gpr h_err (stepi_arm64_encodeMovk64 s base rd h hw h_rd h_err h_pc h_prog.fetch_zero)

theorem emitImm64_arm64_sound (rd : BitVec 5) (imm : UInt64) (s : ArmState) (base : BitVec 64)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = base)
    (h_prog : ProgramLoadedAt s base (emitImm64 rd imm)) :
    let words := emitImm64 rd imm
    let s' := run_arm64 words.length s
    r .ERR s' = .None ∧
    r .PC s' = base + BitVec.ofNat 64 (4 * words.length) ∧
    r (.GPR rd) s' = BitVec.ofNat 64 imm.toNat ∧
    (∀ r' : BitVec 5, r' ≠ rd → r (.GPR r') s' = r (.GPR r') s) ∧
    s'.program = s.program ∧
    s'.mem = s.mem := by
  unfold emitImm64 at h_prog ⊢; dsimp only at h_prog ⊢
  let h0 : BitVec 16 := BitVec.ofNat 16 (imm.toNat % 65536)
  let h1 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 65536) % 65536)
  let h2 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536)
  let h3 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536)
  let w0 : List (BitVec 32) := [encodeMovz64 rd h0 0#2]
  let w1 : List (BitVec 32) := if h1 = 0#16 then [] else [encodeMovk64 rd h1 1#2]
  let w2 : List (BitVec 32) := if h2 = 0#16 then [] else [encodeMovk64 rd h2 2#2]
  let w3 : List (BitVec 32) := if h3 = 0#16 then [] else [encodeMovk64 rd h3 3#2]
  have hp0 := h_prog.append_left.append_left.append_left
  have hp1 := h_prog.append_left.append_left.append_right
  have hp2 := h_prog.append_left.append_right
  have hp3 := h_prog.append_right
  have hm0 := step1_arm64_pc_gpr h_err (stepi_arm64_encodeMovz64 s base rd h0 0#2 h_rd h_err h_pc hp0.fetch_zero)
  let s1 := run_arm64 1 s
  have hclr1 : ∀ i, i < 16 → (r (.GPR rd) s1).getLsbD ((1#2 ++ 0b0000#4).toNat + i) = false := by
    rw [hm0.2.2.1]; exact partInstall_upper_clear 0 16 h0 0#64 (by decide) (fun _ _ => by simp)
  have hm1 := movk_opt_arm64 rd h1 1#2 s1 (base + BitVec.ofNat 64 (4 * w0.length))
    h_rd hm0.1 hm0.2.1 hclr1 (hp1.of_program_eq hm0.2.2.2.2.1)
  let s2 := run_arm64 w1.length s1
  have hs2_pc : r .PC s2 = base + BitVec.ofNat 64 (4 * (w0 ++ w1).length) := by
    rw [hm1.2.1, bv_addr_add_mul4, List.length_append]
  have hs2_rd : r (.GPR rd) s2 = BitVec.partInstall 16 16 h1 (BitVec.partInstall 0 16 h0 0#64) := by
    have := hm1.2.2.1; rw [hm0.2.2.1] at this; exact this
  have hs2_prog : s2.program = s.program := hm1.2.2.2.2.1.trans hm0.2.2.2.2.1
  have hclr2 : ∀ i, i < 16 → (r (.GPR rd) s2).getLsbD ((2#2 ++ 0b0000#4).toNat + i) = false := by
    rw [hs2_rd]
    exact partInstall_upper_clear 16 32 h1 _ (by decide)
      (partInstall_upper_clear 0 32 h0 0#64 (by decide) (fun _ _ => by simp))
  have hm2 := movk_opt_arm64 rd h2 2#2 s2 (base + BitVec.ofNat 64 (4 * (w0 ++ w1).length))
    h_rd hm1.1 hs2_pc hclr2 (hp2.of_program_eq hs2_prog)
  let s3 := run_arm64 w2.length s2
  have hs3_pc : r .PC s3 = base + BitVec.ofNat 64 (4 * (w0 ++ w1 ++ w2).length) := by
    rw [hm2.2.1, bv_addr_add_mul4]; simp only [List.length_append]; rfl
  have hs3_rd : r (.GPR rd) s3 =
      BitVec.partInstall 32 16 h2 (BitVec.partInstall 16 16 h1 (BitVec.partInstall 0 16 h0 0#64)) := by
    have := hm2.2.2.1; rw [hs2_rd] at this; exact this
  have hs3_prog : s3.program = s.program := hm2.2.2.2.2.1.trans hs2_prog
  have hclr3 : ∀ i, i < 16 → (r (.GPR rd) s3).getLsbD ((3#2 ++ 0b0000#4).toNat + i) = false := by
    rw [hs3_rd]
    exact partInstall_upper_clear 32 48 h2 _ (by decide)
      (partInstall_upper_clear 16 48 h1 _ (by decide)
        (partInstall_upper_clear 0 48 h0 0#64 (by decide) (fun _ _ => by simp)))
  have hm3 := movk_opt_arm64 rd h3 3#2 s3 (base + BitVec.ofNat 64 (4 * (w0 ++ w1 ++ w2).length))
    h_rd hm2.1 hs3_pc hclr3 (hp3.of_program_eq hs3_prog)
  have hrun_eq : run_arm64 (w0 ++ w1 ++ w2 ++ w3).length s = run_arm64 w3.length s3 := by
    simp only [List.length_append, run_arm64_plus, w0, List.length_singleton]; rfl
  rw [hrun_eq]
  refine ⟨hm3.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm3.2.1, bv_addr_add_mul4]; simp only [List.length_append]; rfl
  · have hfinal := hm3.2.2.1; rw [hs3_rd] at hfinal; exact hfinal.trans (partInstall_4chunks_eq imm)
  · intro r' hne
    rw [hm3.2.2.2.1 r' hne, hm2.2.2.2.1 r' hne, hm1.2.2.2.1 r' hne, hm0.2.2.2.1 r' hne]
  · exact hm3.2.2.2.2.1.trans hs3_prog
  · exact hm3.2.2.2.2.2.trans (hm2.2.2.2.2.2.trans (hm1.2.2.2.2.2.trans hm0.2.2.2.2.2))

private theorem opt_lsr64_arm64 (rd : BitVec 5) (sh : Nat) (hsh : sh < 64)
    (s : ArmState) (base : BitVec 64)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = base)
    (h_prog : ProgramLoadedAt s base (if sh == 0 then [] else [encodeLsrImm64 rd rd (BitVec.ofNat 6 sh)])) :
    let w := if sh == 0 then [] else [encodeLsrImm64 rd rd (BitVec.ofNat 6 sh)]
    let s' := run_arm64 w.length s
    r .ERR s' = .None ∧
    r .PC s' = base + BitVec.ofNat 64 (4 * w.length) ∧
    r (.GPR rd) s' = r (.GPR rd) s >>> sh ∧
    (∀ r', r' ≠ rd → r (.GPR r') s' = r (.GPR r') s) ∧
    s'.program = s.program ∧
    s'.mem = s.mem := by
  by_cases hz : sh = 0
  · subst hz; dsimp only
    simp only [beq_self_eq_true, ↓reduceIte, List.length_nil, Nat.mul_zero, run_arm64_zero,
               BitVec.add_zero, BitVec.ushiftRight_zero]
    exact ⟨h_err, h_pc, trivial, fun _ _ => trivial, trivial, trivial⟩
  · have hbeq : (sh == 0) = false := beq_false_of_ne hz
    dsimp only; simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h_prog ⊢
    have hstep := step1_arm64_pc_gpr h_err
      (stepi_arm64_encodeLsrImm64 s base rd rd (BitVec.ofNat 6 sh) h_rd h_rd h_err h_pc h_prog.fetch_zero)
    have hshNat : (BitVec.ofNat 6 sh).toNat = sh := by simp; omega
    simpa [hshNat] using hstep

private theorem opt_lsr64_sub1_arm64 (rd : BitVec 5) (sh : Nat) (hsh1 : 1 ≤ sh) (hsh2 : sh ≤ 64)
    (s : ArmState) (base : BitVec 64)
    (h_rd : rd ≠ 31#5) (h_err : r .ERR s = .None) (h_pc : r .PC s = base)
    (h_prog : ProgramLoadedAt s base (if sh ≤ 1 then [] else [encodeLsrImm64 rd rd (BitVec.ofNat 6 (sh - 1))])) :
    let w := if sh ≤ 1 then [] else [encodeLsrImm64 rd rd (BitVec.ofNat 6 (sh - 1))]
    let s' := run_arm64 w.length s
    r .ERR s' = .None ∧
    r .PC s' = base + BitVec.ofNat 64 (4 * w.length) ∧
    r (.GPR rd) s' = r (.GPR rd) s >>> (sh - 1) ∧
    (∀ r', r' ≠ rd → r (.GPR r') s' = r (.GPR r') s) ∧
    s'.program = s.program ∧
    s'.mem = s.mem := by
  by_cases hle : sh ≤ 1
  · have h1 : sh = 1 := by omega
    subst h1; dsimp only
    simp only [Nat.le_refl, ↓reduceIte, List.length_nil, Nat.mul_zero, run_arm64_zero,
               BitVec.add_zero, Nat.sub_self, BitVec.ushiftRight_zero]
    exact ⟨h_err, h_pc, trivial, fun _ _ => trivial, trivial, trivial⟩
  · dsimp only; simp only [hle, ↓reduceIte] at h_prog ⊢
    have hstep := step1_arm64_pc_gpr h_err
      (stepi_arm64_encodeLsrImm64 s base rd rd (BitVec.ofNat 6 (sh - 1)) h_rd h_rd h_err h_pc h_prog.fetch_zero)
    have hshNat : (BitVec.ofNat 6 (sh - 1)).toNat = sh - 1 := by simp; omega
    simpa [hshNat] using hstep

private theorem bv64_ofNat_div_eq_ushr (v : Nat) (sh : Nat) (hv : v < 2 ^ 64) :
    BitVec.ofNat 64 v >>> sh = BitVec.ofNat 64 (v / 2 ^ sh) := by
  apply BitVec.eq_of_toNat_eq
  have hdiv_lt : v / 2 ^ sh < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self v _) hv
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
             Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hdiv_lt]

private theorem uint64_div_toNat (a d : UInt64) :
    (a / d).toNat = a.toNat / d.toNat := by
  change (a.toBitVec / d.toBitVec).toNat = a.toNat / d.toNat
  simp [BitVec.toNat_udiv]

private theorem uint64_mod_toNat (a d : UInt64) :
    (a % d).toNat = a.toNat % d.toNat := by
  change (a.toBitVec % d.toBitVec).toNat = a.toNat % d.toNat
  simp [BitVec.toNat_umod]

private theorem uint32_div_toNat (a d : UInt32) :
    (a / d).toNat = a.toNat / d.toNat := by
  change (a.toBitVec / d.toBitVec).toNat = a.toNat / d.toNat
  simp [BitVec.toNat_udiv]

private theorem uint32_mod_toNat (a d : UInt32) :
    (a % d).toNat = a.toNat % d.toNat := by
  change (a.toBitVec % d.toBitVec).toNat = a.toNat % d.toNat
  simp [BitVec.toNat_umod]

private theorem bv64_msub_div_eq_mod (a d : UInt64) :
    BitVec.ofNat 64 a.toNat - BitVec.ofNat 64 (a / d).toNat * BitVec.ofNat 64 d.toNat =
      BitVec.ofNat 64 (a % d).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [uint64_div_toNat, uint64_mod_toNat]
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hd : d.toNat < 2 ^ 64 := d.toBitVec.isLt
  have hqd : a.toNat / d.toNat * d.toNat + a.toNat % d.toNat = a.toNat := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod a.toNat d.toNat
  have hprod_lt : a.toNat / d.toNat * d.toNat < 2 ^ 64 := by omega
  have hdiv_lt : a.toNat / d.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  have hmod_lt : a.toNat % d.toNat < 2 ^ 64 := by omega
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat,
             Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hdiv_lt,
             Nat.mod_eq_of_lt hprod_lt, Nat.mod_eq_of_lt hmod_lt]
  omega

private theorem bv32_msub_div_eq_mod (a : UInt64) (d : UInt32) :
    BitVec.setWidth 64
      (BitVec.setWidth 32 (BitVec.ofNat 64 a.toNat) -
        BitVec.setWidth 32 (BitVec.ofNat 64 (a.toUInt32 / d).toNat) *
        BitVec.setWidth 32 (BitVec.ofNat 64 d.toUInt64.toNat)) =
      BitVec.ofNat 64 (a.toUInt32 % d).toUInt64.toNat := by
  apply BitVec.eq_of_toNat_eq
  have ha32 : a.toUInt32.toNat = a.toNat % 2 ^ 32 := rfl
  have ha_lt : a.toUInt32.toNat < 2 ^ 32 := a.toUInt32.toBitVec.isLt
  have hd_lt : d.toNat < 2 ^ 32 := d.toBitVec.isLt
  have hd64 : d.toUInt64.toNat = d.toNat := rfl
  have hq_nat : (a.toUInt32 / d).toNat = a.toUInt32.toNat / d.toNat := uint32_div_toNat _ _
  have hm_nat : (a.toUInt32 % d).toUInt64.toNat = a.toUInt32.toNat % d.toNat := by
    change (a.toUInt32 % d).toNat = _; exact uint32_mod_toNat _ _
  have hqd : a.toUInt32.toNat / d.toNat * d.toNat + a.toUInt32.toNat % d.toNat = a.toUInt32.toNat := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hprod_lt : a.toUInt32.toNat / d.toNat * d.toNat < 2 ^ 32 := by omega
  have hq_lt : a.toUInt32.toNat / d.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha_lt
  have ha64 : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat,
             hd64, hq_nat, hm_nat, Nat.mod_eq_of_lt ha64,
             Nat.mod_eq_of_lt (Nat.lt_trans hq_lt (by decide : 2 ^ 32 < 2 ^ 64)),
             Nat.mod_eq_of_lt (Nat.lt_trans hd_lt (by decide : 2 ^ 32 < 2 ^ 64)),
             Nat.mod_eq_of_lt hq_lt, Nat.mod_eq_of_lt hd_lt, Nat.mod_eq_of_lt hprod_lt, ← ha32]
  omega

/-! ### 5.2 Universal 64-Bit Constant Division Soundness (`emitConstUdiv64_arm64_sound`) -/

/-- **Universal (`∀ a d plan`) ARMv8-A `run_arm64` Soundness of `emitConstUdiv64`:**
Executing `emitConstUdiv64 rd tmp1 tmp2 plan` computes exact `a / d` into `rd` in
`words.length` steps, preserving every GPR outside `{rd, tmp1, tmp2}`, `program`, and `mem`. -/
theorem emitConstUdiv64_arm64_sound
    (rd tmp1 tmp2 : BitVec 5) (a d : UInt64) (plan : Udiv64Magic)
    (h_valid : Udiv64MagicValid d plan)
    (h_rd31 : rd ≠ 31#5) (h_t131 : tmp1 ≠ 31#5) (h_t231 : tmp2 ≠ 31#5)
    (h_rd_t1 : rd ≠ tmp1) (h_rd_t2 : rd ≠ tmp2)
    (s : ArmState) (base : BitVec 64)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = base)
    (h_a : r (.GPR rd) s = BitVec.ofNat 64 a.toNat)
    (h_prog : ProgramLoadedAt s base (emitConstUdiv64 rd tmp1 tmp2 plan)) :
    let words := emitConstUdiv64 rd tmp1 tmp2 plan
    let s' := run_arm64 words.length s
    r .ERR s' = .None ∧
    r .PC s' = base + BitVec.ofNat 64 (4 * words.length) ∧
    r (.GPR rd) s' = BitVec.ofNat 64 (a / d).toNat ∧
    (∀ r', r' ≠ rd → r' ≠ tmp1 → r' ≠ tmp2 → r (.GPR r') s' = r (.GPR r') s) ∧
    s'.program = s.program ∧
    s'.mem = s.mem := by
  cases plan with
  | one =>
    unfold Udiv64MagicValid at h_valid; subst h_valid
    dsimp only [emitConstUdiv64, List.length_nil]
    simp only [Nat.mul_zero, run_arm64_zero, BitVec.add_zero]
    have hdiv1 : (a / 1).toNat = a.toNat := by rw [uint64_div_toNat]; exact Nat.div_one a.toNat
    exact ⟨h_err, h_pc, by rw [h_a, hdiv1], fun _ _ _ _ => trivial, trivial, trivial⟩
  | pow2 k =>
    obtain ⟨_, hk64, hdk⟩ := h_valid
    dsimp only [emitConstUdiv64] at h_prog ⊢
    simp only [List.length_singleton]
    have hst := step1_arm64_pc_gpr h_err
      (stepi_arm64_encodeLsrImm64 s base rd rd (BitVec.ofNat 6 k) h_rd31 h_rd31 h_err h_pc h_prog.fetch_zero)
    refine ⟨hst.1, hst.2.1, ?_, fun r' hr _ _ => hst.2.2.2.1 r' hr, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
    rw [hst.2.2.1, h_a, show (BitVec.ofNat 6 k).toNat = k by simp; omega,
        bv64_ofNat_div_eq_ushr a.toNat k a.toBitVec.isLt, uint64_div_toNat, hdk]
  | mulShift m sh =>
    have hchk : checkUdiv64Magic d.toNat m.toNat sh = true := h_valid
    have hsh64 : sh < 64 := by
      unfold checkUdiv64Magic at hchk; simp only [decide_eq_true_eq] at hchk; exact hchk.2.2.1
    unfold emitConstUdiv64 at h_prog ⊢
    let wImm := emitImm64 tmp1 m
    let wMul : List (BitVec 32) := [encodeUmulh64 rd rd tmp1]
    let wSh := if sh == 0 then [] else [encodeLsrImm64 rd rd (BitVec.ofNat 6 sh)]
    have hm := emitImm64_arm64_sound tmp1 m s base h_t131 h_err h_pc h_prog.append_left.append_left
    let s1 := run_arm64 wImm.length s
    have hu := step1_arm64_pc_gpr hm.1
      (stepi_arm64_encodeUmulh64 s1 _ rd rd tmp1 h_rd31 h_rd31 h_t131 hm.1 hm.2.1
        (h_prog.append_left.append_right.of_program_eq hm.2.2.2.2.1).fetch_zero)
    let s2 := run_arm64 1 s1
    have hs2_pc : r .PC s2 = base + BitVec.ofNat 64 (4 * (wImm ++ wMul).length) := by
      rw [hu.2.1, show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv_addr_add_mul4]
      simp [wImm, wMul]
    have hs2_prog : s2.program = s.program := hu.2.2.2.2.1.trans hm.2.2.2.2.1
    have hsh := opt_lsr64_arm64 rd sh hsh64 s2 _ h_rd31 hu.1 hs2_pc
      (h_prog.append_right.of_program_eq hs2_prog)
    have hrun : run_arm64 (wImm ++ wMul ++ wSh).length s = run_arm64 wSh.length s2 := by
      simp only [List.length_append, run_arm64_plus, wMul, List.length_singleton]; rfl
    dsimp only; rw [hrun]
    refine ⟨hsh.1, ?_, ?_, ?_, hsh.2.2.2.2.1.trans hs2_prog,
            hsh.2.2.2.2.2.trans (hu.2.2.2.2.2.trans hm.2.2.2.2.2)⟩
    · rw [hsh.2.1, bv_addr_add_mul4, ← List.length_append]
    · rw [hsh.2.2.1, hu.2.2.1, hm.2.2.2.1 rd h_rd_t1, h_a, hm.2.2.1]
      have ha_lt : a.toNat < 2 ^ 64 := a.toBitVec.isLt
      have hm_lt : m.toNat < 2 ^ 64 := m.toBitVec.isLt
      have hhi_lt : (a.toNat * m.toNat) / 2 ^ 64 < 2 ^ 64 := by
        have h1 : a.toNat * m.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha_lt hm_lt
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr h1
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hm_lt]
      rw [bv64_ofNat_div_eq_ushr _ sh hhi_lt, checkUdiv64Magic_sound d.toNat m.toNat sh a hchk,
          ← uint64_div_toNat]
    · intro r' h1 h2 _
      rw [hsh.2.2.2.1 r' h1, hu.2.2.2.1 r' h1, hm.2.2.2.1 r' h2]
  | mulAddShift mLow sh =>
    have hchk : checkUdiv64MagicAdd d.toNat mLow.toNat sh = true := h_valid
    have ⟨hsh1, hsh64⟩ : 1 ≤ sh ∧ sh ≤ 64 := by
      unfold checkUdiv64MagicAdd at hchk; simp only [decide_eq_true_eq] at hchk
      exact ⟨hchk.2.2.1, hchk.2.2.2.1⟩
    unfold emitConstUdiv64 at h_prog ⊢
    let wImm := emitImm64 tmp1 mLow
    let wCore : List (BitVec 32) := [
      encodeUmulh64 tmp2 rd tmp1,
      encodeSubReg64 rd rd tmp2,
      encodeAddReg64 rd tmp2 rd 1#2 1#6
    ]
    let wSh := if sh ≤ 1 then [] else [encodeLsrImm64 rd rd (BitVec.ofNat 6 (sh - 1))]
    have hm := emitImm64_arm64_sound tmp1 mLow s base h_t131 h_err h_pc h_prog.append_left.append_left
    let s1 := run_arm64 wImm.length s
    have hpCore := h_prog.append_left.append_right.of_program_eq hm.2.2.2.2.1
    have hu := step1_arm64_pc_gpr hm.1
      (stepi_arm64_encodeUmulh64 s1 _ tmp2 rd tmp1 h_t231 h_rd31 h_t131 hm.1 hm.2.1 hpCore.fetch_zero)
    let s2 := run_arm64 1 s1
    have hsub := step1_arm64_gpr_pc hu.1
      (stepi_arm64_encodeSubReg64 s2 _ rd rd tmp2 h_rd31 h_rd31 h_t231 hu.1 hu.2.1
        (hpCore.tail.of_program_eq hu.2.2.2.2.1).fetch_zero)
    let s3 := run_arm64 1 s2
    have hadd := step1_arm64_gpr_pc hsub.1
      (stepi_arm64_encodeAddReg64Lsr s3 _ rd tmp2 rd 1#6 h_rd31 h_t231 h_rd31 hsub.1 hsub.2.1
        (hpCore.tail.tail.of_program_eq (hsub.2.2.2.2.1.trans hu.2.2.2.2.1)).fetch_zero)
    let s4 := run_arm64 1 s3
    have hs4_pc : r .PC s4 = base + BitVec.ofNat 64 (4 * (wImm ++ wCore).length) := by
      rw [hadd.2.1, show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl,
          bv_addr_add_mul4, bv_addr_add_mul4, bv_addr_add_mul4]
      congr 1; congr 1; simp [wImm, wCore]
    have hs4_prog : s4.program = s.program :=
      hadd.2.2.2.2.1.trans (hsub.2.2.2.2.1.trans (hu.2.2.2.2.1.trans hm.2.2.2.2.1))
    have hsh := opt_lsr64_sub1_arm64 rd sh hsh1 hsh64 s4 _ h_rd31 hadd.1 hs4_pc
      (h_prog.append_right.of_program_eq hs4_prog)
    have hrun : run_arm64 (wImm ++ wCore ++ wSh).length s = run_arm64 wSh.length s4 := by
      have : (wImm ++ wCore ++ wSh).length = (((wImm.length + 1) + 1) + 1) + wSh.length := by
        simp [wCore]; omega
      rw [this, run_arm64_plus, run_arm64_plus, run_arm64_plus, run_arm64_plus]
    dsimp only; rw [hrun]
    refine ⟨hsh.1, ?_, ?_, ?_, hsh.2.2.2.2.1.trans hs4_prog,
            hsh.2.2.2.2.2.trans (hadd.2.2.2.2.2.trans (hsub.2.2.2.2.2.trans (hu.2.2.2.2.2.trans hm.2.2.2.2.2)))⟩
    · rw [hsh.2.1, bv_addr_add_mul4, ← List.length_append]
    · have ht_val : r (.GPR tmp2) s2 = BitVec.ofNat 64 ((a.toNat * mLow.toNat) / 2 ^ 64) := by
        rw [hu.2.2.1, hm.2.2.2.1 rd h_rd_t1, h_a, hm.2.2.1]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.toBitVec.isLt, Nat.mod_eq_of_lt mLow.toBitVec.isLt]
      have ht_le : (a.toNat * mLow.toNat) / 2 ^ 64 ≤ a.toNat := umulh_le_self a.toNat mLow.toNat mLow.toBitVec.isLt
      have ha_lt : a.toNat < 2 ^ 64 := a.toBitVec.isLt
      have ht_lt : (a.toNat * mLow.toNat) / 2 ^ 64 < 2 ^ 64 := Nat.lt_of_le_of_lt ht_le ha_lt
      have hsub_val : r (.GPR rd) s3 = BitVec.ofNat 64 (a.toNat - (a.toNat * mLow.toNat) / 2 ^ 64) := by
        rw [hsub.2.2.1, hu.2.2.2.1 rd h_rd_t2, hm.2.2.2.1 rd h_rd_t1, h_a, ht_val]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt ht_lt,
                   Nat.mod_eq_of_lt (show a.toNat - (a.toNat * mLow.toNat) / 2 ^ 64 < 2 ^ 64 by omega)]
        omega
      have hadd_lt : (a.toNat * mLow.toNat) / 2 ^ 64 + (a.toNat - (a.toNat * mLow.toNat) / 2 ^ 64) / 2 < 2 ^ 64 := by
        omega
      have hadd_val : r (.GPR rd) s4 =
          BitVec.ofNat 64 ((a.toNat * mLow.toNat) / 2 ^ 64 + (a.toNat - (a.toNat * mLow.toNat) / 2 ^ 64) / 2) := by
        rw [hadd.2.2.1, hsub.2.2.2.1 tmp2 h_rd_t2.symm, ht_val, hsub_val,
            show (1#6 : BitVec 6).toNat = 1 from rfl,
            bv64_ofNat_div_eq_ushr _ 1 (by omega)]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht_lt,
                   Nat.mod_eq_of_lt (show (a.toNat - (a.toNat * mLow.toNat) / 2 ^ 64) / 2 ^ 1 < 2 ^ 64 by omega),
                   Nat.mod_eq_of_lt hadd_lt, Nat.pow_one]
      rw [hsh.2.2.1, hadd_val, bv64_ofNat_div_eq_ushr _ (sh - 1) hadd_lt,
          checkUdiv64MagicAdd_sound d.toNat mLow.toNat sh a hchk, ← uint64_div_toNat]
    · intro r' h1 h2 h3
      rw [hsh.2.2.2.1 r' h1, hadd.2.2.2.1 r' h1, hsub.2.2.2.1 r' h1, hu.2.2.2.1 r' h3, hm.2.2.2.1 r' h2]

/-! ### 5.3 Universal 64-Bit Constant Modulo Soundness (`emitConstUmod64_arm64_sound`) -/

/-- **Universal (`∀ a d plan`) ARMv8-A `run_arm64` Soundness of `emitConstUmod64`:**
Executing `emitConstUmod64 rd tmp1 tmp2 tmp3 d plan` computes exact `a % d` into `rd` in
`words.length` steps, preserving every GPR outside `{rd, tmp1, tmp2, tmp3}`, `program`, and `mem`. -/
theorem emitConstUmod64_arm64_sound
    (rd tmp1 tmp2 tmp3 : BitVec 5) (a d : UInt64) (plan : Udiv64Magic)
    (h_valid : Udiv64MagicValid d plan)
    (h_rd31 : rd ≠ 31#5) (h_t131 : tmp1 ≠ 31#5) (h_t231 : tmp2 ≠ 31#5) (h_t331 : tmp3 ≠ 31#5)
    (h_rd_t1 : rd ≠ tmp1) (h_rd_t2 : rd ≠ tmp2) (h_rd_t3 : rd ≠ tmp3)
    (h_t1_t2 : tmp1 ≠ tmp2) (h_t2_t3 : tmp2 ≠ tmp3)
    (s : ArmState) (base : BitVec 64)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = base)
    (h_a : r (.GPR rd) s = BitVec.ofNat 64 a.toNat)
    (h_prog : ProgramLoadedAt s base (emitConstUmod64 rd tmp1 tmp2 tmp3 d plan)) :
    let words := emitConstUmod64 rd tmp1 tmp2 tmp3 d plan
    let s' := run_arm64 words.length s
    r .ERR s' = .None ∧
    r .PC s' = base + BitVec.ofNat 64 (4 * words.length) ∧
    r (.GPR rd) s' = BitVec.ofNat 64 (a % d).toNat ∧
    (∀ r', r' ≠ rd → r' ≠ tmp1 → r' ≠ tmp2 → r' ≠ tmp3 → r (.GPR r') s' = r (.GPR r') s) ∧
    s'.program = s.program ∧
    s'.mem = s.mem := by
  cases plan with
  | one =>
    unfold Udiv64MagicValid at h_valid; subst h_valid
    dsimp only [emitConstUmod64] at h_prog ⊢
    simp only [List.length_singleton]
    have hst := step1_arm64_pc_gpr h_err
      (stepi_arm64_encodeMovz64 s base rd 0#16 0#2 h_rd31 h_err h_pc h_prog.fetch_zero)
    refine ⟨hst.1, hst.2.1, ?_, fun r' hr _ _ _ => hst.2.2.2.1 r' hr, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
    rw [hst.2.2.1, uint64_mod_toNat, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_one]
    exact (by decide : BitVec.partInstall (0#2 ++ 0b0000#4).toNat 16 0#16 0#64 = BitVec.ofNat 64 0)
  | pow2 k =>
    obtain ⟨hk1, hk64, hdk⟩ := h_valid
    dsimp only [emitConstUmod64] at h_prog ⊢
    simp only [List.length_singleton]
    have hst := step1_arm64_gpr_pc h_err
      (stepi_arm64_encodeAndLowBits64 s base rd rd k hk1 (by omega) h_rd31 h_err h_pc h_prog.fetch_zero)
    refine ⟨hst.1, hst.2.1, ?_, fun r' hr _ _ _ => hst.2.2.2.1 r' hr, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
    rw [hst.2.2.1, h_a]
    apply BitVec.eq_of_toNat_eq
    have ha_lt : a.toNat < 2 ^ 64 := a.toBitVec.isLt
    have hpow_lt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk64
    rw [uint64_mod_toNat, hdk]
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt,
               Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ 64 by omega),
               Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt a.toNat (Nat.two_pow_pos k)) hpow_lt),
               Nat.and_two_pow_sub_one_eq_mod]
  | mulShift m sh =>
    have hchk : checkUdiv64Magic d.toNat m.toNat sh = true := h_valid
    have hsh64 : sh < 64 := by
      unfold checkUdiv64Magic at hchk; simp only [decide_eq_true_eq] at hchk; exact hchk.2.2.1
    unfold emitConstUmod64 at h_prog ⊢
    let wImm := emitImm64 tmp1 m
    let wMul : List (BitVec 32) := [encodeUmulh64 tmp2 rd tmp1]
    let wSh := if sh == 0 then [] else [encodeLsrImm64 tmp2 tmp2 (BitVec.ofNat 6 sh)]
    let wD := emitImm64 tmp1 d
    let wMsub : List (BitVec 32) := [encodeMsub64 rd tmp2 tmp1 rd]
    have hm := emitImm64_arm64_sound tmp1 m s base h_t131 h_err h_pc
      h_prog.append_left.append_left.append_left.append_left
    let s1 := run_arm64 wImm.length s
    have hu := step1_arm64_pc_gpr hm.1
      (stepi_arm64_encodeUmulh64 s1 _ tmp2 rd tmp1 h_t231 h_rd31 h_t131 hm.1 hm.2.1
        (h_prog.append_left.append_left.append_left.append_right.of_program_eq hm.2.2.2.2.1).fetch_zero)
    let s2 := run_arm64 1 s1
    have hs2_pc : r .PC s2 = base + BitVec.ofNat 64 (4 * (wImm ++ wMul).length) := by
      rw [hu.2.1, show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv_addr_add_mul4]; simp [wImm, wMul]
    have hs2_prog : s2.program = s.program := hu.2.2.2.2.1.trans hm.2.2.2.2.1
    have hsh := opt_lsr64_arm64 tmp2 sh hsh64 s2 _ h_t231 hu.1 hs2_pc
      (h_prog.append_left.append_left.append_right.of_program_eq hs2_prog)
    let s3 := run_arm64 wSh.length s2
    have hs3_pc : r .PC s3 = base + BitVec.ofNat 64 (4 * (wImm ++ wMul ++ wSh).length) := by
      rw [hsh.2.1, bv_addr_add_mul4, ← List.length_append]
    have hs3_prog : s3.program = s.program := hsh.2.2.2.2.1.trans hs2_prog
    have hdImm := emitImm64_arm64_sound tmp1 d s3 _ h_t131 hsh.1 hs3_pc
      (h_prog.append_left.append_right.of_program_eq hs3_prog)
    let s4 := run_arm64 wD.length s3
    have hs4_pc : r .PC s4 = base + BitVec.ofNat 64 (4 * (wImm ++ wMul ++ wSh ++ wD).length) := by
      rw [hdImm.2.1, bv_addr_add_mul4, ← List.length_append]
    have hs4_prog : s4.program = s.program := hdImm.2.2.2.2.1.trans hs3_prog
    have hmsub := step1_arm64_pc_gpr hdImm.1
      (stepi_arm64_encodeMsub64 s4 _ rd tmp2 tmp1 rd h_rd31 h_t231 h_t131 h_rd31 hdImm.1 hs4_pc
        (h_prog.append_right.of_program_eq hs4_prog).fetch_zero)
    have hrun : run_arm64 (wImm ++ wMul ++ wSh ++ wD ++ wMsub).length s = run_arm64 1 s4 := by
      simp only [List.length_append, run_arm64_plus, wMul, wMsub, List.length_singleton]; rfl
    dsimp only; rw [hrun]
    refine ⟨hmsub.1, ?_, ?_, ?_, hmsub.2.2.2.2.1.trans hs4_prog,
            hmsub.2.2.2.2.2.trans (hdImm.2.2.2.2.2.trans (hsh.2.2.2.2.2.trans (hu.2.2.2.2.2.trans hm.2.2.2.2.2)))⟩
    · rw [hmsub.2.1, show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv_addr_add_mul4]
      congr 1; congr 1; simp [wImm, wMul, wSh, wD, wMsub]; omega
    · have hq : r (.GPR tmp2) s4 = BitVec.ofNat 64 (a / d).toNat := by
        rw [hdImm.2.2.2.1 tmp2 h_t1_t2.symm, hsh.2.2.1, hu.2.2.1, hm.2.2.2.1 rd h_rd_t1, h_a, hm.2.2.1]
        have ha_lt : a.toNat < 2 ^ 64 := a.toBitVec.isLt
        have hm_lt : m.toNat < 2 ^ 64 := m.toBitVec.isLt
        have hhi_lt : (a.toNat * m.toNat) / 2 ^ 64 < 2 ^ 64 :=
          (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr (Nat.mul_lt_mul'' ha_lt hm_lt)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hm_lt]
        rw [bv64_ofNat_div_eq_ushr _ sh hhi_lt, checkUdiv64Magic_sound d.toNat m.toNat sh a hchk,
            ← uint64_div_toNat]
      have hrd4 : r (.GPR rd) s4 = BitVec.ofNat 64 a.toNat := by
        rw [hdImm.2.2.2.1 rd h_rd_t1, hsh.2.2.2.1 rd h_rd_t2, hu.2.2.2.1 rd h_rd_t2, hm.2.2.2.1 rd h_rd_t1, h_a]
      rw [hmsub.2.2.1, hrd4, hq, hdImm.2.2.1]
      exact bv64_msub_div_eq_mod a d
    · intro r' h1 h2 h3 _
      rw [hmsub.2.2.2.1 r' h1, hdImm.2.2.2.1 r' h2, hsh.2.2.2.1 r' h3, hu.2.2.2.1 r' h3, hm.2.2.2.1 r' h2]
  | mulAddShift mLow sh =>
    have hchk : checkUdiv64MagicAdd d.toNat mLow.toNat sh = true := h_valid
    have ⟨hsh1, hsh64⟩ : 1 ≤ sh ∧ sh ≤ 64 := by
      unfold checkUdiv64MagicAdd at hchk; simp only [decide_eq_true_eq] at hchk
      exact ⟨hchk.2.2.1, hchk.2.2.2.1⟩
    unfold emitConstUmod64 at h_prog ⊢
    let wImm := emitImm64 tmp1 mLow
    let wCore : List (BitVec 32) := [
      encodeUmulh64 tmp2 rd tmp1,
      encodeSubReg64 tmp3 rd tmp2,
      encodeAddReg64 tmp2 tmp2 tmp3 1#2 1#6
    ]
    let wSh := if sh ≤ 1 then [] else [encodeLsrImm64 tmp2 tmp2 (BitVec.ofNat 6 (sh - 1))]
    let wD := emitImm64 tmp1 d
    let wMsub : List (BitVec 32) := [encodeMsub64 rd tmp2 tmp1 rd]
    have hm := emitImm64_arm64_sound tmp1 mLow s base h_t131 h_err h_pc
      h_prog.append_left.append_left.append_left.append_left
    let s1 := run_arm64 wImm.length s
    have hpCore := h_prog.append_left.append_left.append_left.append_right.of_program_eq hm.2.2.2.2.1
    have hu := step1_arm64_pc_gpr hm.1
      (stepi_arm64_encodeUmulh64 s1 _ tmp2 rd tmp1 h_t231 h_rd31 h_t131 hm.1 hm.2.1 hpCore.fetch_zero)
    let s2 := run_arm64 1 s1
    have hsub := step1_arm64_gpr_pc hu.1
      (stepi_arm64_encodeSubReg64 s2 _ tmp3 rd tmp2 h_t331 h_rd31 h_t231 hu.1 hu.2.1
        (hpCore.tail.of_program_eq hu.2.2.2.2.1).fetch_zero)
    let s3 := run_arm64 1 s2
    have hadd := step1_arm64_gpr_pc hsub.1
      (stepi_arm64_encodeAddReg64Lsr s3 _ tmp2 tmp2 tmp3 1#6 h_t231 h_t231 h_t331 hsub.1 hsub.2.1
        (hpCore.tail.tail.of_program_eq (hsub.2.2.2.2.1.trans hu.2.2.2.2.1)).fetch_zero)
    let s4 := run_arm64 1 s3
    have hs4_pc : r .PC s4 = base + BitVec.ofNat 64 (4 * (wImm ++ wCore).length) := by
      rw [hadd.2.1, show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl,
          bv_addr_add_mul4, bv_addr_add_mul4, bv_addr_add_mul4]
      congr 1; congr 1; simp [wImm, wCore]
    have hs4_prog : s4.program = s.program :=
      hadd.2.2.2.2.1.trans (hsub.2.2.2.2.1.trans (hu.2.2.2.2.1.trans hm.2.2.2.2.1))
    have hsh := opt_lsr64_sub1_arm64 tmp2 sh hsh1 hsh64 s4 _ h_t231 hadd.1 hs4_pc
      (h_prog.append_left.append_left.append_right.of_program_eq hs4_prog)
    let s5 := run_arm64 wSh.length s4
    have hs5_pc : r .PC s5 = base + BitVec.ofNat 64 (4 * (wImm ++ wCore ++ wSh).length) := by
      rw [hsh.2.1, bv_addr_add_mul4, ← List.length_append]
    have hs5_prog : s5.program = s.program := hsh.2.2.2.2.1.trans hs4_prog
    have hdImm := emitImm64_arm64_sound tmp1 d s5 _ h_t131 hsh.1 hs5_pc
      (h_prog.append_left.append_right.of_program_eq hs5_prog)
    let s6 := run_arm64 wD.length s5
    have hs6_pc : r .PC s6 = base + BitVec.ofNat 64 (4 * (wImm ++ wCore ++ wSh ++ wD).length) := by
      rw [hdImm.2.1, bv_addr_add_mul4, ← List.length_append]
    have hs6_prog : s6.program = s.program := hdImm.2.2.2.2.1.trans hs5_prog
    have hmsub := step1_arm64_pc_gpr hdImm.1
      (stepi_arm64_encodeMsub64 s6 _ rd tmp2 tmp1 rd h_rd31 h_t231 h_t131 h_rd31 hdImm.1 hs6_pc
        (h_prog.append_right.of_program_eq hs6_prog).fetch_zero)
    have hrun : run_arm64 (wImm ++ wCore ++ wSh ++ wD ++ wMsub).length s = run_arm64 1 s6 := by
      have : (wImm ++ wCore ++ wSh ++ wD ++ wMsub).length =
          ((((wImm.length + 1) + 1) + 1) + wSh.length + wD.length) + 1 := by
        simp [wCore, wMsub]; omega
      rw [this, run_arm64_plus, run_arm64_plus, run_arm64_plus, run_arm64_plus, run_arm64_plus, run_arm64_plus]
    dsimp only; rw [hrun]
    refine ⟨hmsub.1, ?_, ?_, ?_, hmsub.2.2.2.2.1.trans hs6_prog,
            hmsub.2.2.2.2.2.trans (hdImm.2.2.2.2.2.trans (hsh.2.2.2.2.2.trans
              (hadd.2.2.2.2.2.trans (hsub.2.2.2.2.2.trans (hu.2.2.2.2.2.trans hm.2.2.2.2.2)))))⟩
    · rw [hmsub.2.1, show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv_addr_add_mul4]
      congr 1; congr 1; simp [wImm, wCore, wSh, wD, wMsub]; omega
    · have ht_val : r (.GPR tmp2) s2 = BitVec.ofNat 64 ((a.toNat * mLow.toNat) / 2 ^ 64) := by
        rw [hu.2.2.1, hm.2.2.2.1 rd h_rd_t1, h_a, hm.2.2.1]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.toBitVec.isLt, Nat.mod_eq_of_lt mLow.toBitVec.isLt]
      have ht_le : (a.toNat * mLow.toNat) / 2 ^ 64 ≤ a.toNat := umulh_le_self a.toNat mLow.toNat mLow.toBitVec.isLt
      have ha_lt : a.toNat < 2 ^ 64 := a.toBitVec.isLt
      have ht_lt : (a.toNat * mLow.toNat) / 2 ^ 64 < 2 ^ 64 := Nat.lt_of_le_of_lt ht_le ha_lt
      have hsub_val : r (.GPR tmp3) s3 = BitVec.ofNat 64 (a.toNat - (a.toNat * mLow.toNat) / 2 ^ 64) := by
        rw [hsub.2.2.1, hu.2.2.2.1 rd h_rd_t2, hm.2.2.2.1 rd h_rd_t1, h_a, ht_val]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt ht_lt,
                   Nat.mod_eq_of_lt (show a.toNat - (a.toNat * mLow.toNat) / 2 ^ 64 < 2 ^ 64 by omega)]
        omega
      have hadd_lt : (a.toNat * mLow.toNat) / 2 ^ 64 + (a.toNat - (a.toNat * mLow.toNat) / 2 ^ 64) / 2 < 2 ^ 64 := by
        omega
      have hadd_val : r (.GPR tmp2) s4 =
          BitVec.ofNat 64 ((a.toNat * mLow.toNat) / 2 ^ 64 + (a.toNat - (a.toNat * mLow.toNat) / 2 ^ 64) / 2) := by
        rw [hadd.2.2.1, hsub.2.2.2.1 tmp2 h_t2_t3, ht_val, hsub_val,
            show (1#6 : BitVec 6).toNat = 1 from rfl,
            bv64_ofNat_div_eq_ushr _ 1 (by omega)]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht_lt,
                   Nat.mod_eq_of_lt (show (a.toNat - (a.toNat * mLow.toNat) / 2 ^ 64) / 2 ^ 1 < 2 ^ 64 by omega),
                   Nat.mod_eq_of_lt hadd_lt, Nat.pow_one]
      have hq : r (.GPR tmp2) s6 = BitVec.ofNat 64 (a / d).toNat := by
        rw [hdImm.2.2.2.1 tmp2 h_t1_t2.symm, hsh.2.2.1, hadd_val,
            bv64_ofNat_div_eq_ushr _ (sh - 1) hadd_lt,
            checkUdiv64MagicAdd_sound d.toNat mLow.toNat sh a hchk, ← uint64_div_toNat]
      have hrd6 : r (.GPR rd) s6 = BitVec.ofNat 64 a.toNat := by
        rw [hdImm.2.2.2.1 rd h_rd_t1, hsh.2.2.2.1 rd h_rd_t2, hadd.2.2.2.1 rd h_rd_t2,
            hsub.2.2.2.1 rd h_rd_t3, hu.2.2.2.1 rd h_rd_t2, hm.2.2.2.1 rd h_rd_t1, h_a]
      rw [hmsub.2.2.1, hrd6, hq, hdImm.2.2.1]
      exact bv64_msub_div_eq_mod a d
    · intro r' h1 h2 h3 h4
      rw [hmsub.2.2.2.1 r' h1, hdImm.2.2.2.1 r' h2, hsh.2.2.2.1 r' h3, hadd.2.2.2.1 r' h3,
          hsub.2.2.2.1 r' h4, hu.2.2.2.1 r' h3, hm.2.2.2.1 r' h2]

/-! ### 5.4 Universal 32-Bit Constant Division & Modulo Soundness -/

private theorem setWidth64_setWidth32_eq_toUInt32 (a : UInt64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a.toNat)) =
      BitVec.ofNat 64 a.toUInt32.toNat := by
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have h32 : a.toNat % 2 ^ 32 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hu32 : a.toUInt32.toNat = a.toNat % 2 ^ 32 := rfl
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hu32, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt h32]

/-- **Universal (`∀ a d plan`) ARMv8-A `run_arm64` Soundness of `emitConstUdiv32`:**
Computes exact `(a.toUInt32 / d).toUInt64` into `rd` with zero `UDIV` and zero `CBZ`. -/
theorem emitConstUdiv32_arm64_sound
    (rd tmp1 tmp2 : BitVec 5) (a : UInt64) (d : UInt32) (plan : Udiv32Magic)
    (h_valid : Udiv32MagicValid d plan)
    (h_rd31 : rd ≠ 31#5) (h_t131 : tmp1 ≠ 31#5) (h_t231 : tmp2 ≠ 31#5)
    (h_t1_t2 : tmp1 ≠ tmp2)
    (s : ArmState) (base : BitVec 64)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = base)
    (h_a : r (.GPR rd) s = BitVec.ofNat 64 a.toNat)
    (h_prog : ProgramLoadedAt s base (emitConstUdiv32 rd tmp1 tmp2 plan)) :
    let words := emitConstUdiv32 rd tmp1 tmp2 plan
    let s' := run_arm64 words.length s
    r .ERR s' = .None ∧
    r .PC s' = base + BitVec.ofNat 64 (4 * words.length) ∧
    r (.GPR rd) s' = BitVec.ofNat 64 (a.toUInt32 / d).toUInt64.toNat ∧
    (∀ r', r' ≠ rd → r' ≠ tmp1 → r' ≠ tmp2 → r (.GPR r') s' = r (.GPR r') s) ∧
    s'.program = s.program ∧
    s'.mem = s.mem := by
  cases plan with
  | one =>
    unfold Udiv32MagicValid at h_valid; subst h_valid
    dsimp only [emitConstUdiv32] at h_prog ⊢
    simp only [List.length_singleton]
    have hst := step1_arm64_gpr_pc h_err
      (stepi_arm64_encodeMovReg32 s base rd rd h_rd31 h_rd31 h_err h_pc h_prog.fetch_zero)
    refine ⟨hst.1, hst.2.1, ?_, fun r' hr _ _ => hst.2.2.2.1 r' hr, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
    rw [hst.2.2.1, h_a, setWidth64_setWidth32_eq_toUInt32]
    have hdiv1 : (a.toUInt32 / 1).toUInt64.toNat = a.toUInt32.toNat := by
      change (a.toUInt32 / 1).toNat = _; rw [uint32_div_toNat]; exact Nat.div_one _
    rw [hdiv1]
  | pow2 k =>
    obtain ⟨_, hk32, hdk⟩ := h_valid
    dsimp only [emitConstUdiv32] at h_prog ⊢
    simp only [List.length_singleton]
    have hst := step1_arm64_pc_gpr h_err
      (stepi_arm64_encodeLsrImm32 s base rd rd (BitVec.ofNat 5 k) h_rd31 h_rd31 h_err h_pc h_prog.fetch_zero)
    refine ⟨hst.1, hst.2.1, ?_, fun r' hr _ _ => hst.2.2.2.1 r' hr, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
    rw [hst.2.2.1, h_a, show (BitVec.ofNat 5 k).toNat = k by simp; omega]
    apply BitVec.eq_of_toNat_eq
    have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
    have hq : (a.toUInt32 / d).toUInt64.toNat = a.toUInt32.toNat / 2 ^ k := by
      change (a.toUInt32 / d).toNat = _; rw [uint32_div_toNat, hdk]
    rw [hq]
    have ha32 : a.toUInt32.toNat = a.toNat % 2 ^ 32 := rfl
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
               Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt ha, ← ha32]
  | umulh m =>
    have hchk : checkUdiv32Magic d.toNat m.toNat = true := h_valid
    unfold emitConstUdiv32 at h_prog ⊢
    let wZext : List (BitVec 32) := [encodeMovReg32 tmp2 rd]
    let wImm := emitImm64 tmp1 m
    let wMul : List (BitVec 32) := [encodeUmulh64 rd tmp2 tmp1]
    have hz := step1_arm64_gpr_pc h_err
      (stepi_arm64_encodeMovReg32 s base tmp2 rd h_t231 h_rd31 h_err h_pc h_prog.append_left.append_left.fetch_zero)
    let s1 := run_arm64 1 s
    have hm := emitImm64_arm64_sound tmp1 m s1 (base + BitVec.ofNat 64 (4 * wZext.length))
      h_t131 hz.1 hz.2.1 (h_prog.append_left.append_right.of_program_eq hz.2.2.2.2.1)
    let s2 := run_arm64 wImm.length s1
    have hs2_pc : r .PC s2 = base + BitVec.ofNat 64 (4 * (wZext ++ wImm).length) := by
      rw [hm.2.1, bv_addr_add_mul4, ← List.length_append]
    have hs2_prog : s2.program = s.program := hm.2.2.2.2.1.trans hz.2.2.2.2.1
    have hu := step1_arm64_pc_gpr hm.1
      (stepi_arm64_encodeUmulh64 s2 _ rd tmp2 tmp1 h_rd31 h_t231 h_t131 hm.1 hs2_pc
        (h_prog.append_right.of_program_eq hs2_prog).fetch_zero)
    have hrun : run_arm64 (wZext ++ wImm ++ wMul).length s = run_arm64 1 s2 := by
      simp only [List.length_append, run_arm64_plus, wZext, wMul, List.length_singleton]; rfl
    dsimp only; rw [hrun]
    refine ⟨hu.1, ?_, ?_, ?_, hu.2.2.2.2.1.trans hs2_prog,
            hu.2.2.2.2.2.trans (hm.2.2.2.2.2.trans hz.2.2.2.2.2)⟩
    · rw [hu.2.1, show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv_addr_add_mul4]
      congr 1; congr 1; simp [wZext, wImm, wMul]
    · rw [hu.2.2.1, hm.2.2.2.1 tmp2 h_t1_t2.symm, hz.2.2.1, h_a, setWidth64_setWidth32_eq_toUInt32, hm.2.2.1]
      have ha32_lt : a.toUInt32.toNat < 2 ^ 64 := Nat.lt_trans a.toUInt32.toBitVec.isLt (by decide)
      have hm_lt : m.toNat < 2 ^ 64 := m.toBitVec.isLt
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha32_lt, Nat.mod_eq_of_lt hm_lt]
      rw [checkUdiv32Magic_sound d.toNat m.toNat a.toUInt32 hchk]
      change BitVec.ofNat 64 (a.toUInt32.toNat / d.toNat) = BitVec.ofNat 64 (a.toUInt32 / d).toNat
      rw [uint32_div_toNat]
    · intro r' h1 h2 h3
      rw [hu.2.2.2.1 r' h1, hm.2.2.2.1 r' h2, hz.2.2.2.1 r' h3]

/-- **Universal (`∀ a d plan`) ARMv8-A `run_arm64` Soundness of `emitConstUmod32`:**
Computes exact `(a.toUInt32 % d).toUInt64` into `rd` with zero `UDIV` and zero `CBZ`. -/
theorem emitConstUmod32_arm64_sound
    (rd tmp1 tmp2 tmp3 : BitVec 5) (a : UInt64) (d : UInt32) (plan : Udiv32Magic)
    (h_valid : Udiv32MagicValid d plan)
    (h_rd31 : rd ≠ 31#5) (h_t131 : tmp1 ≠ 31#5) (h_t231 : tmp2 ≠ 31#5) (h_t331 : tmp3 ≠ 31#5)
    (h_rd_t1 : rd ≠ tmp1) (h_rd_t2 : rd ≠ tmp2) (h_rd_t3 : rd ≠ tmp3)
    (h_t1_t2 : tmp1 ≠ tmp2) (h_t1_t3 : tmp1 ≠ tmp3)
    (s : ArmState) (base : BitVec 64)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = base)
    (h_a : r (.GPR rd) s = BitVec.ofNat 64 a.toNat)
    (h_prog : ProgramLoadedAt s base (emitConstUmod32 rd tmp1 tmp2 tmp3 d plan)) :
    let words := emitConstUmod32 rd tmp1 tmp2 tmp3 d plan
    let s' := run_arm64 words.length s
    r .ERR s' = .None ∧
    r .PC s' = base + BitVec.ofNat 64 (4 * words.length) ∧
    r (.GPR rd) s' = BitVec.ofNat 64 (a.toUInt32 % d).toUInt64.toNat ∧
    (∀ r', r' ≠ rd → r' ≠ tmp1 → r' ≠ tmp2 → r' ≠ tmp3 → r (.GPR r') s' = r (.GPR r') s) ∧
    s'.program = s.program ∧
    s'.mem = s.mem := by
  cases plan with
  | one =>
    unfold Udiv32MagicValid at h_valid; subst h_valid
    dsimp only [emitConstUmod32] at h_prog ⊢
    simp only [List.length_singleton]
    have hst := step1_arm64_pc_gpr h_err
      (stepi_arm64_encodeMovz64 s base rd 0#16 0#2 h_rd31 h_err h_pc h_prog.fetch_zero)
    refine ⟨hst.1, hst.2.1, ?_, fun r' hr _ _ _ => hst.2.2.2.1 r' hr, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
    rw [hst.2.2.1]
    have hm1 : (a.toUInt32 % 1).toUInt64.toNat = 0 := by
      change (a.toUInt32 % 1).toNat = 0; rw [uint32_mod_toNat]; exact Nat.mod_one _
    rw [hm1]; exact (by decide : BitVec.partInstall (0#2 ++ 0b0000#4).toNat 16 0#16 0#64 = BitVec.ofNat 64 0)
  | pow2 k =>
    obtain ⟨hk1, hk32, hdk⟩ := h_valid
    dsimp only [emitConstUmod32] at h_prog ⊢
    simp only [List.length_singleton]
    have hst := step1_arm64_gpr_pc h_err
      (stepi_arm64_encodeAndLowBits64 s base rd rd k hk1 (by omega) h_rd31 h_err h_pc h_prog.fetch_zero)
    refine ⟨hst.1, hst.2.1, ?_, fun r' hr _ _ _ => hst.2.2.2.1 r' hr, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
    rw [hst.2.2.1, h_a]
    apply BitVec.eq_of_toNat_eq
    have ha_lt : a.toNat < 2 ^ 64 := a.toBitVec.isLt
    have hpow_lt32 : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hk32
    have hpow_lt64 : 2 ^ k < 2 ^ 64 := Nat.lt_trans hpow_lt32 (by decide)
    have hm_nat : (a.toUInt32 % d).toUInt64.toNat = a.toNat % 2 ^ k := by
      change (a.toUInt32 % d).toNat = _
      rw [uint32_mod_toNat, hdk]
      change (a.toNat % 2 ^ 32) % 2 ^ k = a.toNat % 2 ^ k
      have hdvd : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
      exact Nat.mod_mod_of_dvd a.toNat hdvd
    rw [hm_nat]
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt,
               Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ 64 by omega),
               Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt a.toNat (Nat.two_pow_pos k)) hpow_lt64),
               Nat.and_two_pow_sub_one_eq_mod]
  | umulh m =>
    have hchk : checkUdiv32Magic d.toNat m.toNat = true := h_valid
    unfold emitConstUmod32 at h_prog ⊢
    let wZext : List (BitVec 32) := [encodeMovReg32 tmp2 rd]
    let wImm := emitImm64 tmp1 m
    let wMul : List (BitVec 32) := [encodeUmulh64 tmp3 tmp2 tmp1]
    let wD := emitImm64 tmp1 d.toUInt64
    let wMsub : List (BitVec 32) := [encodeMsub32 rd tmp3 tmp1 rd]
    have hz := step1_arm64_gpr_pc h_err
      (stepi_arm64_encodeMovReg32 s base tmp2 rd h_t231 h_rd31 h_err h_pc
        h_prog.append_left.append_left.append_left.append_left.fetch_zero)
    let s1 := run_arm64 1 s
    have hm := emitImm64_arm64_sound tmp1 m s1 (base + BitVec.ofNat 64 (4 * wZext.length))
      h_t131 hz.1 hz.2.1 (h_prog.append_left.append_left.append_left.append_right.of_program_eq hz.2.2.2.2.1)
    let s2 := run_arm64 wImm.length s1
    have hs2_pc : r .PC s2 = base + BitVec.ofNat 64 (4 * (wZext ++ wImm).length) := by
      rw [hm.2.1, bv_addr_add_mul4, ← List.length_append]
    have hs2_prog : s2.program = s.program := hm.2.2.2.2.1.trans hz.2.2.2.2.1
    have hu := step1_arm64_pc_gpr hm.1
      (stepi_arm64_encodeUmulh64 s2 _ tmp3 tmp2 tmp1 h_t331 h_t231 h_t131 hm.1 hs2_pc
        (h_prog.append_left.append_left.append_right.of_program_eq hs2_prog).fetch_zero)
    let s3 := run_arm64 1 s2
    have hs3_pc : r .PC s3 = base + BitVec.ofNat 64 (4 * (wZext ++ wImm ++ wMul).length) := by
      rw [hu.2.1, show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv_addr_add_mul4]
      congr 1; congr 1; simp [wZext, wImm, wMul]
    have hs3_prog : s3.program = s.program := hu.2.2.2.2.1.trans hs2_prog
    have hdImm := emitImm64_arm64_sound tmp1 d.toUInt64 s3 _ h_t131 hu.1 hs3_pc
      (h_prog.append_left.append_right.of_program_eq hs3_prog)
    let s4 := run_arm64 wD.length s3
    have hs4_pc : r .PC s4 = base + BitVec.ofNat 64 (4 * (wZext ++ wImm ++ wMul ++ wD).length) := by
      rw [hdImm.2.1, bv_addr_add_mul4, ← List.length_append]
    have hs4_prog : s4.program = s.program := hdImm.2.2.2.2.1.trans hs3_prog
    have hmsub := step1_arm64_pc_gpr hdImm.1
      (stepi_arm64_encodeMsub32_local s4 _ rd tmp3 tmp1 rd h_rd31 h_t331 h_t131 h_rd31 hdImm.1 hs4_pc
        (h_prog.append_right.of_program_eq hs4_prog).fetch_zero)
    have hrun : run_arm64 (wZext ++ wImm ++ wMul ++ wD ++ wMsub).length s = run_arm64 1 s4 := by
      simp only [List.length_append, run_arm64_plus, wZext, wMul, wMsub, List.length_singleton]; rfl
    dsimp only; rw [hrun]
    refine ⟨hmsub.1, ?_, ?_, ?_, hmsub.2.2.2.2.1.trans hs4_prog,
            hmsub.2.2.2.2.2.trans (hdImm.2.2.2.2.2.trans (hu.2.2.2.2.2.trans (hm.2.2.2.2.2.trans hz.2.2.2.2.2)))⟩
    · rw [hmsub.2.1, show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv_addr_add_mul4]
      congr 1; congr 1; simp [wZext, wImm, wMul, wD, wMsub]; omega
    · have hq : r (.GPR tmp3) s4 = BitVec.ofNat 64 (a.toUInt32 / d).toNat := by
        rw [hdImm.2.2.2.1 tmp3 h_t1_t3.symm, hu.2.2.1, hm.2.2.2.1 tmp2 h_t1_t2.symm, hz.2.2.1, h_a,
            setWidth64_setWidth32_eq_toUInt32, hm.2.2.1]
        have ha32_lt : a.toUInt32.toNat < 2 ^ 64 := Nat.lt_trans a.toUInt32.toBitVec.isLt (by decide)
        have hm_lt : m.toNat < 2 ^ 64 := m.toBitVec.isLt
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha32_lt, Nat.mod_eq_of_lt hm_lt]
        rw [checkUdiv32Magic_sound d.toNat m.toNat a.toUInt32 hchk, uint32_div_toNat]
      have hrd4 : r (.GPR rd) s4 = BitVec.ofNat 64 a.toNat := by
        rw [hdImm.2.2.2.1 rd h_rd_t1, hu.2.2.2.1 rd h_rd_t3, hm.2.2.2.1 rd h_rd_t1, hz.2.2.2.1 rd h_rd_t2, h_a]
      rw [hmsub.2.2.1, hrd4, hq, hdImm.2.2.1]
      exact bv32_msub_div_eq_mod a d
    · intro r' h1 h2 h3 h4
      rw [hmsub.2.2.2.1 r' h1, hdImm.2.2.2.1 r' h2, hu.2.2.2.1 r' h4, hm.2.2.2.1 r' h2, hz.2.2.2.1 r' h3]

end Soundness

/-! ## 6. Compile-Time 3-Axiom Allowlist Gates -/

#trjitt_verify_axioms udiv_magic_core
#trjitt_verify_axioms checkUdiv64Magic_sound
#trjitt_verify_axioms checkUdiv64MagicAdd_sound
#trjitt_verify_axioms checkUdiv32Magic_sound
#trjitt_verify_axioms chooseUdiv64Magic_valid
#trjitt_verify_axioms chooseUdiv32Magic_valid
#trjitt_verify_axioms constDiv64_witness_10000
#trjitt_verify_axioms constDiv64_witness_3
#trjitt_verify_axioms constDiv64_witness_5
#trjitt_verify_axioms constDiv64_witness_7
#trjitt_verify_axioms constDiv64_witness_10
#trjitt_verify_axioms constDiv64_witness_100
#trjitt_verify_axioms constDiv64_witness_lamports_per_sol
#trjitt_verify_axioms constDiv32_witness_10000
#trjitt_verify_axioms constDiv32_witness_7
#trjitt_verify_axioms stepi_encodeLsrImm32
#trjitt_verify_axioms stepi_encodeLslImm32
#trjitt_verify_axioms stepi_encodeAsrImm32
#trjitt_verify_axioms emitImm64_arm64_sound
#trjitt_verify_axioms emitConstUdiv64_arm64_sound
#trjitt_verify_axioms emitConstUmod64_arm64_sound
#trjitt_verify_axioms emitConstUdiv32_arm64_sound
#trjitt_verify_axioms emitConstUmod32_arm64_sound

end Trjitt.Emit.ConstDiv
