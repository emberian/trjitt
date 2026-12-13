import Lean
import ZellicX86.Spec.Step
import Trjitt.Tactics.Core

/-!
# Metaprogrammed Symbolic Stepper & Decoder Tactic for `ZellicX86` (`Trjitt.Tactics.ZellicX86Sim`)

Custom `Lean.Elab.Tactic` and `MetaM` proof automation tailored to `ZellicX86`'s Intel SDM +
Linux 6.18 x86-64 operational semantics (`ZellicX86.Decode.decode`, `ZellicX86.exec`,
`ZellicX86.Prog.run`, `ZellicX86.Req`, `ZellicX86.instruction`, `ZellicX86.step`, `ZellicX86.run`).

All proof terms synthesized by these tactics are verified by the Lean kernel under the strict
3-axiom allowlist `[propext, Classical.choice, Quot.sound]` — ZERO `sorry`, ZERO `bv_decide`,
ZERO `native_decide`, ZERO `Lean.ofReduceBool`.

Provides:
1. `@[trjitt_x86_simp]` and `@[trjitt_x86_decode_simp]` extensible simp sets (for downstream
   encoder and JIT modules).
2. Pure-kernel `Gprs.get`/`Gprs.set` non-interference and `regOf` normalization lemmas.
3. Prefix-free byte-stream fetch (`FetchMatches`) and executable virtual-memory code-footprint
   (`BytesAt`) predicates preserved across register/RIP/RFLAGS updates.
4. Universal `Rflags` condition-code equivalence theorems for `SUB`/`CMP` and `AND`/`TEST`
   across both 32-bit and 64-bit operands (unsigned and signed comparisons).
5. `ReqAll`, `QuietOracle`, `ExecSteps`, and `ExecReach` combinators universally quantifying
   over EVERY oracle answer stream — including ALL Intel/AMD undefined-flag choices in `Req`.
6. Custom `Lean.Elab.Tactic` / `MetaM` tactics:
   - `trjitt_x86_decode`: discharges `ZellicX86.Decode.decode feat fetch = .ok inst`
   - `trjitt_x86_req`: peels `ReqAll` through `Prog.run` and `Req.ask (.undefined _)` branches
   - `trjitt_x86_step`: symbolically steps `ExecSteps prof 1 s P` and discharges GPR frames.
-/

register_simp_attr trjitt_x86_simp
register_simp_attr trjitt_x86_decode_simp

namespace Trjitt.Tactics.ZellicX86Sim

open ZellicX86 ZellicX86.Decode

/-! ## 1. Pure-Kernel `Gprs` Non-Interference & `Reg` (`Fin 16`) Lemmas -/

section GprFrame

theorem regOf_val (r : ZellicX86.Reg) : regOf r.val = r := by
  ext
  simp [regOf, Nat.mod_eq_of_lt r.isLt]

theorem regOf_lt {n : Nat} (hn : n < 16) : (regOf n).val = n := by
  simp [regOf, Nat.mod_eq_of_lt hn]

theorem regOf_0 : regOf 0 = ⟨0, by omega⟩ := rfl
theorem regOf_1 : regOf 1 = ⟨1, by omega⟩ := rfl
theorem regOf_2 : regOf 2 = ⟨2, by omega⟩ := rfl

theorem gprs_get_set_self (g : Gprs) (r : ZellicX86.Reg) (v : BitVec 64) :
    (g.set r v).get r = v := by
  rcases r with ⟨r, hr⟩
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | n + 16 => omega

theorem gprs_get_set_ne (g : Gprs) {r r' : ZellicX86.Reg} (hne : r ≠ r') (v : BitVec 64) :
    (g.set r v).get r' = g.get r' := by
  have hval : r.val ≠ r'.val := fun h => hne (Fin.ext h)
  rcases r with ⟨r, hr⟩
  rcases r' with ⟨r', hr'⟩
  dsimp only at hval
  match r, r' with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7
  | 8, 8 | 9, 9 | 10, 10 | 11, 11 | 12, 12 | 13, 13 | 14, 14 | 15, 15 =>
    exact absurd rfl hval
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 | 0, 8 | 0, 9 | 0, 10 | 0, 11 | 0, 12 | 0, 13 | 0, 14 | 0, 15
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7 | 1, 8 | 1, 9 | 1, 10 | 1, 11 | 1, 12 | 1, 13 | 1, 14 | 1, 15
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7 | 2, 8 | 2, 9 | 2, 10 | 2, 11 | 2, 12 | 2, 13 | 2, 14 | 2, 15
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7 | 3, 8 | 3, 9 | 3, 10 | 3, 11 | 3, 12 | 3, 13 | 3, 14 | 3, 15
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7 | 4, 8 | 4, 9 | 4, 10 | 4, 11 | 4, 12 | 4, 13 | 4, 14 | 4, 15
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7 | 5, 8 | 5, 9 | 5, 10 | 5, 11 | 5, 12 | 5, 13 | 5, 14 | 5, 15
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7 | 6, 8 | 6, 9 | 6, 10 | 6, 11 | 6, 12 | 6, 13 | 6, 14 | 6, 15
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 | 7, 8 | 7, 9 | 7, 10 | 7, 11 | 7, 12 | 7, 13 | 7, 14 | 7, 15
  | 8, 0 | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 | 8, 7 | 8, 9 | 8, 10 | 8, 11 | 8, 12 | 8, 13 | 8, 14 | 8, 15
  | 9, 0 | 9, 1 | 9, 2 | 9, 3 | 9, 4 | 9, 5 | 9, 6 | 9, 7 | 9, 8 | 9, 10 | 9, 11 | 9, 12 | 9, 13 | 9, 14 | 9, 15
  | 10, 0 | 10, 1 | 10, 2 | 10, 3 | 10, 4 | 10, 5 | 10, 6 | 10, 7 | 10, 8 | 10, 9 | 10, 11 | 10, 12 | 10, 13 | 10, 14 | 10, 15
  | 11, 0 | 11, 1 | 11, 2 | 11, 3 | 11, 4 | 11, 5 | 11, 6 | 11, 7 | 11, 8 | 11, 9 | 11, 10 | 11, 12 | 11, 13 | 11, 14 | 11, 15
  | 12, 0 | 12, 1 | 12, 2 | 12, 3 | 12, 4 | 12, 5 | 12, 6 | 12, 7 | 12, 8 | 12, 9 | 12, 10 | 12, 11 | 12, 13 | 12, 14 | 12, 15
  | 13, 0 | 13, 1 | 13, 2 | 13, 3 | 13, 4 | 13, 5 | 13, 6 | 13, 7 | 13, 8 | 13, 9 | 13, 10 | 13, 11 | 13, 12 | 13, 14 | 13, 15
  | 14, 0 | 14, 1 | 14, 2 | 14, 3 | 14, 4 | 14, 5 | 14, 6 | 14, 7 | 14, 8 | 14, 9 | 14, 10 | 14, 11 | 14, 12 | 14, 13 | 14, 15
  | 15, 0 | 15, 1 | 15, 2 | 15, 3 | 15, 4 | 15, 5 | 15, 6 | 15, 7 | 15, 8 | 15, 9 | 15, 10 | 15, 11 | 15, 12 | 15, 13 | 15, 14 =>
    rfl
  | n + 16, _ => omega
  | _, m + 16 => omega

theorem gprs_get_set_eq_ite (g : Gprs) (r r' : ZellicX86.Reg) (v : BitVec 64) :
    (g.set r v).get r' = if r' = r then v else g.get r' := by
  by_cases h : r' = r
  · subst h; simp [gprs_get_set_self]
  · simp [h, gprs_get_set_ne g (Ne.symm h)]

theorem gprs_set_set_self (g : Gprs) (r : ZellicX86.Reg) (v1 v2 : BitVec 64) :
    (g.set r v1).set r v2 = g.set r v2 := by
  rcases r with ⟨r, hr⟩
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | n + 16 => omega

theorem gprs_ext {g1 g2 : Gprs} (h : ∀ r : ZellicX86.Reg, g1.get r = g2.get r) : g1 = g2 := by
  cases g1; cases g2
  have h0  := h ⟨0,  by omega⟩
  have h1  := h ⟨1,  by omega⟩
  have h2  := h ⟨2,  by omega⟩
  have h3  := h ⟨3,  by omega⟩
  have h4  := h ⟨4,  by omega⟩
  have h5  := h ⟨5,  by omega⟩
  have h6  := h ⟨6,  by omega⟩
  have h7  := h ⟨7,  by omega⟩
  have h8  := h ⟨8,  by omega⟩
  have h9  := h ⟨9,  by omega⟩
  have h10 := h ⟨10, by omega⟩
  have h11 := h ⟨11, by omega⟩
  have h12 := h ⟨12, by omega⟩
  have h13 := h ⟨13, by omega⟩
  have h14 := h ⟨14, by omega⟩
  have h15 := h ⟨15, by omega⟩
  simp only [Gprs.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  rfl

theorem gprs_set_set_comm (g : Gprs) {r1 r2 : ZellicX86.Reg} (hne : r1 ≠ r2) (v1 v2 : BitVec 64) :
    (g.set r1 v1).set r2 v2 = (g.set r2 v2).set r1 v1 := by
  apply gprs_ext
  intro r
  by_cases h1 : r = r1
  · subst h1; rw [gprs_get_set_ne _ hne.symm, gprs_get_set_self, gprs_get_set_self]
  · by_cases h2 : r = r2
    · subst h2; rw [gprs_get_set_self, gprs_get_set_ne _ hne, gprs_get_set_self]
    · rw [gprs_get_set_ne _ (Ne.symm h2), gprs_get_set_ne _ (Ne.symm h1),
          gprs_get_set_ne _ (Ne.symm h1), gprs_get_set_ne _ (Ne.symm h2)]

end GprFrame

/-! ## 2. Address Arithmetic, Prefix-Free `FetchMatches`, and Code Footprint `BytesAt` -/

section CodeFootprint

theorem addr_add_zero (a : Addr) : a.add 0 = a := by
  simp [Addr.add]

theorem addr_add_add (a : Addr) (m n : Nat) : (a.add m).add n = a.add (m + n) := by
  simp only [Addr.add]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Prefix-free streaming byte-fetch predicate: `fetch i = some bs[i]` for every `i < bs.length`.
    Trailing bytes `i ≥ bs.length` are unconstrained, certifying streaming decode regardless of
    what follows in memory. -/
def FetchMatches (fetch : Nat → Option Byte) (bs : List Byte) : Prop :=
  ∀ (i : Nat) (hi : i < bs.length), fetch i = some bs[i]

theorem FetchMatches.get {fetch : Nat → Option Byte} {bs : List Byte}
    (h : FetchMatches fetch bs) (i : Nat) (hi : i < bs.length) :
    fetch i = some bs[i] :=
  h i hi

theorem FetchMatches.append_left {fetch : Nat → Option Byte} {bs1 bs2 : List Byte}
    (h : FetchMatches fetch (bs1 ++ bs2)) : FetchMatches fetch bs1 := by
  intro i hi
  have hi' : i < (bs1 ++ bs2).length := by simp; omega
  have heq := h i hi'
  simpa [List.getElem_append_left hi] using heq

/-- Virtual-memory executable code footprint: every byte `i < bs.length` at `base + i` is
    canonical, permitted for `.fetch` under `feat` and `s.cpu.pkru`, and reads as `bs[i]`. -/
def BytesAt (feat : Features) (s : State) (base : Addr) (bs : List Byte) : Prop :=
  ∀ (i : Nat) (hi : i < bs.length),
    (base.add i).canonical feat.la57 = true ∧
    (s.proc.mm.mem.check feat s.cpu.pkru .fetch (base.add i)).isNone = true ∧
    s.proc.mm.mem.readByte (base.add i) = bs[i]

theorem BytesAt.toFetchMatches {feat : Features} {s : State} {bs : List Byte}
    (h : BytesAt feat s s.cpu.rip bs) :
    FetchMatches (fetchByte feat s) bs := by
  intro i hi
  obtain ⟨hcan, hchk, hrd⟩ := h i hi
  simp [fetchByte, hcan, hchk, hrd]

theorem BytesAt.append_left {feat : Features} {s : State} {base : Addr} {bs1 bs2 : List Byte}
    (h : BytesAt feat s base (bs1 ++ bs2)) : BytesAt feat s base bs1 := by
  intro i hi
  have hi' : i < (bs1 ++ bs2).length := by simp; omega
  simpa [List.getElem_append_left hi] using h i hi'

theorem BytesAt.append_right {feat : Features} {s : State} {base : Addr} {bs1 bs2 : List Byte}
    (h : BytesAt feat s base (bs1 ++ bs2)) : BytesAt feat s (base.add bs1.length) bs2 := by
  intro i hi
  have hi' : bs1.length + i < (bs1 ++ bs2).length := by simp; omega
  have hbi := h (bs1.length + i) hi'
  have hsub : bs1.length + i - bs1.length = i := Nat.add_sub_cancel_left _ _
  rw [addr_add_add]
  simpa [List.getElem_append_right (Nat.le_add_right bs1.length i), hsub] using hbi

theorem BytesAt.slice {feat : Features} {s : State} {base : Addr} {bs1 bs2 bs3 : List Byte}
    (h : BytesAt feat s base (bs1 ++ bs2 ++ bs3)) :
    BytesAt feat s (base.add bs1.length) bs2 := by
  rw [List.append_assoc] at h
  exact (h.append_right).append_left

theorem BytesAt.of_same_mem_pkru {feat : Features} {s1 s2 : State} {base : Addr} {bs : List Byte}
    (h : BytesAt feat s1 base bs)
    (hmem : s2.proc.mm.mem = s1.proc.mm.mem)
    (hpk : s2.cpu.pkru = s1.cpu.pkru) :
    BytesAt feat s2 base bs := by
  intro i hi
  rw [hmem, hpk]
  exact h i hi

theorem BytesAt.modCpu_same_pkru {feat : Features} {s : State} {base : Addr} {bs : List Byte}
    {f : Cpu → Cpu} (hpk : (f s.cpu).pkru = s.cpu.pkru)
    (h : BytesAt feat s base bs) :
    BytesAt feat (s.modCpu f) base bs :=
  h.of_same_mem_pkru rfl hpk

theorem BytesAt.canonical_at {feat : Features} {s : State} {base : Addr} {bs : List Byte}
    (h : BytesAt feat s base bs) {i : Nat} (hi : i < bs.length) :
    (base.add i).canonical feat.la57 = true :=
  (h i hi).1

end CodeFootprint

/-! ## 3. Pure-Kernel `Rflags` Condition-Code Equivalence Lemmas (Zero `bv_decide`) -/

section FlagBridge

theorem bitvec_sub_eq_zero_iff {w : Nat} (x y : BitVec w) :
    ((x - y) == (0 : BitVec w)) = (x == y) := by
  cases h : (x == y) with
  | true =>
    have heq : x = y := beq_iff_eq.mp h
    subst heq; simp
  | false =>
    have hne : x ≠ y := beq_eq_false_iff_ne.mp h
    rw [beq_eq_false_iff_ne]
    intro h0
    have heq : x = y := by
      calc x = (x - y) + y := (BitVec.sub_add_cancel x y).symm
           _ = (0 : BitVec w) + y := by rw [h0]
           _ = y := by simp
    exact hne heq

theorem borrowSub_false_iff {w : Nat} (x y : BitVec w) :
    borrowSub x y false = decide (x.toNat < y.toNat) := by
  simp [borrowSub, Bool.toNat]

theorem rflags_cond_e_sub {w : Nat} (x y : BitVec w) (f : Rflags) :
    (f.arith (x - y) (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false)).cond 4 =
      (x == y) := by
  simp only [Rflags.cond, Rflags.arith]
  exact bitvec_sub_eq_zero_iff x y

theorem rflags_cond_ne_sub {w : Nat} (x y : BitVec w) (f : Rflags) :
    (f.arith (x - y) (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false)).cond 5 =
      (x != y) := by
  simp only [Rflags.cond, Rflags.arith, bne]
  rw [bitvec_sub_eq_zero_iff x y]

theorem rflags_cond_b_sub {w : Nat} (x y : BitVec w) (f : Rflags) :
    (f.arith (x - y) (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false)).cond 2 =
      decide (x.toNat < y.toNat) := by
  simp [Rflags.cond, Rflags.arith, borrowSub, Bool.toNat]

theorem rflags_cond_ae_sub {w : Nat} (x y : BitVec w) (f : Rflags) :
    (f.arith (x - y) (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false)).cond 3 =
      decide (y.toNat ≤ x.toNat) := by
  simp only [Rflags.cond, Rflags.arith, borrowSub, Bool.toNat, Nat.add_zero]
  by_cases h : x.toNat < y.toNat
  · have h2 : ¬ (y.toNat ≤ x.toNat) := by omega
    simp [h, h2]
  · have h2 : y.toNat ≤ x.toNat := by omega
    simp [h, h2]

theorem rflags_cond_be_sub {w : Nat} (x y : BitVec w) (f : Rflags) :
    (f.arith (x - y) (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false)).cond 6 =
      decide (x.toNat ≤ y.toNat) := by
  simp only [Rflags.cond, Rflags.arith, borrowSub, Bool.toNat, Nat.add_zero]
  rw [bitvec_sub_eq_zero_iff x y]
  by_cases hlt : x.toNat < y.toNat
  · have hle : x.toNat ≤ y.toNat := by omega
    simp [hlt, hle]
  · by_cases heq : x = y
    · subst heq; simp
    · have hneq : (x == y) = false := beq_eq_false_iff_ne.mpr heq
      have hgt : ¬ (x.toNat ≤ y.toNat) := by
        intro hle
        have : x.toNat = y.toNat := by omega
        exact heq (BitVec.eq_of_toNat_eq this)
      simp [hlt, hneq, hgt]

theorem rflags_cond_a_sub {w : Nat} (x y : BitVec w) (f : Rflags) :
    (f.arith (x - y) (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false)).cond 7 =
      decide (y.toNat < x.toNat) := by
  have hbe := rflags_cond_be_sub x y f
  simp only [Rflags.cond] at hbe ⊢
  rw [hbe]
  by_cases h : x.toNat ≤ y.toNat
  · have h2 : ¬ (y.toNat < x.toNat) := by omega
    simp [h, h2]
  · have h2 : y.toNat < x.toNat := by omega
    simp [h, h2]

private theorem bitvec_msb_eq_decide {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.msb = decide (2 ^ (w - 1) ≤ x.toNat) := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv => lhs; rw [show w = (w - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have htoInt : x.toInt = if x.toNat < 2 ^ (w - 1) then (x.toNat : Int) else (x.toNat : Int) - ((2 ^ w : Nat) : Int) := by
    rw [BitVec.toInt]
    by_cases h : x.toNat < 2 ^ (w - 1)
    · have h2 : 2 * x.toNat < 2 ^ w := by omega
      simp only [h, h2, ↓reduceIte]
    · have h2 : ¬ (2 * x.toNat < 2 ^ w) := by omega
      simp only [h, h2, ↓reduceIte]
  rw [BitVec.msb_eq_toInt, htoInt]
  have hlt : x.toNat < 2 ^ w := x.isLt
  by_cases h : x.toNat < 2 ^ (w - 1)
  · have hge : ¬ (2 ^ (w - 1) ≤ x.toNat) := by omega
    have hnn : ¬ ((x.toNat : Int) < 0) := by omega
    simp only [h, hge, hnn, ↓reduceIte, decide_false]
  · have hge : 2 ^ (w - 1) ≤ x.toNat := by omega
    have hneg : (x.toNat : Int) - ((2 ^ w : Nat) : Int) < 0 := by omega
    simp only [h, hge, hneg, ↓reduceIte, decide_true]

/-- Pure-kernel proof of x86 signed `<` (`SF ≠ OF` after `x - y`) for arbitrary width `w > 0`. -/
theorem rflags_cond_l_sub {w : Nat} (hw : 0 < w) (x y : BitVec w) (f : Rflags) :
    (f.arith (x - y) (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false)).cond 12 =
      decide (x.toInt < y.toInt) := by
  simp only [Rflags.cond, Rflags.arith, overflowSub]
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv => lhs; rw [show w = (w - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hxlt := x.isLt
  have hylt := y.isLt
  have hsubNat : (x - y).toNat = (x.toNat + (2 ^ w - y.toNat)) % 2 ^ w := by
    rw [BitVec.toNat_sub, Nat.add_comm]
  cases hx : x.msb with
  | false =>
    have hx_n : x.toNat < 2 ^ (w - 1) := by
      rw [bitvec_msb_eq_decide hw] at hx; simp at hx; exact hx
    have hx_i : x.toInt = (x.toNat : Int) := by
      simp [BitVec.toInt, show 2 * x.toNat < 2 ^ w by omega]
    cases hy : y.msb with
    | false =>
      have hy_n : y.toNat < 2 ^ (w - 1) := by
        rw [bitvec_msb_eq_decide hw] at hy; simp at hy; exact hy
      have hy_i : y.toInt = (y.toNat : Int) := by
        simp [BitVec.toInt, show 2 * y.toNat < 2 ^ w by omega]
      simp only [bne_self_eq_false, Bool.false_and, Bool.bne_false]
      rw [bitvec_msb_eq_decide hw, hsubNat, hx_i, hy_i]
      by_cases hxy : x.toNat < y.toNat
      · have hmod : (x.toNat + (2 ^ w - y.toNat)) % 2 ^ w = x.toNat + 2 ^ w - y.toNat := by
          have : x.toNat + (2 ^ w - y.toNat) < 2 ^ w := by omega
          rw [Nat.mod_eq_of_lt this]; omega
        rw [hmod]
        have h1 : 2 ^ (w - 1) ≤ x.toNat + 2 ^ w - y.toNat := by omega
        have h2 : (x.toNat : Int) < (y.toNat : Int) := by omega
        simp [h1, h2]
      · have hmod : (x.toNat + (2 ^ w - y.toNat)) % 2 ^ w = x.toNat - y.toNat := by
          have heq : x.toNat + (2 ^ w - y.toNat) = (x.toNat - y.toNat) + 2 ^ w := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have h1 : ¬ (2 ^ (w - 1) ≤ x.toNat - y.toNat) := by omega
        have h2 : ¬ ((x.toNat : Int) < (y.toNat : Int)) := by omega
        simp [h1, h2]
    | true =>
      have hy_n : 2 ^ (w - 1) ≤ y.toNat := by
        rw [bitvec_msb_eq_decide hw] at hy; simp at hy; exact hy
      have hy_i : y.toInt = (y.toNat : Int) - ((2 ^ w : Nat) : Int) := by
        rw [BitVec.toInt]; simp only [show ¬ (2 * y.toNat < 2 ^ w) by omega, ↓reduceIte]
      have hge : ¬ (x.toInt < y.toInt) := by rw [hx_i, hy_i]; omega
      simp [hge]
  | true =>
    have hx_n : 2 ^ (w - 1) ≤ x.toNat := by
      rw [bitvec_msb_eq_decide hw] at hx; simp at hx; exact hx
    have hx_i : x.toInt = (x.toNat : Int) - ((2 ^ w : Nat) : Int) := by
      rw [BitVec.toInt]; simp only [show ¬ (2 * x.toNat < 2 ^ w) by omega, ↓reduceIte]
    cases hy : y.msb with
    | false =>
      have hy_n : y.toNat < 2 ^ (w - 1) := by
        rw [bitvec_msb_eq_decide hw] at hy; simp at hy; exact hy
      have hy_i : y.toInt = (y.toNat : Int) := by
        simp [BitVec.toInt, show 2 * y.toNat < 2 ^ w by omega]
      have hlt : x.toInt < y.toInt := by rw [hx_i, hy_i]; omega
      cases (x - y).msb <;> simp [hlt]
    | true =>
      have hy_n : 2 ^ (w - 1) ≤ y.toNat := by
        rw [bitvec_msb_eq_decide hw] at hy; simp at hy; exact hy
      have hy_i : y.toInt = (y.toNat : Int) - ((2 ^ w : Nat) : Int) := by
        rw [BitVec.toInt]; simp only [show ¬ (2 * y.toNat < 2 ^ w) by omega, ↓reduceIte]
      simp only [bne_self_eq_false, Bool.false_and, Bool.bne_false]
      rw [bitvec_msb_eq_decide hw, hsubNat, hx_i, hy_i]
      by_cases hxy : x.toNat < y.toNat
      · have hmod : (x.toNat + (2 ^ w - y.toNat)) % 2 ^ w = x.toNat + 2 ^ w - y.toNat := by
          have : x.toNat + (2 ^ w - y.toNat) < 2 ^ w := by omega
          rw [Nat.mod_eq_of_lt this]; omega
        rw [hmod]
        have h1 : 2 ^ (w - 1) ≤ x.toNat + 2 ^ w - y.toNat := by omega
        have h2 : (x.toNat : Int) - ((2 ^ w : Nat) : Int) < (y.toNat : Int) - ((2 ^ w : Nat) : Int) := by omega
        simp only [h1, h2, decide_true]
      · have hmod : (x.toNat + (2 ^ w - y.toNat)) % 2 ^ w = x.toNat - y.toNat := by
          have heq : x.toNat + (2 ^ w - y.toNat) = (x.toNat - y.toNat) + 2 ^ w := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have h1 : ¬ (2 ^ (w - 1) ≤ x.toNat - y.toNat) := by omega
        have h2 : ¬ ((x.toNat : Int) - ((2 ^ w : Nat) : Int) < (y.toNat : Int) - ((2 ^ w : Nat) : Int)) := by omega
        simp only [h1, h2, decide_false]

theorem rflags_cond_ge_sub {w : Nat} (hw : 0 < w) (x y : BitVec w) (f : Rflags) :
    (f.arith (x - y) (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false)).cond 13 =
      decide (y.toInt ≤ x.toInt) := by
  have hl := rflags_cond_l_sub hw x y f
  simp only [Rflags.cond, Rflags.arith] at hl ⊢
  have hnot : ((x - y).msb == overflowSub x y (x - y)) = !((x - y).msb != overflowSub x y (x - y)) := by
    cases (x - y).msb <;> cases overflowSub x y (x - y) <;> rfl
  rw [hnot, hl]
  by_cases h : x.toInt < y.toInt
  · have h2 : ¬ (y.toInt ≤ x.toInt) := by omega
    simp [h, h2]
  · have h2 : y.toInt ≤ x.toInt := by omega
    simp [h, h2]

theorem rflags_cond_le_sub {w : Nat} (hw : 0 < w) (x y : BitVec w) (f : Rflags) :
    (f.arith (x - y) (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false)).cond 14 =
      decide (x.toInt ≤ y.toInt) := by
  have hl := rflags_cond_l_sub hw x y f
  have he := rflags_cond_e_sub x y f
  simp only [Rflags.cond] at hl he ⊢
  rw [he, hl]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hneq : (x == y) = false := beq_eq_false_iff_ne.mpr hxy
    have hineq : x.toInt ≠ y.toInt := fun h => hxy (BitVec.eq_of_toInt_eq h)
    rw [hneq, Bool.false_or]
    by_cases hlt : x.toInt < y.toInt
    · have hle : x.toInt ≤ y.toInt := by omega
      simp [hlt, hle]
    · have hle : ¬ (x.toInt ≤ y.toInt) := by omega
      simp [hlt, hle]

theorem rflags_cond_g_sub {w : Nat} (hw : 0 < w) (x y : BitVec w) (f : Rflags) :
    (f.arith (x - y) (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false)).cond 15 =
      decide (y.toInt < x.toInt) := by
  have hle := rflags_cond_le_sub hw x y f
  simp only [Rflags.cond] at hle ⊢
  rw [hle]
  by_cases h : x.toInt ≤ y.toInt
  · have h2 : ¬ (y.toInt < x.toInt) := by omega
    simp [h, h2]
  · have h2 : y.toInt < x.toInt := by omega
    simp [h, h2]

theorem rflags_cond_ne_test {w : Nat} (x y : BitVec w) (f : Rflags) (af : Bool) :
    (f.arith (x &&& y) false false af).cond 5 = ((x &&& y) != 0#w) := by
  simp [Rflags.cond, Rflags.arith, bne]

theorem rflags_cond_e_test {w : Nat} (x y : BitVec w) (f : Rflags) (af : Bool) :
    (f.arith (x &&& y) false false af).cond 4 = ((x &&& y) == 0#w) := by
  simp [Rflags.cond, Rflags.arith]

end FlagBridge

/-! ## 4. Universal `ReqAll`, `QuietOracle`, `ExecSteps`, and `ExecReach` -/

section ReqAndRun

/-- Universal postcondition predicate on `ZellicX86.Req α`: holds iff EVERY possible sequence
    of answers to every `Request` issued by the program (including ALL Intel/AMD undefined flag
    bits!) satisfies `P`. -/
inductive ReqAll {α : Type} (P : α → Prop) : Req α → Prop where
  | pure {a : α} : P a → ReqAll P (.pure a)
  | ask {r : Request} {k : r.Answer → Req α} :
      (∀ ans : r.Answer, ReqAll P (k ans)) → ReqAll P (.ask r k)

theorem ReqAll_pure_iff {α : Type} {P : α → Prop} {a : α} :
    ReqAll P (.pure a) ↔ P a :=
  ⟨fun h => by cases h with | pure hp => exact hp, fun hp => .pure hp⟩

theorem ReqAll_ask_iff {α : Type} {P : α → Prop} {r : Request} {k : r.Answer → Req α} :
    ReqAll P (.ask r k) ↔ ∀ ans : r.Answer, ReqAll P (k ans) :=
  ⟨fun h => by cases h with | ask hk => exact hk, fun hk => .ask hk⟩

theorem ReqAll.runStream {α : Type} {P : α → Prop} {req : Req α}
    (h : ReqAll P req) (o : Oracle) (t : Nat) :
    P (req.runStream o t).1 := by
  induction h generalizing t with
  | pure hp => exact hp
  | ask _ ih => exact ih (o t _) (t + 1)

theorem ReqAll.mono {α : Type} {P Q : α → Prop} {req : Req α}
    (h : ReqAll P req) (himp : ∀ a, P a → Q a) : ReqAll Q req := by
  induction h with
  | pure hp => exact .pure (himp _ hp)
  | ask _ ih => exact .ask (fun ans => ih ans)

theorem ReqAll.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {m : Req α} {f : α → Req β}
    (hm : ReqAll P m) (hf : ∀ a, P a → ReqAll Q (f a)) :
    ReqAll Q (m.bind f) := by
  induction hm with
  | pure hp => exact hf _ hp
  | ask _ ih => exact .ask (fun ans => ih ans)

/-- An undisturbed single-threaded Linux environment oracle: no external signals, ptrace writes,
    or kernel preemption events arrive between instructions. ALL processor-internal requests
    (`Request.undefined w`, `Request.pick n`, etc.) remain 100% unconstrained and universally
    quantified! -/
def QuietOracle (o : Oracle) : Prop :=
  ∀ (t cpus : Nat), (o t (.between cpus)).val = []

/-- Universal `n`-step execution predicate over `ZellicX86.run`: for EVERY quiet oracle `o`
    (all undefined-flag combinations!) and EVERY stream position `t`, running `n` steps from `s`
    stays `.running` with zero syscall events and reaches a state satisfying `P`. -/
def ExecSteps (prof : Profile) (n : Nat) (s : State) (P : State → Prop) : Prop :=
  ∀ (o : Oracle), QuietOracle o → ∀ (t : Nat),
    ∃ s' t', ZellicX86.run prof o n s t = (.running s', [], t') ∧ P s'

/-- Universal multi-step reachability predicate over `ZellicX86.run` (existential step count,
    permitting value-dependent fast/slow internal branches such as guarded `#DE`-free `IDIV`). -/
def ExecReach (prof : Profile) (s : State) (P : State → Prop) : Prop :=
  ∀ (o : Oracle), QuietOracle o → ∀ (t : Nat),
    ∃ n s' t', ZellicX86.run prof o n s t = (.running s', [], t') ∧ P s'

theorem ExecSteps.zero {prof : Profile} {s : State} {P : State → Prop} (hp : P s) :
    ExecSteps prof 0 s P :=
  fun _ _ t => ⟨s, t, rfl, hp⟩

theorem ExecSteps.mono {prof : Profile} {n : Nat} {s : State} {P Q : State → Prop}
    (h : ExecSteps prof n s P) (himp : ∀ s', P s' → Q s') : ExecSteps prof n s Q := by
  intro o ho t
  obtain ⟨s', t', hrun, hp⟩ := h o ho t
  exact ⟨s', t', hrun, himp s' hp⟩

theorem run_add (prof : Profile) (o : Oracle) :
    ∀ (n1 n2 : Nat) (s : State) (t : Nat) (s1 : State) (t1 : Nat),
      ZellicX86.run prof o n1 s t = (.running s1, [], t1) →
      ZellicX86.run prof o (n1 + n2) s t = ZellicX86.run prof o n2 s1 t1
  | 0, n2, s, t, s1, t1, h => by
    simp only [ZellicX86.run, Prod.mk.injEq, Status.running.injEq] at h
    obtain ⟨rfl, _, rfl⟩ := h
    simp
  | n1 + 1, n2, s, t, s1, t1, h => by
    rw [Nat.succ_add]
    simp only [ZellicX86.run] at h ⊢
    cases hst : (ZellicX86.step prof s).runStream o t with
    | mk sr t' =>
      cases sr with
      | stopped out => simp [hst] at h
      | running s' ev =>
        simp only [hst] at h ⊢
        cases hrem : ZellicX86.run prof o n1 s' t' with
        | mk st2 rem =>
          cases rem with
          | mk evs t2 =>
            simp only [hrem, Prod.mk.injEq] at h
            obtain ⟨hst2, hevs, ht2⟩ := h
            subst hst2; subst ht2
            have hev_nil : ev.toList = [] ∧ evs = [] := List.append_eq_nil_iff.mp hevs
            have hrun1 : ZellicX86.run prof o n1 s' t' = (.running s1, [], t2) := by
              rw [hrem, hev_nil.2]
            rw [run_add prof o n1 n2 s' t' s1 t2 hrun1]
            cases ZellicX86.run prof o n2 s1 t2 with
            | mk stf rf =>
              cases rf with
              | mk evsf tf => simp [hev_nil.1]

theorem ExecSteps.trans {prof : Profile} {n1 n2 : Nat} {s : State} {P Q : State → Prop}
    (h1 : ExecSteps prof n1 s P) (h2 : ∀ s', P s' → ExecSteps prof n2 s' Q) :
    ExecSteps prof (n1 + n2) s Q := by
  intro o ho t
  obtain ⟨s1, t1, hr1, hp1⟩ := h1 o ho t
  obtain ⟨s2, t2, hr2, hq2⟩ := h2 s1 hp1 o ho t1
  exact ⟨s2, t2, (run_add prof o n1 n2 s t s1 t1 hr1).trans hr2, hq2⟩

theorem ExecReach.of_steps {prof : Profile} {n : Nat} {s : State} {P : State → Prop}
    (h : ExecSteps prof n s P) : ExecReach prof s P := by
  intro o ho t
  obtain ⟨s', t', hr, hp⟩ := h o ho t
  exact ⟨n, s', t', hr, hp⟩

theorem ExecReach.refl {prof : Profile} {s : State} {P : State → Prop} (hp : P s) :
    ExecReach prof s P :=
  ExecReach.of_steps (ExecSteps.zero hp)

theorem ExecReach.mono {prof : Profile} {s : State} {P Q : State → Prop}
    (h : ExecReach prof s P) (himp : ∀ s', P s' → Q s') : ExecReach prof s Q := by
  intro o ho t
  obtain ⟨n, s', t', hr, hp⟩ := h o ho t
  exact ⟨n, s', t', hr, himp s' hp⟩

theorem ExecReach.trans {prof : Profile} {s : State} {P Q : State → Prop}
    (h1 : ExecReach prof s P) (h2 : ∀ s', P s' → ExecReach prof s' Q) :
    ExecReach prof s Q := by
  intro o ho t
  obtain ⟨n1, s1, t1, hr1, hp1⟩ := h1 o ho t
  obtain ⟨n2, s2, t2, hr2, hq2⟩ := h2 s1 hp1 o ho t1
  exact ⟨n1 + n2, s2, t2, (run_add prof o n1 n2 s t s1 t1 hr1).trans hr2, hq2⟩

/-- Core single-step bridge from `ZellicX86.Decode.decode` + `ReqAll` on `Prog.run` directly to
    `ExecSteps prof 1 s P` over `ZellicX86.step` and `ZellicX86.run`! -/
theorem ExecSteps.one_of_decode {prof : Profile} {s : State} {inst : Inst} {P : State → Prop}
    (htf : s.cpu.rflags.tf = false)
    (hdec : Decode.decode prof.feat (fetchByte prof.feat s) = .ok inst)
    (hreq : ReqAll (fun r => ∃ s', r = .ok .next s' ∧ P s')
      ((exec prof inst).run prof.feat prof.linux.splitLock
        (s.modCpu fun c => { c with rip := c.rip.add inst.len, rflags := { c.rflags with rf := false } }))) :
    ExecSteps prof 1 s P := by
  intro o ho t
  have hstep : (ZellicX86.step prof s).runStream o t =
      (ZellicX86.instruction prof s).runStream o (t + 1) := by
    simp only [ZellicX86.step, Bind.bind, Req.bind, Req.request, Req.runStream, ho t prof.cpus, envEvents]
  have hinst : ZellicX86.instruction prof s =
      ((exec prof inst).run prof.feat prof.linux.splitLock
        (s.modCpu fun c => { c with rip := c.rip.add inst.len, rflags := { c.rflags with rf := false } })).bind
        (fun r => match r with
          | .ok .next s₂ => .pure (.running s₂ none)
          | .ok .syscall s₂ => syscall prof s₂
          | .ok .again s₂ =>
            if readBytes s₂.proc.mm.mem s.cpu.rip inst.len = readBytes s.proc.mm.mem s.cpu.rip inst.len then
              .pure (.running (s₂.modCpu fun c => { c with rip := s.cpu.rip }) none)
            else .pure (.stopped (.notModelled (.feature "string instruction storing into its own bytes")))
          | .exception e => raiseException prof (exceptionState s (s.modCpu fun c => { c with rip := c.rip.add inst.len, rflags := { c.rflags with rf := false } }) e) e
          | .notModelled w => .pure (.stopped (.notModelled w))) := by
    unfold ZellicX86.instruction
    simp only [htf, Bool.false_eq_true, ↓reduceIte, hdec]
    rfl
  have hall : ReqAll (fun sr => ∃ s', sr = .running s' none ∧ P s') (ZellicX86.instruction prof s) := by
    rw [hinst]
    refine hreq.bind ?_
    rintro r ⟨s', rfl, hp⟩
    exact ReqAll.pure ⟨s', rfl, hp⟩
  have hres := hall.runStream o (t + 1)
  obtain ⟨s', hsr, hp⟩ := hres
  refine ⟨s', ((ZellicX86.instruction prof s).runStream o (t + 1)).2, ?_, hp⟩
  simp only [ZellicX86.run, hstep]
  cases hpair : (ZellicX86.instruction prof s).runStream o (t + 1) with
  | mk sr t' =>
    rw [hpair] at hsr
    dsimp only at hsr
    subst hsr
    simp

/-- Convenience wrapper for single-instruction stepping with `BytesAt` code footprint. -/
theorem ExecSteps.one_of_bytesAt {prof : Profile} {s : State} {bs : List Byte} {inst : Inst}
    {P : State → Prop}
    (htf : s.cpu.rflags.tf = false)
    (hbytes : BytesAt prof.feat s s.cpu.rip bs)
    (hdec : ∀ (fetch : Nat → Option Byte), FetchMatches fetch bs → Decode.decode prof.feat fetch = .ok inst)
    (hreq : ReqAll (fun r => ∃ s', r = .ok .next s' ∧ P s')
      ((exec prof inst).run prof.feat prof.linux.splitLock
        (s.modCpu fun c => { c with rip := c.rip.add inst.len, rflags := { c.rflags with rf := false } }))) :
    ExecSteps prof 1 s P :=
  ExecSteps.one_of_decode htf (hdec (fetchByte prof.feat s) hbytes.toFetchMatches) hreq

end ReqAndRun

/-! ## 5. Decoder Helper Lemmas for Parameterized Registers & Little-Endian Words -/

section DecodeHelpers

/-- Unfold `Decode.next >>= f` cleanly for any byte `b` fetched at `pos < 15`. -/
theorem D_bind_next {α : Type} (f : Nat → D α) (fetch : Nat → Option Byte)
    (pos : Nat) (hpos : pos < 15) (b : Byte) (hb : fetch pos = some b) :
    (Decode.next >>= f) fetch pos = f b.toNat fetch (pos + 1) := by
  simp only [Bind.bind, Decode.next, hpos, ↓reduceIte, hb]

/-- Evaluate `pure a : D α` at `(fetch, pos)`. -/
theorem D_pure {α : Type} (a : α) (fetch : Nat → Option Byte) (pos : Nat) :
    (pure a : D α) fetch pos = .ok (a, pos) := rfl

/-- Evaluate `(pure a >>= f : D β)` at `(fetch, pos)`. -/
theorem D_bind_pure {α β : Type} (a : α) (f : α → D β) (fetch : Nat → Option Byte) (pos : Nat) :
    ((pure a : D α) >>= f) fetch pos = f a fetch pos := rfl

/-- Evaluate `(x >>= f : D β)` at `(fetch, pos)`. -/
theorem D_bind_eval {α β : Type} (x : D α) (f : α → D β) (fetch : Nat → Option Byte) (pos : Nat) :
    (x >>= f) fetch pos =
      match x fetch pos with
      | .ok (a, j) => f a fetch j
      | .error e => .error e := rfl

/-- Evaluate `Decode.pos` at `(fetch, pos)`. -/
theorem D_pos (fetch : Nat → Option Byte) (pos : Nat) :
    Decode.pos fetch pos = .ok (pos, pos) := rfl

/-- Evaluate 1-byte `Decode.readLE 1` directly through `Decode.next`. -/
theorem readLE_1 (fetch : Nat → Option Byte) (pos : Nat) :
    Decode.readLE 1 fetch pos =
      match Decode.next fetch pos with
      | .ok (a, j) => .ok (a, j)
      | .error e => .error e := by
  simp only [Decode.readLE, D_bind_eval, D_pure, Nat.mul_zero, Nat.add_zero]
  cases Decode.next fetch pos <;> rfl

theorem pfx_w_zero (osz : Bool) : Pfx.w { osz := osz, rex := 0 } = false := by simp [Pfx.w]
theorem pfx_r_zero (osz : Bool) : Pfx.r { osz := osz, rex := 0 } = 0 := by simp [Pfx.r]
theorem pfx_x_zero (osz : Bool) : Pfx.x { osz := osz, rex := 0 } = 0 := by simp [Pfx.x]
theorem pfx_b_zero (osz : Bool) : Pfx.b { osz := osz, rex := 0 } = 0 := by simp [Pfx.b]
theorem pfx_w_default : Pfx.w ({} : Pfx) = false := by simp [Pfx.w]
theorem pfx_r_default : Pfx.r ({} : Pfx) = 0 := by simp [Pfx.r]
theorem pfx_x_default : Pfx.x ({} : Pfx) = 0 := by simp [Pfx.x]
theorem pfx_b_default : Pfx.b ({} : Pfx) = 0 := by simp [Pfx.b]

/-- Fast one-byte opcode bridge: bypasses VEX/EVEX/0F/APX dispatch directly to `Decode.finish`. -/
theorem decode_oneByte (feat : Features) (fetch : Nat → Option Byte) (p : Pfx) (opc pos : Nat)
    (hp : Decode.prefixes 16 {} fetch 0 = .ok ((p, opc), pos))
    (hne : opc ≠ 0x0F ∧ opc ≠ 0xC4 ∧ opc ≠ 0xC5 ∧ opc ≠ 0x62 ∧ opc ≠ 0xD5) :
    Decode.decode feat fetch =
      match Decode.finish feat p false 0 opc (Decode.oneByte opc) fetch pos with
      | .ok (i, _) => .ok i
      | .error .ud => .ud
      | .error .gp => .gp
      | .error (.pf o) => .pf o
      | .error (.nm map o) => .nm map o := by
  simp only [Decode.decode, Decode.decodeInst, D_bind_eval, hp,
             hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2,
             false_or, false_and, ↓reduceIte]
  rfl

/-- Fast two-byte (`0x0F`) opcode bridge: bypasses `0x38`/`0x3A`/VEX/EVEX dispatch directly to `Decode.finish`. -/
theorem decode_twoByte (feat : Features) (fetch : Nat → Option Byte) (p : Pfx) (pos : Nat)
    (b2 : Byte)
    (hp : Decode.prefixes 16 {} fetch 0 = .ok ((p, 0x0F), pos))
    (hpos : pos < 15) (hb2 : fetch pos = some b2)
    (hne : b2.toNat ≠ 0x38 ∧ b2.toNat ≠ 0x3A) :
    Decode.decode feat fetch =
      match Decode.finish feat p false 0x0F b2.toNat (Decode.twoByte b2.toNat) fetch (pos + 1) with
      | .ok (i, _) => .ok i
      | .error .ud => .ud
      | .error .gp => .gp
      | .error (.pf o) => .pf o
      | .error (.nm map o) => .nm map o := by
  simp only [Decode.decode, Decode.decodeInst, D_bind_eval, hp, ↓reduceIte,
             Decode.next, hpos, hb2, hne.1, hne.2]
  rfl

/-- Fast one-byte opcode bridge for a concrete `Byte` literal. -/
theorem decode_oneByte_byte (feat : Features) (fetch : Nat → Option Byte) (p : Pfx) (opc : Byte) (pos : Nat)
    (hp : Decode.prefixes 16 {} fetch 0 = .ok ((p, opc.toNat), pos))
    (hne : opc.toNat ≠ 0x0F ∧ opc.toNat ≠ 0xC4 ∧ opc.toNat ≠ 0xC5 ∧ opc.toNat ≠ 0x62 ∧ opc.toNat ≠ 0xD5) :
    Decode.decode feat fetch =
      match Decode.finish feat p false 0 opc.toNat (Decode.oneByte opc.toNat) fetch pos with
      | .ok (i, _) => .ok i
      | .error .ud => .ud
      | .error .gp => .gp
      | .error (.pf o) => .pf o
      | .error (.nm map o) => .nm map o :=
  decode_oneByte feat fetch p opc.toNat pos hp hne

/-- Fast two-byte (`0x0F`) opcode bridge for concrete `Byte` literals. -/
theorem decode_twoByte_byte (feat : Features) (fetch : Nat → Option Byte) (p : Pfx) (pos : Nat) (b2 : Byte)
    (hp : Decode.prefixes 16 {} fetch 0 = .ok ((p, (0x0F#8 : Byte).toNat), pos))
    (hpos : pos < 15) (hb2 : fetch pos = some b2)
    (hne : b2.toNat ≠ 0x38 ∧ b2.toNat ≠ 0x3A) :
    Decode.decode feat fetch =
      match Decode.finish feat p false 0x0F b2.toNat (Decode.twoByte b2.toNat) fetch (pos + 1) with
      | .ok (i, _) => .ok i
      | .error .ud => .ud
      | .error .gp => .gp
      | .error (.pf o) => .pf o
      | .error (.nm map o) => .nm map o :=
  decode_twoByte feat fetch p pos b2 hp hpos hb2 hne

/-- Single-step helper for `Decode.prefixes` on a REX byte (`0x40 ≤ b < 0x50`). -/
private theorem prefixes_step_rex (fuel : Nat) (p : Pfx) (fetch : Nat → Option Byte)
    (pos : Nat) (hpos : pos < 15) (b : Byte)
    (hb : fetch pos = some b) (hrex : 0x40 ≤ b.toNat ∧ b.toNat < 0x50) :
    Decode.prefixes (fuel + 1) p fetch pos = Decode.prefixes fuel { p with rex := b.toNat } fetch (pos + 1) := by
  rw [Decode.prefixes, D_bind_next _ fetch pos hpos b hb]
  have hmatch :
      (match b.toNat with
       | 0x66 => Decode.prefixes fuel { p with osz := true, rex := 0 }
       | 0x67 => Decode.prefixes fuel { p with asz := true, rex := 0 }
       | 0xF0 => Decode.prefixes fuel { p with lock := true, rex := 0 }
       | 0xF2 => Decode.prefixes fuel { p with rep := 0xF2, rex := 0 }
       | 0xF3 => Decode.prefixes fuel { p with rep := 0xF3, rex := 0 }
       | 0x26 => Decode.prefixes fuel { p with rex := 0 }
       | 0x2E => Decode.prefixes fuel { p with rex := 0 }
       | 0x36 => Decode.prefixes fuel { p with rex := 0 }
       | 0x3E => Decode.prefixes fuel { p with rex := 0 }
       | 0x64 => Decode.prefixes fuel { p with seg := some .fs, rex := 0 }
       | 0x65 => Decode.prefixes fuel { p with seg := some .gs, rex := 0 }
       | _ => if 0x40 ≤ b.toNat ∧ b.toNat < 0x50 then Decode.prefixes fuel { p with rex := b.toNat } else pure (p, b.toNat)) =
      Decode.prefixes fuel { p with rex := b.toNat } := by
    split
    all_goals first | omega | simp only [hrex, and_self, ↓reduceIte]
  exact congrFun (congrFun hmatch fetch) (pos + 1)

/-- Single-step helper for `Decode.prefixes` on `0x66` (operand-size prefix). -/
private theorem prefixes_step_66 (fuel : Nat) (p : Pfx) (fetch : Nat → Option Byte)
    (pos : Nat) (hpos : pos < 15) (hb : fetch pos = some 0x66#8) :
    Decode.prefixes (fuel + 1) p fetch pos =
      Decode.prefixes fuel { p with osz := true, rex := 0 } fetch (pos + 1) := by
  rw [Decode.prefixes, D_bind_next _ fetch pos hpos 0x66#8 hb]
  rfl

/-- Single-step helper for `Decode.prefixes` exiting on a non-prefix opcode byte `opc`. -/
private theorem prefixes_step_opc (fuel : Nat) (p : Pfx) (fetch : Nat → Option Byte)
    (pos : Nat) (hpos : pos < 15) (opc : Byte) (hb : fetch pos = some opc)
    (hopc : opc.toNat ≠ 0x66 ∧ opc.toNat ≠ 0x67 ∧ opc.toNat ≠ 0xF0 ∧
            opc.toNat ≠ 0xF2 ∧ opc.toNat ≠ 0xF3 ∧ opc.toNat ≠ 0x26 ∧
            opc.toNat ≠ 0x2E ∧ opc.toNat ≠ 0x36 ∧ opc.toNat ≠ 0x3E ∧
            opc.toNat ≠ 0x64 ∧ opc.toNat ≠ 0x65 ∧ ¬ (0x40 ≤ opc.toNat ∧ opc.toNat < 0x50)) :
    Decode.prefixes (fuel + 1) p fetch pos = .ok ((p, opc.toNat), pos + 1) := by
  rw [Decode.prefixes, D_bind_next _ fetch pos hpos opc hb]
  have hmatch :
      (match opc.toNat with
       | 0x66 => Decode.prefixes fuel { p with osz := true, rex := 0 }
       | 0x67 => Decode.prefixes fuel { p with asz := true, rex := 0 }
       | 0xF0 => Decode.prefixes fuel { p with lock := true, rex := 0 }
       | 0xF2 => Decode.prefixes fuel { p with rep := 0xF2, rex := 0 }
       | 0xF3 => Decode.prefixes fuel { p with rep := 0xF3, rex := 0 }
       | 0x26 => Decode.prefixes fuel { p with rex := 0 }
       | 0x2E => Decode.prefixes fuel { p with rex := 0 }
       | 0x36 => Decode.prefixes fuel { p with rex := 0 }
       | 0x3E => Decode.prefixes fuel { p with rex := 0 }
       | 0x64 => Decode.prefixes fuel { p with seg := some .fs, rex := 0 }
       | 0x65 => Decode.prefixes fuel { p with seg := some .gs, rex := 0 }
       | _ => if 0x40 ≤ opc.toNat ∧ opc.toNat < 0x50 then Decode.prefixes fuel { p with rex := opc.toNat } else pure (p, opc.toNat)) =
      (pure (p, opc.toNat) : D (Pfx × Nat)) := by
    split
    all_goals first | omega | simp only [hopc.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte]
  exact congrFun (congrFun hmatch fetch) (pos + 1)

/-- Prefix-scan helper: a single REX byte (`0x40 ≤ b < 0x50`) followed by a non-prefix opcode byte
    `opc` exits `Decode.prefixes` in exactly 2 steps with `{ rex := b }`. -/
theorem prefixes_rex_opc (fetch : Nat → Option Byte) (b opc : Byte)
    (hb0 : fetch 0 = some b) (hb1 : fetch 1 = some opc)
    (hrex : 0x40 ≤ b.toNat ∧ b.toNat < 0x50)
    (hopc : opc.toNat ≠ 0x66 ∧ opc.toNat ≠ 0x67 ∧ opc.toNat ≠ 0xF0 ∧
            opc.toNat ≠ 0xF2 ∧ opc.toNat ≠ 0xF3 ∧ opc.toNat ≠ 0x26 ∧
            opc.toNat ≠ 0x2E ∧ opc.toNat ≠ 0x36 ∧ opc.toNat ≠ 0x3E ∧
            opc.toNat ≠ 0x64 ∧ opc.toNat ≠ 0x65 ∧ ¬ (0x40 ≤ opc.toNat ∧ opc.toNat < 0x50)) :
    Decode.prefixes 16 {} fetch 0 = .ok (({ rex := b.toNat }, opc.toNat), 2) := by
  rw [prefixes_step_rex 15 {} fetch 0 (by omega) b hb0 hrex,
      prefixes_step_opc 14 { rex := b.toNat } fetch 1 (by omega) opc hb1 hopc]

/-- Prefix-scan helper: a single non-prefix opcode byte `opc` (no REX) exits `Decode.prefixes`
    in 1 step with `{}`. -/
theorem prefixes_no_rex_opc (fetch : Nat → Option Byte) (opc : Byte)
    (hb0 : fetch 0 = some opc)
    (hopc : opc.toNat ≠ 0x66 ∧ opc.toNat ≠ 0x67 ∧ opc.toNat ≠ 0xF0 ∧
            opc.toNat ≠ 0xF2 ∧ opc.toNat ≠ 0xF3 ∧ opc.toNat ≠ 0x26 ∧
            opc.toNat ≠ 0x2E ∧ opc.toNat ≠ 0x36 ∧ opc.toNat ≠ 0x3E ∧
            opc.toNat ≠ 0x64 ∧ opc.toNat ≠ 0x65 ∧ ¬ (0x40 ≤ opc.toNat ∧ opc.toNat < 0x50)) :
    Decode.prefixes 16 {} fetch 0 = .ok (({}, opc.toNat), 1) :=
  prefixes_step_opc 15 {} fetch 0 (by omega) opc hb0 hopc

/-- Prefix-scan helper: `0x66` operand-size prefix + REX byte + non-prefix opcode byte. -/
theorem prefixes_66_rex_opc (fetch : Nat → Option Byte) (b opc : Byte)
    (hb0 : fetch 0 = some 0x66#8) (hb1 : fetch 1 = some b) (hb2 : fetch 2 = some opc)
    (hrex : 0x40 ≤ b.toNat ∧ b.toNat < 0x50)
    (hopc : opc.toNat ≠ 0x66 ∧ opc.toNat ≠ 0x67 ∧ opc.toNat ≠ 0xF0 ∧
            opc.toNat ≠ 0xF2 ∧ opc.toNat ≠ 0xF3 ∧ opc.toNat ≠ 0x26 ∧
            opc.toNat ≠ 0x2E ∧ opc.toNat ≠ 0x36 ∧ opc.toNat ≠ 0x3E ∧
            opc.toNat ≠ 0x64 ∧ opc.toNat ≠ 0x65 ∧ ¬ (0x40 ≤ opc.toNat ∧ opc.toNat < 0x50)) :
    Decode.prefixes 16 {} fetch 0 = .ok (({ osz := true, rex := b.toNat }, opc.toNat), 3) := by
  rw [prefixes_step_66 15 {} fetch 0 (by omega) hb0,
      prefixes_step_rex 14 { osz := true, rex := 0 } fetch 1 (by omega) b hb1 hrex,
      prefixes_step_opc 13 { osz := true, rex := b.toNat } fetch 2 (by omega) opc hb2 hopc]

private theorem nat_le4_recombine (n : Nat) (hn : n < 2 ^ 32) :
    n % 256 + 256 * ((n / 256) % 256 + 256 * ((n / 65536) % 256 + 256 * ((n / 16777216) % 256))) = n := by
  omega

/-- Decode 4 little-endian bytes of a `Nat` (`n < 2^32`) starting at `pos` (`pos + 4 ≤ 15`). -/
theorem readLE4_nat (fetch : Nat → Option Byte) (pos : Nat) (hpos : pos + 4 ≤ 15)
    (n : Nat) (hn : n < 2 ^ 32)
    (hb0 : fetch pos = some (BitVec.ofNat 8 n))
    (hb1 : fetch (pos + 1) = some (BitVec.ofNat 8 (n >>> 8)))
    (hb2 : fetch (pos + 2) = some (BitVec.ofNat 8 (n >>> 16)))
    (hb3 : fetch (pos + 3) = some (BitVec.ofNat 8 (n >>> 24))) :
    Decode.readLE 4 fetch pos = .ok (n, pos + 4) := by
  simp only [Decode.readLE, Bind.bind, Monad.toBind, Pure.pure, Decode.next,
             show pos < 15 by omega, show pos + 1 < 15 by omega,
             show pos + 2 < 15 by omega, show pos + 3 < 15 by omega,
             ↓reduceIte, hb0, hb1, hb2, hb3, BitVec.toNat_ofNat,
             Nat.shiftRight_eq_div_pow]
  have hsum : n % 2 ^ 8 + 256 * (n / 2 ^ 8 % 2 ^ 8 + 256 * (n / 2 ^ 16 % 2 ^ 8 + 256 * (n / 2 ^ 24 % 2 ^ 8 + 256 * 0))) = n := by
    have := nat_le4_recombine n hn
    simpa [Nat.mul_zero, Nat.add_zero] using this
  rw [hsum]

/-- Decode 4 little-endian bytes of a `UInt32` starting at `pos` (`pos + 4 ≤ 15`). -/
theorem readLE4_u32 (fetch : Nat → Option Byte) (pos : Nat) (hpos : pos + 4 ≤ 15) (v : UInt32)
    (hb0 : fetch pos = some (BitVec.ofNat 8 v.toNat))
    (hb1 : fetch (pos + 1) = some (BitVec.ofNat 8 (v.toNat >>> 8)))
    (hb2 : fetch (pos + 2) = some (BitVec.ofNat 8 (v.toNat >>> 16)))
    (hb3 : fetch (pos + 3) = some (BitVec.ofNat 8 (v.toNat >>> 24))) :
    Decode.readLE 4 fetch pos = .ok (v.toNat, pos + 4) :=
  readLE4_nat fetch pos hpos v.toNat v.toBitVec.isLt hb0 hb1 hb2 hb3

/-- Decode 8 little-endian bytes of a `UInt64` starting at `pos` (`pos + 8 ≤ 15`). -/
theorem readLE8_u64 (fetch : Nat → Option Byte) (pos : Nat) (hpos : pos + 8 ≤ 15) (v : UInt64)
    (hb0 : fetch pos = some (BitVec.ofNat 8 v.toNat))
    (hb1 : fetch (pos + 1) = some (BitVec.ofNat 8 (v.toNat >>> 8)))
    (hb2 : fetch (pos + 2) = some (BitVec.ofNat 8 (v.toNat >>> 16)))
    (hb3 : fetch (pos + 3) = some (BitVec.ofNat 8 (v.toNat >>> 24)))
    (hb4 : fetch (pos + 4) = some (BitVec.ofNat 8 (v.toNat >>> 32)))
    (hb5 : fetch (pos + 5) = some (BitVec.ofNat 8 (v.toNat >>> 40)))
    (hb6 : fetch (pos + 6) = some (BitVec.ofNat 8 (v.toNat >>> 48)))
    (hb7 : fetch (pos + 7) = some (BitVec.ofNat 8 (v.toNat >>> 56))) :
    Decode.readLE 8 fetch pos = .ok (v.toNat, pos + 8) := by
  have hv : v.toNat < 2 ^ 64 := v.toBitVec.isLt
  have hlo : v.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hhi : v.toNat / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by omega)
  have hhi_rec := nat_le4_recombine (v.toNat / 2 ^ 32) hhi
  have hlo_rec := nat_le4_recombine (v.toNat % 2 ^ 32) hlo
  have hdiv_mod : v.toNat % 2 ^ 32 + 2 ^ 32 * (v.toNat / 2 ^ 32) = v.toNat := by
    rw [Nat.add_comm]; exact Nat.div_add_mod v.toNat (2 ^ 32)
  simp only [Decode.readLE, Bind.bind, Monad.toBind, Pure.pure, Decode.next,
             show pos < 15 by omega, show pos + 1 < 15 by omega,
             show pos + 2 < 15 by omega, show pos + 3 < 15 by omega,
             show pos + 4 < 15 by omega, show pos + 5 < 15 by omega,
             show pos + 6 < 15 by omega, show pos + 7 < 15 by omega,
             ↓reduceIte, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, BitVec.toNat_ofNat,
             Nat.shiftRight_eq_div_pow, Nat.mul_zero, Nat.add_zero]
  have h4 : v.toNat / 2 ^ 32 % 2 ^ 8 = (v.toNat / 2 ^ 32) % 256 := rfl
  have h5 : v.toNat / 2 ^ 40 % 2 ^ 8 = ((v.toNat / 2 ^ 32) / 256) % 256 := by
    rw [Nat.div_div_eq_div_mul]
  have h6 : v.toNat / 2 ^ 48 % 2 ^ 8 = ((v.toNat / 2 ^ 32) / 65536) % 256 := by
    rw [Nat.div_div_eq_div_mul]
  have h7 : v.toNat / 2 ^ 56 % 2 ^ 8 = ((v.toNat / 2 ^ 32) / 16777216) % 256 := by
    rw [Nat.div_div_eq_div_mul]
  have h0 : v.toNat % 2 ^ 8 = (v.toNat % 2 ^ 32) % 256 := by omega
  have h1 : v.toNat / 2 ^ 8 % 2 ^ 8 = ((v.toNat % 2 ^ 32) / 256) % 256 := by omega
  have h2 : v.toNat / 2 ^ 16 % 2 ^ 8 = ((v.toNat % 2 ^ 32) / 65536) % 256 := by omega
  have h3 : v.toNat / 2 ^ 24 % 2 ^ 8 = ((v.toNat % 2 ^ 32) / 16777216) % 256 := by omega
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hsum :
      (v.toNat % 2 ^ 32) % 256 +
        256 * (((v.toNat % 2 ^ 32) / 256) % 256 +
          256 * (((v.toNat % 2 ^ 32) / 65536) % 256 +
            256 * (((v.toNat % 2 ^ 32) / 16777216) % 256 +
              256 * ((v.toNat / 2 ^ 32) % 256 +
                256 * (((v.toNat / 2 ^ 32) / 256) % 256 +
                  256 * (((v.toNat / 2 ^ 32) / 65536) % 256 +
                    256 * ((v.toNat / 2 ^ 32) / 16777216 % 256))))))) = v.toNat := by
    rw [hhi_rec]
    have hexp : ∀ a b c d e : Nat,
        a + 256 * (b + 256 * (c + 256 * (d + 256 * e))) =
          (a + 256 * (b + 256 * (c + 256 * d))) + 2 ^ 32 * e := by
      intros; omega
    rw [hexp, hlo_rec, hdiv_mod]
  rw [hsum]

/-- `Decode.sext 32 64 v.toNat` equals `(BitVec.signExtend 64 v.toBitVec).toNat` for all `v : UInt32`. -/
theorem decode_sext32_64_toNat (v : UInt32) :
    BitVec.ofNat 64 (Decode.sext 32 64 v.toNat) = v.toBitVec.signExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have hv : v.toNat < 2 ^ 32 := v.toBitVec.isLt
  rw [BitVec.toNat_ofNat, BitVec.toNat_signExtend, BitVec.toNat_setWidth,
      bitvec_msb_eq_decide (by omega : 0 < 32), UInt32.toNat_toBitVec]
  unfold Decode.sext
  by_cases h : v.toNat < 2 ^ 31
  · have hge : ¬ (2 ^ 31 ≤ v.toNat) := by omega
    simp [h, hge, Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)]
  · have hge : 2 ^ 31 ≤ v.toNat := by omega
    simp only [h, hge, ↓reduceIte, decide_true]
    rw [Nat.mod_eq_of_lt (by omega : v.toNat + 2 ^ 64 - 2 ^ 32 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)]
    omega

/-- `Decode.sext 8 64 b.toNat` equals `(BitVec.signExtend 64 b).toNat` for all `b : BitVec 8`. -/
theorem decode_sext8_64_toNat (b : BitVec 8) :
    BitVec.ofNat 64 (Decode.sext 8 64 b.toNat) = b.signExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have hb : b.toNat < 2 ^ 8 := b.isLt
  rw [BitVec.toNat_ofNat, BitVec.toNat_signExtend, BitVec.toNat_setWidth,
      bitvec_msb_eq_decide (by omega : 0 < 8)]
  unfold Decode.sext
  by_cases h : b.toNat < 2 ^ 7
  · have hge : ¬ (2 ^ 7 ≤ b.toNat) := by omega
    simp [h, hge, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]
  · have hge : 2 ^ 7 ≤ b.toNat := by omega
    simp only [h, hge, ↓reduceIte, decide_true]
    rw [Nat.mod_eq_of_lt (by omega : b.toNat + 2 ^ 64 - 2 ^ 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]
    omega

/-- `Decode.sext 8 32 b.toNat` equals `(BitVec.signExtend 32 b).toNat` for all `b : BitVec 8`. -/
theorem decode_sext8_32_toNat (b : BitVec 8) :
    BitVec.ofNat 32 (Decode.sext 8 32 b.toNat) = b.signExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  have hb : b.toNat < 2 ^ 8 := b.isLt
  rw [BitVec.toNat_ofNat, BitVec.toNat_signExtend, BitVec.toNat_setWidth,
      bitvec_msb_eq_decide (by omega : 0 < 8)]
  unfold Decode.sext
  by_cases h : b.toNat < 2 ^ 7
  · have hge : ¬ (2 ^ 7 ≤ b.toNat) := by omega
    simp [h, hge, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
  · have hge : 2 ^ 7 ≤ b.toNat := by omega
    simp only [h, hge, ↓reduceIte, decide_true]
    rw [Nat.mod_eq_of_lt (by omega : b.toNat + 2 ^ 32 - 2 ^ 8 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
    omega

/-- `Decode.sext 32 32 v.toNat = v.toNat` for all `v : UInt32`. -/
theorem decode_sext32_32 (v : UInt32) :
    Decode.sext 32 32 v.toNat = v.toNat := by
  unfold Decode.sext
  have hv : v.toNat < 2 ^ 32 := v.toBitVec.isLt
  split <;> omega

end DecodeHelpers

/-! ## 6. Custom `Lean.Elab.Tactic` / `MetaM` Tactics (`trjitt_x86_decode`, `trjitt_x86_req`, `trjitt_x86_step`) -/

section MetaMTactics

open Lean Elab Tactic Meta

private def peelReqAllLoop : Nat → TacticM Unit
  | 0 => return
  | fuel + 1 => do
    let goals ← getGoals
    if goals.isEmpty then return
    let mut progress := false
    let mut newGoals : List MVarId := []
    for g in goals do
      let ty ← g.withContext do instantiateMVars (← g.getType)
      if ty.isAppOfArity ``ReqAll 3 then
        let reqExpr ← g.withContext do whnfR ty.getAppArgs[2]!
        if reqExpr.isAppOfArity ``Req.ask 3 then
          let g' ← g.withContext do
            let gs ← g.apply (← mkConstWithFreshMVarLevels ``ReqAll.ask)
            match gs with
            | [sub] =>
              let (_, sub') ← sub.intro1P
              pure [sub']
            | _ => pure gs
          newGoals := newGoals ++ g'
          progress := true
        else if reqExpr.isAppOfArity ``Req.pure 2 then
          let gs ← g.withContext do g.apply (← mkConstWithFreshMVarLevels ``ReqAll.pure)
          newGoals := newGoals ++ gs
          progress := true
        else
          newGoals := newGoals ++ [g]
      else
        newGoals := newGoals ++ [g]
    setGoals newGoals
    if progress then peelReqAllLoop fuel

/-- Run `trjitt_x86_req`: MetaM peeler for `ReqAll` goals over `ZellicX86.Prog.run` and
    `ZellicX86.Req` (handling arbitrarily many `Op.choose` / `undefinedBit` nondeterministic
    flag queries without manual `ReqAll.ask` boilerplate!). -/
def runTrjittX86Req : TacticM Unit := do
  evalTactic (← `(tactic|
    simp +decide only [
      ZellicX86.exec, ZellicX86.Sem.add, ZellicX86.Sem.sub, ZellicX86.Sem.and,
      ZellicX86.Sem.or, ZellicX86.Sem.xor, ZellicX86.Sem.cmp, ZellicX86.Sem.test,
      ZellicX86.Sem.neg, ZellicX86.Sem.not, ZellicX86.Sem.mov, ZellicX86.Sem.movsxd,
      ZellicX86.Sem.movzx, ZellicX86.Sem.movsx, ZellicX86.movSigned,
      ZellicX86.Sem.imul, ZellicX86.Sem.mul, ZellicX86.Sem.div, ZellicX86.Sem.idiv,
      ZellicX86.Sem.shl, ZellicX86.Sem.shr, ZellicX86.Sem.sar, ZellicX86.Sem.ror,
      ZellicX86.Sem.rol, ZellicX86.Sem.bswap, ZellicX86.Sem.cwd, ZellicX86.Sem.cbw,
      ZellicX86.Sem.jmp, ZellicX86.Sem.jcc, ZellicX86.Sem.nop,
      ZellicX86.shiftInst, ZellicX86.shiftRot, ZellicX86.imulTrunc, ZellicX86.mulWide,
      ZellicX86.dividend, ZellicX86.divResult,
      ZellicX86.alu, ZellicX86.addOp, ZellicX86.subOp, ZellicX86.logicOp,
      ZellicX86.readOp, ZellicX86.writeOp, ZellicX86.accOf, ZellicX86.jumpTo,
      ZellicX86.done, ZellicX86.Decode.Opd.width,
      ZellicX86.Prog.readReg, ZellicX86.Prog.writeReg, ZellicX86.Prog.readFlags,
      ZellicX86.Prog.writeFlags, ZellicX86.Prog.readRip, ZellicX86.Prog.writeRip,
      ZellicX86.Prog.undefined, ZellicX86.Prog.undefinedBit,
      ZellicX86.Prog.bind, ZellicX86.Prog.run, ZellicX86.Op.Ret,
      ZellicX86.State.modCpu,
      Bind.bind, Pure.pure, Monad.toBind,
      ZellicX86.Req.bind, ZellicX86.Req.request,
      ReqAll_pure_iff, ReqAll_ask_iff,
      regOf_val, regOf_lt, regOf_0, regOf_1, regOf_2, gprs_get_set_self, gprs_set_set_self,
      addr_add_zero, addr_add_add,
      true_or, or_true, false_or, or_false, true_and, and_true, false_and, and_false,
      not_true_eq_false, not_false_eq_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      trjitt_x86_simp]))
  try evalTactic (← `(tactic| repeat intro)) catch _ => pure ()
  peelReqAllLoop 16

/-- `trjitt_x86_req`: MetaM symbolic peeler for `ReqAll` over `ZellicX86.Prog.run`. -/
elab "trjitt_x86_req" : tactic => runTrjittX86Req

private partial def findOpcodeApp? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``ZellicX86.Decode.oneByte 1 || e.isAppOfArity ``ZellicX86.Decode.twoByte 1 then
    some e
  else match e with
  | .app f a => findOpcodeApp? f <|> findOpcodeApp? a
  | .lam _ _ b _ => findOpcodeApp? b
  | .letE _ _ v b _ => findOpcodeApp? v <|> findOpcodeApp? b
  | .mdata _ b => findOpcodeApp? b
  | _ => none

/-- Run `trjitt_x86_decode`: 3-phase MetaM symbolic decoder for `ZellicX86.Decode.decode`.
    Phase 1: Bypasses `Decode.decodeInst` completely via `decode_oneByte_byte` / `decode_twoByte_byte`
    (inspecting `opc` via `isDefEq` against `0x0F` so VEX/EVEX/APX are never unfolded).
    Phase 2: Rewrites local `oneByte`/`twoByte` lemmas if present, else reduces concrete
    `oneByte k` / `twoByte k` in O(1) via `whnf` + `Eq.refl` (NEVER expanding the 256-arm `eq_def`!).
    Phase 3: Discharges `Decode.finish`, `select`, `decodeRM`, `operands`, `finishForm` via
    `@[trjitt_x86_decode_simp]` + local `fetch`/`readLE`/`decodeRM` equations. -/
def runTrjittX86Decode : TacticM Unit := do
  let mvarId ← getMainGoal
  let (prefInfo, fetchIdents, mapIdents, auxIdents, hasRmHyp, hasDecode) ← mvarId.withContext do
    let gTy ← instantiateMVars (← mvarId.getType)
    let hasDec := (gTy.find? (·.isConstOf ``ZellicX86.Decode.decode)).isSome
    let lctx ← getLCtx
    let mut prefs : Array (Ident × Bool) := #[]
    let mut fetches : Array Ident := #[]
    let mut maps : Array Ident := #[]
    let mut aux : Array Ident := #[]
    let mut hasRm := false
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      let ty ← instantiateMVars ldecl.type
      if let some (_, lhs, rhs) := ty.eq? then
        if lhs.isAppOf ``ZellicX86.Decode.prefixes then
          -- rhs is `Except.ok ((p, opc), pos)`
          let mut is0F := false
          if rhs.isAppOfArity ``Except.ok 3 then
            let pair1 := rhs.getAppArgs[2]!
            if pair1.isAppOfArity ``Prod.mk 4 then
              let pair2 := pair1.getAppArgs[2]!
              if pair2.isAppOfArity ``Prod.mk 4 then
                let opcExpr := pair2.getAppArgs[3]!
                is0F ← isDefEq opcExpr (mkNatLit 0x0F)
          prefs := prefs.push (mkIdent ldecl.userName, is0F)
        else if lhs.isAppOf ``ZellicX86.Decode.oneByte || lhs.isAppOf ``ZellicX86.Decode.twoByte then
          maps := maps.push (mkIdent ldecl.userName)
        else if lhs.isAppOf ``ZellicX86.Decode.decodeRM then
          aux := aux.push (mkIdent ldecl.userName)
          hasRm := true
        else if lhs.isAppOf ``ZellicX86.Decode.readLE then
          aux := aux.push (mkIdent ldecl.userName)
        else if rhs.isAppOf ``Option.some then
          fetches := fetches.push (mkIdent ldecl.userName)
    pure (prefs, fetches, maps, aux, hasRm, hasDec)
  -- Phase 1: bypass `Decode.decodeInst` completely via `decode_oneByte_byte` / `decode_twoByte_byte`!
  if hasDecode then
    for (hp, is0F) in prefInfo do
      if is0F then
        for hb in fetchIdents do
          try
            evalTactic (← `(tactic| rw [decode_twoByte_byte _ _ _ _ _ $hp (by omega) $hb (by decide)]))
            break
          catch _ => pure ()
      else
        try
          evalTactic (← `(tactic| rw [decode_oneByte_byte _ _ _ _ _ $hp (by decide)]))
        catch _ => pure ()
  -- Phase 2: resolve opcode table lookup (`oneByte` / `twoByte`) in O(1) via `whnf` + `rfl`
  if !mapIdents.isEmpty then
    try evalTactic (← `(tactic| simp only [$[$mapIdents:ident],*])) catch _ => pure ()
  else
    let g ← getMainGoal
    let g' ← g.withContext do
      let gTy ← instantiateMVars (← g.getType)
      match findOpcodeApp? gTy with
      | some app =>
        let rhs ← whnf app
        if rhs != app then
          let eqTy ← mkEq app rhs
          let pf ← mkEqRefl app
          let m1 ← g.assert `_x86_opc_map eqTy pf
          let (fvar, m2) ← m1.intro1P
          pure (some (fvar, m2))
        else
          pure none
      | none => pure none
    if let some (fvar, m2) := g' then
      replaceMainGoal [m2]
      let nm ← m2.withContext do pure (mkIdent (← fvar.getUserName))
      evalTactic (← `(tactic| rw [$nm:ident]))
  -- Phase 3: finish operand decoding & instruction assembly
  if hasRmHyp then
    evalTactic (← `(tactic|
      simp +decide only [
        D_bind_eval, D_pure, D_bind_pure, D_pos, readLE_1,
        Option.getD_some, Option.getD_none,
        ZellicX86.Decode.finish, ZellicX86.Decode.finishForm,
        ZellicX86.Decode.select,
        ZellicX86.Decode.operands, ZellicX86.Decode.operand,
        ZellicX86.Decode.allValid, ZellicX86.Decode.opSize,
        ZellicX86.Decode.reportedSize, ZellicX86.Decode.Sz.bits,
        ZellicX86.Decode.gpr, ZellicX86.Decode.pos,
        ZellicX86.Decode.Pfx.vvvv,
        ZellicX86.Decode.OS.usesModRM, ZellicX86.Decode.OS.usesVvvv,
        ZellicX86.Decode.OS.usesVsib,
        ZellicX86.Decode.grp1, ZellicX86.Decode.grp2, ZellicX86.Decode.grp3,
        ZellicX86.Decode.op, ZellicX86.Decode.next,
        pfx_w_zero, pfx_r_zero, pfx_x_zero, pfx_b_zero,
        pfx_w_default, pfx_r_default, pfx_x_default, pfx_b_default,
        BitVec.toNat_ofNat, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceSub,
        List.getElem_cons_zero, List.getElem_cons_succ,
        List.any_cons, List.any_nil, List.length_cons, List.length_nil,
        Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or,
        Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
        not_true_eq_false, not_false_eq_true,
        false_or, or_false, false_and, and_false, true_and, and_true, ↓reduceIte,
        decode_sext32_32, trjitt_x86_decode_simp,
        $[$fetchIdents:ident],*, $[$auxIdents:ident],*]))
  else
    evalTactic (← `(tactic|
      simp +decide only [
        D_bind_eval, D_pure, D_bind_pure, D_pos, readLE_1,
        Option.getD_some, Option.getD_none,
        ZellicX86.Decode.finish, ZellicX86.Decode.finishForm,
        ZellicX86.Decode.select, ZellicX86.Decode.decodeRM,
        ZellicX86.Decode.operands, ZellicX86.Decode.operand,
        ZellicX86.Decode.allValid, ZellicX86.Decode.opSize,
        ZellicX86.Decode.reportedSize, ZellicX86.Decode.Sz.bits,
        ZellicX86.Decode.gpr, ZellicX86.Decode.pos,
        ZellicX86.Decode.Pfx.vvvv,
        ZellicX86.Decode.OS.usesModRM, ZellicX86.Decode.OS.usesVvvv,
        ZellicX86.Decode.OS.usesVsib,
        ZellicX86.Decode.grp1, ZellicX86.Decode.grp2, ZellicX86.Decode.grp3,
        ZellicX86.Decode.op, ZellicX86.Decode.next,
        pfx_w_zero, pfx_r_zero, pfx_x_zero, pfx_b_zero,
        pfx_w_default, pfx_r_default, pfx_x_default, pfx_b_default,
        BitVec.toNat_ofNat, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceSub,
        List.getElem_cons_zero, List.getElem_cons_succ,
        List.any_cons, List.any_nil, List.length_cons, List.length_nil,
        Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or,
        Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
        not_true_eq_false, not_false_eq_true,
        false_or, or_false, false_and, and_false, true_and, and_true, ↓reduceIte,
        decode_sext32_32, trjitt_x86_decode_simp,
        $[$fetchIdents:ident],*, $[$auxIdents:ident],*]))
  try evalTactic (← `(tactic| rfl)) catch _ => pure ()

/-- `trjitt_x86_decode`: MetaM symbolic decoder tactic for `ZellicX86.Decode.decode`. -/
elab "trjitt_x86_decode" : tactic => runTrjittX86Decode

/-- Run `trjitt_x86_step`: symbolically advances `ExecSteps prof 1 s P` through
    `ExecSteps.one_of_bytesAt` + `trjitt_x86_req` and simplifies GPR frames. -/
def runTrjittX86Step : TacticM Unit := do
  evalTactic (← `(tactic|
    (try apply ExecSteps.one_of_bytesAt)
    <;> (try assumption)
    <;> (try trjitt_x86_req)
    <;> (try simp only [regOf_val, regOf_lt, gprs_get_set_self, gprs_set_set_self,
                        addr_add_zero, addr_add_add, trjitt_x86_simp])))

/-- `trjitt_x86_step`: MetaM symbolic single-step execution tactic for `ZellicX86`. -/
elab "trjitt_x86_step" : tactic => runTrjittX86Step

end MetaMTactics

end Trjitt.Tactics.ZellicX86Sim
