import Trjitt.AxiomGate
import Trjitt.Backend.X64IsaLemmas
import Trjitt.Emit.MemAndCallSim.X64

/-!
# x86-64 stepping kit (`Trjitt.Emit.X64Stepper`)

Facts shared by frame lemmas about the shipped x86-64 emitter: exact `rel32` displacement
resolution, the signed `≤ 0` test after `TEST x, x` (the CU-meter check), and the `RFLAGS`
condition-code bridges to `evalJcc64` / `evalJcc32` for every `CMP`-based sBPF condition.
-/

namespace Trjitt.Emit.X64Stepper

open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Backend.X64IsaLemmas

/-- Encode a signed `rel32` displacement from the end of an instruction (`fromEnd`) to a target
    byte offset (`targetOff`). -/
def rel32Disp (fromEnd targetOff : Nat) : Int32 :=
  Int32.ofInt ((targetOff : Int) - (fromEnd : Int))

/-- **`rel32_target_exact`:** For any binary offsets `< 2 ^ 31`, the encoded `Int32` displacement
    resolves `rip + signExtend(rel32)` to the exact target address `rip.add targetOff`! -/
theorem rel32_target_exact (rip : Addr) (fromEnd targetOff : Nat)
    (hfrom : fromEnd < 2 ^ 31) (htgt : targetOff < 2 ^ 31) :
    (rip.add fromEnd) + (rel32Disp fromEnd targetOff).toBitVec.signExtend 64 =
      rip.add targetOff := by
  have hdiff_lo : -(2 ^ 31 : Int) ≤ (targetOff : Int) - (fromEnd : Int) := by omega
  have hdiff_hi : (targetOff : Int) - (fromEnd : Int) < 2 ^ 31 := by omega
  have h32 : (rel32Disp fromEnd targetOff).toBitVec.toInt = (targetOff : Int) - (fromEnd : Int) := by
    unfold rel32Disp
    change (BitVec.ofInt 32 ((targetOff : Int) - (fromEnd : Int))).toInt = _
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le hdiff_lo (by omega)
  have hsext : (rel32Disp fromEnd targetOff).toBitVec.signExtend 64 =
      BitVec.ofInt 64 ((targetOff : Int) - (fromEnd : Int)) := by
    rw [← BitVec.ofInt_toInt (x := (rel32Disp fromEnd targetOff).toBitVec.signExtend 64),
        BitVec.toInt_signExtend_of_le (by omega), h32]
  rw [hsext]
  simp only [Addr.add]
  have hcast1 : BitVec.ofNat 64 fromEnd = BitVec.ofInt 64 (fromEnd : Int) := by
    rw [BitVec.ofInt_natCast]
  have hcast2 : BitVec.ofInt 64 (targetOff : Int) = BitVec.ofNat 64 targetOff := by
    rw [BitVec.ofInt_natCast]
  have hsum : BitVec.ofNat 64 fromEnd + BitVec.ofInt 64 ((targetOff : Int) - (fromEnd : Int)) =
      BitVec.ofNat 64 targetOff := by
    rw [hcast1, ← BitVec.ofInt_add]
    have : (fromEnd : Int) + ((targetOff : Int) - (fromEnd : Int)) = (targetOff : Int) := by omega
    rw [this, hcast2]
  rw [BitVec.add_assoc, hsum]


/-- Signed `x ≤ 0` on `BitVec 64` coincides with `ZF ∨ SF` after `TEST x, x`. -/
theorem bitvec_le_zero_iff (x : BitVec 64) : ((x == 0) || x.msb) = decide (x.toInt ≤ 0) := by
  rw [BitVec.msb_eq_toInt]
  by_cases h0 : x = 0
  · subst h0; simp
  · have hne : (x == 0) = false := beq_eq_false_iff_ne.mpr h0
    rw [hne, Bool.false_or]
    by_cases hlt : x.toInt < 0
    · simp [hlt, show x.toInt ≤ 0 by omega]
    · simp [hlt, show ¬ (x.toInt ≤ 0) by
        intro hle
        have : x.toInt = 0 := by omega
        exact h0 (BitVec.eq_of_toInt_eq (by simpa using this))]

/-- Pure-kernel flag-to-`evalJcc64` bridge for all 10 `CMP`-based `JmpCond`s. -/
theorem rflags_cond_eq_evalJcc64 (c : JmpCond) (hns : c ≠ .set) (a b : UInt64) (f : Rflags) :
    (f.arith (a.toBitVec - b.toBitVec)
      (borrowSub a.toBitVec b.toBitVec false)
      (overflowSub a.toBitVec b.toBitVec (a.toBitVec - b.toBitVec))
      (auxSub a.toBitVec b.toBitVec false)).cond (jmpCondToX64 c).code = evalJcc64 c a b := by
  have hsa : (Int64.ofUInt64 a).toInt = a.toBitVec.toInt := rfl
  have hsb : (Int64.ofUInt64 b).toInt = b.toBitVec.toInt := rfl
  cases c with
  | set => exact absurd rfl hns
  | eq =>
    rw [jmpCondToX64, X64Cond.code, rflags_cond_e_sub, evalJcc64]
    cases h : (a == b)
    · exact beq_eq_false_iff_ne.mpr (fun heq => by simp [UInt64.eq_of_toBitVec_eq heq] at h)
    · rw [eq_of_beq h]; simp
  | ne =>
    rw [jmpCondToX64, X64Cond.code, rflags_cond_ne_sub, evalJcc64]
    cases h : (a == b)
    · have hne : a.toBitVec ≠ b.toBitVec := fun heq => by simp [UInt64.eq_of_toBitVec_eq heq] at h
      simp [bne, h, hne]
    · rw [eq_of_beq h]; simp
  | lt => rw [jmpCondToX64, X64Cond.code, rflags_cond_b_sub, evalJcc64]; rfl
  | ge => rw [jmpCondToX64, X64Cond.code, rflags_cond_ae_sub, evalJcc64]; rfl
  | le => rw [jmpCondToX64, X64Cond.code, rflags_cond_be_sub, evalJcc64]; rfl
  | gt => rw [jmpCondToX64, X64Cond.code, rflags_cond_a_sub, evalJcc64]; rfl
  | slt => rw [jmpCondToX64, X64Cond.code, rflags_cond_l_sub (by omega), evalJcc64_slt_toInt, hsa, hsb]
  | sge => rw [jmpCondToX64, X64Cond.code, rflags_cond_ge_sub (by omega), evalJcc64_sge_toInt, hsa, hsb]
  | sle => rw [jmpCondToX64, X64Cond.code, rflags_cond_le_sub (by omega), evalJcc64_sle_toInt, hsa, hsb]
  | sgt => rw [jmpCondToX64, X64Cond.code, rflags_cond_g_sub (by omega), evalJcc64_sgt_toInt, hsa, hsb]

/-- `UInt32` inequality coincides with `BitVec 32` inequality under `toBitVec`. -/
theorem uint32_bne_toBitVec (a b : UInt32) : (a.toBitVec != b.toBitVec) = (a != b) := by
  cases h : (a != b) with
  | true =>
    have hne : a ≠ b := bne_iff_ne.mp h
    have hb : a.toBitVec ≠ b.toBitVec := fun heq => hne (UInt32.eq_of_toBitVec_eq heq)
    exact bne_iff_ne.mpr hb
  | false =>
    have heq : a = b := bne_eq_false_iff_eq.mp h
    subst heq
    exact bne_eq_false_iff_eq.mpr rfl

/-- Pure-kernel flag-to-`evalJcc32` bridge for all 10 `CMP`-based `JmpCond`s at width 32. -/
theorem rflags_cond_eq_evalJcc32 (c : JmpCond) (hns : c ≠ .set) (a b : UInt64) (f : Rflags) :
    (f.arith (a.toUInt32.toBitVec - b.toUInt32.toBitVec)
      (borrowSub a.toUInt32.toBitVec b.toUInt32.toBitVec false)
      (overflowSub a.toUInt32.toBitVec b.toUInt32.toBitVec (a.toUInt32.toBitVec - b.toUInt32.toBitVec))
      (auxSub a.toUInt32.toBitVec b.toUInt32.toBitVec false)).cond (jmpCondToX64 c).code =
        evalJcc32 c a b := by
  have hsa : (Int32.ofUInt32 a.toUInt32).toInt = a.toUInt32.toBitVec.toInt := rfl
  have hsb : (Int32.ofUInt32 b.toUInt32).toInt = b.toUInt32.toBitVec.toInt := rfl
  cases c with
  | set => exact absurd rfl hns
  | eq =>
    rw [jmpCondToX64, X64Cond.code, rflags_cond_e_sub, evalJcc32]
    cases h : (a.toUInt32 == b.toUInt32)
    · exact beq_eq_false_iff_ne.mpr (fun heq => by simp [UInt32.eq_of_toBitVec_eq heq] at h)
    · rw [eq_of_beq h]; simp
  | ne =>
    rw [jmpCondToX64, X64Cond.code, rflags_cond_ne_sub, evalJcc32]
    exact uint32_bne_toBitVec _ _
  | lt => rw [jmpCondToX64, X64Cond.code, rflags_cond_b_sub, evalJcc32]; rfl
  | ge => rw [jmpCondToX64, X64Cond.code, rflags_cond_ae_sub, evalJcc32]; rfl
  | le => rw [jmpCondToX64, X64Cond.code, rflags_cond_be_sub, evalJcc32]; rfl
  | gt => rw [jmpCondToX64, X64Cond.code, rflags_cond_a_sub, evalJcc32]; rfl
  | slt => rw [jmpCondToX64, X64Cond.code, rflags_cond_l_sub (by omega), evalJcc32_slt_toInt, hsa, hsb]
  | sge => rw [jmpCondToX64, X64Cond.code, rflags_cond_ge_sub (by omega), evalJcc32_sge_toInt, hsa, hsb]
  | sle => rw [jmpCondToX64, X64Cond.code, rflags_cond_le_sub (by omega), evalJcc32_sle_toInt, hsa, hsb]
  | sgt => rw [jmpCondToX64, X64Cond.code, rflags_cond_g_sub (by omega), evalJcc32_sgt_toInt, hsa, hsb]


#trjitt_verify_axioms rel32_target_exact
#trjitt_verify_axioms bitvec_le_zero_iff
#trjitt_verify_axioms rflags_cond_eq_evalJcc64
#trjitt_verify_axioms uint32_bne_toBitVec
#trjitt_verify_axioms rflags_cond_eq_evalJcc32

end Trjitt.Emit.X64Stepper
