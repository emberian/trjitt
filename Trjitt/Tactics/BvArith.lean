import Trjitt.Emit.Arm64Stepper
import Trjitt.Emit.X64Encoder

/-!
Arithmetic and condition-code closers for fixed-width words. The simp sets are
local to the tactics. In particular they never change the global normal form
of machine words or turn a register equality into a modular equation elsewhere.
-/

namespace Trjitt.Tactics.BvArith

open Lean Meta
open Trjitt.Backend.BitVecBridges

theorem boolNat (c : Bool) : c.toNat = if c then 1 else 0 := by cases c <;> rfl

-- The append lemma is indexed by a sum of widths. Simplifying that sum first
-- prevents it from matching the concrete width in a subsequent rewrite.
theorem join64 (x y : BitVec 64) :
    (x ++ y : BitVec 128).toNat = x.toNat * 2^64 + y.toNat :=
  BitVec.toNat_append_eq_mul_add x y

theorem wrapAdd {w : Nat} (a b : BitVec w) :
    (a + b).toNat = if a.toNat + b.toNat < 2^w then a.toNat + b.toNat
      else a.toNat + b.toNat - 2^w := by
  split
  · exact BitVec.toNat_add_of_lt ‹_›
  · rw [BitVec.toNat_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem wrapSub {w : Nat} (a b : BitVec w) :
    (a - b).toNat = if b.toNat ≤ a.toNat then a.toNat - b.toNat
      else 2^w - (b.toNat - a.toNat) := by
  split
  · exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr ‹_›)
  · exact BitVec.toNat_sub_of_lt (BitVec.lt_def.mpr (by omega))

theorem singleMask (x k : Nat) :
    x &&& 2^k = if 2^k ≤ x % 2^(k+1) then 2^k else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases h : k = i
  · subst i
    have he : (x % 2^(k+1)).testBit k = x.testBit k := by simp
    rw [← he]
    split
    · rename_i h
      simp [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h
        (Nat.mod_lt _ (Nat.two_pow_pos _))]
    · rename_i h
      simp [Nat.testBit_lt_two_pow (Nat.lt_of_not_le h)]
  · split <;> simp [h]

/-- Recognize both a low-bit field and an isolated bit, including hex literals.
The guessed exponent is checked by kernel conversion against the original mask. -/
simproc_decl natMask ((_ : Nat) &&& (_ : Nat)) := fun e => do
  let x := e.appFn!.appArg!
  let mask := e.appArg!
  if mask.hasFVar || mask.hasMVar then return .continue
  let some m ← getNatValue? (← whnf mask) | return .continue
  let k := (m+1).log2
  let pf ← if m+1 == 2^k then
      mkAppM ``Nat.and_two_pow_sub_one_eq_mod #[x, mkNatLit k]
    else if m == 2^m.log2 then
      mkAppM ``singleMask #[x, mkNatLit m.log2]
    else return .continue
  let some (_, _, rhs) := (← inferType pf).eq? | return .continue
  return .visit { expr := rhs, proof? := some pf }

/-- Keep unsigned variables as BitVec.toNat atoms so that omega installs isLt
for every width, including expressions such as a register-file read. -/
macro "trjitt_bv_words" : tactic => `(tactic|
  (simp -implicitDefEqProofs (config := { failIfUnchanged := false }) only [
    evalSatSub64, satSub64, uMax64, uMin64, ge_iff_le, gt_iff_lt,
    ← UInt8.toNat_toBitVec, ← UInt16.toNat_toBitVec, ← UInt32.toNat_toBitVec,
    ← UInt64.toNat_toBitVec, ← Int32.toInt_toBitVec, ← Int64.toInt_toBitVec,
    $(mkIdent `int_toBitVec_meta):ident, UInt8.toBitVec_ofNat, UInt16.toBitVec_ofNat, UInt32.toBitVec_ofNat,
    UInt64.toBitVec_ofNat, UInt8.toBitVec_ofNat', UInt16.toBitVec_ofNat',
    UInt32.toBitVec_ofNat', UInt64.toBitVec_ofNat', Int32.toBitVec_ofNat,
    Int64.toBitVec_ofNat, Int32.toBitVec_ofNat', Int64.toBitVec_ofNat',
    BitVec.lt_def, BitVec.le_def, BitVec.toNat_eq, BitVec.toNat_ne,
    BitVec.ofNat_eq_ofNat, BitVec.zeroExtend_eq_setWidth] at *))

macro "trjitt_bv_normalize" : tactic => `(tactic|
  (simp -implicitDefEqProofs (config := { failIfUnchanged := false }) only [
    BitVec.ult, BitVec.ule, BitVec.shiftLeft_eq',
    BitVec.ushiftRight_eq', BitVec.sshiftRight_eq', BitVec.reduceSMod,
    BitVec.toInt_sshiftRight, BitVec.slt_eq_decide,
    BitVec.sle_eq_decide, BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond,
    BitVec.lt_def, BitVec.le_def, BitVec.toNat_eq, BitVec.toNat_ne,
    BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_neg,
    BitVec.toNat_umod, BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.toNat_ofBool, BitVec.toNat_ofInt, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_sshiftRight_eq_toNat_emod, BitVec.toNat_signExtend,
    BitVec.toNat_setWidth, join64, BitVec.toNat_append_eq_mul_add, BitVec.extractLsb'_toNat,
    BitVec.extractLsb_toNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Int.shiftRight_eq_div_pow, natMask, Nat.mod_mod, Nat.reduceMod, Nat.reducePow,
    Nat.reduceSub, Nat.reduceAdd, Nat.add_zero, Nat.zero_add, Bool.toNat_false,
    Bool.toNat_true, boolNat, Bool.not_eq_true', Bool.and_eq_true, Bool.or_eq_true,
    Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false',
    decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq,
    bne_iff_ne, beq_eq_false_iff_ne, Bool.false_eq_true,
    true_iff, iff_true, false_iff, iff_false, true_and, and_true, false_or, or_false, ↓reduceIte] at *))

macro "trjitt_bv_finish" : tactic => `(tactic|
  trjitt_bv_normalize
  <;> first | omega | (repeat' (split at * <;> trjitt_bv_normalize)) <;> omega)

/-- Prefer the linear remainder encoding for concrete widths. If the modulus is
symbolic, retry with the two possible wrap cases for each sum or difference. -/
macro "trjitt_bv_arith" : tactic => `(tactic|
  (try apply Bool.eq_iff_iff.mpr)
  <;> trjitt_bv_words
  <;> first
    | trjitt_bv_finish
    | (simp only [wrapAdd, wrapSub] at * <;> trjitt_bv_finish))

open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.X64Encoder
open Trjitt.Tactics.LnsymSim Trjitt.Tactics.ZellicX86Sim
open ZellicX86 (Rflags borrowSub carryAdd overflowSub overflowAdd)

/-- Reduce the architectural condition decoder once, before touching arithmetic.
This also works when the state includes the destination register write. -/
theorem conditions (s : ArmState) :
    (ConditionHolds Cond.cs s = decide (read_flag .C s = 1#1)) ∧
    (ConditionHolds Cond.cc s = !decide (read_flag .C s = 1#1)) ∧
    (ConditionHolds Cond.hi s = decide (read_flag .C s = 1#1 ∧ read_flag .Z s = 0#1)) ∧
    (ConditionHolds Cond.ls s = !decide (read_flag .C s = 1#1 ∧ read_flag .Z s = 0#1)) ∧
    (ConditionHolds Cond.ge s = decide (read_flag .N s = read_flag .V s)) ∧
    (ConditionHolds Cond.lt s = !decide (read_flag .N s = read_flag .V s)) ∧
    (ConditionHolds Cond.eq s = decide (read_flag .Z s = 1#1)) ∧
    (ConditionHolds Cond.ne s = !decide (read_flag .Z s = 1#1)) ∧
    (ConditionHolds Cond.mi s = decide (read_flag .N s = 1#1)) ∧
    (ConditionHolds Cond.pl s = !decide (read_flag .N s = 1#1)) ∧
    (ConditionHolds Cond.gt s = decide (read_flag .N s = read_flag .V s ∧ read_flag .Z s = 0#1)) ∧
    (ConditionHolds Cond.le s = !decide (read_flag .N s = read_flag .V s ∧ read_flag .Z s = 0#1)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem flagAfterReg (p : PFlag) (rd : BitVec 5) (v : BitVec 64) (s : ArmState) :
    read_flag p (w (.GPR rd) v s) = read_flag p s := by
  unfold read_flag
  exact r_of_w_different (fun h => StateField.noConfusion h)

theorem sameBit (a b : Bool) : (a == b) = decide (a = true ↔ b = true) := by
  cases a <;> cases b <;> rfl

theorem differentBit (a b : Bool) : (a != b) = !decide (a = true ↔ b = true) := by
  cases a <;> cases b <;> rfl

/-- Use the proved comparison identities before expanding a raw flag update.
The fallback handles individual fields and carry-in operations directly. -/
macro "trjitt_bv_flags" : tactic => `(tactic|
  (simp (config := { failIfUnchanged := false }) only [
    conditions, flagAfterReg, read_flag_Z_write_pstate, read_flag_N_write_pstate,
    read_flag_C_write_pstate, read_flag_V_write_pstate, X64Cond.code,
    rflags_cond_b_sub, rflags_cond_ae_sub, rflags_cond_a_sub, rflags_cond_be_sub,
    rflags_cond_e_sub, rflags_cond_ne_sub, rflags_cond_l_sub (by decide : 0 < 64),
    rflags_cond_ge_sub (by decide : 0 < 64), rflags_cond_g_sub (by decide : 0 < 64),
    rflags_cond_le_sub (by decide : 0 < 64)] at *)
  <;> (simp (config := { failIfUnchanged := false }) only [
    addWithCarry_sub_hi_iff, addWithCarry_sub_gt_iff (by decide : 1 ≤ 64),
    addWithCarry_sub_n_eq_v_iff (by decide : 1 ≤ 64), BitVec.ult] at *)
  <;> (simp (config := { failIfUnchanged := false }) only [
    addWithCarry_sub_z_iff, addWithCarry_sub_c_iff, Rflags.cond, Rflags.arith,
    carryAdd, borrowSub, overflowAdd, overflowSub, boolNat, sameBit, differentBit] at *)
  <;> (simp (config := { failIfUnchanged := false }) only [
    AddWithCarry, make_pstate, BitVec.lsb, BitVec.zero] at *)
  <;> trjitt_bv_arith)

end Trjitt.Tactics.BvArith
