import Trjitt.Tactics.BvArith
import Trjitt.Emit.Arm64Stepper
import Trjitt.Emit.X64Encoder

/-!
Condition-code closers for both hosts. The architectural flag decoders are
reduced to comparisons first, and the remaining goal is word arithmetic.
-/

namespace Trjitt.Tactics.BvArith

open Trjitt.Backend.BitVecBridges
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
