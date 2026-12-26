-- SPDX-License-Identifier: Apache-2.0
import Trjitt.SvmSyscalls
import Trjitt.Ir.ReturnData

/-!
# The built-in syscalls and the meter

`solanaBuiltin_pays`: no built-in syscall gives units back, and one that stops the program because the units are gone leaves none.
-/

namespace Trjitt.SvmSyscalls

open Trjitt.Sbpf Trjitt.Ir

set_option autoImplicit false

/-- What a syscall may do to the units of `st`. -/
def Pays (st : VmState) : StepOutcome → Prop
  | .cont s => s.cu.toInt ≤ st.cu.toInt ∧ (0 ≤ st.cu.toInt → 0 ≤ s.cu.toInt)
  | .halt c s => c = .outOfCompute → s.cu.toInt ≤ 0

theorem consumeCu_range {st s : VmState} {cost : UInt64} (h : consumeCu st cost = some s) : s.cu.toInt ≤ st.cu.toInt ∧ 0 ≤ s.cu.toInt := by
  unfold consumeCu at h
  split at h
  · cases h
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    cases h
    show (Int64.ofUInt64 (st.cu.toUInt64 - cost)).toInt ≤ _ ∧ 0 ≤ (Int64.ofUInt64 (st.cu.toUInt64 - cost)).toInt
    rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero] at h1
    have h2 : cost.toNat ≤ st.cu.toUInt64.toNat := Nat.le_of_not_lt h2
    have e : (st.cu.toUInt64 - cost).toNat = st.cu.toUInt64.toNat - cost.toNat := UInt64.toNat_sub_of_le _ _ h2
    have a1 : st.cu.toInt = BitVec.toInt st.cu.toBitVec := rfl
    have a2 : (Int64.ofUInt64 (st.cu.toUInt64 - cost)).toInt = BitVec.toInt (st.cu.toUInt64 - cost).toBitVec := rfl
    have a3 : st.cu.toUInt64.toNat = st.cu.toBitVec.toNat := rfl
    have a4 : (st.cu.toUInt64 - cost).toNat = (st.cu.toUInt64 - cost).toBitVec.toNat := rfl
    rw [a2, BitVec.toInt_eq_toNat_cond, ← a4, e]
    rw [a1, BitVec.toInt_eq_toNat_cond, ← a3] at h1 ⊢
    split at h1 <;> split <;> constructor <;> omega

theorem consumeCu_le {st s : VmState} {cost : UInt64} (h : consumeCu st cost = some s) : s.cu.toInt ≤ st.cu.toInt := (consumeCu_range h).1

theorem Pays.of_le {a b : VmState} (h : b.cu.toInt ≤ a.cu.toInt ∧ 0 ≤ b.cu.toInt) {o : StepOutcome} (p : Pays b o) : Pays a o := by
  cases o with
  | cont => exact ⟨Int.le_trans p.1 h.1, fun _ => p.2 h.2⟩
  | halt => exact p

theorem Pays.same {st s : VmState} (h : s.cu = st.cu) : Pays st (.cont s) := by
  show s.cu.toInt ≤ _ ∧ _
  rw [h]; exact ⟨Int.le_refl _, id⟩

theorem gone {st : VmState} : Pays st (.halt .outOfCompute { st with cu := -1 }) := fun _ => by show (-1 : Int64).toInt ≤ 0; decide

/-- Pay, or stop. -/
theorem Pays.charge {st : VmState} {cost : UInt64} {f : VmState → StepOutcome} (h : ∀ s, Pays s (f s)) :
    Pays st (match consumeCu st cost with | none => .halt .outOfCompute { st with cu := -1 } | some s => f s) := by
  cases e : consumeCu st cost with
  | none => exact gone
  | some s => exact (h s).of_le (consumeCu_range e)

theorem pays_sysvarWrite (c : SyscallCfg) (st : VmState) (d : UInt64) (b : ByteArray) (r : UInt64) : Pays st (sysvarWrite c st d b r) := by
  unfold sysvarWrite
  split
  · exact fun e => nomatch e
  · exact .same rfl

theorem pays_typed (c : SyscallCfg) (id : ByteArray) (size n : Nat) (cost : UInt64) (st : VmState) : Pays st (typedSysvar c id size n cost st) := by
  unfold typedSysvar
  refine Pays.charge fun s => ?_
  repeat' split
  all_goals first
    | exact pays_sysvarWrite ..
    | exact fun e => nomatch e

theorem pays_getSysvar (c : SyscallCfg) (st : VmState) : Pays st (getSysvar c st) := by
  unfold getSysvar
  refine Pays.charge fun s => ?_
  repeat' split
  all_goals first
    | exact pays_sysvarWrite ..
    | exact fun e => nomatch e

theorem pays_pda (c : SyscallCfg) (hash : UInt32) (st : VmState) : Pays st (handlePdaSyscall c hash st) := by
  unfold handlePdaSyscall
  split
  · split
    · exact fun e => nomatch e
    · refine Pays.charge fun s => ?_
      dsimp only
      split <;> exact pays_sysvarWrite ..
  split
  · split
    · exact fun e => nomatch e
    split
    · exact Pays.charge fun s => pays_sysvarWrite ..
    · refine Pays.charge fun s => ?_
      split
      · exact fun e => nomatch e
      split
      · exact fun e => nomatch e
      · exact pays_sysvarWrite c { s with mem := _ } _ _ _
  · exact fun e => nomatch e

theorem pays_sysvars (c : SyscallCfg) (hash : UInt32) (st : VmState) : Pays st (handleSysvarSyscall c hash st) := by
  unfold handleSysvarSyscall
  repeat' split
  · exact pays_typed ..
  · exact pays_typed ..
  · exact pays_getSysvar ..
  · exact pays_pda ..

/-- Hashing pays for every slice. -/
theorem feed_units (cfg : AgaveConfig) (d : ByteArray) (o : Nat) : ∀ (k i : Nat) (st : VmState) (sha : Sha256State),
    match sha256FeedSlices cfg d o k i st sha with
    | .ok (s, _) => s.cu.toInt ≤ st.cu.toInt ∧ (0 ≤ st.cu.toInt → 0 ≤ s.cu.toInt)
    | .error (r, s) => r = .outOfCompute → s.cu.toInt ≤ 0
  | 0, _, st, _ => ⟨Int.le_refl _, id⟩
  | k + 1, i, st, sha => by
    unfold sha256FeedSlices
    dsimp only
    generalize (if Sbpf.readU64LE d (o + i * 16 + 8) / 2 ≥ 10 then Sbpf.readU64LE d (o + i * 16 + 8) / 2 else 10 : UInt64) = cost
    cases e : consumeCu st cost with
    | none => exact fun _ => by show (-1 : Int64).toInt ≤ 0; decide
    | some s =>
      have hs := consumeCu_range e
      have on : ∀ sha', match sha256FeedSlices cfg d o k (i + 1) s sha' with
          | .ok (s', _) => s'.cu.toInt ≤ st.cu.toInt ∧ (0 ≤ st.cu.toInt → 0 ≤ s'.cu.toInt)
          | .error (r, s') => r = .outOfCompute → s'.cu.toInt ≤ 0 := fun sha' => by
        have := feed_units cfg d o k (i + 1) s sha'
        revert this
        cases sha256FeedSlices cfg d o k (i + 1) s sha' with
        | ok p => exact fun h => ⟨Int.le_trans h.1 hs.1, fun _ => h.2 hs.2⟩
        | error p => exact id
      dsimp only
      by_cases h0 : (Sbpf.readU64LE d (o + i * 16 + 8) == 0) = true
      · rw [ite_eq_left h0]; exact on _
      · rw [ite_eq_right h0]
        cases resolveReadSlice cfg s.mem (Sbpf.readU64LE d (o + i * 16)) (Sbpf.readU64LE d (o + i * 16 + 8)) with
        | none => exact fun e => nomatch e
        | some p => exact on _

theorem pays_mainnet (c : SyscallCfg) (hash : UInt32) (st : VmState) : Pays st (handleMainnetSyscall c hash st) := by
  have stop : ∀ {s s' : VmState}, s'.cu = -1 → Pays s (.halt .outOfCompute s') := fun e _ => by rw [e]; decide
  unfold handleMainnetSyscall
  dsimp only
  split
  · refine Pays.charge fun s => ?_
    split
    · exact fun e => nomatch e
    · exact .same rfl
  split
  · refine Pays.charge fun s => ?_
    split
    · exact fun e => nomatch e
    split
    · exact fun e => nomatch e
    split
    · exact fun e => nomatch e
    split
    · exact stop rfl
    split
    · exact stop rfl
    split
    · exact stop rfl
    · split
      · exact fun e => nomatch e
      · have h := consumeCu_range ‹consumeCu _ _ = some _›; exact ⟨h.1, fun _ => h.2⟩
  split
  · exact Pays.charge fun s => .same rfl
  split
  · refine Pays.charge fun s => ?_
    split
    · exact fun e => nomatch e
    split
    · exact fun e => nomatch e
    · exact .same rfl
  split
  · refine Pays.charge fun s => ?_
    generalize (if s.returnData.size.toUInt64 < st.getReg 2 then s.returnData.size.toUInt64 else st.getReg 2) = len
    split
    · exact .same rfl
    split
    · exact stop rfl
    · split
      · exact fun e => nomatch e
      split
      · exact fun e => nomatch e
      · have h := consumeCu_range ‹consumeCu _ _ = some _›; exact ⟨h.1, fun _ => h.2⟩
  split
  · split
    · exact fun e => nomatch e
    refine Pays.charge fun s => ?_
    split
    · exact fun e => nomatch e
    split
    · exact fun e => nomatch e
    · rename_i d o _
      split
      · exact fun e => nomatch e
      have f := feed_units c.vm d o (st.getReg 2).toNat 0 s sha256Init
      revert f
      cases sha256FeedSlices c.vm d o (st.getReg 2).toNat 0 s sha256Init with
      | error p => exact id
      | ok p =>
        intro f
        dsimp only
        split
        · exact fun e => nomatch e
        · exact f
  · exact pays_sysvars ..

/-- **The built-in syscalls keep the meter in order**: none gives units back or goes on with fewer than none, and one that stops the program because the units are gone
    leaves none. -/
theorem solanaBuiltin_pays (c : SyscallCfg) (hash : UInt32) (st : VmState) : Pays st (solanaBuiltinSyscallHandler c hash st) := by
  unfold solanaBuiltinSyscallHandler
  dsimp only
  split
  · exact fun e => nomatch e
  repeat' (split; (refine Pays.charge fun s => ?_; repeat' split) <;> first | (exact fun e => nomatch e) | exact .same rfl)
  exact pays_mainnet ..

#trjitt_verify_axioms solanaBuiltin_pays

end Trjitt.SvmSyscalls
