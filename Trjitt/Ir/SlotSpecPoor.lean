-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.SlotSpecSkip

/-!
# Calls that cannot be paid for (`Trjitt.Ir.SlotSpec`)

`sysSkip_sound` says what a skipped system call does when the budget covers it. Here is the other half: a budget below its price stops the program inside the call, with no
units left (`sysSkip_poor`). The runtime reports that as another error than a program that runs out of units by itself.
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Backend
set_option linter.deprecated false

theorem consumeCu_poor (s : VmState) (k : UInt64) (h0 : 0 ≤ s.cu.toInt) (h : s.cu.toInt < k.toNat) : consumeCu s k = none := by
  have h1 : ¬ s.cu < 0 := by rw [Int64.lt_iff_toInt_lt]; show ¬ s.cu.toInt < 0; omega
  have hu : (s.cu.toUInt64.toNat : Int) = s.cu.toInt := by
    have := Int64.toInt_lt s.cu
    have e : s.cu.toInt = Int.bmod s.cu.toUInt64.toNat (2 ^ 64) := by
      show s.cu.toBitVec.toInt = _
      rw [BitVec.toInt_eq_toNat_bmod]; rfl
    have hl := s.cu.toUInt64.toNat_lt
    rw [e] at h0 this ⊢
    rw [Int.bmod_def] at *
    split at * <;> omega
  have h2 : k > s.cu.toUInt64 := by
    show s.cu.toUInt64 < k
    rw [UInt64.lt_iff_toNat_lt]; omega
  unfold consumeCu
  simp only [h1, h2, decide_true, Bool.or_true, ↓reduceIte]

/-- A budget below `k` stops the call. -/
def Poor (c : SyscallCfg) (h : UInt32) (s : VmState) (k : UInt64) : Prop :=
  0 ≤ s.cu.toInt → s.cu.toInt < k.toNat → ∃ v, slotHandler c h s = .halt .syscallAbort v ∧ v.cu.toInt ≤ 0

variable {c : SyscallCfg} {s t : VmState} {T : Marks} {S S' : Prov} {k : UInt64}

theorem skipLog_poor (hrel : PrefixRel T s t) (h : skipLog c t T S = some (k, S')) : Poor c SYS_SOL_LOG s k := by
  intro h0 hcu
  unfold skipLog at h
  split at h
  rotate_left
  · cases h
  rename_i hg
  split at h
  rotate_left
  · cases h
  split at h
  rotate_left
  · cases h
  cases h
  have e2 : s.getReg 2 = t.getReg 2 := hrel.regs.vals 2 hg.2
  have hcu1 := consumeCu_poor s _ h0 hcu
  have h1 : (SYS_SOL_LOG == SYS_ABORT) = false := by decide
  have h2 : (SYS_SOL_LOG == SYS_SOL_PANIC) = false := by decide
  rw [slotHandler_builtin (by decide)]
  unfold solanaBuiltinSyscallHandler
  dsimp only
  simp only [h1, h2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, e2, hcu1]
  exact ⟨_, rfl, by show (0 : Int64).toInt ≤ 0; decide⟩

theorem skipCopy_poor {h : UInt32} (hh : h = SYS_SOL_MEMCPY ∨ h = SYS_SOL_MEMMOVE) (hrel : PrefixRel T s t) (hk : skipCopy c h t T S = some (k, S')) : Poor c h s k := by
  intro h0 hcu
  unfold skipCopy at hk
  split at hk
  rotate_left
  · cases hk
  rename_i hg
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  split at hk
  rotate_left
  · cases hk
  split at hk
  rotate_left
  · cases hk
  cases hk
  have e1 : s.getReg 1 = t.getReg 1 := hrel.regs.vals 1 g1
  have e2 : s.getReg 2 = t.getReg 2 := hrel.regs.vals 2 g2
  have e3 : s.getReg 3 = t.getReg 3 := hrel.regs.vals 3 g3
  have hcu1 := consumeCu_poor s _ h0 hcu
  rcases hh with rfl | rfl
  · have h1 : (SYS_SOL_MEMCPY == SYS_ABORT) = false := by decide
    have h2 : (SYS_SOL_MEMCPY == SYS_SOL_PANIC) = false := by decide
    have h3 : (SYS_SOL_MEMCPY == SYS_SOL_LOG) = false := by decide
    have h4 : (SYS_SOL_MEMCPY == SYS_SOL_LOG_64 || SYS_SOL_MEMCPY == SYS_SOL_LOG_COMPUTE_UNITS) = false := by decide
    rw [slotHandler_builtin (by decide)]
    unfold solanaBuiltinSyscallHandler
    dsimp only
    simp only [h1, h2, h3, h4, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, e1, e2, e3, hcu1]
    exact ⟨_, rfl, by show (0 : Int64).toInt ≤ 0; decide⟩
  · have h1 : (SYS_SOL_MEMMOVE == SYS_ABORT) = false := by decide
    have h2 : (SYS_SOL_MEMMOVE == SYS_SOL_PANIC) = false := by decide
    have h3 : (SYS_SOL_MEMMOVE == SYS_SOL_LOG) = false := by decide
    have h4 : (SYS_SOL_MEMMOVE == SYS_SOL_LOG_64 || SYS_SOL_MEMMOVE == SYS_SOL_LOG_COMPUTE_UNITS) = false := by decide
    have h5 : (SYS_SOL_MEMMOVE == SYS_SOL_MEMCPY) = false := by decide
    rw [slotHandler_builtin (by decide)]
    unfold solanaBuiltinSyscallHandler
    dsimp only
    simp only [h1, h2, h3, h4, h5, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, e1, e2, e3, hcu1]
    exact ⟨_, rfl, by show (0 : Int64).toInt ≤ 0; decide⟩

theorem skipSet_poor (hrel : PrefixRel T s t) (hk : skipSet c t T S = some (k, S')) : Poor c SYS_SOL_MEMSET s k := by
  intro h0 hcu
  unfold skipSet at hk
  split at hk
  rotate_left
  · cases hk
  rename_i hg
  obtain ⟨g1, g3, g5⟩ := hg
  split at hk
  rotate_left
  · cases hk
  split at hk
  rotate_left
  · cases hk
  cases hk
  have e3 : s.getReg 3 = t.getReg 3 := hrel.regs.vals 3 g3
  have hcu1 := consumeCu_poor s _ h0 hcu
  have h1 : (SYS_SOL_MEMSET == SYS_ABORT) = false := by decide
  have h2 : (SYS_SOL_MEMSET == SYS_SOL_PANIC) = false := by decide
  have h3 : (SYS_SOL_MEMSET == SYS_SOL_LOG) = false := by decide
  have h4 : (SYS_SOL_MEMSET == SYS_SOL_LOG_64 || SYS_SOL_MEMSET == SYS_SOL_LOG_COMPUTE_UNITS) = false := by decide
  have h5 : (SYS_SOL_MEMSET == SYS_SOL_MEMCPY) = false := by decide
  have h6 : (SYS_SOL_MEMSET == SYS_SOL_MEMMOVE) = false := by decide
  rw [slotHandler_builtin (by decide)]
  unfold solanaBuiltinSyscallHandler
  dsimp only
  simp only [h1, h2, h3, h4, h5, h6, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, e3, hcu1]
  exact ⟨_, rfl, by show (0 : Int64).toInt ≤ 0; decide⟩

theorem skipCmp_poor (hrel : PrefixRel T s t) (hk : skipCmp c t T S = some (k, S')) : Poor c SYS_SOL_MEMCMP s k := by
  intro h0 hcu
  unfold skipCmp at hk
  split at hk
  rotate_left
  · cases hk
  rename_i hg
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg
  split at hk
  rotate_left
  · cases hk
  cases hk
  have e3 : s.getReg 3 = t.getReg 3 := hrel.regs.vals 3 g3
  have hcu1 := consumeCu_poor s _ h0 hcu
  have h1 : (SYS_SOL_MEMCMP == SYS_ABORT) = false := by decide
  have h2 : (SYS_SOL_MEMCMP == SYS_SOL_PANIC) = false := by decide
  have h3 : (SYS_SOL_MEMCMP == SYS_SOL_LOG) = false := by decide
  have h4 : (SYS_SOL_MEMCMP == SYS_SOL_LOG_64 || SYS_SOL_MEMCMP == SYS_SOL_LOG_COMPUTE_UNITS) = false := by decide
  have h5 : (SYS_SOL_MEMCMP == SYS_SOL_MEMCPY) = false := by decide
  have h6 : (SYS_SOL_MEMCMP == SYS_SOL_MEMMOVE) = false := by decide
  have h7 : (SYS_SOL_MEMCMP == SYS_SOL_MEMSET) = false := by decide
  rw [slotHandler_builtin (by decide)]
  unfold solanaBuiltinSyscallHandler
  dsimp only
  simp only [h1, h2, h3, h4, h5, h6, h7, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, e3, hcu1]
  exact ⟨_, rfl, by show (0 : Int64).toInt ≤ 0; decide⟩

theorem skipTyped_poor {h : UInt32} (hh : isTypedGetter h = true) (hk : skipTyped c h t T S = some (k, S')) : Poor c h s k := by
  intro h0 hcu
  unfold skipTyped at hk
  split at hk
  rotate_left
  · cases hk
  split at hk
  · cases hk
  rename_i bs hbs
  split at hk
  rotate_left
  · cases hk
  split at hk
  rotate_left
  · cases hk
  cases hk
  have hcu1 := consumeCu_poor s _ h0 hcu
  have own : typedCost h bs.size = 100 + UInt64.ofNat bs.size → ∃ v, typedGetter c h s = .halt .syscallAbort v ∧ v.cu.toInt ≤ 0 := fun hcost => by
    rw [hcost] at hcu1
    unfold typedGetter
    simp only [hbs, hcu1]
    exact ⟨_, rfl, by show (0 : Int64).toInt ≤ 0; decide⟩
  have typed : ∀ (id : ByteArray) (sz n : Nat) (cost : UInt64), consumeCu s cost = none → ∃ v, typedSysvar c id sz n cost s = .halt .syscallAbort v ∧ v.cu.toInt ≤ 0 := by
    intro id sz n cost f
    unfold typedSysvar
    simp only [f]
    exact ⟨_, rfl, by show (0 : Int64).toInt ≤ 0; decide⟩
  simp only [isTypedGetter, Bool.or_eq_true, beq_iff_eq] at hh
  rcases hh with ((rfl | rfl) | rfl) | rfl
  · exact typed SYSVAR_CLOCK_ID 40 40 140 hcu1
  · exact typed SYSVAR_RENT_ID 17 24 124 hcu1
  · exact own rfl
  · exact own rfl

theorem skipCreate_poor (hrel : PrefixRel T s t) (hk : skipCreate c t T S = some (k, S')) : Poor c SYS_SOL_CREATE_PROGRAM_ADDRESS s k := by
  intro h0 hcu
  unfold skipCreate at hk
  split at hk
  rotate_left
  · cases hk
  rename_i hg
  split at hk
  · cases hk
  rename_i seeds pid hp
  dsimp only at hk
  split at hk
  · cases hk
  split at hk
  rotate_left
  · cases hk
  cases hk
  have hcu1 := consumeCu_poor s _ h0 hcu
  rw [slotHandler_builtin (by decide)]
  show ∃ v, handlePdaSyscall c SYS_SOL_CREATE_PROGRAM_ADDRESS s = _ ∧ _
  unfold handlePdaSyscall
  simp only [beq_self_eq_true, ↓reduceIte, pda_inputs hrel hp hg.2, hcu1]
  exact ⟨_, rfl, by show (0 : Int64).toInt ≤ 0; decide⟩

theorem skipFind_poor (hrel : PrefixRel T s t) (hk : skipFind c t T S = some (k, S')) : Poor c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS s k := by
  intro h0 hcu
  unfold skipFind at hk
  split at hk
  rotate_left
  · cases hk
  rename_i hg
  obtain ⟨g4, g5, g6, g7⟩ := hg
  split at hk
  · cases hk
  rename_i seeds pid hp
  split at hk
  · cases hk
  rename_i n h hf
  split at hk
  rotate_left
  · cases hk
  split at hk
  rotate_left
  · cases hk
  cases hk
  have hcu1 := consumeCu_poor s _ h0 hcu
  have hne : (SYS_SOL_TRY_FIND_PROGRAM_ADDRESS == SYS_SOL_CREATE_PROGRAM_ADDRESS) = false := by decide
  rw [slotHandler_builtin (by decide)]
  show ∃ v, handlePdaSyscall c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS s = _ ∧ _
  unfold handlePdaSyscall
  simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, pda_inputs hrel hp g6, hf, hcu1]
  exact ⟨_, rfl, by show (0 : Int64).toInt ≤ 0; decide⟩

/-- **A skipped call that cannot be paid for stops the program.** -/
theorem sysSkip_poor {h : UInt32} (hrel : PrefixRel T s t) (hk : sysSkip c h t T S = some (k, S')) : Poor c h s k := by
  unfold sysSkip at hk
  split at hk
  · rename_i hh; exact skipCopy_poor hh hrel hk
  split at hk
  · rename_i hh; subst hh; exact skipSet_poor hrel hk
  split at hk
  · rename_i hh; subst hh; exact skipCmp_poor hrel hk
  split at hk
  · rename_i hh; subst hh; exact skipLog_poor hrel hk
  split at hk
  · rename_i hh; exact skipTyped_poor hh hk
  split at hk
  · rename_i hh; subst hh; exact skipCreate_poor hrel hk
  split at hk
  · rename_i hh; subst hh; exact skipFind_poor hrel hk
  · cases hk

#trjitt_verify_axioms sysSkip_poor

end Trjitt.Ir.SlotSpec
