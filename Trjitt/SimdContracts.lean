import Trjitt.SvmSyscalls
import Trjitt.AxiomGate

/-!
Success contracts at the guest-memory interface. The native leaf additionally
requires an opted-in callback, flat window hits and host-side nonaliasing.
Any additional rejection is sound because misses use the original callback.
These lemmas describe the data operations, not machine-code decoding.
-/
namespace Trjitt.SimdContracts
open Sbpf SvmSyscalls

theorem small_cost (n : UInt64) (h : n ≤ 128) : memOpCuCost n = 10 := by
  have hs : (n / 250).toNat < 10 := by
    rw [UInt64.toNat_div]
    change n.toNat / 250 < 10
    have hn : n.toNat ≤ 128 := h
    omega
  have hlt : n / 250 < 10 := hs
  simp [memOpCuCost, UInt64.not_le.mpr hlt]

/-- Both wrapped subtractions are checked. One of them is always the
    exact unsigned distance, even if the two addresses straddle zero. -/
theorem separated {a b n : UInt64} (ab : n ≤ a - b) (ba : n ≤ b - a) :
    ¬ (n > 0 && absDiffU64 a b < n) = true := by
  unfold absDiffU64
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rintro ⟨_,h⟩
  split at h
  · exact UInt64.not_le.mpr h ab
  · exact UInt64.not_le.mpr h ba

/-- The x64 exclusive-end check and ARM subtraction check on flat slots.
    The end fits in 64 bits even when the offset is the last byte. -/
theorem window_check (off : UInt32) (n len : UInt64) (h : n ≤ 128) :
    (off.toUInt64 + n ≤ len) ↔ (n ≤ len ∧ off.toUInt64 ≤ len - n) := by
  have hn : n.toNat ≤ 128 := h
  have ho : off.toNat < 4294967296 := off.toNat_lt
  have sum : (off.toUInt64 + n).toNat = off.toNat + n.toNat := by
    rw [UInt64.toNat_add, UInt32.toNat_toUInt64]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hl : n ≤ len
  · rw [UInt64.le_iff_toNat_le, sum, and_iff_right hl, UInt64.le_iff_toNat_le,
        UInt32.toNat_toUInt64, UInt64.toNat_sub_of_le _ _ hl]
    rw [UInt64.le_iff_toNat_le] at hl
    omega
  · simp only [hl, false_and, iff_false, UInt64.le_iff_toNat_le, sum]
    rw [UInt64.le_iff_toNat_le] at hl
    omega

theorem copy_hit (c : SyscallCfg) (s t : VmState) (m : GuestMem) (a : ByteArray) (i : Nat)
    (hs : s.getReg 3 ≤ 128) (hc : consumeCu s 10 = some t)
    (ab : s.getReg 3 ≤ s.getReg 1 - s.getReg 2)
    (ba : s.getReg 3 ≤ s.getReg 2 - s.getReg 1)
    (hr : resolveReadSlice c.vm t.mem (s.getReg 2) (s.getReg 3) = some (a,i))
    (hw : blitGuestSliceFrom c.vm t.mem (s.getReg 1) a i (s.getReg 3) = some m) :
    solanaBuiltinSyscallHandler c SYS_SOL_MEMCPY s = .cont ({ t with mem := m }.setReg 0 0) := by
  simp [solanaBuiltinSyscallHandler, small_cost _ hs, hc, hr, hw, separated ab ba,
    SYS_SOL_MEMCPY, SYS_ABORT, SYS_SOL_PANIC, SYS_SOL_LOG, SYS_SOL_LOG_64, SYS_SOL_LOG_COMPUTE_UNITS]


theorem fill_hit (c : SyscallCfg) (s t : VmState) (m : GuestMem)
    (hs : s.getReg 3 ≤ 128) (hc : consumeCu s 10 = some t)
    (hw : fillGuestSlice c.vm t.mem (s.getReg 1) (s.getReg 3) (s.getReg 2).toUInt8 = some m) :
    solanaBuiltinSyscallHandler c SYS_SOL_MEMSET s = .cont ({ t with mem := m }.setReg 0 0) := by
  simp [solanaBuiltinSyscallHandler, small_cost _ hs, hc, hw, SYS_SOL_MEMSET, SYS_SOL_MEMMOVE,
    SYS_SOL_MEMCPY, SYS_ABORT, SYS_SOL_PANIC, SYS_SOL_LOG, SYS_SOL_LOG_64, SYS_SOL_LOG_COMPUTE_UNITS]

theorem compare_hit (c : SyscallCfg) (s t : VmState) (m : GuestMem) (a b : ByteArray) (i j : Nat)
    (hs : s.getReg 3 ≤ 128) (hc : consumeCu s 10 = some t)
    (ha : resolveReadSlice c.vm t.mem (s.getReg 1) (s.getReg 3) = some (a,i))
    (hb : resolveReadSlice c.vm t.mem (s.getReg 2) (s.getReg 3) = some (b,j))
    (hal : hostAligned c t.mem (s.getReg 4) 4 4 = true)
    (hw : writeGuestSlice c.vm t.mem (s.getReg 4)
      (le32Bytes (compareBytesDiffAt a i b j (s.getReg 3).toNat).toUInt32) = some m) :
    solanaBuiltinSyscallHandler c SYS_SOL_MEMCMP s = .cont ({ t with mem := m }.setReg 0 0) := by
  simp [solanaBuiltinSyscallHandler, small_cost _ hs, hc, ha, hb, hw, hal,
    SYS_SOL_MEMCMP, SYS_SOL_MEMSET, SYS_SOL_MEMMOVE, SYS_SOL_MEMCPY, SYS_ABORT, SYS_SOL_PANIC,
    SYS_SOL_LOG, SYS_SOL_LOG_64, SYS_SOL_LOG_COMPUTE_UNITS]

/-- Skipping equal SIMD chunks preserves the first unsigned-byte difference. -/
theorem compare_skip (a b : ByteArray) (i j n k : Nat)
    (he : ∀ u < k, a.get! (i+u) = b.get! (j+u)) :
    compareBytesDiffAt a i b j (k+n) = compareBytesDiffAt a (i+k) b (j+k) n := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    have h := ih (i+1) (j+1) (by
      intro u hu
      simpa [Nat.add_assoc, Nat.add_comm 1] using he (u+1) (by omega))
    rw [Nat.succ_add, compareBytesDiffAt, compareBytesDiffAt.go]
    have h0 := he 0 (by omega)
    simp only [Nat.add_zero] at h0
    simpa [compareBytesDiffAt, h0, Nat.add_assoc, Nat.add_comm 1] using h

abbrev Half := Fin 16 → BitVec 8

/-- PCMPEQB, PAND and PMOVMSKB, one output bit per pair of byte positions. -/
def compareMask (a b c d : Half) : BitVec 16 :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 16 => (a i == b i) && (c i == d i))).setWidth 16

theorem sse_equal (a b c d : Half) :
    compareMask a b c d = 0xffff#16 ↔ a = b ∧ c = d := by
  have bit (i : Fin 16) : (compareMask a b c d).getLsbD i.val =
      ((a i == b i) && (c i == d i)) := by
    rw [compareMask, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [i.isLt]
  have ones (i : Fin 16) : (0xffff#16).getLsbD i.val = true := by
    change (BitVec.allOnes 16).getLsbD i.val = true
    rw [BitVec.getLsbD_allOnes, decide_eq_true i.isLt]
  constructor
  · intro h
    have each (i : Fin 16) : a i = b i ∧ c i = d i := by
      have e := bit i
      rw [h, ones] at e
      simpa using e.symm
    exact ⟨funext fun i => (each i).1, funext fun i => (each i).2⟩
  · rintro ⟨rfl,rfl⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [bit ⟨i,hi⟩, ones ⟨i,hi⟩]
    simp

/-- Unsigned maximum over the 16 XOR/OR bytes used by NEON. -/
def maxByte (x : Half) := (List.ofFn x).foldr max 0

theorem neon_equal (a b c d : Half) :
    maxByte (fun i => (a i ^^^ b i) ||| (c i ^^^ d i)) = 0 ↔ a = b ∧ c = d := by
  have zero (xs : List (BitVec 8)) : xs.foldr max 0 = 0#8 ↔ ∀ x ∈ xs, x = 0#8 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldr_cons, List.forall_mem_cons, ← ih]
      generalize xs.foldr max (0 : BitVec 8) = y
      change (if x ≤ y then y else x) = 0#8 ↔ _
      split
      · rename_i h
        exact ⟨fun e => ⟨BitVec.le_zero_iff.mp (e ▸ h), e⟩, And.right⟩
      · rename_i h
        exact ⟨fun e => absurd (show x ≤ y by rw [e]; exact Nat.zero_le y.toNat) h, And.left⟩
  change maxByte (fun i => (a i ^^^ b i) ||| (c i ^^^ d i)) = 0#8 ↔ _
  rw [maxByte, zero]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, funext_iff, forall_and]

#trjitt_verify_axioms copy_hit
#trjitt_verify_axioms fill_hit
#trjitt_verify_axioms compare_hit
#trjitt_verify_axioms compare_skip
#trjitt_verify_axioms window_check
#trjitt_verify_axioms sse_equal
#trjitt_verify_axioms neon_equal
end Trjitt.SimdContracts
