-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64MemSym
import Trjitt.Backend.Arm64MemBytes
import Trjitt.Backend.MemSyscalls

/-!
# The compare

`cmp_run`: from the first round over words to the word that stores the result, memory stays as it is and `xTmp3` gets the difference
of the first pair of bytes that differ, or 0 (`Diff`).
-/

namespace Trjitt.Backend.Arm64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64Cold
open Trjitt.Backend.MemSyscalls (Diff)

/-- With `r` of `n` bytes to go: everything in front agrees. -/
structure Cmp (G0 : Regs) (M : Memory) (A B : BitVec 64) (n r : Nat) (z : Sy) : Prop where
  le   : r ≤ n
  a    : z.G 16#5 = A + BitVec.ofNat 64 (n - r)
  b    : z.G 13#5 = B + BitVec.ofNat 64 (n - r)
  cnt  : z.G 14#5 = BitVec.ofNat 64 r
  mem  : z.M = M
  eq   : ∀ i, i < n - r → M (A + BitVec.ofNat 64 i) = M (B + BitVec.ofNat 64 i)
  same : Same [13#5, 14#5, 15#5, 16#5, 17#5] G0 z.G

variable {base : Site} {n : Nat} {G0 : Regs} {M : Memory} {A B : BitVec 64}

theorem next_at (a : BitVec 64) (p : Nat) (i : BitVec 12) : a + BitVec.ofNat 64 p + BitVec.zeroExtend 64 i = a + BitVec.ofNat 64 (p + i.toNat) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, imm_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem less {r : Nat} (hr : r < 4096) (i : BitVec 12) (h : i.toNat ≤ r) : BitVec.ofNat 64 r - zeroExtend 64 i = BitVec.ofNat 64 (r - i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, imm_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem flat0 (a : BitVec 64) (x : Nat) : a + BitVec.zeroExtend 64 0#12 <<< x = a := by simp

/-- A round that found its bytes equal goes on behind them. -/
theorem Cmp.step {r : Nat} {z z' : Sy} (C : Cmp G0 M A B n r z) (hn : n < 4096) (i : BitVec 12) (hi : i.toNat ≤ r) (he : ∀ k, k < i.toNat → M (z.G 16#5 + BitVec.ofNat 64 k) = M (z.G 13#5 + BitVec.ofNat 64 k))
    (h16 : z'.G 16#5 = z.G 16#5 + zeroExtend 64 i) (h13 : z'.G 13#5 = z.G 13#5 + zeroExtend 64 i) (h14 : z'.G 14#5 = z.G 14#5 - zeroExtend 64 i) (hM : z'.M = z.M)
    (hs : Same [13#5, 14#5, 15#5, 16#5, 17#5] z.G z'.G) : Cmp G0 M A B n (r - i.toNat) z' where
  le := by have := C.le; omega
  a := by rw [h16, C.a, next_at]; congr 2; have := C.le; omega
  b := by rw [h13, C.b, next_at]; congr 2; have := C.le; omega
  cnt := by rw [h14, C.cnt, less (by have := C.le; omega) i hi]
  mem := hM.trans C.mem
  eq k hk := by
    by_cases h : k < n - r
    · exact C.eq k h
    · have := he (k - (n - r)) (by have := C.le; omega)
      rw [C.a, C.b, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, show n - r + (k - (n - r)) = k by omega] at this
      exact this
  same := C.same.trans hs

def loads (w : MemWidth) : List I := [ldr 15#5 16#5 w 0#12, ldr 17#5 13#5 w 0#12]
def nexts (i : BitVec 12) : List I := [addI 13#5 13#5 i, addI 16#5 16#5 i, subI 14#5 14#5 i]

/-- Eight bytes at a time, down to the first difference or the last seven. -/
theorem words_run (hn : n < 4096) : ∀ (r : Nat) {z : Sy} {t : ArmState}, At base 157 z t → Cmp G0 M A B n r z → Go t (fun u => ∃ z' r', At base 167 z' u ∧ Cmp G0 M A B n r' z') := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro z t o C
    have hr : r < 4096 := Nat.lt_of_le_of_lt C.le hn
    refine Go.trans (o.code [cmpI 14#5 8#12] (by decide +kernel) ⟨trivial, trivial⟩) fun t1 o1 => ?_
    have f1 : (exec [cmpI 14#5 8#12] z).F Cond.cc = some (decide (r < 8)) := by
      refine (cc_of _ _).trans ?_
      rw [C.cnt, nat64 hr, imm_toNat]; rfl
    refine Go.trans (At.bc o1 (j := 167) (by decide +kernel) f1) fun t2 o2 => ?_
    have C1 : Cmp G0 M A B n r (exec [cmpI 14#5 8#12] z) := ⟨C.le, C.a, C.b, C.cnt, C.mem, C.eq, C.same⟩
    by_cases h : r < 8
    · simp only [h, decide_true, ↓reduceIte] at o2
      exact Go.refl ⟨_, r, o2, C1⟩
    simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte] at o2
    refine Go.trans (o2.code (loads .b8 ++ [cmpR 15#5 17#5]) (by decide +kernel) ⟨trivial, trivial, trivial, trivial⟩) fun t3 o3 => ?_
    generalize hz3 : exec (loads .b8 ++ [cmpR 15#5 17#5]) (exec [cmpI 14#5 8#12] z) = z3 at o3
    have e15 : z3.G 15#5 = Memory.read_bytes 8 (z.G 16#5) M := by
      rw [← hz3]
      show setWidth 64 (Memory.read_bytes 8 (z.G 16#5 + zeroExtend 64 0#12 <<< 3) z.M) = _
      rw [flat0, C.mem]; exact BitVec.setWidth_eq _
    have e17 : z3.G 17#5 = Memory.read_bytes 8 (z.G 13#5) M := by
      rw [← hz3]
      show setWidth 64 (Memory.read_bytes 8 (z.G 13#5 + zeroExtend 64 0#12 <<< 3) z.M) = _
      rw [flat0, C.mem]; exact BitVec.setWidth_eq _
    have s3 : Same [13#5, 14#5, 15#5, 16#5, 17#5] z.G z3.G := by
      rw [← hz3]; exact ((Same.refl _ _).up (rd := 15#5) (by decide) _).up (rd := 17#5) (by decide) _
    have h13 : z3.G 13#5 = z.G 13#5 := by rw [← hz3]; rfl
    have h14 : z3.G 14#5 = z.G 14#5 := by rw [← hz3]; rfl
    have h16 : z3.G 16#5 = z.G 16#5 := by rw [← hz3]; rfl
    have hM : z3.M = z.M := by rw [← hz3]; rfl
    have f3 : z3.F Cond.ne = some (z3.G 15#5 != z3.G 17#5) := by rw [← hz3]; rfl
    refine Go.trans (At.bc o3 (j := 167) (by decide +kernel) f3) fun t4 o4 => ?_
    by_cases hq : z3.G 15#5 = z3.G 17#5
    · rw [show (z3.G 15#5 != z3.G 17#5) = false by rw [bne_eq_false_iff_eq]; exact hq] at o4
      simp only [Bool.false_eq_true, ↓reduceIte] at o4
      refine Go.trans (o4.code (nexts 8#12) (by decide +kernel) ⟨trivial, trivial, trivial, trivial⟩) fun t5 o5 => ?_
      refine Go.trans (At.b o5 (j := 157) (by decide +kernel)) fun t6 o6 => ih (r - 8) (by omega) o6 ?_
      refine C.step hn 8#12 (by show 8 ≤ r; omega) (fun k hk => ?_) ?_ ?_ ?_ ?_ ?_
      · have hk : k < 8 := hk
        rw [e15, e17] at hq
        have := congrArg (BitVec.extractLsByte · k) hq
        rwa [byte_read (by decide) hk, byte_read (by decide) hk] at this
      · show z3.G 16#5 + _ = _; rw [h16]
      · show z3.G 13#5 + _ = _; rw [h13]
      · show z3.G 14#5 - _ = _; rw [h14]
      · exact hM
      · exact ((s3.up (rd := 13#5) (by decide) _).up (rd := 16#5) (by decide) _).up (rd := 14#5) (by decide) _
    · rw [show (z3.G 15#5 != z3.G 17#5) = true by rw [bne_iff_ne]; exact hq] at o4
      simp only [↓reduceIte] at o4
      exact Go.refl ⟨z3, r, o4, C.le, h16.trans C.a, h13.trans C.b, h14.trans C.cnt, hM.trans C.mem, C.eq, C.same.trans s3⟩

/-- A byte at a time, to the first difference or the end. `xTmp3` is 0 while all agree. -/
theorem bytes_run (hn : n < 4096) : ∀ (r : Nat) {z : Sy} {t : ArmState}, At base 168 z t → Cmp G0 M A B n r z → z.G 15#5 = 0#64 →
    Go t (fun u => ∃ z', At base 177 z' u ∧ z'.M = M ∧ Same [13#5, 14#5, 15#5, 16#5, 17#5] G0 z'.G ∧
      Diff (fun i => M (A + BitVec.ofNat 64 i)) (fun i => M (B + BitVec.ofNat 64 i)) n (setWidth 32 (z'.G 15#5))) := by
  intro r
  induction r with
  | zero =>
    intro z t o C h15
    refine Go.mono (At.bz o (d := 14#5) (j := 177) (by decide +kernel)) fun u o1 => ⟨z, ?_, C.mem, C.same, .inl ⟨fun i hi => C.eq i (by omega), by rw [h15]; decide⟩⟩
    rwa [ite_eq_left C.cnt] at o1
  | succ r ih =>
    intro z t o C h15
    have hle := C.le
    refine Go.trans (At.bz o (d := 14#5) (j := 177) (by decide +kernel)) fun t1 o1 => ?_
    rw [ite_eq_right (by
      rw [C.cnt]; intro h; have := congrArg BitVec.toNat h; rw [nat64 (by omega)] at this; exact absurd this (by simp))] at o1
    refine Go.trans (o1.code (loads .b1 ++ [subR 15#5 15#5 17#5]) (by decide +kernel) ⟨trivial, trivial, trivial, trivial⟩) fun t2 o2 => ?_
    generalize hz2 : exec (loads .b1 ++ [subR 15#5 15#5 17#5]) z = z2 at o2
    have rd : ∀ a : BitVec 64, setWidth 64 (Memory.read_bytes MemWidth.b1.bytes.toNat (a + zeroExtend 64 0#12 <<< 0) M) = setWidth 64 (M a) := by
      intro a
      rw [flat0]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
      show (decide (j < 64) && (Memory.read_bytes 1 a M).getLsbD j) = _
      rw [Memory.getLsbD_read_bytes (by decide)]
      by_cases h8 : j < 8
      · rw [show j / 8 = 0 by omega, show j % 8 = j by omega]; simp [h8]
      · rw [BitVec.getLsbD_of_ge (M a) j (by omega)]; simp [h8]
    have e15 : z2.G 15#5 = setWidth 64 (M (z.G 16#5)) - setWidth 64 (M (z.G 13#5)) := by
      rw [← hz2]
      show setWidth 64 (Memory.read_bytes MemWidth.b1.bytes.toNat (z.G 16#5 + zeroExtend 64 0#12 <<< 0) z.M) -
        setWidth 64 (Memory.read_bytes MemWidth.b1.bytes.toNat (z.G 13#5 + zeroExtend 64 0#12 <<< 0) z.M) = _
      rw [C.mem, rd, rd]
    have s2 : Same [13#5, 14#5, 15#5, 16#5, 17#5] z.G z2.G := by
      rw [← hz2]; exact (((Same.refl _ _).up (rd := 15#5) (by decide) _).up (rd := 17#5) (by decide) _).up (rd := 15#5) (by decide) _
    have h13 : z2.G 13#5 = z.G 13#5 := by rw [← hz2]; rfl
    have h14 : z2.G 14#5 = z.G 14#5 := by rw [← hz2]; rfl
    have h16 : z2.G 16#5 = z.G 16#5 := by rw [← hz2]; rfl
    have hM : z2.M = z.M := by rw [← hz2]; rfl
    have zero : z2.G 15#5 = 0#64 ↔ M (z.G 16#5) = M (z.G 13#5) := by
      rw [e15]
      have h1 := (M (z.G 16#5)).isLt
      have h2 := (M (z.G 13#5)).isLt
      constructor
      · intro h
        apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
        omega
      · intro h; rw [h, BitVec.sub_self]
    refine Go.trans (At.bnz o2 (d := 15#5) (j := 177) (by decide +kernel)) fun t3 o3 => ?_
    by_cases hq : z2.G 15#5 = 0#64
    · rw [ite_eq_right (fun h => h hq)] at o3
      refine Go.trans (o3.code (nexts 1#12) (by decide +kernel) ⟨trivial, trivial, trivial, trivial⟩) fun t4 o4 => ?_
      refine Go.trans (At.b o4 (j := 168) (by decide +kernel)) fun t5 o5 => ih o5 ?_ hq
      refine C.step (r := r + 1) hn 1#12 (by show 1 ≤ r + 1; omega) (fun k hk => ?_) ?_ ?_ ?_ ?_ ?_
      · obtain rfl : k = 0 := by have hk : k < 1 := hk; omega
        rw [BitVec.add_zero, BitVec.add_zero]; exact zero.mp hq
      · show z2.G 16#5 + _ = _; rw [h16]
      · show z2.G 13#5 + _ = _; rw [h13]
      · show z2.G 14#5 - _ = _; rw [h14]
      · exact hM
      · exact ((s2.up (rd := 13#5) (by decide) _).up (rd := 16#5) (by decide) _).up (rd := 14#5) (by decide) _
    · rw [ite_eq_left hq] at o3
      refine Go.refl ⟨z2, o3, hM.trans C.mem, C.same.trans s2, .inr ⟨n - (r + 1), by omega, C.eq, ?_, ?_⟩⟩
      · intro h; dsimp only at h; rw [← C.a, ← C.b] at h; exact hq (zero.mpr h)
      · dsimp only
        rw [← C.a, ← C.b, e15]
        have h1 := (M (z.G 16#5)).isLt
        have h2 := (M (z.G 13#5)).isLt
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
        omega

/-- **The compare.** -/
theorem cmp_run {z : Sy} {t : ArmState} (o : At base 157 z t) (h16 : z.G 16#5 = A) (h13 : z.G 13#5 = B) (h14 : z.G 14#5 = BitVec.ofNat 64 n) (hn : n < 4096) :
    Go t (fun u => ∃ z', At base 177 z' u ∧ z'.M = z.M ∧ Same [13#5, 14#5, 15#5, 16#5, 17#5] z.G z'.G ∧
      Diff (fun i => z.M (A + BitVec.ofNat 64 i)) (fun i => z.M (B + BitVec.ofNat 64 i)) n (setWidth 32 (z'.G 15#5))) := by
  refine Go.trans (words_run (G0 := z.G) (M := z.M) (A := A) (B := B) hn n o ⟨Nat.le_refl _, by rw [Nat.sub_self, BitVec.add_zero]; exact h16, by rw [Nat.sub_self, BitVec.add_zero]; exact h13, h14, rfl, fun i hi => by omega, Same.refl _ _⟩)
    fun t1 ⟨z1, r1, o1, C1⟩ => ?_
  refine Go.trans (o1.code [movz 15#5 0#16 0#2] (by decide +kernel) ⟨trivial, trivial⟩) fun t2 o2 => ?_
  exact bytes_run hn r1 o2 ⟨C1.le, C1.a, C1.b, C1.cnt, C1.mem, C1.eq, C1.same.up (rd := 15#5) (by decide) _⟩ (movz_zero _ _ _)

#trjitt_verify_axioms cmp_run

end Trjitt.Backend.Arm64MemRoutine
