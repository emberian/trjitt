/-
  Trjitt.Pass.SuperInsn
  O(1) 16-Bit Live-Register Bitmask Analyzer (`RegMask := BitVec 16`),
  Kops Verified Hardware-Idiom Superinstruction Pass (`rot64`/`rot32`, `csel64`, `ubfx64`,
  `shiftAdd64`, `fastLoadPair64`/`fastStorePair64`), Universal (`∀ prog`) Meter-Exact
  Soundness (`superInsn_sound`, `optimizeSbpfSuper_sound`), and Native ARMv8-A `LNSym`
  Instruction Equivalences (`ORR ... ROR`, `RORV`, `CMP+CSEL`, `UBFM`, shifted `ADD`, `LDP`/`STP`).

  Zero runtime translation validation, zero `sorry`, zero `bv_decide`, zero `native_decide`,
  strictly `[propext, Classical.choice, Quot.sound]` gated by `#trjitt_verify_axioms`.
-/

import Trjitt.AxiomGate
import Trjitt.Pass.Pipeline
import Trjitt.Tactics.PassSim
import Trjitt.Tactics.LnsymSim
import Trjitt.Emit.Arm64Encoder

namespace Trjitt.Pass.SuperInsn

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Pass.Peephole
open Trjitt.Pass.Pipeline
open Trjitt.Tactics.PassSim
open Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder

/-! ## 1. `O(1)` 16-Bit Live-Register Bitmask Summary (`RegMask := BitVec 16`) -/

/-- 16-bit live-register summary bitmask for Solana sBPF (`r0..r10` occupy bits `0..10`). -/
abbrev RegMask := BitVec 16

/-- All 11 architectural sBPF registers `r0..r10` live (`0b0000_0111_1111_1111`). -/
abbrev allSbpfRegsMask : RegMask := 0x07FF#16

/-- Registers live at `exit`: `r0..r5` and `r10` (`r6..r9` are callee-saved and restored/ignored). -/
abbrev exitLiveMask : RegMask := 0x043F#16

/-- Callee-saved sBPF registers `r6..r9` (`0b0000_0011_1100_0000`). -/
abbrev calleeSavedMask : RegMask := 0x03C0#16

/-- Single-bit mask for sBPF register `r` (`0#16` if `r ≥ 11`). -/
@[inline] def regMaskBit (r : Reg) : RegMask :=
  if r.toNat < 11 then (1#16 <<< r.toNat) else 0#16

/-- `O(1)` bitwise dead-register predicate: bit `r` (`0 ≤ r < 11`) is `0` in `mask`. -/
@[inline] def maskDead (mask : RegMask) (r : Reg) : Bool :=
  decide (r.toNat < 11) && ((mask &&& (1#16 <<< r.toNat)) == 0#16)

/-- Bitwise subset relation on 16-bit register masks (`m1 ⊆ m2`). -/
def MaskSub (m1 m2 : RegMask) : Prop :=
  ∀ i : Nat, i < 11 → (m2 &&& (1#16 <<< i)) = 0#16 → (m1 &&& (1#16 <<< i)) = 0#16

/-! ### 1.1 Pure-Kernel `BitVec 16` Bitmask Lemmas (Zero `bv_decide`) -/

theorem bv16_and_one_shift_eq_zero_iff (m : RegMask) {i : Nat} (hi : i < 16) :
    (m &&& (1#16 <<< i)) = 0#16 ↔ m.getLsbD i = false := by
  constructor
  · intro h
    have hb := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      hi, decide_true, Bool.true_and, Nat.lt_irrefl, decide_false, Bool.not_false,
      Nat.sub_self, show Nat.testBit 1 0 = true by decide,
      show Nat.testBit 0 i = false by simp, Bool.and_true] at hb
    simpa using hb
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      hj, decide_true, Bool.true_and]
    by_cases hlt : j < i
    · simp [hlt]
    · by_cases heq : j = i
      · subst heq; simp [h]
      · have hpos : 0 < j - i := by omega
        have htb : Nat.testBit 1 (j - i) = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : 1 / 2 ^ (j - i) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
          simp [hdiv]
        simp [hlt, htb]

theorem regMaskBit_getLsbD (r : Reg) {i : Nat} (hi : i < 11) :
    (regMaskBit r).getLsbD i = decide (r.toNat = i) := by
  unfold regMaskBit
  by_cases hr : r.toNat < 11
  · simp only [hr, ↓reduceIte, BitVec.getLsbD_shiftLeft, show i < 16 by omega, decide_true,
      Bool.true_and]
    by_cases heq : r.toNat = i
    · subst heq; simp
    · by_cases hlt : i < r.toNat
      · simp [hlt, heq]
      · have htb : Nat.testBit 1 (i - r.toNat) = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : 1 / 2 ^ (i - r.toNat) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
          simp [hdiv]
        simp [hlt, heq, BitVec.getLsbD_ofNat, htb]
  · simp only [hr, ↓reduceIte, BitVec.getLsbD_zero]
    have hne : r.toNat ≠ i := by omega
    simp [hne]

theorem allSbpfRegsMask_getLsbD {i : Nat} (hi : i < 11) :
    allSbpfRegsMask.getLsbD i = true := by
  have : ∀ k : Fin 11, allSbpfRegsMask.getLsbD k.val = true := by decide
  exact this ⟨i, hi⟩

theorem exitLiveMask_getLsbD {i : Nat} (hi : i < 11) :
    exitLiveMask.getLsbD i = decide (i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9) := by
  have : ∀ k : Fin 11, exitLiveMask.getLsbD k.val =
      decide (k.val ≠ 6 ∧ k.val ≠ 7 ∧ k.val ≠ 8 ∧ k.val ≠ 9) := by decide
  exact this ⟨i, hi⟩

theorem maskDead_iff (mask : RegMask) (r : Reg) :
    maskDead mask r = true ↔ r.toNat < 11 ∧ mask.getLsbD r.toNat = false := by
  unfold maskDead
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hlt, h0⟩
    exact ⟨hlt, (bv16_and_one_shift_eq_zero_iff mask (by omega)).mp h0⟩
  · rintro ⟨hlt, hf⟩
    exact ⟨hlt, (bv16_and_one_shift_eq_zero_iff mask (by omega)).mpr hf⟩

theorem maskDead_false_of_getLsbD_true {mask : RegMask} {r : Reg}
    (hlt : r.toNat < 11) (ht : mask.getLsbD r.toNat = true) :
    maskDead mask r = false := by
  cases h : maskDead mask r with
  | false => rfl
  | true =>
    have hf := ((maskDead_iff mask r).mp h).2
    rw [ht] at hf; cases hf

theorem maskDead_allSbpfRegsMask (r : Reg) :
    maskDead allSbpfRegsMask r = false := by
  by_cases hr : r.toNat < 11
  · exact maskDead_false_of_getLsbD_true hr (allSbpfRegsMask_getLsbD hr)
  · simp [maskDead, hr]

theorem MaskSub.refl (m : RegMask) : MaskSub m m := fun _ _ h => h

theorem MaskSub.trans {m1 m2 m3 : RegMask} (h12 : MaskSub m1 m2) (h23 : MaskSub m2 m3) :
    MaskSub m1 m3 := fun i hi h3 => h12 i hi (h23 i hi h3)

theorem MaskSub.of_all (m : RegMask) : MaskSub m allSbpfRegsMask := by
  intro i hi hall
  have h1 := (bv16_and_one_shift_eq_zero_iff allSbpfRegsMask (by omega)).mp hall
  have h2 := allSbpfRegsMask_getLsbD hi
  rw [h2] at h1; cases h1

theorem MaskSub.or_left (m1 m2 : RegMask) : MaskSub m1 (m1 ||| m2) := by
  intro i hi h
  rw [bv16_and_one_shift_eq_zero_iff _ (by omega)] at h ⊢
  simp only [BitVec.getLsbD_or, Bool.or_eq_false_iff] at h
  exact h.1

theorem MaskSub.or_right (m1 m2 : RegMask) : MaskSub m2 (m1 ||| m2) := by
  intro i hi h
  rw [bv16_and_one_shift_eq_zero_iff _ (by omega)] at h ⊢
  simp only [BitVec.getLsbD_or, Bool.or_eq_false_iff] at h
  exact h.2

theorem MaskSub.and_allSbpf (m : RegMask) : MaskSub m (m &&& allSbpfRegsMask) := by
  intro i hi h
  rw [bv16_and_one_shift_eq_zero_iff _ (by omega)] at h ⊢
  simp only [BitVec.getLsbD_and, allSbpfRegsMask_getLsbD hi, Bool.and_true] at h
  exact h

theorem MaskSub.mono_eqExcept {m1 m2 : RegMask} {s1 s2 : VmState}
    (hsub : MaskSub m1 m2) (heq : EqExcept (maskDead m2) s1 s2) :
    EqExcept (maskDead m1) s1 s2 := by
  obtain ⟨hpc, hcu, hfr, hmem, hsz, hreg⟩ := heq
  refine ⟨hpc, hcu, hfr, hmem, hsz, fun i hi hd1 => hreg i hi (fun h256 => ?_)⟩
  have h1 := hd1 h256
  cases h2 : maskDead m2 (UInt8.ofNat i) with
  | false => rfl
  | true =>
    have ⟨hlt, hget2⟩ := (maskDead_iff m2 (UInt8.ofNat i)).mp h2
    have h02 := (bv16_and_one_shift_eq_zero_iff m2 (by omega)).mpr hget2
    have h01 := hsub (UInt8.ofNat i).toNat hlt h02
    have hget1 := (bv16_and_one_shift_eq_zero_iff m1 (by omega)).mp h01
    have ht1 := (maskDead_iff m1 (UInt8.ofNat i)).mpr ⟨hlt, hget1⟩
    rw [h1] at ht1; cases ht1

theorem eqExcept_allSbpfRegsMask_eq {s1 s2 : VmState}
    (heq : EqExcept (maskDead allSbpfRegsMask) s1 s2) : s1 = s2 := by
  obtain ⟨hpc, hcu, hfr, hmem, hsz, hreg⟩ := heq
  cases s1 with | mk r1 pc1 cu1 fr1 m1 =>
  cases s2 with | mk r2 pc2 cu2 fr2 m2 =>
  simp only at hpc hcu hfr hmem hsz hreg
  subst hpc hcu hfr hmem
  simp only [VmState.mk.injEq, and_true]
  apply Array.ext
  · exact hsz
  · intro i hi1 hi2
    rw [← getElem!_pos r1 i hi1, ← getElem!_pos r2 i hi2]
    exact hreg i hi1 (fun _ => maskDead_allSbpfRegsMask (UInt8.ofNat i))

theorem eqExcept_getReg_of_regMaskBit {m : RegMask} {s1 s2 : VmState}
    (heq : EqExcept (maskDead m) s1 s2) (r : Reg)
    (hsub : MaskSub (regMaskBit r) m) :
    s1.getReg r = s2.getReg r := by
  apply EqExcept.getReg_eq heq r
  by_cases hr : r.toNat < 11
  · cases hd : maskDead m r with
    | false => rfl
    | true =>
      have h0m := (bv16_and_one_shift_eq_zero_iff m (by omega)).mpr ((maskDead_iff m r).mp hd).2
      have h0r := hsub r.toNat hr h0m
      have hf := (bv16_and_one_shift_eq_zero_iff (regMaskBit r) (by omega)).mp h0r
      rw [regMaskBit_getLsbD r hr] at hf
      simp at hf
  · simp [maskDead, hr]

theorem eqExcept_setReg_of_defMask {mBefore mAfter : RegMask} {s1 s2 : VmState}
    (dst : Reg) (v : UInt64)
    (hsub : MaskSub (mAfter &&& ~~~(regMaskBit dst)) mBefore)
    (heq : EqExcept (maskDead mBefore) s1 s2) :
    EqExcept (maskDead mAfter) (s1.setReg dst v) (s2.setReg dst v) := by
  obtain ⟨hpc, hcu, hfr, hmem, hsz, hreg⟩ := heq
  refine ⟨hpc, hcu, hfr, hmem, by simp [VmState.setReg, hsz], fun i hi hdAfter => ?_⟩
  simp only [VmState.setReg, array_set_bang_size] at hi ⊢
  by_cases heqi : i = dst.toNat
  · subst heqi
    rw [getElem_bang_set_bang_self s1.regs dst.toNat v hi,
        getElem_bang_set_bang_self s2.regs dst.toNat v (hsz ▸ hi)]
  · rw [getElem_bang_set_bang_ne s1.regs dst.toNat i v heqi,
        getElem_bang_set_bang_ne s2.regs dst.toNat i v heqi]
    apply hreg i hi
    intro h256
    have hdA := hdAfter h256
    by_cases hlt11 : (UInt8.ofNat i).toNat < 11
    · cases hdb : maskDead mBefore (UInt8.ofNat i) with
      | false => rfl
      | true =>
        have h0b := (bv16_and_one_shift_eq_zero_iff mBefore (by omega)).mpr ((maskDead_iff mBefore _).mp hdb).2
        have h0ad := hsub (UInt8.ofNat i).toNat hlt11 h0b
        have hfad := (bv16_and_one_shift_eq_zero_iff _ (by omega)).mp h0ad
        have hne_u8 : dst.toNat ≠ (UInt8.ofNat i).toNat := by
          rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h256]; exact Ne.symm heqi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, show (UInt8.ofNat i).toNat < 16 by omega,
          decide_true, Bool.true_and, regMaskBit_getLsbD dst hlt11, hne_u8, decide_false,
          Bool.not_false, Bool.and_true] at hfad
        have hta := (maskDead_iff mAfter (UInt8.ofNat i)).mpr ⟨hlt11, hfad⟩
        rw [hdA] at hta; cases hta
    · simp only [maskDead, hlt11, decide_false, Bool.false_and]

theorem maskSub_keep_succ {mSucc mAfter mBefore : RegMask} (dst : Reg)
    (hsucc : MaskSub mSucc mAfter)
    (hkeep : MaskSub (mAfter &&& ~~~(regMaskBit dst)) mBefore) :
    MaskSub (mSucc &&& ~~~(regMaskBit dst)) mBefore := by
  intro i hi h0
  have h1 := hkeep i hi h0
  rw [bv16_and_one_shift_eq_zero_iff _ (by omega)] at h1 ⊢
  simp only [BitVec.getLsbD_and, Bool.and_eq_false_iff] at h1 ⊢
  rcases h1 with ha | hd
  · left
    exact (bv16_and_one_shift_eq_zero_iff _ (by omega)).mp
      (hsucc i hi ((bv16_and_one_shift_eq_zero_iff _ (by omega)).mpr ha))
  · right; exact hd

theorem eqExcept_exit_callee_restore_mask {s1 s2 : VmState}
    (heq : EqExcept (maskDead exitLiveMask) s1 s2)
    (f6 f7 f8 f9 f10 : UInt64) (frames' : Array CallFrame) (retPc : Nat) :
    let r1 := s1.setReg 6 f6 |>.setReg 7 f7 |>.setReg 8 f8 |>.setReg 9 f9 |>.setReg 10 f10
    let r2 := s2.setReg 6 f6 |>.setReg 7 f7 |>.setReg 8 f8 |>.setReg 9 f9 |>.setReg 10 f10
    { r1 with frames := frames', pc := retPc } = { r2 with frames := frames', pc := retPc } := by
  dsimp only
  obtain ⟨hpc, hcu, hfr, hmem, hsz, hreg⟩ := heq
  cases s1 with | mk arr1 pc1 cu1 fr1 m1 =>
  cases s2 with | mk arr2 pc2 cu2 fr2 m2 =>
  simp only at hpc hcu hfr hmem hsz hreg
  subst hpc hcu hfr hmem
  have hr6 : (6 : Reg).toNat = 6 := rfl
  have hr7 : (7 : Reg).toNat = 7 := rfl
  have hr8 : (8 : Reg).toNat = 8 := rfl
  have hr9 : (9 : Reg).toNat = 9 := rfl
  have hr10 : (10 : Reg).toNat = 10 := rfl
  simp only [VmState.setReg, VmState.mk.injEq, and_true, hr6, hr7, hr8, hr9, hr10]
  apply Array.ext
  · simp [array_set_bang_size, hsz]
  · intro i hi1 hi2
    have hi1' : i < arr1.size := by simpa [array_set_bang_size] using hi1
    have hi2' : i < arr2.size := by simpa [array_set_bang_size] using hi2
    rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2]
    by_cases h10 : i = 10
    · subst h10
      rw [getElem_bang_set_bang_self _ 10 f10 (by simpa [array_set_bang_size] using hi1'),
          getElem_bang_set_bang_self _ 10 f10 (by simpa [array_set_bang_size] using hi2')]
    · rw [getElem_bang_set_bang_ne _ 10 i f10 h10, getElem_bang_set_bang_ne _ 10 i f10 h10]
      by_cases h9 : i = 9
      · subst h9
        rw [getElem_bang_set_bang_self _ 9 f9 (by simpa [array_set_bang_size] using hi1'),
            getElem_bang_set_bang_self _ 9 f9 (by simpa [array_set_bang_size] using hi2')]
      · rw [getElem_bang_set_bang_ne _ 9 i f9 h9, getElem_bang_set_bang_ne _ 9 i f9 h9]
        by_cases h8 : i = 8
        · subst h8
          rw [getElem_bang_set_bang_self _ 8 f8 (by simpa [array_set_bang_size] using hi1'),
              getElem_bang_set_bang_self _ 8 f8 (by simpa [array_set_bang_size] using hi2')]
        · rw [getElem_bang_set_bang_ne _ 8 i f8 h8, getElem_bang_set_bang_ne _ 8 i f8 h8]
          by_cases h7 : i = 7
          · subst h7
            rw [getElem_bang_set_bang_self _ 7 f7 (by simpa [array_set_bang_size] using hi1'),
                getElem_bang_set_bang_self _ 7 f7 (by simpa [array_set_bang_size] using hi2')]
          · rw [getElem_bang_set_bang_ne _ 7 i f7 h7, getElem_bang_set_bang_ne _ 7 i f7 h7]
            by_cases h6 : i = 6
            · subst h6
              rw [getElem_bang_set_bang_self _ 6 f6 hi1', getElem_bang_set_bang_self _ 6 f6 hi2']
            · rw [getElem_bang_set_bang_ne _ 6 i f6 h6, getElem_bang_set_bang_ne _ 6 i f6 h6]
              apply hreg i hi1'
              intro h256
              by_cases hlt11 : i < 11
              · have hto : (UInt8.ofNat i).toNat = i := by
                  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h256]
                apply maskDead_false_of_getLsbD_true (by rw [hto]; exact hlt11)
                rw [hto, exitLiveMask_getLsbD hlt11]
                simp [h6, h7, h8, h9]
              · have hto : (UInt8.ofNat i).toNat = i := by
                  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h256]
                simp [maskDead, hto, hlt11]

/-! ### 1.2 Per-Instruction `O(1)` Use/Def Bitmasks & Bottom-Up Backward Analyzer -/

/-- `O(1)` use bitmask of a `FusedBranch`. -/
def fusedBranchUseMask : FusedBranch → RegMask
  | .movJcc64Imm _ src _ _ _         => regMaskBit src
  | .movJcc64Reg _ lhs rhs _ _       => regMaskBit lhs ||| regMaskBit rhs
  | .movJcc32Imm _ src _ _ _         => regMaskBit src
  | .movJcc32Reg _ lhs rhs _ _       => regMaskBit lhs ||| regMaskBit rhs
  | .aluImmJcc64Imm op lhs _ _ _ _ _ => if op == .mov then 0#16 else regMaskBit lhs
  | .aluRegJcc64Imm op lhs rhs _ _ _ _ =>
    (if op == .mov then 0#16 else regMaskBit lhs) ||| regMaskBit rhs
  | .aluImmJcc64Reg op lhs _ _ rhs _ _ =>
    (if op == .mov then 0#16 else regMaskBit lhs) ||| regMaskBit rhs
  | .aluRegJcc64Reg op lhs rhs1 _ rhs2 _ _ =>
    (if op == .mov then 0#16 else regMaskBit lhs) ||| regMaskBit rhs1 ||| regMaskBit rhs2

/-- `O(1)` use bitmask of a `FastMemOp`. -/
def fastMemUseMask : FastMemOp → RegMask
  | .load _ _ base _       => regMaskBit base
  | .storeReg _ base src _ => regMaskBit base ||| regMaskBit src
  | .storeImm _ base _ _   => regMaskBit base

/-- `O(1)` definite-overwrite bitmask of a `FastMemOp`. -/
def fastMemDefMask : FastMemOp → RegMask
  | .load _ dst _ _ => regMaskBit dst
  | _               => 0#16

/-- `O(1)` use bitmask of a canonical `Sbpf.Insn`. -/
def insnUseMask : Insn → RegMask
  | .alu64Imm op dst _    => if op == .mov then 0#16 else regMaskBit dst
  | .alu64Reg op dst src  => (if op == .mov then 0#16 else regMaskBit dst) ||| regMaskBit src
  | .alu32Imm op dst _    => if op == .mov then 0#16 else regMaskBit dst
  | .alu32Reg op dst src  => (if op == .mov then 0#16 else regMaskBit dst) ||| regMaskBit src
  | .endian _ dst         => regMaskBit dst
  | .lddw _ _             => 0#16
  | .ldx _ _ src _        => regMaskBit src
  | .stx _ dst src _      => regMaskBit dst ||| regMaskBit src
  | .stImm _ dst _ _      => regMaskBit dst
  | .ja _                 => 0#16
  | .jcc64Imm _ dst _ _   => regMaskBit dst
  | .jcc64Reg _ dst src _ => regMaskBit dst ||| regMaskBit src
  | .jcc32Imm _ dst _ _   => regMaskBit dst
  | .jcc32Reg _ dst src _ => regMaskBit dst ||| regMaskBit src
  | .callImm _            => allSbpfRegsMask
  | .callSyscall _        => allSbpfRegsMask
  | .callReg _            => allSbpfRegsMask
  | .exit                 => exitLiveMask

/-- `O(1)` definite-overwrite bitmask of a canonical `Sbpf.Insn` (flat 1-level explicit match). -/
def insnDefMask : Insn → RegMask
  | .alu64Imm op dst _   => if op == .mov then regMaskBit dst else 0#16
  | .alu64Reg op dst _   => if op == .mov then regMaskBit dst else 0#16
  | .alu32Imm op dst _   => if op == .mov then regMaskBit dst else 0#16
  | .alu32Reg op dst _   => if op == .mov then regMaskBit dst else 0#16
  | .lddw dst _          => regMaskBit dst
  | .ldx _ dst _ _       => regMaskBit dst
  | .exit                => calleeSavedMask
  | .endian _ _ | .stx _ _ _ _ | .stImm _ _ _ _ | .ja _
  | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .callImm _ | .callSyscall _ | .callReg _ => 0#16

/-- `O(1)` use bitmask of an `IrOp`. -/
def opUseMask : IrOp → RegMask
  | .sbpf insn                     => insnUseMask insn
  | .nop _                         => 0#16
  | .fusedCmpBranch fb _           => fusedBranchUseMask fb
  | .checkedWindow base _ _ _ body => regMaskBit base ||| fastMemUseMask body
  | .fastMemLoad _ _ base _        => regMaskBit base
  | .fastMemStoreReg _ base src _  => regMaskBit base ||| regMaskBit src
  | .fastMemStoreImm _ base _ _    => regMaskBit base
  | .frameBump _ _ _ _             => regMaskBit 10
  | .fastStackLoad _ _ _           => regMaskBit 10
  | .fastStackStoreReg _ src _     => regMaskBit 10 ||| regMaskBit src
  | .fastStackStoreImm _ _ _       => regMaskBit 10

/-- `O(1)` definite-overwrite bitmask of an `IrOp` (flat 1-level explicit match). -/
def opDefMask : IrOp → RegMask
  | .sbpf insn                  => insnDefMask insn
  | .checkedWindow _ _ _ _ body => fastMemDefMask body
  | .fastMemLoad _ dst _ _      => regMaskBit dst
  | .fastStackLoad _ dst _      => regMaskBit dst
  | .nop _ | .fusedCmpBranch _ _ | .fastMemStoreReg _ _ _ _ | .fastMemStoreImm _ _ _ _
  | .frameBump _ _ _ _ | .fastStackStoreReg _ _ _ | .fastStackStoreImm _ _ _ => 0#16

/-- Compute the live-after bitmask at `pc` from already-finalized strictly-forward `lb` entries.
    Returns `allSbpfRegsMask` at calls, exits, backward edges, or out-of-bounds targets. -/
def computeAfterMask (ops : Array (Option IrOp)) (lb : Array RegMask) (pc : Nat) (op : IrOp) : RegMask :=
  match opSuccPcs op pc with
  | none => allSbpfRegsMask
  | some succs =>
    if succs.all (fun s => decide (pc < s) && decide (s < ops.size)) then
      succs.foldl (fun acc s => acc ||| lb[s]!) 0#16
    else
      allSbpfRegsMask

/-- Whether an `Insn` is a call boundary (`callImm` / `callSyscall` / `callReg`). -/
def insnIsCall : Insn → Bool
  | .callImm _ | .callSyscall _ | .callReg _ => true
  | .alu64Imm _ _ _ | .alu64Reg _ _ _ | .alu32Imm _ _ _ | .alu32Reg _ _ _
  | .endian _ _ | .lddw _ _ | .ldx _ _ _ _ | .stx _ _ _ _ | .stImm _ _ _ _
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .exit => false

/-- Flat 1-level live-before computation for canonical `Sbpf.Insn`. -/
def insnBeforeMask (insn : Insn) (afterMask : RegMask) : RegMask :=
  match insn with
  | .exit => exitLiveMask
  | .callImm _ | .callSyscall _ | .callReg _ => allSbpfRegsMask
  | .alu64Imm _ _ _ | .alu64Reg _ _ _ | .alu32Imm _ _ _ | .alu32Reg _ _ _
  | .endian _ _ | .lddw _ _ | .ldx _ _ _ _ | .stx _ _ _ _ | .stImm _ _ _ _
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _ =>
    (insnUseMask insn ||| (afterMask &&& ~~~(insnDefMask insn))) &&& allSbpfRegsMask

/-- Compute the live-before bitmask at `pc` from `op` and its live-after bitmask `afterMask` (flat 1-level match). -/
def computeBeforeMask (op : IrOp) (afterMask : RegMask) : RegMask :=
  match op with
  | .sbpf insn => insnBeforeMask insn afterMask
  | .nop _ | .fusedCmpBranch _ _ | .checkedWindow _ _ _ _ _ | .fastMemLoad _ _ _ _
  | .fastMemStoreReg _ _ _ _ | .fastMemStoreImm _ _ _ _ | .frameBump _ _ _ _
  | .fastStackLoad _ _ _ | .fastStackStoreReg _ _ _ | .fastStackStoreImm _ _ _ =>
    (opUseMask op ||| (afterMask &&& ~~~(opDefMask op))) &&& allSbpfRegsMask

/-- Single `O(N)` bottom-up backward liveness sweep computing `(liveBefore, liveAfter)` arrays. -/
def computeLivenessAux (ops : Array (Option IrOp)) :
    Nat → Array RegMask → Array RegMask → (Array RegMask × Array RegMask)
  | 0, lb, la => (lb, la)
  | pc + 1, lb, la =>
    match ops[pc]! with
    | none =>
      computeLivenessAux ops pc (lb.set! pc allSbpfRegsMask) (la.set! pc allSbpfRegsMask)
    | some op =>
      let afterM  := computeAfterMask ops lb pc op
      let beforeM := computeBeforeMask op afterM
      computeLivenessAux ops pc (lb.set! pc beforeM) (la.set! pc afterM)

/-- Compute `(liveRegsBefore, liveRegsAfter)` bitmask arrays in a single `O(N)` backward sweep. -/
def computeLiveness (prog : IrProg) : Array RegMask × Array RegMask :=
  let init := Array.replicate prog.ops.size allSbpfRegsMask
  computeLivenessAux prog.ops prog.ops.size init init

/-- Per-slot `BitVec 16` bitmask of registers potentially live BEFORE executing slot `pc`. -/
def liveRegsBefore (prog : IrProg) : Array RegMask := (computeLiveness prog).1

/-- Per-slot `BitVec 16` bitmask of registers potentially live AFTER executing slot `pc`. -/
def liveRegsAfter (prog : IrProg) : Array RegMask := (computeLiveness prog).2

/-- Total lookup of `liveBefore` at `pc`, defaulting conservatively to `allSbpfRegsMask` OOB. -/
@[inline] def liveBeforeAt (lb : Array RegMask) (pc : Nat) : RegMask :=
  if pc < lb.size then lb[pc]! else allSbpfRegsMask

/-- Local dataflow soundness invariant for a `BitVec 16` liveness table `lb` over `prog : IrProg`. -/
def LivenessValid (prog : IrProg) (lb : Array RegMask) : Prop :=
  lb.size = prog.ops.size ∧
  ∀ pc : Nat, pc < prog.ops.size →
    match prog.ops[pc]! with
    | none => lb[pc]! = allSbpfRegsMask
    | some op =>
      let afterM := computeAfterMask prog.ops lb pc op
      lb[pc]! = computeBeforeMask op afterM

private theorem foldl_or_sub (lb : Array RegMask) :
    ∀ (succs : List Nat) (acc : RegMask) (s : Nat),
      (MaskSub acc (succs.foldl (fun a x => a ||| lb[x]!) acc)) ∧
      (s ∈ succs → MaskSub lb[s]! (succs.foldl (fun a x => a ||| lb[x]!) acc))
  | [], acc, _ => ⟨MaskSub.refl acc, fun h => nomatch h⟩
  | x :: xs, acc, s => by
    simp only [List.foldl_cons]
    have hih := foldl_or_sub lb xs (acc ||| lb[x]!) s
    constructor
    · exact (MaskSub.or_left acc lb[x]!).trans hih.1
    · intro hs
      rcases List.mem_cons.mp hs with hEq | hmem
      · subst hEq; exact (MaskSub.or_right acc lb[s]!).trans hih.1
      · exact hih.2 hmem

private theorem computeAfterMask_congr (ops : Array (Option IrOp)) (lb1 lb2 : Array RegMask)
    (pc : Nat) (op : IrOp)
    (hgt : ∀ j : Nat, pc < j → j < ops.size → lb1[j]! = lb2[j]!) :
    computeAfterMask ops lb1 pc op = computeAfterMask ops lb2 pc op := by
  unfold computeAfterMask
  cases hsucc : opSuccPcs op pc with
  | none => rfl
  | some succs =>
    dsimp only
    split
    · rename_i hall
      simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
      have hfold : ∀ (l : List Nat) (acc : RegMask),
          (∀ s ∈ l, pc < s ∧ s < ops.size) →
          l.foldl (fun a s => a ||| lb1[s]!) acc = l.foldl (fun a s => a ||| lb2[s]!) acc := by
        intro l
        induction l with
        | nil => intro acc _; rfl
        | cons x xs ih =>
          intro acc hxs
          have hx := hxs x (List.mem_cons_self ..)
          simp only [List.foldl_cons, hgt x hx.1 hx.2]
          exact ih _ (fun s hs => hxs s (List.mem_cons_of_mem _ hs))
      exact hfold succs 0#16 hall
    · rfl

private theorem computeLivenessAux_spec (ops : Array (Option IrOp)) :
    ∀ (k : Nat) (lb la : Array RegMask),
      k ≤ ops.size →
      lb.size = ops.size →
      la.size = ops.size →
      (∀ pc : Nat, k ≤ pc → pc < ops.size →
        match ops[pc]! with
        | none => lb[pc]! = allSbpfRegsMask ∧ la[pc]! = allSbpfRegsMask
        | some op =>
          la[pc]! = computeAfterMask ops lb pc op ∧
          lb[pc]! = computeBeforeMask op la[pc]!) →
      let res := computeLivenessAux ops k lb la
      res.1.size = ops.size ∧
      res.2.size = ops.size ∧
      (∀ pc : Nat, k ≤ pc → pc < ops.size → res.1[pc]! = lb[pc]! ∧ res.2[pc]! = la[pc]!) ∧
      (∀ pc : Nat, pc < ops.size →
        match ops[pc]! with
        | none => res.1[pc]! = allSbpfRegsMask ∧ res.2[pc]! = allSbpfRegsMask
        | some op =>
          res.2[pc]! = computeAfterMask ops res.1 pc op ∧
          res.1[pc]! = computeBeforeMask op res.2[pc]!)
  | 0, lb, la, _, hlb, hla, hinv =>
    ⟨hlb, hla, fun _ _ _ => ⟨rfl, rfl⟩, fun pc hpc => hinv pc (Nat.zero_le _) hpc⟩
  | k + 1, lb, la, hle, hlb, hla, hinv => by
    unfold computeLivenessAux
    have hk_lt : k < ops.size := by omega
    cases hop : ops[k]! with
    | none =>
      let lb1 := lb.set! k allSbpfRegsMask
      let la1 := la.set! k allSbpfRegsMask
      have hlb1_sz : lb1.size = ops.size := by simp [lb1, array_set_bang_size, hlb]
      have hla1_sz : la1.size = ops.size := by simp [la1, array_set_bang_size, hla]
      have hgt_eq : ∀ j : Nat, k < j → j < ops.size → lb1[j]! = lb[j]! := by
        intro j hkj _; exact getElem_bang_set_bang_ne lb k j _ (by omega)
      have hinv1 : ∀ pc : Nat, k ≤ pc → pc < ops.size →
          match ops[pc]! with
          | none => lb1[pc]! = allSbpfRegsMask ∧ la1[pc]! = allSbpfRegsMask
          | some op =>
            la1[pc]! = computeAfterMask ops lb1 pc op ∧
            lb1[pc]! = computeBeforeMask op la1[pc]! := by
        intro pc hpc1 hpc2
        by_cases heq : pc = k
        · subst heq
          simp only [hop, lb1, la1, getElem_bang_set_bang_self lb pc _ (by omega),
            getElem_bang_set_bang_self la pc _ (by omega), and_self]
        · have hlb_pc : lb1[pc]! = lb[pc]! := getElem_bang_set_bang_ne lb k pc _ heq
          have hla_pc : la1[pc]! = la[pc]! := getElem_bang_set_bang_ne la k pc _ heq
          have hprev := hinv pc (by omega) hpc2
          cases hpcop : ops[pc]! with
          | none => simp only [hpcop] at hprev; rw [hlb_pc, hla_pc]; exact hprev
          | some op =>
            simp only [hpcop] at hprev
            dsimp only
            rw [hlb_pc, hla_pc, computeAfterMask_congr ops lb1 lb pc op (fun j hj1 hj2 => hgt_eq j (by omega) hj2)]
            exact hprev
      obtain ⟨hsz1, hsz2, hpres, hall⟩ := computeLivenessAux_spec ops k lb1 la1 (by omega) hlb1_sz hla1_sz hinv1
      refine ⟨hsz1, hsz2, fun pc hpc1 hpc2 => ?_, hall⟩
      have hp := hpres pc (by omega) hpc2
      rw [getElem_bang_set_bang_ne lb k pc _ (by omega),
          getElem_bang_set_bang_ne la k pc _ (by omega)] at hp
      exact hp
    | some op =>
      let afterM := computeAfterMask ops lb k op
      let beforeM := computeBeforeMask op afterM
      let lb1 := lb.set! k beforeM
      let la1 := la.set! k afterM
      have hlb1_sz : lb1.size = ops.size := by simp [lb1, array_set_bang_size, hlb]
      have hla1_sz : la1.size = ops.size := by simp [la1, array_set_bang_size, hla]
      have hgt_eq : ∀ j : Nat, k < j → j < ops.size → lb1[j]! = lb[j]! := by
        intro j hkj _; exact getElem_bang_set_bang_ne lb k j _ (by omega)
      have hinv1 : ∀ pc : Nat, k ≤ pc → pc < ops.size →
          match ops[pc]! with
          | none => lb1[pc]! = allSbpfRegsMask ∧ la1[pc]! = allSbpfRegsMask
          | some op' =>
            la1[pc]! = computeAfterMask ops lb1 pc op' ∧
            lb1[pc]! = computeBeforeMask op' la1[pc]! := by
        intro pc hpc1 hpc2
        by_cases heq : pc = k
        · subst heq
          simp only [hop, lb1, la1, getElem_bang_set_bang_self lb pc _ (by omega),
            getElem_bang_set_bang_self la pc _ (by omega)]
          rw [computeAfterMask_congr ops lb1 lb pc op (fun j hj1 hj2 => hgt_eq j hj1 hj2)]
          exact ⟨rfl, rfl⟩
        · have hlb_pc : lb1[pc]! = lb[pc]! := getElem_bang_set_bang_ne lb k pc _ heq
          have hla_pc : la1[pc]! = la[pc]! := getElem_bang_set_bang_ne la k pc _ heq
          have hprev := hinv pc (by omega) hpc2
          cases hpcop : ops[pc]! with
          | none => simp only [hpcop] at hprev; rw [hlb_pc, hla_pc]; exact hprev
          | some op' =>
            simp only [hpcop] at hprev
            dsimp only
            rw [hlb_pc, hla_pc, computeAfterMask_congr ops lb1 lb pc op' (fun j hj1 hj2 => hgt_eq j (by omega) hj2)]
            exact hprev
      obtain ⟨hsz1, hsz2, hpres, hall⟩ := computeLivenessAux_spec ops k lb1 la1 (by omega) hlb1_sz hla1_sz hinv1
      refine ⟨hsz1, hsz2, fun pc hpc1 hpc2 => ?_, hall⟩
      have hp := hpres pc (by omega) hpc2
      rw [getElem_bang_set_bang_ne lb k pc _ (by omega),
          getElem_bang_set_bang_ne la k pc _ (by omega)] at hp
      exact hp

/-- Exact specification of `computeLiveness`: establishes both `LivenessValid` and exact `liveRegsAfter` links. -/
theorem computeLiveness_spec (prog : IrProg) :
    (liveRegsBefore prog).size = prog.ops.size ∧
    (liveRegsAfter prog).size = prog.ops.size ∧
    (∀ pc : Nat, pc < prog.ops.size →
      match prog.ops[pc]! with
      | none => (liveRegsBefore prog)[pc]! = allSbpfRegsMask ∧ (liveRegsAfter prog)[pc]! = allSbpfRegsMask
      | some op =>
        (liveRegsAfter prog)[pc]! = computeAfterMask prog.ops (liveRegsBefore prog) pc op ∧
        (liveRegsBefore prog)[pc]! = computeBeforeMask op (liveRegsAfter prog)[pc]!) := by
  have h := computeLivenessAux_spec prog.ops prog.ops.size
    (Array.replicate prog.ops.size allSbpfRegsMask)
    (Array.replicate prog.ops.size allSbpfRegsMask)
    (Nat.le_refl _) (Array.size_replicate ..) (Array.size_replicate ..)
    (fun pc hge hlt => absurd hlt (by omega))
  exact ⟨h.1, h.2.1, h.2.2.2⟩

theorem computeLiveness_valid (prog : IrProg) :
    LivenessValid prog (liveRegsBefore prog) := by
  obtain ⟨hsz, _, hall⟩ := computeLiveness_spec prog
  refine ⟨hsz, fun pc hpc => ?_⟩
  have h := hall pc hpc
  cases hop : prog.ops[pc]! with
  | none => simp only [hop] at h; exact h.1
  | some op => simp only [hop] at h; dsimp only; rw [← h.1]; exact h.2

/-- Every static successor `s ∈ succs` of slot `pc` satisfies `liveBeforeAt lb s ⊆ computeAfterMask ops lb pc op`. -/
theorem liveBeforeAt_sub_afterMask (ops : Array (Option IrOp)) (lb : Array RegMask)
    (hsz : lb.size = ops.size) (pc : Nat) (op : IrOp) (succs : List Nat)
    (hsucc : opSuccPcs op pc = some succs) {s : Nat} (hs : s ∈ succs) :
    MaskSub (liveBeforeAt lb s) (computeAfterMask ops lb pc op) := by
  unfold computeAfterMask
  rw [hsucc]
  dsimp only
  split
  · rename_i hall
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
    have hs_lt : s < lb.size := by rw [hsz]; exact (hall s hs).2
    simp only [liveBeforeAt, hs_lt, ↓reduceIte]
    exact (foldl_or_sub lb succs 0#16 s).2 hs
  · exact MaskSub.of_all _

/-! ### 1.3 Universal `BitVec 16` Liveness Soundness (`stepIr_liveEq` & `regDeadMask_sound`) -/

private theorem fusedBranch_eval_of_liveEq (ver : Version) (fb : FusedBranch) (m : RegMask)
    {s1 s2 : VmState} (heq : EqExcept (maskDead m) s1 s2)
    (hsub : MaskSub (fusedBranchUseMask fb) m) :
    evalFusedBranch ver fb s1 = evalFusedBranch ver fb s2 := by
  cases fb with
  | movJcc64Imm cond src tgt ft imm =>
    simp only [fusedBranchUseMask] at hsub
    simp only [evalFusedBranch, eqExcept_getReg_of_regMaskBit heq src hsub]
  | movJcc64Reg cond lhs rhs tgt ft =>
    simp only [fusedBranchUseMask] at hsub
    have hl := eqExcept_getReg_of_regMaskBit heq lhs ((MaskSub.or_left _ _).trans hsub)
    have hr := eqExcept_getReg_of_regMaskBit heq rhs ((MaskSub.or_right _ _).trans hsub)
    simp only [evalFusedBranch, hl, hr]
  | movJcc32Imm cond src tgt ft imm =>
    simp only [fusedBranchUseMask] at hsub
    simp only [evalFusedBranch, eqExcept_getReg_of_regMaskBit heq src hsub]
  | movJcc32Reg cond lhs rhs tgt ft =>
    simp only [fusedBranchUseMask] at hsub
    have hl := eqExcept_getReg_of_regMaskBit heq lhs ((MaskSub.or_left _ _).trans hsub)
    have hr := eqExcept_getReg_of_regMaskBit heq rhs ((MaskSub.or_right _ _).trans hsub)
    simp only [evalFusedBranch, hl, hr]
  | aluImmJcc64Imm op lhs aluImm cond tgt ft cmpImm =>
    simp only [fusedBranchUseMask] at hsub
    cases hop : op == .mov with
    | true =>
      have : op = .mov := by cases op <;> first | rfl | exact absurd hop (by decide)
      subst this; simp [evalFusedBranch, evalAlu64]
    | false =>
      simp only [hop, Bool.false_eq_true, ↓reduceIte] at hsub
      simp only [evalFusedBranch, eqExcept_getReg_of_regMaskBit heq lhs hsub]
  | aluRegJcc64Imm op lhs rhs cond tgt ft cmpImm =>
    simp only [fusedBranchUseMask] at hsub
    have hr := eqExcept_getReg_of_regMaskBit heq rhs ((MaskSub.or_right _ _).trans hsub)
    cases hop : op == .mov with
    | true =>
      have : op = .mov := by cases op <;> first | rfl | exact absurd hop (by decide)
      subst this; simp only [evalFusedBranch, evalAlu64, hr]
    | false =>
      simp only [hop, Bool.false_eq_true, ↓reduceIte] at hsub
      have hl := eqExcept_getReg_of_regMaskBit heq lhs ((MaskSub.or_left _ _).trans hsub)
      simp only [evalFusedBranch, hl, hr]
  | aluImmJcc64Reg op lhs aluImm cond rhs tgt ft =>
    simp only [fusedBranchUseMask] at hsub
    have hr := eqExcept_getReg_of_regMaskBit heq rhs ((MaskSub.or_right _ _).trans hsub)
    cases hop : op == .mov with
    | true =>
      have : op = .mov := by cases op <;> first | rfl | exact absurd hop (by decide)
      subst this; simp only [evalFusedBranch, evalAlu64, hr]
    | false =>
      simp only [hop, Bool.false_eq_true, ↓reduceIte] at hsub
      have hl := eqExcept_getReg_of_regMaskBit heq lhs ((MaskSub.or_left _ _).trans hsub)
      simp only [evalFusedBranch, hl, hr]
  | aluRegJcc64Reg op lhs rhs1 cond rhs2 tgt ft =>
    simp only [fusedBranchUseMask] at hsub
    have hr2 := eqExcept_getReg_of_regMaskBit heq rhs2 ((MaskSub.or_right _ _).trans hsub)
    have h12 := (MaskSub.or_left _ _).trans hsub
    have hr1 := eqExcept_getReg_of_regMaskBit heq rhs1 ((MaskSub.or_right _ _).trans h12)
    cases hop : op == .mov with
    | true =>
      have : op = .mov := by cases op <;> first | rfl | exact absurd hop (by decide)
      subst this; simp only [evalFusedBranch, evalAlu64, hr1, hr2]
    | false =>
      simp only [hop, Bool.false_eq_true, ↓reduceIte] at h12
      have hl := eqExcept_getReg_of_regMaskBit heq lhs ((MaskSub.or_left _ _).trans h12)
      simp only [evalFusedBranch, hl, hr1, hr2]

private theorem evalFusedBranch_mem_succs' (ver : Version) (fb : FusedBranch) (vm : VmState) (tgtPc : Nat)
    (hfb : evalFusedBranch ver fb vm = some tgtPc) : tgtPc ∈ fusedBranchSuccs fb := by
  cases fb with
  | movJcc64Imm _ _ _ _ _ | movJcc64Reg _ _ _ _ _ | movJcc32Imm _ _ _ _ _ | movJcc32Reg _ _ _ _ _ =>
    simp only [evalFusedBranch, Option.some.injEq] at hfb; subst hfb
    simp only [fusedBranchSuccs]; split <;> simp
  | aluImmJcc64Imm _ _ _ _ _ _ _ | aluRegJcc64Imm _ _ _ _ _ _ _
  | aluImmJcc64Reg _ _ _ _ _ _ _ | aluRegJcc64Reg _ _ _ _ _ _ _ =>
    simp only [evalFusedBranch] at hfb
    split at hfb
    · cases hfb
    · simp only [Option.some.injEq] at hfb; subst hfb
      simp only [fusedBranchSuccs]; split <;> simp

private theorem maskSub_use_of {u d a b : RegMask}
    (h : b = (u ||| (a &&& ~~~d)) &&& allSbpfRegsMask) : MaskSub u b := by
  rw [h]; exact (MaskSub.or_left _ _).trans (MaskSub.and_allSbpf _)

private theorem maskSub_keep_of {u d a b : RegMask}
    (h : b = (u ||| (a &&& ~~~d)) &&& allSbpfRegsMask) : MaskSub (a &&& ~~~d) b := by
  rw [h]; exact (MaskSub.or_right _ _).trans (MaskSub.and_allSbpf _)

private theorem maskSub_after_of {u d a b : RegMask}
    (h : b = (u ||| (a &&& ~~~d)) &&& allSbpfRegsMask) (hd : d = 0#16) : MaskSub a b := by
  have hk := maskSub_keep_of h
  rw [hd] at hk
  have hnot0 : ~~~(0#16 : BitVec 16) = BitVec.allOnes 16 := by decide
  rw [hnot0, BitVec.and_allOnes] at hk
  exact hk

/-- Helper: single-step preservation of `EqExcept (maskDead (liveBeforeAt lb pc))` across any `stepIr`! -/
theorem stepIr_liveEq_preserve (prog : IrProg) (lb : Array RegMask) (sys : SyscallHandler)
    (hvalid : LivenessValid prog lb)
    {st1 st2 : IrState} (hv1 : IrStateValid st1) (hv2 : IrStateValid st2)
    (heq : EqExcept (maskDead (liveBeforeAt lb st1.vm.pc)) st1.vm st2.vm) :
    match stepIr prog sys st1, stepIr prog sys st2 with
    | .halt c1 vm1,     .halt c2 vm2     => OutcomeObsEq (.halt c1 vm1) (.halt c2 vm2)
    | .cont st1',       .cont st2'       =>
        EqExcept (maskDead (liveBeforeAt lb st1'.vm.pc)) st1'.vm st2'.vm
    | .contFused2 st1', .contFused2 st2' =>
        EqExcept (maskDead (liveBeforeAt lb st1'.vm.pc)) st1'.vm st2'.vm
    | _,                _                => False := by
  have hpc_eq : st1.vm.pc = st2.vm.pc := heq.1
  have hcu_eq : st1.vm.cu = st2.vm.cu := heq.2.1
  have hfr_eq : st1.vm.frames = st2.vm.frames := heq.2.2.1
  have hmem_eq : st1.vm.mem = st2.vm.mem := heq.2.2.2.1
  have hsz_lb : lb.size = prog.ops.size := hvalid.1
  by_cases hcu : st1.vm.cu ≤ 0
  · have hcu2 : st2.vm.cu ≤ 0 := by rw [← hcu_eq]; exact hcu
    simp only [stepIr, hcu, hcu2, ↓reduceIte]
    exact OutcomeObsEq.of_halt_ne_ok (by decide) heq
  · have hcu2 : ¬ (st2.vm.cu ≤ 0) := by rw [← hcu_eq]; exact hcu
    by_cases hpc_ge : st1.vm.pc ≥ prog.numSlots
    · have hpc2 : st2.vm.pc ≥ prog.numSlots := by rw [← hpc_eq]; exact hpc_ge
      simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, ↓reduceIte]
      exact OutcomeObsEq.of_halt_ne_ok (by decide) heq
    · have hpc2 : ¬ (st2.vm.pc ≥ prog.numSlots) := by rw [← hpc_eq]; exact hpc_ge
      by_cases hpc_ops : st1.vm.pc < prog.ops.size
      · have hlb_pc : liveBeforeAt lb st1.vm.pc = lb[st1.vm.pc]! := by
          simp [liveBeforeAt, hsz_lb, hpc_ops]
        rw [hlb_pc] at heq
        have hloc := hvalid.2 st1.vm.pc hpc_ops
        cases hop : prog.ops[st1.vm.pc]! with
        | none =>
          have hop2 : prog.ops[st2.vm.pc]! = none := by rw [← hpc_eq]; exact hop
          simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte]
          exact OutcomeObsEq.of_halt_ne_ok (by decide) heq
        | some op =>
          simp only [hop] at hloc
          have hop2 : prog.ops[st2.vm.pc]! = some op := by rw [← hpc_eq]; exact hop
          have heq1 : EqExcept (maskDead lb[st1.vm.pc]!)
              { st1.vm with cu := st1.vm.cu - 1 } { st2.vm with cu := st2.vm.cu - 1 } := by
            rw [hcu_eq]; exact EqExcept.with_cu heq (st2.vm.cu - 1)
          have hv1' : IrStateValid { st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } } :=
            irStateValid_with_cu_pc hv1 (st1.vm.cu - 1) st1.vm.pc
          have hv2' : IrStateValid { st2 with vm := { st2.vm with cu := st2.vm.cu - 1 } } :=
            irStateValid_with_cu_pc hv2 (st2.vm.cu - 1) st2.vm.pc
          cases op with
          | sbpf insn =>
            cases insn with
            | callImm tgt =>
              simp only [computeBeforeMask, insnBeforeMask] at hloc
              rw [hloc] at heq
              have hvm := eqExcept_allSbpfRegsMask_eq heq
              have hstep := stepIr_same_op_eq (prog1 := prog) (prog2 := prog) sys rfl rfl
                (fun _ => rfl) hv1 hv2 hvm (by rw [hvm])
              cases h1 : stepIr prog sys st1 <;> cases h2 : stepIr prog sys st2 <;>
                simp only [h1, h2] at hstep
              · exact EqExcept.of_eq hstep
              · exact EqExcept.of_eq hstep
              · rcases hstep with ⟨rfl, rfl⟩; exact OutcomeObsEq.refl _
            | callSyscall hash =>
              simp only [computeBeforeMask, insnBeforeMask] at hloc
              rw [hloc] at heq
              have hvm := eqExcept_allSbpfRegsMask_eq heq
              have hstep := stepIr_same_op_eq (prog1 := prog) (prog2 := prog) sys rfl rfl
                (fun _ => rfl) hv1 hv2 hvm (by rw [hvm])
              cases h1 : stepIr prog sys st1 <;> cases h2 : stepIr prog sys st2 <;>
                simp only [h1, h2] at hstep
              · exact EqExcept.of_eq hstep
              · exact EqExcept.of_eq hstep
              · rcases hstep with ⟨rfl, rfl⟩; exact OutcomeObsEq.refl _
            | callReg r =>
              simp only [computeBeforeMask, insnBeforeMask] at hloc
              rw [hloc] at heq
              have hvm := eqExcept_allSbpfRegsMask_eq heq
              have hstep := stepIr_same_op_eq (prog1 := prog) (prog2 := prog) sys rfl rfl
                (fun _ => rfl) hv1 hv2 hvm (by rw [hvm])
              cases h1 : stepIr prog sys st1 <;> cases h2 : stepIr prog sys st2 <;>
                simp only [h1, h2] at hstep
              · exact EqExcept.of_eq hstep
              · exact EqExcept.of_eq hstep
              · rcases hstep with ⟨rfl, rfl⟩; exact OutcomeObsEq.refl _
            | exit =>
              simp only [computeBeforeMask, insnBeforeMask] at hloc
              rw [hloc] at heq1
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr]
              by_cases hf : st2.vm.frames.size > 0
              · have hf1 : st1.vm.frames.size > 0 := by rw [hfr_eq]; exact hf
                have hfb : st1.vm.frames.back! = st2.vm.frames.back! := congrArg Array.back! hfr_eq
                have hfp : st1.vm.frames.pop = st2.vm.frames.pop := congrArg Array.pop hfr_eq
                simp only [hf, hf1, ↓reduceIte, IrState.clearWins, hfb, hfp]
                exact EqExcept.of_eq (eqExcept_exit_callee_restore_mask heq1 _ _ _ _ _ _ _)
              · have hf1 : ¬ (st1.vm.frames.size > 0) := by rw [hfr_eq]; exact hf
                simp only [hf, hf1, ↓reduceIte]
                have hr0 : maskDead exitLiveMask 0 = false := by decide
                exact OutcomeObsEq.of_halt_ok heq1 hr0
            | alu64Imm aop dst imm =>
              simp only [computeBeforeMask, insnBeforeMask] at hloc
              have huse := maskSub_use_of hloc
              have hkeep := maskSub_keep_of hloc
              have hsucc_sub :=
                liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.alu64Imm aop dst imm))
                  [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
              have hval : evalAlu64 prog.version aop true ({ st1.vm with cu := st1.vm.cu - 1 }.getReg dst) (sext32To64 imm) =
                  evalAlu64 prog.version aop true ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) := by
                cases hmov : aop == .mov with
                | true =>
                  have : aop = .mov := by cases aop <;> first | rfl | exact absurd hmov (by decide)
                  subst this; rfl
                | false =>
                  simp only [insnUseMask, hmov, Bool.false_eq_true, ↓reduceIte] at huse
                  rw [eqExcept_getReg_of_regMaskBit heq1 dst huse]
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, hval,
                IrState.setReg, Insn.slots]
              cases evalAlu64 prog.version aop true ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some v =>
                rw [← hpc_eq]
                rcases Bool.eq_false_or_eq_true (aop == .mov) with hmov | hmov
                · simp only [insnDefMask, hmov, ↓reduceIte] at hkeep
                  exact EqExcept.with_pc (eqExcept_setReg_of_defMask dst v (maskSub_keep_succ dst hsucc_sub hkeep) heq1) (st1.vm.pc + 1)
                · have ha := maskSub_after_of hloc (by simp [insnDefMask, hmov])
                  exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (eqExcept_setReg_same_pc heq1 dst v (st1.vm.pc + 1))
            | alu64Reg aop dst src =>
              simp only [computeBeforeMask, insnBeforeMask] at hloc
              have huse := maskSub_use_of hloc
              have hkeep := maskSub_keep_of hloc
              have hsucc_sub :=
                liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.alu64Reg aop dst src))
                  [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
              simp only [insnUseMask] at huse
              have hsrc := eqExcept_getReg_of_regMaskBit heq1 src ((MaskSub.or_right _ _).trans huse)
              have hval : evalAlu64 prog.version aop false ({ st1.vm with cu := st1.vm.cu - 1 }.getReg dst) ({ st1.vm with cu := st1.vm.cu - 1 }.getReg src) =
                  evalAlu64 prog.version aop false ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) := by
                cases hmov : aop == .mov with
                | true =>
                  have : aop = .mov := by cases aop <;> first | rfl | exact absurd hmov (by decide)
                  subst this; simp [evalAlu64, hsrc]
                | false =>
                  simp only [hmov, Bool.false_eq_true, ↓reduceIte] at huse
                  have hdst := eqExcept_getReg_of_regMaskBit heq1 dst ((MaskSub.or_left _ _).trans huse)
                  rw [hdst, hsrc]
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, hval,
                IrState.setReg, Insn.slots]
              cases evalAlu64 prog.version aop false ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some v =>
                rw [← hpc_eq]
                rcases Bool.eq_false_or_eq_true (aop == .mov) with hmov | hmov
                · simp only [insnDefMask, hmov, ↓reduceIte] at hkeep
                  exact EqExcept.with_pc (eqExcept_setReg_of_defMask dst v (maskSub_keep_succ dst hsucc_sub hkeep) heq1) (st1.vm.pc + 1)
                · have ha := maskSub_after_of hloc (by simp [insnDefMask, hmov])
                  exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (eqExcept_setReg_same_pc heq1 dst v (st1.vm.pc + 1))
            | alu32Imm aop dst imm =>
              simp only [computeBeforeMask, insnBeforeMask] at hloc
              have huse := maskSub_use_of hloc
              have hkeep := maskSub_keep_of hloc
              have hsucc_sub :=
                liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.alu32Imm aop dst imm))
                  [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
              have hval : evalAlu32 prog.version aop true ({ st1.vm with cu := st1.vm.cu - 1 }.getReg dst) (sext32To64 imm) =
                  evalAlu32 prog.version aop true ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) := by
                cases hmov : aop == .mov with
                | true =>
                  have : aop = .mov := by cases aop <;> first | rfl | exact absurd hmov (by decide)
                  subst this; rfl
                | false =>
                  simp only [insnUseMask, hmov, Bool.false_eq_true, ↓reduceIte] at huse
                  rw [eqExcept_getReg_of_regMaskBit heq1 dst huse]
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, hval,
                IrState.setReg, Insn.slots]
              cases evalAlu32 prog.version aop true ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) (sext32To64 imm) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some v =>
                rw [← hpc_eq]
                rcases Bool.eq_false_or_eq_true (aop == .mov) with hmov | hmov
                · simp only [insnDefMask, hmov, ↓reduceIte] at hkeep
                  exact EqExcept.with_pc (eqExcept_setReg_of_defMask dst v (maskSub_keep_succ dst hsucc_sub hkeep) heq1) (st1.vm.pc + 1)
                · have ha := maskSub_after_of hloc (by simp [insnDefMask, hmov])
                  exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (eqExcept_setReg_same_pc heq1 dst v (st1.vm.pc + 1))
            | alu32Reg aop dst src =>
              simp only [computeBeforeMask, insnBeforeMask] at hloc
              have huse := maskSub_use_of hloc
              have hkeep := maskSub_keep_of hloc
              have hsucc_sub :=
                liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.alu32Reg aop dst src))
                  [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
              simp only [insnUseMask] at huse
              have hsrc := eqExcept_getReg_of_regMaskBit heq1 src ((MaskSub.or_right _ _).trans huse)
              have hval : evalAlu32 prog.version aop false ({ st1.vm with cu := st1.vm.cu - 1 }.getReg dst) ({ st1.vm with cu := st1.vm.cu - 1 }.getReg src) =
                  evalAlu32 prog.version aop false ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) := by
                cases hmov : aop == .mov with
                | true =>
                  have : aop = .mov := by cases aop <;> first | rfl | exact absurd hmov (by decide)
                  subst this; simp [evalAlu32, hsrc]
                | false =>
                  simp only [hmov, Bool.false_eq_true, ↓reduceIte] at huse
                  have hdst := eqExcept_getReg_of_regMaskBit heq1 dst ((MaskSub.or_left _ _).trans huse)
                  rw [hdst, hsrc]
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, hval,
                IrState.setReg, Insn.slots]
              cases evalAlu32 prog.version aop false ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst) ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some v =>
                rw [← hpc_eq]
                rcases Bool.eq_false_or_eq_true (aop == .mov) with hmov | hmov
                · simp only [insnDefMask, hmov, ↓reduceIte] at hkeep
                  exact EqExcept.with_pc (eqExcept_setReg_of_defMask dst v (maskSub_keep_succ dst hsucc_sub hkeep) heq1) (st1.vm.pc + 1)
                · have ha := maskSub_after_of hloc (by simp [insnDefMask, hmov])
                  exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (eqExcept_setReg_same_pc heq1 dst v (st1.vm.pc + 1))
            | endian k dst =>
              simp only [computeBeforeMask, insnBeforeMask] at hloc
              have huse := maskSub_use_of hloc
              have ha := maskSub_after_of hloc rfl
              have hsucc_sub :=
                liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.endian k dst))
                  [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
              simp only [insnUseMask] at huse
              have hdst := eqExcept_getReg_of_regMaskBit heq1 dst huse
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, hdst,
                IrState.setReg, Insn.slots]
              rw [← hpc_eq]
              exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (eqExcept_setReg_same_pc heq1 dst _ (st1.vm.pc + 1))
            | lddw dst imm =>
              simp only [computeBeforeMask, insnBeforeMask] at hloc
              have hkeep := maskSub_keep_of hloc
              simp only [insnDefMask] at hkeep
              have hsucc_sub :=
                liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.lddw dst imm))
                  [st1.vm.pc + 2] rfl (List.mem_singleton.mpr rfl)
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr,
                IrState.setReg, Insn.slots]
              rw [← hpc_eq]
              exact EqExcept.with_pc (eqExcept_setReg_of_defMask dst imm (maskSub_keep_succ dst hsucc_sub hkeep) heq1) (st1.vm.pc + 2)
            | ldx w dst src off =>
              simp only [computeBeforeMask, insnBeforeMask] at hloc
              have huse := maskSub_use_of hloc
              have hkeep := maskSub_keep_of hloc
              simp only [insnUseMask] at huse
              simp only [insnDefMask] at hkeep
              have hsucc_sub :=
                liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.ldx w dst src off))
                  [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
              have hsrc := eqExcept_getReg_of_regMaskBit heq1 src huse
              have hld : st1.vm.mem.load w ({ st1.vm with cu := st1.vm.cu - 1 }.getReg src + sextInt64 off.toInt) =
                  st2.vm.mem.load w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src + sextInt64 off.toInt) := by
                rw [hmem_eq, hsrc]
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, hld,
                IrState.setReg, Insn.slots]
              cases st2.vm.mem.load w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src + sextInt64 off.toInt) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some v =>
                rw [← hpc_eq]
                exact EqExcept.with_pc (eqExcept_setReg_of_defMask dst v (maskSub_keep_succ dst hsucc_sub hkeep) heq1) (st1.vm.pc + 1)
            | stx w dst src off =>
              simp only [computeBeforeMask, insnBeforeMask] at hloc
              have huse := maskSub_use_of hloc
              have ha := maskSub_after_of hloc rfl
              simp only [insnUseMask] at huse
              have hsucc_sub :=
                liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.stx w dst src off))
                  [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
              have hdst := eqExcept_getReg_of_regMaskBit heq1 dst ((MaskSub.or_left _ _).trans huse)
              have hsrc := eqExcept_getReg_of_regMaskBit heq1 src ((MaskSub.or_right _ _).trans huse)
              have hst : st1.vm.mem.store w ({ st1.vm with cu := st1.vm.cu - 1 }.getReg dst + sextInt64 off.toInt)
                    ({ st1.vm with cu := st1.vm.cu - 1 }.getReg src) =
                  st2.vm.mem.store w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst + sextInt64 off.toInt)
                    ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) := by
                rw [hmem_eq, hdst, hsrc]
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, hst, Insn.slots]
              cases st2.vm.mem.store w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst + sextInt64 off.toInt)
                  ({ st2.vm with cu := st2.vm.cu - 1 }.getReg src) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some m' =>
                rw [← hpc_eq]
                exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (EqExcept.with_mem_pc heq1 m' (st1.vm.pc + 1))
            | stImm w dst off imm =>
              simp only [computeBeforeMask, insnBeforeMask] at hloc
              have huse := maskSub_use_of hloc
              have ha := maskSub_after_of hloc rfl
              simp only [insnUseMask] at huse
              have hsucc_sub :=
                liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.stImm w dst off imm))
                  [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
              have hdst := eqExcept_getReg_of_regMaskBit heq1 dst huse
              have hst : st1.vm.mem.store w ({ st1.vm with cu := st1.vm.cu - 1 }.getReg dst + sextInt64 off.toInt) (sext32To64 imm) =
                  st2.vm.mem.store w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst + sextInt64 off.toInt) (sext32To64 imm) := by
                rw [hmem_eq, hdst]
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, hst, Insn.slots]
              cases st2.vm.mem.store w ({ st2.vm with cu := st2.vm.cu - 1 }.getReg dst + sextInt64 off.toInt) (sext32To64 imm) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some m' =>
                rw [← hpc_eq]
                exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (EqExcept.with_mem_pc heq1 m' (st1.vm.pc + 1))
            | ja off =>
              simp only [computeBeforeMask, insnBeforeMask] at hloc
              have ha := maskSub_after_of hloc rfl
              have hsucc_sub :=
                liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc (.sbpf (.ja off))
                  [jumpTargetPc st1.vm.pc off] rfl (List.mem_singleton.mpr rfl)
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, IrState.clearWins]
              rw [← hpc_eq]
              exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (EqExcept.with_pc heq1 (jumpTargetPc st1.vm.pc off))
            | jcc64Imm cond dst off imm =>
              simp only [computeBeforeMask, insnBeforeMask] at hloc
              have huse := maskSub_use_of hloc
              have ha := maskSub_after_of hloc rfl
              simp only [insnUseMask] at huse
              have hdst := eqExcept_getReg_of_regMaskBit heq1 dst huse
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, hdst,
                IrState.clearWins, Insn.slots]
              have hgr : ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg dst = st2.vm.getReg dst := rfl
              rw [hgr, ← hpc_eq]
              by_cases htk : evalJcc64 cond (st2.vm.getReg dst) (sext32To64 imm) = true
              · simp only [htk, ↓reduceIte]
                have hsucc_sub := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc
                  (.sbpf (.jcc64Imm cond dst off imm)) [jumpTargetPc st1.vm.pc off, st1.vm.pc + 1] rfl
                  (s := jumpTargetPc st1.vm.pc off) (by simp)
                exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (EqExcept.with_pc heq1 _)
              · simp only [htk, ↓reduceIte]
                have hsucc_sub := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc
                  (.sbpf (.jcc64Imm cond dst off imm)) [jumpTargetPc st1.vm.pc off, st1.vm.pc + 1] rfl
                  (s := st1.vm.pc + 1) (by simp)
                exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (EqExcept.with_pc heq1 _)
            | jcc64Reg cond dst src off =>
              simp only [computeBeforeMask, insnBeforeMask] at hloc
              have huse := maskSub_use_of hloc
              have ha := maskSub_after_of hloc rfl
              simp only [insnUseMask] at huse
              have hdst := eqExcept_getReg_of_regMaskBit heq1 dst ((MaskSub.or_left _ _).trans huse)
              have hsrc := eqExcept_getReg_of_regMaskBit heq1 src ((MaskSub.or_right _ _).trans huse)
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, hdst, hsrc,
                IrState.clearWins, Insn.slots]
              have hgr1 : ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg dst = st2.vm.getReg dst := rfl
              have hgr2 : ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src = st2.vm.getReg src := rfl
              rw [hgr1, hgr2, ← hpc_eq]
              by_cases htk : evalJcc64 cond (st2.vm.getReg dst) (st2.vm.getReg src) = true
              · simp only [htk, ↓reduceIte]
                have hsucc_sub := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc
                  (.sbpf (.jcc64Reg cond dst src off)) [jumpTargetPc st1.vm.pc off, st1.vm.pc + 1] rfl
                  (s := jumpTargetPc st1.vm.pc off) (by simp)
                exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (EqExcept.with_pc heq1 _)
              · simp only [htk, ↓reduceIte]
                have hsucc_sub := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc
                  (.sbpf (.jcc64Reg cond dst src off)) [jumpTargetPc st1.vm.pc off, st1.vm.pc + 1] rfl
                  (s := st1.vm.pc + 1) (by simp)
                exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (EqExcept.with_pc heq1 _)
            | jcc32Imm cond dst off imm =>
              simp only [computeBeforeMask, insnBeforeMask] at hloc
              have huse := maskSub_use_of hloc
              have ha := maskSub_after_of hloc rfl
              simp only [insnUseMask] at huse
              have hdst := eqExcept_getReg_of_regMaskBit heq1 dst huse
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, hdst,
                IrState.clearWins, Insn.slots]
              have hgr : ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg dst = st2.vm.getReg dst := rfl
              rw [hgr, ← hpc_eq]
              by_cases htk : evalJcc32 cond (st2.vm.getReg dst) (sext32To64 imm) = true
              · simp only [htk, ↓reduceIte]
                have hsucc_sub := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc
                  (.sbpf (.jcc32Imm cond dst off imm)) [jumpTargetPc st1.vm.pc off, st1.vm.pc + 1] rfl
                  (s := jumpTargetPc st1.vm.pc off) (by simp)
                exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (EqExcept.with_pc heq1 _)
              · simp only [htk, ↓reduceIte]
                have hsucc_sub := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc
                  (.sbpf (.jcc32Imm cond dst off imm)) [jumpTargetPc st1.vm.pc off, st1.vm.pc + 1] rfl
                  (s := st1.vm.pc + 1) (by simp)
                exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (EqExcept.with_pc heq1 _)
            | jcc32Reg cond dst src off =>
              simp only [computeBeforeMask, insnBeforeMask] at hloc
              have huse := maskSub_use_of hloc
              have ha := maskSub_after_of hloc rfl
              simp only [insnUseMask] at huse
              have hdst := eqExcept_getReg_of_regMaskBit heq1 dst ((MaskSub.or_left _ _).trans huse)
              have hsrc := eqExcept_getReg_of_regMaskBit heq1 src ((MaskSub.or_right _ _).trans huse)
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepSbpfIr, hdst, hsrc,
                IrState.clearWins, Insn.slots]
              have hgr1 : ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg dst = st2.vm.getReg dst := rfl
              have hgr2 : ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src = st2.vm.getReg src := rfl
              rw [hgr1, hgr2, ← hpc_eq]
              by_cases htk : evalJcc32 cond (st2.vm.getReg dst) (st2.vm.getReg src) = true
              · simp only [htk, ↓reduceIte]
                have hsucc_sub := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc
                  (.sbpf (.jcc32Reg cond dst src off)) [jumpTargetPc st1.vm.pc off, st1.vm.pc + 1] rfl
                  (s := jumpTargetPc st1.vm.pc off) (by simp)
                exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (EqExcept.with_pc heq1 _)
              · simp only [htk, ↓reduceIte]
                have hsucc_sub := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc
                  (.sbpf (.jcc32Reg cond dst src off)) [jumpTargetPc st1.vm.pc off, st1.vm.pc + 1] rfl
                  (s := st1.vm.pc + 1) (by simp)
                exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (EqExcept.with_pc heq1 _)
          | nop cost =>
            simp only [computeBeforeMask, insnBeforeMask] at hloc
            have ha := maskSub_after_of hloc rfl
            have hsucc_sub := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc
              (.nop cost) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
            simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte]
            rw [← hpc_eq, ← hcu_eq]
            exact MaskSub.mono_eqExcept (hsucc_sub.trans ha)
              (eqExcept_with_cu_pc heq (st1.vm.cu - Int64.ofInt cost) (st1.vm.pc + 1))
          | fusedCmpBranch fb cost =>
            simp only [computeBeforeMask, insnBeforeMask] at hloc
            have huse := maskSub_use_of hloc
            have ha := maskSub_after_of hloc rfl
            simp only [opUseMask] at huse
            have hev := fusedBranch_eval_of_liveEq prog.version fb lb[st1.vm.pc]! heq1 huse
            simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, hev]
            cases hfb : evalFusedBranch prog.version fb { st2.vm with cu := st2.vm.cu - 1 } with
            | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
            | some tgtPc =>
              by_cases hcu1 : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).cu ≤ 0
              · have hcu1' : ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).cu ≤ 0 := by
                  simpa [hcu_eq] using hcu1
                simp only [hcu1, hcu1', ↓reduceIte]
                rw [← hpc_eq]
                exact OutcomeObsEq.of_halt_ne_ok (by decide) (EqExcept.with_pc heq1 (st1.vm.pc + 1))
              · have hcu1' : ¬ ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).cu ≤ 0 := by
                  simpa [hcu_eq] using hcu1
                simp only [hcu1, hcu1', ↓reduceIte, IrState.clearWins]
                have hmem := evalFusedBranch_mem_succs' prog.version fb _ tgtPc hfb
                have hsucc_sub := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc
                  (.fusedCmpBranch fb cost) (fusedBranchSuccs fb) rfl hmem
                rw [← hcu_eq]
                exact MaskSub.mono_eqExcept (hsucc_sub.trans ha)
                  (eqExcept_with_cu_pc heq1 (st1.vm.cu - 1 - 1) tgtPc)
          | checkedWindow base minOff span wr body =>
            simp only [computeBeforeMask, insnBeforeMask] at hloc
            have huse := maskSub_use_of hloc
            have hkeep := maskSub_keep_of hloc
            simp only [opUseMask] at huse
            have hbodyUse := (MaskSub.or_right _ _).trans huse
            have hsucc_sub := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc
              (.checkedWindow base minOff span wr body) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
            have hvw1 : ∀ lw, checkWindow st1.vm.mem base (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg base) minOff span wr = some lw →
                WinValid { st1.vm with cu := st1.vm.cu - 1 } lw :=
              fun lw hlw => checkWindow_valid { st1.vm with cu := st1.vm.cu - 1 } base minOff span wr hlw
            have hvw2 : ∀ lw, checkWindow st2.vm.mem base (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base) minOff span wr = some lw →
                WinValid { st2.vm with cu := st2.vm.cu - 1 } lw :=
              fun lw hlw => checkWindow_valid { st2.vm with cu := st2.vm.cu - 1 } base minOff span wr hlw
            cases body with
            | load w dst b off =>
              simp only [fastMemUseMask] at hbodyUse
              simp only [opDefMask, fastMemDefMask] at hkeep
              have hb := eqExcept_getReg_of_regMaskBit heq1 b hbodyUse
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepFastMemOp]
              rw [fastMemLoad_eq_slow _ _ hvw1, fastMemLoad_eq_slow _ _ hvw2]
              have hld : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.load w
                  (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt) =
                  ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
                  (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt) := by
                rw [hb]; dsimp only; rw [hmem_eq]
              simp only [hld, IrState.setReg]
              cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
                  (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some v =>
                rw [← hpc_eq]
                exact EqExcept.with_pc (eqExcept_setReg_of_defMask dst v (maskSub_keep_succ dst hsucc_sub hkeep) heq1) (st1.vm.pc + 1)
            | storeReg w b src off =>
              simp only [fastMemUseMask] at hbodyUse
              have ha := maskSub_after_of hloc rfl
              have hb := eqExcept_getReg_of_regMaskBit heq1 b ((MaskSub.or_left _ _).trans hbodyUse)
              have hs := eqExcept_getReg_of_regMaskBit heq1 src ((MaskSub.or_right _ _).trans hbodyUse)
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepFastMemOp]
              rw [fastMemStore_eq_slow _ _ hvw1, fastMemStore_eq_slow _ _ hvw2]
              have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
                  (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt)
                  (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg src) =
                  ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                  (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt)
                  (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) := by
                rw [hb, hs]; dsimp only; rw [hmem_eq]
              simp only [hst]
              cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                  (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt)
                  (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some m' =>
                rw [← hpc_eq]
                exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (EqExcept.with_mem_pc heq1 m' (st1.vm.pc + 1))
            | storeImm w b off imm =>
              simp only [fastMemUseMask] at hbodyUse
              have ha := maskSub_after_of hloc rfl
              have hb := eqExcept_getReg_of_regMaskBit heq1 b hbodyUse
              simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepFastMemOp]
              rw [fastMemStore_eq_slow _ _ hvw1, fastMemStore_eq_slow _ _ hvw2]
              have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
                  (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt) (sext32To64 imm) =
                  ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                  (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt) (sext32To64 imm) := by
                rw [hb]; dsimp only; rw [hmem_eq]
              simp only [hst]
              cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                  (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg b + sextInt64 off.toInt) (sext32To64 imm) with
              | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
              | some m' =>
                rw [← hpc_eq]
                exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (EqExcept.with_mem_pc heq1 m' (st1.vm.pc + 1))
          | fastMemLoad w dst base off =>
            simp only [computeBeforeMask, insnBeforeMask] at hloc
            have huse := maskSub_use_of hloc
            have hkeep := maskSub_keep_of hloc
            simp only [opUseMask] at huse
            simp only [opDefMask] at hkeep
            have hsucc_sub := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc
              (.fastMemLoad w dst base off) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
            have hb := eqExcept_getReg_of_regMaskBit heq1 base huse
            simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepFastMemOp]
            rw [fastMemLoad_eq_slow _ st1.win hv1'.1, fastMemLoad_eq_slow _ st2.win hv2'.1]
            have hld : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.load w
                (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) =
                ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) := by
              rw [hb]; dsimp only; rw [hmem_eq]
            simp only [hld, IrState.setReg]
            cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) with
            | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
            | some v =>
              rw [← hpc_eq]
              have hsub' : MaskSub (liveBeforeAt lb (st1.vm.pc + 1) &&& ~~~(regMaskBit dst)) lb[st1.vm.pc]! := by
                intro i hi h0
                have h1 := hkeep i hi h0
                rw [bv16_and_one_shift_eq_zero_iff _ (by omega)] at h1 ⊢
                simp only [BitVec.getLsbD_and, Bool.and_eq_false_iff] at h1 ⊢
                rcases h1 with ha | hd
                · left
                  exact (bv16_and_one_shift_eq_zero_iff _ (by omega)).mp
                    (hsucc_sub i hi ((bv16_and_one_shift_eq_zero_iff _ (by omega)).mpr ha))
                · right; exact hd
              exact EqExcept.with_pc (eqExcept_setReg_of_defMask dst v hsub' heq1) (st1.vm.pc + 1)
          | fastMemStoreReg w base src off =>
            simp only [computeBeforeMask, insnBeforeMask] at hloc
            have huse := maskSub_use_of hloc
            have ha := maskSub_after_of hloc rfl
            simp only [opUseMask] at huse
            have hsucc_sub := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc
              (.fastMemStoreReg w base src off) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
            have hb := eqExcept_getReg_of_regMaskBit heq1 base ((MaskSub.or_left _ _).trans huse)
            have hs := eqExcept_getReg_of_regMaskBit heq1 src ((MaskSub.or_right _ _).trans huse)
            simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepFastMemOp]
            rw [fastMemStore_eq_slow _ st1.win hv1'.1, fastMemStore_eq_slow _ st2.win hv2'.1]
            have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
                (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt)
                (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg src) =
                ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt)
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) := by
              rw [hb, hs]; dsimp only; rw [hmem_eq]
            simp only [hst]
            cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt)
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) with
            | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
            | some m' =>
              rw [← hpc_eq]
              exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (EqExcept.with_mem_pc heq1 m' (st1.vm.pc + 1))
          | fastMemStoreImm w base off imm =>
            simp only [computeBeforeMask, insnBeforeMask] at hloc
            have huse := maskSub_use_of hloc
            have ha := maskSub_after_of hloc rfl
            simp only [opUseMask] at huse
            have hsucc_sub := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc
              (.fastMemStoreImm w base off imm) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
            have hb := eqExcept_getReg_of_regMaskBit heq1 base huse
            simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, stepFastMemOp]
            rw [fastMemStore_eq_slow _ st1.win hv1'.1, fastMemStore_eq_slow _ st2.win hv2'.1]
            have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
                (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) (sext32To64 imm) =
                ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) (sext32To64 imm) := by
              rw [hb]; dsimp only; rw [hmem_eq]
            simp only [hst]
            cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) (sext32To64 imm) with
            | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
            | some m' =>
              rw [← hpc_eq]
              exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (EqExcept.with_mem_pc heq1 m' (st1.vm.pc + 1))
          | frameBump delta minOff span wr =>
            simp only [computeBeforeMask, insnBeforeMask] at hloc
            have huse := maskSub_use_of hloc
            have ha := maskSub_after_of hloc rfl
            simp only [opUseMask] at huse
            have hsucc_sub := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc
              (.frameBump delta minOff span wr) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
            have hr10 := eqExcept_getReg_of_regMaskBit heq1 10 huse
            simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte, IrState.setReg, hr10]
            rw [← hpc_eq]
            exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (eqExcept_setReg_same_pc heq1 10 _ (st1.vm.pc + 1))
          | fastStackLoad w dst off =>
            simp only [computeBeforeMask, insnBeforeMask] at hloc
            have huse := maskSub_use_of hloc
            have hkeep := maskSub_keep_of hloc
            simp only [opUseMask] at huse
            simp only [opDefMask] at hkeep
            have hsucc_sub := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc
              (.fastStackLoad w dst off) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
            have hr10 := eqExcept_getReg_of_regMaskBit heq1 10 huse
            simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte]
            rw [fastStackLoad_eq_slow _ st1.stackWin hv1'.2, fastStackLoad_eq_slow _ st2.stackWin hv2'.2]
            have hld : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.load w
                (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) =
                ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) := by
              rw [hr10]; dsimp only; rw [hmem_eq]
            simp only [hld, IrState.setReg]
            cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.load w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) with
            | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
            | some v =>
              rw [← hpc_eq]
              have hsub' : MaskSub (liveBeforeAt lb (st1.vm.pc + 1) &&& ~~~(regMaskBit dst)) lb[st1.vm.pc]! := by
                intro i hi h0
                have h1 := hkeep i hi h0
                rw [bv16_and_one_shift_eq_zero_iff _ (by omega)] at h1 ⊢
                simp only [BitVec.getLsbD_and, Bool.and_eq_false_iff] at h1 ⊢
                rcases h1 with ha | hd
                · left
                  exact (bv16_and_one_shift_eq_zero_iff _ (by omega)).mp
                    (hsucc_sub i hi ((bv16_and_one_shift_eq_zero_iff _ (by omega)).mpr ha))
                · right; exact hd
              exact EqExcept.with_pc (eqExcept_setReg_of_defMask dst v hsub' heq1) (st1.vm.pc + 1)
          | fastStackStoreReg w src off =>
            simp only [computeBeforeMask, insnBeforeMask] at hloc
            have huse := maskSub_use_of hloc
            have ha := maskSub_after_of hloc rfl
            simp only [opUseMask] at huse
            have hsucc_sub := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc
              (.fastStackStoreReg w src off) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
            have hr10 := eqExcept_getReg_of_regMaskBit heq1 10 ((MaskSub.or_left _ _).trans huse)
            have hs := eqExcept_getReg_of_regMaskBit heq1 src ((MaskSub.or_right _ _).trans huse)
            simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte]
            rw [fastStackStore_eq_slow _ st1.stackWin hv1'.2, fastStackStore_eq_slow _ st2.stackWin hv2'.2]
            have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
                (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt)
                (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg src) =
                ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt)
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) := by
              rw [hr10, hs]; dsimp only; rw [hmem_eq]
            simp only [hst]
            cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt)
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg src) with
            | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
            | some m' =>
              rw [← hpc_eq]
              exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (EqExcept.with_mem_pc heq1 m' (st1.vm.pc + 1))
          | fastStackStoreImm w off imm =>
            simp only [computeBeforeMask, insnBeforeMask] at hloc
            have huse := maskSub_use_of hloc
            have ha := maskSub_after_of hloc rfl
            simp only [opUseMask] at huse
            have hsucc_sub := liveBeforeAt_sub_afterMask prog.ops lb hsz_lb st1.vm.pc
              (.fastStackStoreImm w off imm) [st1.vm.pc + 1] rfl (List.mem_singleton.mpr rfl)
            have hr10 := eqExcept_getReg_of_regMaskBit heq1 10 huse
            simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop, hop2, ↓reduceIte]
            rw [fastStackStore_eq_slow _ st1.stackWin hv1'.2, fastStackStore_eq_slow _ st2.stackWin hv2'.2]
            have hst : ({ st1.vm with cu := st1.vm.cu - 1 } : VmState).mem.store w
                (({ st1.vm with cu := st1.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) (sext32To64 imm) =
                ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) (sext32To64 imm) := by
              rw [hr10]; dsimp only; rw [hmem_eq]
            simp only [hst]
            cases ({ st2.vm with cu := st2.vm.cu - 1 } : VmState).mem.store w
                (({ st2.vm with cu := st2.vm.cu - 1 } : VmState).getReg 10 + sextInt64 off.toInt) (sext32To64 imm) with
            | none => exact OutcomeObsEq.of_halt_ne_ok (by decide) heq1
            | some m' =>
              rw [← hpc_eq]
              exact MaskSub.mono_eqExcept (hsucc_sub.trans ha) (EqExcept.with_mem_pc heq1 m' (st1.vm.pc + 1))
      · -- `st1.vm.pc ≥ prog.ops.size`: `prog.ops[pc]! = none`, halts `.invalidCallTarget`
        have hop1 : prog.ops[st1.vm.pc]! = none := by
          rw [getElem!_neg prog.ops st1.vm.pc hpc_ops]; rfl
        have hop2 : prog.ops[st2.vm.pc]! = none := by rw [← hpc_eq]; exact hop1
        simp only [stepIr, hcu, hcu2, hpc_ge, hpc2, hop1, hop2, ↓reduceIte]
        exact OutcomeObsEq.of_halt_ne_ok (by decide) heq

/-- Multi-step universal soundness of any valid `BitVec 16` liveness table `lb`. -/
theorem liveBefore_runIrState_sound (prog : IrProg) (lb : Array RegMask) (sys : SyscallHandler)
    (hvalid : LivenessValid prog lb) :
    ∀ (fuel : Nat) (st1 st2 : IrState),
      IrStateValid st1 → IrStateValid st2 →
      EqExcept (maskDead (liveBeforeAt lb st1.vm.pc)) st1.vm st2.vm →
      OutcomeObsEq (runIrState prog sys fuel st1) (runIrState prog sys fuel st2) := by
  intro fuel
  suffices hstrong : ∀ (bound fuel : Nat) (st1 st2 : IrState),
      fuel ≤ bound → IrStateValid st1 → IrStateValid st2 →
      EqExcept (maskDead (liveBeforeAt lb st1.vm.pc)) st1.vm st2.vm →
      OutcomeObsEq (runIrState prog sys fuel st1) (runIrState prog sys fuel st2) from
    fun st1 st2 hv1 hv2 heq => hstrong fuel fuel st1 st2 (Nat.le_refl _) hv1 hv2 heq
  intro bound
  induction bound with
  | zero =>
    intro fuel st1 st2 hle _ _ heq
    have h0 : fuel = 0 := by omega
    subst h0
    simp only [runIrState]
    exact OutcomeObsEq.of_halt_ne_ok (by decide) heq
  | succ b ih =>
    intro fuel st1 st2 hle hv1 hv2 heq
    cases fuel with
    | zero =>
      simp only [runIrState]
      exact OutcomeObsEq.of_halt_ne_ok (by decide) heq
    | succ n =>
      simp only [runIrState]
      have hstep := stepIr_liveEq_preserve prog lb sys hvalid hv1 hv2 heq
      cases h1 : stepIr prog sys st1 with
      | halt c1 vm1 =>
        cases h2 : stepIr prog sys st2 with
        | halt c2 vm2 => simp only [h1, h2] at hstep; exact hstep
        | cont _ | contFused2 _ => simp only [h1, h2] at hstep
      | cont st1' =>
        cases h2 : stepIr prog sys st2 with
        | cont st2' =>
          simp only [h1, h2] at hstep
          have hv1' := (stepIr_preserves_valid prog sys hv1).1 h1
          have hv2' := (stepIr_preserves_valid prog sys hv2).1 h2
          exact ih n st1' st2' (by omega) hv1' hv2' hstep
        | halt _ _ | contFused2 _ => simp only [h1, h2] at hstep
      | contFused2 st1' =>
        cases h2 : stepIr prog sys st2 with
        | contFused2 st2' =>
          simp only [h1, h2] at hstep
          cases n with
          | zero =>
            have h0eq : EqExcept (maskDead (liveBeforeAt lb st1.vm.pc))
                { st1.vm with cu := st1.vm.cu - 1, pc := st1.vm.pc + 1 }
                { st2.vm with cu := st2.vm.cu - 1, pc := st2.vm.pc + 1 } := by
              obtain ⟨hpc1, hcu1, hfr1, hmem1, hsz1, hreg1⟩ := heq
              exact ⟨by dsimp only; rw [hpc1], by dsimp only; rw [hcu1], hfr1, hmem1, hsz1, hreg1⟩
            exact OutcomeObsEq.of_halt_ne_ok (by decide) h0eq
          | succ m =>
            have hv1' := (stepIr_preserves_valid prog sys hv1).2 h1
            have hv2' := (stepIr_preserves_valid prog sys hv2).2 h2
            exact ih m st1' st2' (by omega) hv1' hv2' hstep
        | halt _ _ | cont _ => simp only [h1, h2] at hstep

/-- **Universal `O(1)` Bitmask Dead-Register Soundness (`regDeadMask_sound`):**
    For ALL `prog : IrProg`, ALL syscall handlers `sys`, ALL `fuel : Nat`, ALL states `st : VmState`,
    and ANY architectural register `r` (`r.toNat < 11`) whose bit in the `BitVec 16` live mask at
    `st.pc` is `0` (`(mask &&& (1#16 <<< r.toNat)) = 0#16`), overwriting `r` with ANY value `v : UInt64`
    is 100% unobservable (`OutcomeObsEq`) across all subsequent execution steps! -/
theorem regDeadMask_sound (prog : IrProg) (sys : SyscallHandler)
    (fuel : Nat) (st : VmState) (r : Reg) (v : UInt64)
    (hr : r.toNat < 11)
    (hdead : (liveBeforeAt (liveRegsBefore prog) st.pc &&& (1#16 <<< r.toNat)) = 0#16) :
    OutcomeObsEq (runIrFuel prog sys fuel (st.setReg r v)) (runIrFuel prog sys fuel st) := by
  have heq : EqExcept (maskDead (liveBeforeAt (liveRegsBefore prog) st.pc)) (st.setReg r v) st := by
    refine ⟨rfl, rfl, rfl, rfl, by simp [VmState.setReg], fun i hi hd => ?_⟩
    simp only [VmState.setReg, array_set_bang_size] at hi ⊢
    have hne : i ≠ r.toNat := by
      intro heqi; subst heqi
      have hlt256 : r.toNat < 256 := r.toBitVec.isLt
      have hof : UInt8.ofNat r.toNat = r := by apply UInt8.eq_of_toBitVec_eq; simp
      have hf := hd hlt256
      rw [hof] at hf
      have ht : maskDead (liveBeforeAt (liveRegsBefore prog) st.pc) r = true := by
        simp [maskDead, hr, hdead]
      rw [ht] at hf; cases hf
    exact getElem_bang_set_bang_ne st.regs r.toNat i v hne
  exact liveBefore_runIrState_sound prog (liveRegsBefore prog) sys (computeLiveness_valid prog)
    fuel { vm := st.setReg r v } { vm := st } (irStateValid_init _) (irStateValid_init _) heq

/-- **Post-Instruction `liveRegsAfter` Corollary (`regDeadAfterMask_sound`):**
    If `(liveRegsAfter prog)[pc]!` has bit `r` clear (`((liveRegsAfter prog)[pc]! &&& (1#16 <<< r.toNat)) = 0#16`)
    for `pc < prog.ops.size` with `prog.ops[pc]! = some op`, then for EVERY static successor `succPc`
    of `op` at `pc`, modifying scratch register `r` to ANY value `v : UInt64` upon entering `succPc`
    is 100% unobservable (`OutcomeObsEq`) at all subsequent steps! -/
theorem regDeadAfterMask_sound (prog : IrProg) (sys : SyscallHandler)
    (pc succPc fuel : Nat) (op : IrOp) (succs : List Nat)
    (st : VmState) (r : Reg) (v : UInt64)
    (hpc : pc < prog.ops.size)
    (hop : prog.ops[pc]! = some op)
    (hsucc : opSuccPcs op pc = some succs)
    (hmem : succPc ∈ succs)
    (hstpc : st.pc = succPc)
    (hr : r.toNat < 11)
    (hdead : ((liveRegsAfter prog)[pc]! &&& (1#16 <<< r.toNat)) = 0#16) :
    OutcomeObsEq (runIrFuel prog sys fuel (st.setReg r v)) (runIrFuel prog sys fuel st) := by
  obtain ⟨hsz, _, hall⟩ := computeLiveness_spec prog
  have hpc_spec := hall pc hpc
  simp only [hop] at hpc_spec
  rw [hpc_spec.1] at hdead
  have hsub := liveBeforeAt_sub_afterMask prog.ops (liveRegsBefore prog) hsz pc op succs hsucc hmem
  have hdead_succ := hsub r.toNat hr hdead
  rw [← hstpc] at hdead_succ
  exact regDeadMask_sound prog sys fuel st r v hr hdead_succ

#trjitt_verify_axioms computeLiveness_valid
#trjitt_verify_axioms liveBefore_runIrState_sound
#trjitt_verify_axioms regDeadMask_sound
#trjitt_verify_axioms regDeadAfterMask_sound

end Trjitt.Pass.SuperInsn
