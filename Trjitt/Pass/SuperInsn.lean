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

namespace Trjitt.Pass.SuperInsn

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Pass.Peephole
open Trjitt.Pass.Pipeline
open Trjitt.Tactics.PassSim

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
      exact OutcomeObsEq.of_halt_ne_ok (by decide)
        ⟨heq.1, by simp [hcu_eq], heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2.1, heq.2.2.2.2.2⟩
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

/-! ## 2. Meter-Exact Hardware-Idiom Superinstruction IR (`SuperOp`, `SuperProg`) -/

/-! ### 2.1 Pure-Kernel Algebraic Semantics & 64/32-Bit Identities (Zero `bv_decide`) -/

/-- Exact 64-bit rotate-left by `k % 64` (equivalent to ARM64 `ROR #(64 - k)` for `1 ≤ k < 64`). -/
@[inline] def evalRotl64 (x : UInt64) (k : Nat) : UInt64 :=
  (x <<< UInt64.ofNat (k % 64)) ||| (x >>> UInt64.ofNat ((64 - k % 64) % 64))

/-- Exact 32-bit rotate-left by `k % 32`, zero-extended to 64 bits (ARM64 `ORR Wd, WZR, Wm, ROR #(32 - k)`). -/
@[inline] def evalRotl32 (x : UInt64) (k : Nat) : UInt64 :=
  let x32 := x.toUInt32
  ((x32 <<< UInt32.ofNat (k % 32)) ||| (x32 >>> UInt32.ofNat ((32 - k % 32) % 32))).toUInt64

/-- Exact 64-bit unsigned bitfield extract `(x >>> lsb) &&& ((1 <<< width) - 1)` (ARM64 `UBFM`). -/
@[inline] def evalUbfx64 (x : UInt64) (lsb width : Nat) : UInt64 :=
  (x >>> UInt64.ofNat lsb) &&& ((1 <<< UInt64.ofNat width) - 1)

/-- Exact 64-bit scaled index addition `base + (idx <<< sh)` (ARM64 `ADD Xd, Xn, Xm, LSL #sh` / x86 `LEA`). -/
@[inline] def evalShiftAdd64 (base idx : UInt64) (sh : Nat) : UInt64 :=
  base + (idx <<< UInt64.ofNat sh)

private theorem bv_getLsbD_ge {w : Nat} (x : BitVec w) {i : Nat} (h : w ≤ i) :
    x.getLsbD i = false := by
  change Nat.testBit x.toNat i = false
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlt : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h)
  rw [Nat.div_eq_of_lt hlt]; rfl

private theorem int32_toInt_ofNat_lt (k : Nat) (hk : k < 2 ^ 31) :
    (Int32.ofNat k).toInt = (k : Int) := by
  change (BitVec.ofNat 32 k).toInt = (k : Int)
  unfold BitVec.toInt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : 2 * k < 2 ^ 32 := by omega
  simp [hlt]

theorem sext32To64_ofNat_and_63 (k : Nat) (hk : k < 64) :
    (sext32To64 (Int32.ofNat k) &&& 63) = UInt64.ofNat k := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hi : (Int32.ofNat k).toInt = (k : Int) := int32_toInt_ofNat_lt k (by omega)
  have hsext : (sext32To64 (Int32.ofNat k)).toNat = k := by
    simp only [sext32To64, hi]
    change (BitVec.ofInt 64 (k : Int)).toNat = k
    rw [BitVec.toNat_ofInt]
    have hm : ((k : Int) % (2 ^ 64 : Nat)) = (k : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm]; omega
  change ((sext32To64 (Int32.ofNat k)).toNat &&& (63 : UInt64).toNat) = k % 2 ^ 64
  rw [hsext, Nat.mod_eq_of_lt (by omega)]
  have h63 : (63 : UInt64).toNat = 2 ^ 6 - 1 := by decide
  rw [h63, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem sext32To64_ofNat_toUInt32_and_31 (k : Nat) (hk : k < 32) :
    ((sext32To64 (Int32.ofNat k)).toUInt32 &&& 31) = UInt32.ofNat k := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hi : (Int32.ofNat k).toInt = (k : Int) := int32_toInt_ofNat_lt k (by omega)
  have hsext : (sext32To64 (Int32.ofNat k)).toUInt32.toNat = k := by
    simp only [sext32To64, hi]
    change ((BitVec.ofInt 64 (k : Int)).toNat) % 2 ^ 32 = k
    rw [BitVec.toNat_ofInt]
    have hm : ((k : Int) % (2 ^ 64 : Nat)) = (k : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm]; simp only [Int.toNat_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  change ((sext32To64 (Int32.ofNat k)).toUInt32.toNat &&& (31 : UInt32).toNat) = k % 2 ^ 32
  rw [hsext, Nat.mod_eq_of_lt (by omega)]
  have h31 : (31 : UInt32).toNat = 2 ^ 5 - 1 := by decide
  rw [h31, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem rotl64_xor_eq_or (x : UInt64) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 64) :
    (x <<< UInt64.ofNat k) ^^^ (x >>> UInt64.ofNat (64 - k)) = evalRotl64 x k := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmk : k % 64 = k := Nat.mod_eq_of_lt hk2
  have hmr : (64 - k) % 64 = 64 - k := Nat.mod_eq_of_lt (by omega)
  have hshl : (UInt64.ofNat k).toBitVec.toNat % 64 = k := by
    change k % 2 ^ 64 % 64 = k; omega
  have hshr : (UInt64.ofNat (64 - k)).toBitVec.toNat % 64 = 64 - k := by
    change (64 - k) % 2 ^ 64 % 64 = 64 - k; omega
  simp only [evalRotl64, hmk, hmr, UInt64.toBitVec_xor, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    hi, decide_true, Bool.true_and, hshl, hshr]
  by_cases hlt : i < k
  · simp [hlt, hmk, hmr, hi]
  · have hge : 64 ≤ 64 - k + i := by omega
    have hf : x.toBitVec.getLsbD (64 - k + i) = false := bv_getLsbD_ge x.toBitVec hge
    simp [hlt, hmk, hmr, hi, hf]

theorem rotl64_or_comm (x : UInt64) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 64) :
    (x >>> UInt64.ofNat (64 - k)) ||| (x <<< UInt64.ofNat k) = evalRotl64 x k := by
  have hmk : k % 64 = k := Nat.mod_eq_of_lt hk2
  have hmr : (64 - k) % 64 = 64 - k := Nat.mod_eq_of_lt (by omega)
  apply UInt64.eq_of_toBitVec_eq
  simp only [evalRotl64, hmk, hmr, UInt64.toBitVec_or]
  exact BitVec.or_comm _ _

theorem rotl64_xor_comm (x : UInt64) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 64) :
    (x >>> UInt64.ofNat (64 - k)) ^^^ (x <<< UInt64.ofNat k) = evalRotl64 x k := by
  rw [← rotl64_xor_eq_or x k hk1 hk2]
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_xor]
  exact BitVec.xor_comm _ _

theorem rotl64_eq_rotateRight (x : UInt64) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 64) :
    (evalRotl64 x k).toBitVec = BitVec.rotateRight x.toBitVec (64 - k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmk : k % 64 = k := Nat.mod_eq_of_lt hk2
  have hmr : (64 - k) % 64 = 64 - k := Nat.mod_eq_of_lt (by omega)
  have hsub : 64 - (64 - k) = k := by omega
  have hshl : (UInt64.ofNat k).toBitVec.toNat % 64 = k := by
    change k % 2 ^ 64 % 64 = k; omega
  have hshr : (UInt64.ofNat (64 - k)).toBitVec.toNat % 64 = 64 - k := by
    change (64 - k) % 2 ^ 64 % 64 = 64 - k; omega
  simp only [evalRotl64, hmk, hmr, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and,
    hshl, hshr, hsub]
  by_cases hlt : i < k
  · simp [hlt, hmk, hmr, hi]
  · have hge : 64 ≤ 64 - k + i := by omega
    have hf : x.toBitVec.getLsbD (64 - k + i) = false := bv_getLsbD_ge x.toBitVec hge
    have hltik : i - k < 64 := by omega
    simp [hlt, hmk, hmr, hi, hf, BitVec.getLsbD_eq_getElem hltik]

theorem rotl32_xor_eq_or (x : UInt64) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 32) :
    ((x.toUInt32 <<< UInt32.ofNat k) ^^^ (x.toUInt32 >>> UInt32.ofNat (32 - k))).toUInt64 = evalRotl32 x k := by
  have hmk : k % 32 = k := Nat.mod_eq_of_lt hk2
  have hmr : (32 - k) % 32 = 32 - k := Nat.mod_eq_of_lt (by omega)
  simp only [evalRotl32, hmk, hmr]
  congr 1
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hshl : (UInt32.ofNat k).toBitVec.toNat % 32 = k := by
    change k % 2 ^ 32 % 32 = k; omega
  have hshr : (UInt32.ofNat (32 - k)).toBitVec.toNat % 32 = 32 - k := by
    change (32 - k) % 2 ^ 32 % 32 = 32 - k; omega
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt32.toBitVec_shiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and,
    hshl, hshr]
  by_cases hlt : i < k
  · simp [hlt, hmk, hmr, hi]
  · simp [hlt, hmk, hmr, hi, show ¬ (32 - k + i < 32) by omega]

theorem rotl32_or_comm (x : UInt64) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 32) :
    ((x.toUInt32 >>> UInt32.ofNat (32 - k)) ||| (x.toUInt32 <<< UInt32.ofNat k)).toUInt64 = evalRotl32 x k := by
  have hmk : k % 32 = k := Nat.mod_eq_of_lt hk2
  have hmr : (32 - k) % 32 = 32 - k := Nat.mod_eq_of_lt (by omega)
  simp only [evalRotl32, hmk, hmr]
  congr 1
  apply UInt32.eq_of_toBitVec_eq
  simp only [UInt32.toBitVec_or]
  exact BitVec.or_comm _ _

theorem rotl32_xor_comm (x : UInt64) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 32) :
    ((x.toUInt32 >>> UInt32.ofNat (32 - k)) ^^^ (x.toUInt32 <<< UInt32.ofNat k)).toUInt64 = evalRotl32 x k := by
  rw [← rotl32_xor_eq_or x k hk1 hk2]
  congr 1
  apply UInt32.eq_of_toBitVec_eq
  simp only [UInt32.toBitVec_xor]
  exact BitVec.xor_comm _ _

theorem rotl32_eq_rotateRight (x : UInt64) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 32) :
    (evalRotl32 x k).toBitVec = BitVec.setWidth 64 (BitVec.rotateRight (BitVec.setWidth 32 x.toBitVec) (32 - k)) := by
  have hmk : k % 32 = k := Nat.mod_eq_of_lt hk2
  have hmr : (32 - k) % 32 = 32 - k := Nat.mod_eq_of_lt (by omega)
  have hsub : 32 - (32 - k) = k := by omega
  have hshl : (UInt32.ofNat k).toBitVec.toNat % 32 = k := by
    change k % 2 ^ 32 % 32 = k; omega
  have hshr : (UInt32.ofNat (32 - k)).toBitVec.toNat % 32 = 32 - k := by
    change (32 - k) % 2 ^ 32 % 32 = 32 - k; omega
  simp only [evalRotl32, hmk, hmr, UInt32.toBitVec_toUInt64]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    UInt64.toBitVec_toUInt32, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and,
    hshl, hshr, hsub]
  by_cases hlt : i < k
  · simp [hlt, hmk, hmr, hi, hsub, show ¬ (32 ≤ i + (32 - k)) by omega]
  · simp [hlt, hmk, hmr, hi, hsub, show ¬ (32 - k + i < 32) by omega, show i - k < 32 by omega]

/-- Recover bitfield width `w ∈ [1, 31]` from a low-bit mask `imm = (1 <<< w) - 1`. -/
def maskWidthAux (v : Int) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    let w := 31 - rem
    if v == ((2 ^ w - 1 : Nat) : Int) then some w else maskWidthAux v rem

def maskWidthOfInt32 (imm : Int32) : Option Nat :=
  if imm.toInt > 0 then maskWidthAux imm.toInt 31 else none

private theorem maskWidthAux_spec (v : Int) :
    ∀ (rem w : Nat), rem ≤ 31 → maskWidthAux v rem = some w →
      1 ≤ w ∧ w ≤ 31 ∧ v = ((2 ^ w - 1 : Nat) : Int)
  | 0, _, _, h => by simp [maskWidthAux] at h
  | rem + 1, w, hle, h => by
    unfold maskWidthAux at h
    dsimp only at h
    split at h
    · rename_i heq
      simp only [Option.some.injEq] at h; subst h
      simp only [beq_iff_eq] at heq
      exact ⟨by omega, by omega, heq⟩
    · exact maskWidthAux_spec v rem w (by omega) h

theorem maskWidthOfInt32_spec {imm : Int32} {w : Nat} (h : maskWidthOfInt32 imm = some w) :
    1 ≤ w ∧ w ≤ 31 ∧ sext32To64 imm = (1 <<< UInt64.ofNat w) - 1 := by
  unfold maskWidthOfInt32 at h
  split at h
  · obtain ⟨hw1, hw2, hv⟩ := maskWidthAux_spec imm.toInt 31 w (Nat.le_refl _) h
    refine ⟨hw1, hw2, ?_⟩
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    have hpow_lt : 2 ^ w < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hpow_pos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have hsext : (sext32To64 imm).toNat = 2 ^ w - 1 := by
      simp only [sext32To64, hv, Int64.toUInt64, Int64.ofInt, UInt64.toNat, BitVec.toNat_ofInt]
      have hm : (((2 ^ w - 1 : Nat) : Int) % (2 ^ 64 : Nat)) = ((2 ^ w - 1 : Nat) : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm]; simp
    have hrhs : ((1 <<< UInt64.ofNat w) - (1 : UInt64)).toNat = 2 ^ w - 1 := by
      have hsh : (1 <<< UInt64.ofNat w).toNat = 2 ^ w := by
        rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt (a := w) (b := 2 ^ 64) (by omega),
            Nat.mod_eq_of_lt (a := w) (b := 64) (by omega)]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow_lt]
      have hle1 : (1 : UInt64) ≤ (1 <<< UInt64.ofNat w) := by
        rw [UInt64.le_iff_toNat_le, hsh]; exact hpow_pos
      rw [UInt64.toNat_sub_of_le _ _ hle1, hsh]; rfl
    change (sext32To64 imm).toNat = ((1 <<< UInt64.ofNat w) - (1 : UInt64)).toNat
    rw [hsext, hrhs]
  · cases h

/-! ### 2.2 Exact `Int64` Multi-Step CU Metering Lemmas -/

theorem int64_sub_ofInt_zero (c : Int64) : c - Int64.ofInt 0 = c := by
  cases c with | ofUInt64 u =>
  change Int64.ofUInt64 (u - (Int64.ofInt 0).toUInt64) = Int64.ofUInt64 u
  congr 1; apply UInt64.eq_of_toBitVec_eq; simp [Int64.ofInt]

theorem int64_sub_ofInt_one (c : Int64) : c - Int64.ofInt 1 = c - 1 := rfl

theorem int64_sub_ofInt_step (c : Int64) (k : Nat) :
    (c - Int64.ofInt k) - 1 = c - Int64.ofInt (k + 1) := by
  cases c with | ofUInt64 u =>
  change Int64.ofUInt64 ((u - (Int64.ofInt k).toUInt64) - 1) =
    Int64.ofUInt64 (u - (Int64.ofInt (k + 1)).toUInt64)
  congr 1; apply UInt64.eq_of_toBitVec_eq
  change (u.toBitVec - BitVec.ofInt 64 k) - 1#64 = u.toBitVec - BitVec.ofInt 64 ((k + 1 : Nat) : Int)
  have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
  rw [hcast, BitVec.ofInt_add]
  change (u.toBitVec - BitVec.ofInt 64 k) - 1#64 = u.toBitVec - (BitVec.ofInt 64 k + 1#64)
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add,
      BitVec.add_assoc, BitVec.sub_eq_add_neg]

private theorem int64_sub2 (c : Int64) : (c - 1) - 1 = c - Int64.ofInt ((2 : Nat) : Int) :=
  int64_sub_ofInt_step c 1

private theorem int64_sub3 (c : Int64) : ((c - 1) - 1) - 1 = c - Int64.ofInt ((3 : Nat) : Int) :=
  calc ((c - 1) - 1) - 1 = (c - Int64.ofInt ((2 : Nat) : Int)) - 1 := by rw [int64_sub2 c]
    _ = c - Int64.ofInt ((3 : Nat) : Int) := int64_sub_ofInt_step c 2

private theorem int64_sub4 (c : Int64) : (((c - 1) - 1) - 1) - 1 = c - Int64.ofInt ((4 : Nat) : Int) :=
  calc (((c - 1) - 1) - 1) - 1 = (c - Int64.ofInt ((3 : Nat) : Int)) - 1 := by rw [int64_sub3 c]
    _ = c - Int64.ofInt ((4 : Nat) : Int) := int64_sub_ofInt_step c 3

private theorem int64_sub5 (c : Int64) : ((((c - 1) - 1) - 1) - 1) - 1 = c - Int64.ofInt ((5 : Nat) : Int) :=
  calc ((((c - 1) - 1) - 1) - 1) - 1 = (c - Int64.ofInt ((4 : Nat) : Int)) - 1 := by rw [int64_sub4 c]
    _ = c - Int64.ofInt ((5 : Nat) : Int) := int64_sub_ofInt_step c 4

theorem int64_le_zero_iff (c : Int64) : (c ≤ 0) ↔ c.toInt ≤ 0 := by
  rw [Int64.le_iff_toInt_le]; rfl

theorem int64_sub_ofInt_toInt {c : Int64} {k : Nat} (hlo : (k : Int) ≤ c.toInt) (hk : k ≤ 16) :
    (c - Int64.ofInt k).toInt = c.toInt - k := by
  have hc_hi : c.toInt < 2 ^ 63 := BitVec.toInt_lt (x := c.toBitVec)
  have hof : (Int64.ofInt k).toInt = (k : Int) := by
    change (BitVec.ofInt 64 (k : Int)).toInt = (k : Int)
    rw [BitVec.toInt_ofInt, Int.bmod_def]
    have h1 : (k : Int) % (2 ^ 64 : Nat) = (k : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1]; split <;> omega
  simp only [Int64.toInt, Int64.toBitVec_sub, BitVec.toInt_sub]
  change (c.toInt - (Int64.ofInt k).toInt).bmod (2 ^ 64) = c.toInt - k
  rw [hof, Int.bmod_def]
  have h1 : (c.toInt - k) % (2 ^ 64 : Nat) = c.toInt - k :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1]; split <;> omega

theorem int64_sub_ofInt_le_zero_iff {c : Int64} {k : Nat} (hlo : (k : Int) ≤ c.toInt) (hk : k ≤ 16) :
    (c - Int64.ofInt k ≤ 0) ↔ c.toInt ≤ k := by
  rw [int64_le_zero_iff, int64_sub_ofInt_toInt hlo hk]; omega

/-! ### 2.3 128-Bit Adjacent Pair Memory Fast Paths (`LDP`/`STP` Transparency) -/

/-- Exact 3-way outcome of an adjacent 128-bit pair load `[base+off], [base+off+8]`. -/
inductive PairLoadRes where
  | fault1
  | fault2 (v1 : UInt64)
  | ok (v1 v2 : UInt64)
  deriving Repr, BEq, DecidableEq

/-- Exact 3-way outcome of an adjacent 128-bit pair store `[base+off], [base+off+8]`. -/
inductive PairStoreRes where
  | fault1
  | fault2 (mem1 : GuestMem)
  | ok (mem1 mem2 : GuestMem)

/-- Slow-path reference for adjacent 128-bit pair load. -/
def slowLoadPair64 (mem : GuestMem) (baseVal : UInt64) (off off2 : Int16) : PairLoadRes :=
  match mem.load .b8 (baseVal + sextInt64 off.toInt) with
  | none => .fault1
  | some v1 =>
    match mem.load .b8 (baseVal + sextInt64 off2.toInt) with
    | none => .fault2 v1
    | some v2 => .ok v1 v2

/-- Slow-path reference for adjacent 128-bit pair store. -/
def slowStorePair64 (mem : GuestMem) (baseVal : UInt64) (off off2 : Int16)
    (v1 v2 : UInt64) : PairStoreRes :=
  match mem.store .b8 (baseVal + sextInt64 off.toInt) v1 with
  | none => .fault1
  | some mem1 =>
    match mem1.store .b8 (baseVal + sextInt64 off2.toInt) v2 with
    | none => .fault2 mem1
    | some mem2 => .ok mem1 mem2

/-- Fast 128-bit pair load under active `LiveWindow` (`[off, off + 16) ⊆ [minOff, minOff + span)`),
    performing a single contiguous 16-byte region read (`LDP`) with exact slow-path fallback! -/
def execFastLoadPair64 (vm : VmState) (win : Option LiveWindow)
    (base : Reg) (off off2 : Int16) : PairLoadRes :=
  match win with
  | some lw =>
    if lw.baseReg == base &&
       decide (off2.toInt = off.toInt + 8) &&
       decide (lw.minOff ≤ off.toInt ∧ off.toInt + 16 ≤ lw.minOff + (lw.span : Int)) then
      let hostOff := lw.hostOff + (off.toInt - lw.minOff).toNat
      let reg := getRegion vm.mem lw.region
      .ok (readRegionBytes reg .b8 hostOff) (readRegionBytes reg .b8 (hostOff + 8))
    else
      slowLoadPair64 vm.mem (vm.getReg base) off off2
  | none =>
    slowLoadPair64 vm.mem (vm.getReg base) off off2

/-- Fast 128-bit direct stack pair load `[r10 + off], [r10 + off + 8]` under `LiveStackWindow`. -/
def execFastStackLoadPair64 (vm : VmState) (swin : Option LiveStackWindow)
    (off off2 : Int16) : PairLoadRes :=
  match swin with
  | some sw =>
    if decide (off2.toInt = off.toInt + 8) &&
       decide (sw.minOff ≤ off.toInt ∧ off.toInt + 16 ≤ sw.minOff + (sw.span : Int)) then
      let hostOff := sw.hostOff + (off.toInt - sw.minOff).toNat
      .ok (readRegionBytes vm.mem.stack .b8 hostOff) (readRegionBytes vm.mem.stack .b8 (hostOff + 8))
    else
      slowLoadPair64 vm.mem (vm.getReg 10) off off2
  | none =>
    slowLoadPair64 vm.mem (vm.getReg 10) off off2

/-- Fast 128-bit pair store under active writable `LiveWindow` (`STP`) with exact slow-path fallback! -/
def execFastStorePair64 (vm : VmState) (win : Option LiveWindow)
    (base : Reg) (off off2 : Int16) (v1 v2 : UInt64) : PairStoreRes :=
  match win with
  | some lw =>
    if lw.baseReg == base && lw.writable &&
       decide (off2.toInt = off.toInt + 8) &&
       decide (lw.minOff ≤ off.toInt ∧ off.toInt + 16 ≤ lw.minOff + (lw.span : Int)) then
      let hostOff := lw.hostOff + (off.toInt - lw.minOff).toNat
      let mem1 := writeRegionBytes vm.mem lw.region hostOff .b8 v1
      let mem2 := writeRegionBytes mem1 lw.region (hostOff + 8) .b8 v2
      .ok mem1 mem2
    else
      slowStorePair64 vm.mem (vm.getReg base) off off2 v1 v2
  | none =>
    slowStorePair64 vm.mem (vm.getReg base) off off2 v1 v2

/-- Fast 128-bit direct stack pair store `[r10 + off], [r10 + off + 8]` under `LiveStackWindow`. -/
def execFastStackStorePair64 (vm : VmState) (swin : Option LiveStackWindow)
    (off off2 : Int16) (v1 v2 : UInt64) : PairStoreRes :=
  match swin with
  | some sw =>
    if sw.writable &&
       decide (off2.toInt = off.toInt + 8) &&
       decide (sw.minOff ≤ off.toInt ∧ off.toInt + 16 ≤ sw.minOff + (sw.span : Int)) then
      let hostOff := sw.hostOff + (off.toInt - sw.minOff).toNat
      let mem1 := writeRegionBytes vm.mem .stack hostOff .b8 v1
      let mem2 := writeRegionBytes mem1 .stack (hostOff + 8) .b8 v2
      .ok mem1 mem2
    else
      slowStorePair64 vm.mem (vm.getReg 10) off off2 v1 v2
  | none =>
    slowStorePair64 vm.mem (vm.getReg 10) off off2 v1 v2

/-- Universal transparency: under `WinValid`, 128-bit `execFastLoadPair64` is bit-identical to
    two sequential slow-path `GuestMem.load .b8` calls! -/
theorem execFastLoadPair64_eq_slow (vm : VmState) (win : Option LiveWindow)
    (hv : ∀ lw, win = some lw → WinValid vm lw)
    (base : Reg) (off off2 : Int16) :
    execFastLoadPair64 vm win base off off2 = slowLoadPair64 vm.mem (vm.getReg base) off off2 := by
  unfold execFastLoadPair64
  cases win with
  | none => rfl
  | some lw =>
    dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨⟨hbr, hoff2⟩, hlo, hhi⟩ := hcond
      subst hbr
      have h1 := fastMemLoad_eq_slow vm (some lw) hv .b8 lw.baseReg off
      have h2 := fastMemLoad_eq_slow vm (some lw) hv .b8 lw.baseReg off2
      have hb8 : ((MemWidth.b8).bytes.toNat : Int) = 8 := rfl
      have hc1 : (lw.baseReg == lw.baseReg &&
          decide (lw.minOff ≤ off.toInt ∧ off.toInt + ((MemWidth.b8).bytes.toNat : Int) ≤ lw.minOff + (lw.span : Int))) = true := by
        simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq, hb8]
        omega
      have hc2 : (lw.baseReg == lw.baseReg &&
          decide (lw.minOff ≤ off2.toInt ∧ off2.toInt + ((MemWidth.b8).bytes.toNat : Int) ≤ lw.minOff + (lw.span : Int))) = true := by
        simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq, hb8]
        omega
      simp only [execFastMemLoad, hc1, ↓reduceIte] at h1
      simp only [execFastMemLoad, hc2, ↓reduceIte] at h2
      have hdelta : (off2.toInt - lw.minOff).toNat = (off.toInt - lw.minOff).toNat + 8 := by omega
      rw [hdelta, ← Nat.add_assoc] at h2
      unfold slowLoadPair64
      rw [← h1, ← h2]
    · rfl

/-- Universal transparency for direct stack 128-bit `execFastStackLoadPair64`. -/
theorem execFastStackLoadPair64_eq_slow (vm : VmState) (swin : Option LiveStackWindow)
    (hv : ∀ sw, swin = some sw → StackWinValid vm sw) (off off2 : Int16) :
    execFastStackLoadPair64 vm swin off off2 = slowLoadPair64 vm.mem (vm.getReg 10) off off2 := by
  unfold execFastStackLoadPair64
  cases swin with
  | none => rfl
  | some sw =>
    dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hoff2, hlo, hhi⟩ := hcond
      have h1 := fastStackLoad_eq_slow vm (some sw) hv .b8 off
      have h2 := fastStackLoad_eq_slow vm (some sw) hv .b8 off2
      have hb8 : ((MemWidth.b8).bytes.toNat : Int) = 8 := rfl
      have hc1 : decide (sw.minOff ≤ off.toInt ∧ off.toInt + ((MemWidth.b8).bytes.toNat : Int) ≤ sw.minOff + (sw.span : Int)) = true := by
        simp only [decide_eq_true_eq, hb8]; omega
      have hc2 : decide (sw.minOff ≤ off2.toInt ∧ off2.toInt + ((MemWidth.b8).bytes.toNat : Int) ≤ sw.minOff + (sw.span : Int)) = true := by
        simp only [decide_eq_true_eq, hb8]; omega
      simp only [execFastStackLoad, hc1, ↓reduceIte] at h1
      simp only [execFastStackLoad, hc2, ↓reduceIte] at h2
      have hdelta : (off2.toInt - sw.minOff).toNat = (off.toInt - sw.minOff).toNat + 8 := by omega
      rw [hdelta, ← Nat.add_assoc] at h2
      unfold slowLoadPair64
      rw [← h1, ← h2]
    · rfl

/-- Universal transparency: under `WinValid`, 128-bit `execFastStorePair64` is bit-identical to
    two sequential slow-path `GuestMem.store .b8` calls! -/
theorem execFastStorePair64_eq_slow (vm : VmState) (win : Option LiveWindow)
    (hv : ∀ lw, win = some lw → WinValid vm lw)
    (base : Reg) (off off2 : Int16) (v1 v2 : UInt64) :
    execFastStorePair64 vm win base off off2 v1 v2 =
      slowStorePair64 vm.mem (vm.getReg base) off off2 v1 v2 := by
  unfold execFastStorePair64
  cases win with
  | none => rfl
  | some lw =>
    dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨hbr, hwr⟩, hoff2⟩, hlo, hhi⟩ := hcond
      subst hbr
      have h1 := fastMemStore_eq_slow vm (some lw) hv .b8 lw.baseReg off v1
      have hb8 : ((MemWidth.b8).bytes.toNat : Int) = 8 := rfl
      have hc1 : (lw.baseReg == lw.baseReg && lw.writable &&
          decide (lw.minOff ≤ off.toInt ∧ off.toInt + ((MemWidth.b8).bytes.toNat : Int) ≤ lw.minOff + (lw.span : Int))) = true := by
        simp only [beq_self_eq_true, hwr, Bool.true_and, decide_eq_true_eq, hb8]; omega
      simp only [execFastMemStore, hc1, ↓reduceIte] at h1
      let hostOff := lw.hostOff + (off.toInt - lw.minOff).toNat
      let mem1 := writeRegionBytes vm.mem lw.region hostOff .b8 v1
      let vm1 : VmState := { vm with mem := mem1 }
      have hv1 : ∀ lw', some lw = some lw' → WinValid vm1 lw' := by
        intro lw' hlw'; injection hlw' with hlw'; subst hlw'
        exact winValid_of_memLayout (vm1 := vm) (vm2 := vm1) rfl
          (memLayoutEq_writeRegionBytes vm.mem lw.region hostOff .b8 v1) (hv lw rfl)
      have h2 := fastMemStore_eq_slow vm1 (some lw) hv1 .b8 lw.baseReg off2 v2
      have hc2 : (lw.baseReg == lw.baseReg && lw.writable &&
          decide (lw.minOff ≤ off2.toInt ∧ off2.toInt + ((MemWidth.b8).bytes.toNat : Int) ≤ lw.minOff + (lw.span : Int))) = true := by
        simp only [beq_self_eq_true, hwr, Bool.true_and, decide_eq_true_eq, hb8]; omega
      simp only [execFastMemStore, hc2, ↓reduceIte] at h2
      have hdelta : (off2.toInt - lw.minOff).toNat = (off.toInt - lw.minOff).toNat + 8 := by omega
      rw [hdelta, ← Nat.add_assoc] at h2
      unfold slowStorePair64
      rw [← h1]
      dsimp only
      change PairStoreRes.ok mem1 (writeRegionBytes mem1 lw.region (hostOff + 8) .b8 v2) =
        match vm1.mem.store .b8 (vm1.getReg lw.baseReg + sextInt64 off2.toInt) v2 with
        | none => .fault2 mem1
        | some mem2 => .ok mem1 mem2
      rw [← h2]
    · rfl

/-- Universal transparency for direct stack 128-bit `execFastStackStorePair64`. -/
theorem execFastStackStorePair64_eq_slow (vm : VmState) (swin : Option LiveStackWindow)
    (hv : ∀ sw, swin = some sw → StackWinValid vm sw) (off off2 : Int16) (v1 v2 : UInt64) :
    execFastStackStorePair64 vm swin off off2 v1 v2 =
      slowStorePair64 vm.mem (vm.getReg 10) off off2 v1 v2 := by
  unfold execFastStackStorePair64
  cases swin with
  | none => rfl
  | some sw =>
    dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hwr, hoff2⟩, hlo, hhi⟩ := hcond
      have h1 := fastStackStore_eq_slow vm (some sw) hv .b8 off v1
      have hb8 : ((MemWidth.b8).bytes.toNat : Int) = 8 := rfl
      have hc1 : (sw.writable &&
          decide (sw.minOff ≤ off.toInt ∧ off.toInt + ((MemWidth.b8).bytes.toNat : Int) ≤ sw.minOff + (sw.span : Int))) = true := by
        simp only [hwr, Bool.true_and, decide_eq_true_eq, hb8]; omega
      simp only [execFastStackStore, hc1, ↓reduceIte] at h1
      let hostOff := sw.hostOff + (off.toInt - sw.minOff).toNat
      obtain ⟨mem1, hmem1⟩ : ∃ m, m = writeRegionBytes vm.mem .stack hostOff .b8 v1 := ⟨_, rfl⟩
      have hlay1 : MemLayoutEq vm.mem mem1 := by
        rw [hmem1]; exact memLayoutEq_writeRegionBytes vm.mem .stack hostOff .b8 v1
      let vm1 : VmState := { vm with mem := mem1 }
      have hv1 : ∀ sw', some sw = some sw' → StackWinValid vm1 sw' := by
        intro sw' hsw'; injection hsw' with hsw'; subst hsw'
        exact stackWinValid_of_memLayout (vm1 := vm) (vm2 := vm1) rfl hlay1 (hv sw rfl)
      have h2 := fastStackStore_eq_slow vm1 (some sw) hv1 .b8 off2 v2
      have hc2 : (sw.writable &&
          decide (sw.minOff ≤ off2.toInt ∧ off2.toInt + ((MemWidth.b8).bytes.toNat : Int) ≤ sw.minOff + (sw.span : Int))) = true := by
        simp only [hwr, Bool.true_and, decide_eq_true_eq, hb8]; omega
      simp only [execFastStackStore, hc2, ↓reduceIte] at h2
      have hdelta : (off2.toInt - sw.minOff).toNat = (off.toInt - sw.minOff).toNat + 8 := by omega
      rw [hdelta, ← Nat.add_assoc] at h2
      unfold slowStorePair64
      rw [← h1, ← hmem1]
      dsimp only
      change PairStoreRes.ok mem1 (writeRegionBytes mem1 .stack (hostOff + 8) .b8 v2) =
        match vm1.mem.store .b8 (vm1.getReg 10 + sextInt64 off2.toInt) v2 with
        | none => .fault2 mem1
        | some mem2 => .ok mem1 mem2
      rw [← h2]
    · rfl

/-! ### 2.4 `SuperOp` & `SuperProg` Operational Semantics (`stepSuper`, `runSuperFuel`) -/

/-- Value operand selected by `csel64` (register or sign-extended 32-bit immediate). -/
inductive SelectVal where
  | reg (r : Reg)
  | imm (v : Int32)
  deriving Repr, BEq, DecidableEq, Inhabited

@[inline] def SelectVal.eval (vm : VmState) : SelectVal → UInt64
  | .reg r => vm.getReg r
  | .imm v => sext32To64 v

/-- Right-hand comparison operand of `csel64` (register or sign-extended 32-bit immediate). -/
inductive CmpRhs where
  | reg (r : Reg)
  | imm (v : Int32)
  deriving Repr, BEq, DecidableEq, Inhabited

@[inline] def CmpRhs.eval (vm : VmState) : CmpRhs → UInt64
  | .reg r => vm.getReg r
  | .imm v => sext32To64 v

/-- Control-flow shape fused into branchless `csel64` (preserves exact mid-idiom CU exhaustion PC!). -/
inductive CselShape where
  | branchOverMov -- 3 slots: `mov dst, takenVal; jcc cond lhs rhs +1; mov dst, fallVal` (2 CU taken / 3 CU fall)
  | diamond       -- 4 slots: `jcc cond lhs rhs +2; mov dst, fallVal; ja +1; mov dst, takenVal` (2 CU taken / 3 CU fall)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Meter-exact Kops hardware-idiom superinstruction IR extending `IrOp`.
    Every superinstruction preserves exact sBPF PC slots and exact Solana consensus CU charges! -/
inductive SuperOp where
  /-- Any underlying `Trjitt.Pass.Ir.IrOp` (canonical sBPF, `nop`, `fusedCmpBranch`, windowed/stack fast mem). -/
  | base (op : IrOp)
  /-- Idiom 1a: 64-bit rotate-left `dst := rotl64(src, k)` (`1 ≤ k < 64`, 4 or 5 slots -> 1 ARM64 `ORR ... ROR` / x86 `ROL`). -/
  | rot64 (dst src : Reg) (k : Nat) (origSlots : Nat)
  /-- Idiom 1b: 32-bit rotate-left `dst := zext32(rotl32(src, k))` (`1 ≤ k < 32`, 4 or 5 slots -> 1 ARM64 `ORR W, ROR`). -/
  | rot32 (dst src : Reg) (k : Nat) (origSlots : Nat)
  /-- Idiom 2: Branchless conditional select `dst := if evalJcc64 cond lhs rhs then takenVal else fallVal`
      with exact path-sensitive Solana CU accounting (2 CU taken / 3 CU fallthrough; ARM64 `CMP+CSEL` / x86 `CMP+CMOVcc`). -/
  | csel64 (cond : JmpCond) (lhs : Reg) (rhs : CmpRhs) (dst : Reg)
      (takenVal fallVal : SelectVal) (shape : CselShape)
  /-- Idiom 3: Unsigned bitfield extract `dst := (src >>> lsb) &&& ((1 <<< width) - 1)`
      (2 or 3 slots -> 1 ARM64 `UBFM`). -/
  | ubfx64 (dst src : Reg) (lsb width : Nat) (origSlots : Nat)
  /-- Idiom 4: Scaled index add `dst := base + (idx <<< sh)` (`sh ∈ {1,2,3,4}`,
      2 or 3 slots -> 1 ARM64 shifted `ADD` / x86 `LEA`). -/
  | shiftAdd64 (dst base idx : Reg) (sh : Nat) (origSlots : Nat)
  /-- Idiom 5a: 128-bit adjacent pair load `(dst1, dst2) := ([base+off], [base+off+8])`
      inside `LiveWindow`/`LiveStackWindow` (`dst1 ≠ base`, `dst1 ≠ dst2` -> 1 ARM64 `LDP`). -/
  | fastLoadPair64 (dst1 dst2 base : Reg) (off off2 : Int16) (isStack : Bool)
  /-- Idiom 5b: Coalesced `checkedWindow` fused with adjacent 128-bit pair load (`LDP`). -/
  | checkedLoadPair64 (wbase : Reg) (minOff : Int) (span : Nat) (writable : Bool)
      (dst1 dst2 base : Reg) (off off2 : Int16)
  /-- Idiom 5c: 128-bit adjacent pair store `([base+off], [base+off+8]) := (src1, src2)`
      inside `LiveWindow`/`LiveStackWindow` (`STP`). -/
  | fastStorePair64 (base src1 src2 : Reg) (off off2 : Int16) (isStack : Bool)
  /-- Idiom 5d: Coalesced `checkedWindow` fused with adjacent 128-bit pair store (`STP`). -/
  | checkedStorePair64 (wbase : Reg) (minOff : Int) (span : Nat) (writable : Bool)
      (base src1 src2 : Reg) (off off2 : Int16)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Slot-preserving superinstruction IR program. -/
structure SuperProg where
  version  : Version
  entryPc  : Nat
  numSlots : Nat
  ops      : Array (Option SuperOp)
  isLeader : Array Bool
  deriving Repr, Inhabited

/-- Canonical 1-to-1 lifting of `IrProg` into `SuperProg`. -/
def liftIrToSuper (prog : IrProg) : SuperProg where
  version  := prog.version
  entryPc  := prog.entryPc
  numSlots := prog.numSlots
  ops      := prog.ops.map (Option.map SuperOp.base)
  isLeader := prog.isLeader

/-- Single-step execution result for `stepSuper` supporting exact multi-step fuel & CU accounting. -/
inductive SuperStepOutcome where
  | halt (code : ExitCode) (vm : VmState)
  /-- Halts with `code` after `preSteps` (`≥ 1`) canonical sub-steps; if fuel runs out earlier
      (`fuel ≤ preSteps`), halts `.outOfCompute` at `shortVm fuel`. -/
  | haltAfter (preSteps : Nat) (code : ExitCode) (vmHalt : VmState) (shortVm : Nat → VmState)
  /-- Continues after `extraSteps + 1` canonical sBPF steps; if `fuel ≤ extraSteps`,
      halts `.outOfCompute` at `shortVm fuel`. -/
  | cont (extraSteps : Nat) (st : IrState) (shortVm : Nat → VmState)
  deriving Inhabited

/-- Lift an `IrStepOutcome` into `SuperStepOutcome`. -/
@[inline] def ofIrOutcome (st : IrState) : IrStepOutcome → SuperStepOutcome
  | .halt c vm      => .halt c vm
  | .cont st'       => .cont 0 st' (fun _ => st.vm)
  | .contFused2 st' => .cont 1 st' (fun _ => { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 })

/-- Execute a pure straight-line `k`-step register-writing superinstruction (`k ≥ 1`) with exact
    mid-idiom CU & fuel accounting. -/
@[inline] def stepPureSuper (k : Nat) (dst : Reg) (res : UInt64) (st : IrState) : SuperStepOutcome :=
  let shortVm : Nat → VmState := fun j =>
    { st.vm with cu := st.vm.cu - Int64.ofInt j, pc := st.vm.pc + j }
  if st.vm.cu.toInt < (k : Int) then
    let done := st.vm.cu.toInt.toNat
    .haltAfter done .outOfCompute (shortVm done) shortVm
  else
    let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt k }
    .cont (k - 1) ({ st with vm := vm' }.setReg dst res (st.vm.pc + k)) shortVm

/-- Execute a base `IrOp` inside `SuperProg` (matching `stepIr` verbatim, including `callReg` checks). -/
def stepBaseOp (prog : SuperProg) (sys : SyscallHandler) (op : IrOp) (st : IrState) : SuperStepOutcome :=
  let nextPc := st.vm.pc + 1
  match op with
  | .sbpf (.callReg r) =>
    let vm := { st.vm with cu := st.vm.cu - 1 }
    let vaddr := vm.getReg r
    if vaddr < 0x100000000 then .halt .invalidCallTarget vm
    else
      let off := vaddr - 0x100000000
      if off.toNat % 8 != 0 then .halt .invalidCallTarget vm
      else
        let tgt := off.toNat / 8
        if tgt ≥ prog.numSlots || prog.ops[tgt]!.isNone then
          .halt .invalidCallTarget vm
        else if vm.frames.size + 1 ≥ 64 then
          .halt .callDepthExceeded vm
        else
          let frame : CallFrame := {
            savedR6 := vm.getReg 6
            savedR7 := vm.getReg 7
            savedR8 := vm.getReg 8
            savedR9 := vm.getReg 9
            savedR10 := vm.getReg 10
            returnPc := nextPc
          }
          let bump : UInt64 :=
            if prog.version.manualStackFrameBump then 0
            else if prog.version.stackFrameGaps then 8192
            else 4096
          let vm' := { vm.setReg 10 (vm.getReg 10 + bump) with
                       frames := vm.frames.push frame, pc := tgt }
          .cont 0 (IrState.clearWins vm') (fun _ => st.vm)
  | .sbpf insn =>
    let dummy : IrProg := ⟨prog.version, prog.entryPc, prog.numSlots, #[], #[]⟩
    ofIrOutcome st (stepSbpfIr dummy sys insn st)
  | .nop cost =>
    let vm' := { st.vm with cu := st.vm.cu - Int64.ofInt cost, pc := nextPc }
    .cont 0 { st with vm := vm' } (fun _ => st.vm)
  | .fusedCmpBranch fb _ =>
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    match evalFusedBranch prog.version fb vm1 with
    | none => .halt .divByZeroOrOverflow vm1
    | some tgtPc =>
      if vm1.cu ≤ 0 then
        .halt .outOfCompute { vm1 with pc := nextPc }
      else
        let vm2 := { vm1 with cu := vm1.cu - 1, pc := tgtPc }
        .cont 1 (IrState.clearWins vm2) (fun _ => { st.vm with cu := st.vm.cu - 1, pc := nextPc })
  | .checkedWindow base minOff span writable body =>
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    let win' := checkWindow vm1.mem base (vm1.getReg base) minOff span writable
    ofIrOutcome st (stepFastMemOp body { st with vm := vm1, win := win' } nextPc)
  | .fastMemLoad w dst base off =>
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    ofIrOutcome st (stepFastMemOp (.load w dst base off) { st with vm := vm1 } nextPc)
  | .fastMemStoreReg w base src off =>
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    ofIrOutcome st (stepFastMemOp (.storeReg w base src off) { st with vm := vm1 } nextPc)
  | .fastMemStoreImm w base off imm =>
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    ofIrOutcome st (stepFastMemOp (.storeImm w base off imm) { st with vm := vm1 } nextPc)
  | .frameBump delta minOff span writable =>
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    let newR10 := vm1.getReg 10 + sext32To64 delta
    let st1 := ({ st with vm := vm1 }).setReg 10 newR10 nextPc
    let sw' := checkStackWindow st1.vm.mem (st1.vm.getReg 10) minOff span writable
    .cont 0 { st1 with stackWin := sw' } (fun _ => st.vm)
  | .fastStackLoad w dst off =>
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    match execFastStackLoad vm1 st.stackWin w off with
    | none => .halt .accessViolation vm1
    | some v => .cont 0 ({ st with vm := vm1 }.setReg dst v nextPc) (fun _ => st.vm)
  | .fastStackStoreReg w src off =>
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    match execFastStackStore vm1 st.stackWin w off (vm1.getReg src) with
    | none => .halt .accessViolation vm1
    | some mem' => .cont 0 { st with vm := { vm1 with mem := mem', pc := nextPc } } (fun _ => st.vm)
  | .fastStackStoreImm w off imm =>
    let vm1 := { st.vm with cu := st.vm.cu - 1 }
    match execFastStackStore vm1 st.stackWin w off (sext32To64 imm) with
    | none => .halt .accessViolation vm1
    | some mem' => .cont 0 { st with vm := { vm1 with mem := mem', pc := nextPc } } (fun _ => st.vm)

/-- Execute a 128-bit adjacent pair load superinstruction with exact window fast path & fault semantics. -/
def stepLoadPair (dst1 dst2 base : Reg) (off off2 : Int16) (isStack : Bool)
    (st : IrState) : SuperStepOutcome :=
  let vm1 := { st.vm with cu := st.vm.cu - 1 }
  let res :=
    if isStack then execFastStackLoadPair64 vm1 st.stackWin off off2
    else execFastLoadPair64 vm1 st.win base off off2
  let shortVm : Nat → VmState := fun _ => { vm1 with pc := st.vm.pc + 1 }
  match res with
  | .fault1 => .halt .accessViolation vm1
  | .fault2 _ =>
    if vm1.cu ≤ 0 then
      .haltAfter 1 .outOfCompute { vm1 with pc := st.vm.pc + 1 } shortVm
    else
      .haltAfter 1 .accessViolation { vm1 with cu := vm1.cu - 1, pc := st.vm.pc + 1 } shortVm
  | .ok v1 v2 =>
    if vm1.cu ≤ 0 then
      .haltAfter 1 .outOfCompute { vm1 with pc := st.vm.pc + 1 } shortVm
    else
      let st1 := ({ st with vm := vm1 }).setReg dst1 v1 (st.vm.pc + 1)
      let st2 := ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 } }).setReg dst2 v2 (st.vm.pc + 2)
      .cont 1 st2 shortVm

/-- Execute a 128-bit adjacent pair store superinstruction with exact window fast path & fault semantics. -/
def stepStorePair (base src1 src2 : Reg) (off off2 : Int16) (isStack : Bool)
    (st : IrState) : SuperStepOutcome :=
  let vm1 := { st.vm with cu := st.vm.cu - 1 }
  let v1 := vm1.getReg src1
  let v2 := vm1.getReg src2
  let res :=
    if isStack then execFastStackStorePair64 vm1 st.stackWin off off2 v1 v2
    else execFastStorePair64 vm1 st.win base off off2 v1 v2
  match res with
  | .fault1 => .halt .accessViolation vm1
  | .fault2 mem1 =>
    let shortVm : Nat → VmState := fun _ => { vm1 with mem := mem1, pc := st.vm.pc + 1 }
    if vm1.cu ≤ 0 then
      .haltAfter 1 .outOfCompute { vm1 with mem := mem1, pc := st.vm.pc + 1 } shortVm
    else
      .haltAfter 1 .accessViolation { vm1 with cu := vm1.cu - 1, mem := mem1, pc := st.vm.pc + 1 } shortVm
  | .ok mem1 mem2 =>
    let shortVm : Nat → VmState := fun _ => { vm1 with mem := mem1, pc := st.vm.pc + 1 }
    if vm1.cu ≤ 0 then
      .haltAfter 1 .outOfCompute { vm1 with mem := mem1, pc := st.vm.pc + 1 } shortVm
    else
      let vm2 := { vm1 with cu := vm1.cu - 1, mem := mem2, pc := st.vm.pc + 2 }
      .cont 1 { st with vm := vm2 } shortVm

/-- Execute a decoded `SuperOp` at `st.vm.pc` (factored out for clean dependent-free simplification). -/
def stepSuperOp (prog : SuperProg) (sys : SyscallHandler) (op : SuperOp) (st : IrState) : SuperStepOutcome :=
  match op with
  | .base irOp => stepBaseOp prog sys irOp st
  | .rot64 dst src k slots =>
    stepPureSuper slots dst (evalRotl64 (st.vm.getReg src) k) st
  | .rot32 dst src k slots =>
    stepPureSuper slots dst (evalRotl32 (st.vm.getReg src) k) st
  | .csel64 cond lhs rhs dst takenVal fallVal shape =>
    let taken := evalJcc64 cond (st.vm.getReg lhs) (rhs.eval st.vm)
    let res := if taken then takenVal.eval st.vm else fallVal.eval st.vm
    let cost : Nat := if taken then 2 else 3
    let nextPc : Nat := match shape with
      | .branchOverMov => st.vm.pc + 3
      | .diamond       => st.vm.pc + 4
    let shortVm : Nat → VmState := fun j =>
      match shape with
      | .branchOverMov => { st.vm with cu := st.vm.cu - Int64.ofInt j, pc := st.vm.pc + j }
      | .diamond =>
        if taken then { st.vm with cu := st.vm.cu - Int64.ofInt j, pc := st.vm.pc + 3 }
        else { st.vm with cu := st.vm.cu - Int64.ofInt j, pc := st.vm.pc + j }
    if st.vm.cu.toInt < (cost : Int) then
      let done := st.vm.cu.toInt.toNat
      .haltAfter done .outOfCompute (shortVm done) shortVm
    else
      let vm' := { st.vm.setReg dst res with cu := st.vm.cu - Int64.ofInt cost, pc := nextPc }
      .cont (cost - 1) (IrState.clearWins vm') shortVm
  | .ubfx64 dst src lsb width slots =>
    stepPureSuper slots dst (evalUbfx64 (st.vm.getReg src) lsb width) st
  | .shiftAdd64 dst base idx sh slots =>
    stepPureSuper slots dst (evalShiftAdd64 (st.vm.getReg base) (st.vm.getReg idx) sh) st
  | .fastLoadPair64 dst1 dst2 base off off2 isStack =>
    stepLoadPair dst1 dst2 base off off2 isStack st
  | .checkedLoadPair64 wbase minOff span wr dst1 dst2 base off off2 =>
    let win' := checkWindow st.vm.mem wbase (st.vm.getReg wbase) minOff span wr
    stepLoadPair dst1 dst2 base off off2 false { st with win := win' }
  | .fastStorePair64 base src1 src2 off off2 isStack =>
    stepStorePair base src1 src2 off off2 isStack st
  | .checkedStorePair64 wbase minOff span wr base src1 src2 off off2 =>
    let win' := checkWindow st.vm.mem wbase (st.vm.getReg wbase) minOff span wr
    stepStorePair base src1 src2 off off2 false { st with win := win' }

/-- Execute one superinstruction at `st.vm.pc`. -/
def stepSuper (prog : SuperProg) (sys : SyscallHandler) (st : IrState) : SuperStepOutcome :=
  if st.vm.cu ≤ 0 then
    .halt .outOfCompute st.vm
  else if st.vm.pc ≥ prog.numSlots then
    .halt .executionOverrun { st.vm with cu := st.vm.cu - 1 }
  else
    match prog.ops[st.vm.pc]! with
    | none => .halt .invalidCallTarget st.vm
    | some op => stepSuperOp prog sys op st

/-- Fuel-bounded superinstruction execution matching `runIrState` at every fuel & CU boundary. -/
def runSuperState (prog : SuperProg) (sys : SyscallHandler) : Nat → IrState → StepOutcome
  | 0, st => .halt .outOfCompute st.vm
  | n + 1, st =>
    match stepSuper prog sys st with
    | .halt c vm' => .halt c vm'
    | .haltAfter preSteps c vmHalt shortVm =>
      if preSteps ≤ n then .halt c vmHalt
      else .halt .outOfCompute (shortVm (n + 1))
    | .cont extra st' shortVm =>
      if extra ≤ n then runSuperState prog sys (n - extra) st'
      else .halt .outOfCompute (shortVm (n + 1))
termination_by fuel _ => fuel

/-- Top-level superinstruction execution from clean architectural `VmState`. -/
def runSuperFuel (prog : SuperProg) (sys : SyscallHandler) (fuel : Nat) (st : VmState) : StepOutcome :=
  runSuperState prog sys fuel { vm := st }

theorem stepBaseOp_eq_stepIr (sprog : SuperProg) (irProg : IrProg) (sys : SyscallHandler)
    (hver : sprog.version = irProg.version)
    (hslots : sprog.numSlots = irProg.numSlots)
    (hnone : ∀ pc : Nat, sprog.ops[pc]!.isNone = irProg.ops[pc]!.isNone)
    (op : IrOp) (st : IrState)
    (hcu : ¬ (st.vm.cu ≤ 0)) (hpc : ¬ (st.vm.pc ≥ irProg.numSlots))
    (hop : irProg.ops[st.vm.pc]! = some op) :
    stepBaseOp sprog sys op st = ofIrOutcome st (stepIr irProg sys st) := by
  unfold stepIr
  simp only [hcu, hpc, hop, ↓reduceIte]
  cases op with
  | sbpf insn =>
    cases insn with
    | callReg r =>
      simp only [stepBaseOp, stepSbpfIr, hver, hslots, Insn.slots]
      split
      · rfl
      · split
        · rfl
        · rw [hnone]
          split
          · rfl
          · split <;> rfl
    | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
    | endian _ _ | lddw _ _ | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _
    | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _
    | callImm _ | callSyscall _ | exit =>
      simp only [stepBaseOp, stepSbpfIr, hver]
  | fusedCmpBranch fb _ =>
    simp only [stepBaseOp, hver]
    cases evalFusedBranch irProg.version fb { st.vm with cu := st.vm.cu - 1 } with
    | none => rfl
    | some tgt =>
      by_cases h1 : ({ st.vm with cu := st.vm.cu - 1 } : VmState).cu ≤ 0 <;>
        simp [h1, ofIrOutcome]
  | fastStackLoad w dst off =>
    simp only [stepBaseOp]
    cases execFastStackLoad { st.vm with cu := st.vm.cu - 1 } st.stackWin w off <;> rfl
  | fastStackStoreReg w src off =>
    simp only [stepBaseOp]
    cases execFastStackStore { st.vm with cu := st.vm.cu - 1 } st.stackWin w off
        (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src) <;> rfl
  | fastStackStoreImm w off imm =>
    simp only [stepBaseOp]
    cases execFastStackStore { st.vm with cu := st.vm.cu - 1 } st.stackWin w off (sext32To64 imm) <;> rfl
  | nop _ | checkedWindow _ _ _ _ _ | fastMemLoad _ _ _ _ | fastMemStoreReg _ _ _ _
  | fastMemStoreImm _ _ _ _ | frameBump _ _ _ _ =>
    rfl

private theorem array_map_get_bang_opt_super {α β : Type} (arr : Array (Option α)) (f : α → β) (i : Nat) :
    (arr.map (Option.map f))[i]! = Option.map f (arr[i]!) := by
  by_cases hi : i < arr.size
  · have hi' : i < (arr.map (Option.map f)).size := by simp [hi]
    rw [getElem!_pos _ i hi', getElem!_pos _ i hi, Array.getElem_map]
  · have hi' : ¬ i < (arr.map (Option.map f)).size := by simp [hi]
    rw [getElem!_neg _ i hi', getElem!_neg _ i hi]; rfl

/-- **Universal Lifting Equivalence (`liftIrToSuper_exact`):**
    Executing `liftIrToSuper prog` is bit-for-bit identical to `runIrFuel prog`! -/
theorem liftIrToSuper_exact (prog : IrProg) (sys : SyscallHandler)
    (fuel : Nat) (st : VmState) :
    runSuperFuel (liftIrToSuper prog) sys fuel st = runIrFuel prog sys fuel st := by
  suffices hstrong : ∀ (bound fuel : Nat) (st : IrState), fuel ≤ bound →
      runSuperState (liftIrToSuper prog) sys fuel st = runIrState prog sys fuel st from
    hstrong fuel fuel { vm := st } (Nat.le_refl _)
  intro bound
  induction bound with
  | zero =>
    intro fuel st hle; have h0 : fuel = 0 := by omega
    subst h0; simp [runSuperState, runIrState]
  | succ b ih =>
    intro fuel st hle
    cases fuel with
    | zero => simp [runSuperState, runIrState]
    | succ n =>
      unfold runSuperState runIrState
      have hnone : ∀ pc : Nat, (liftIrToSuper prog).ops[pc]!.isNone = prog.ops[pc]!.isNone := by
        intro pc; simp [liftIrToSuper, array_map_get_bang_opt_super]
      by_cases hcu : st.vm.cu ≤ 0
      · simp [stepSuper, stepIr, hcu]
      · by_cases hpc : st.vm.pc ≥ prog.numSlots
        · simp [stepSuper, stepIr, liftIrToSuper, hcu, hpc]
        · cases hop : prog.ops[st.vm.pc]! with
          | none =>
            have hop' : (liftIrToSuper prog).ops[st.vm.pc]! = none := by
              simp [liftIrToSuper, array_map_get_bang_opt_super, hop]
            have hss : stepSuper (liftIrToSuper prog) sys st = .halt .invalidCallTarget st.vm := by
              unfold stepSuper; simp only [liftIrToSuper, hcu, hpc, ↓reduceIte]
              have hop'' : (prog.ops.map (Option.map SuperOp.base))[st.vm.pc]! = none := hop'
              rw [hop'']
            have hsi : stepIr prog sys st = .halt .invalidCallTarget st.vm := by
              unfold stepIr; simp only [hcu, hpc, hop, ↓reduceIte]
            rw [hss, hsi]
          | some op =>
            have hop' : (liftIrToSuper prog).ops[st.vm.pc]! = some (.base op) := by
              simp [liftIrToSuper, array_map_get_bang_opt_super, hop]
            have hstep : stepSuper (liftIrToSuper prog) sys st = ofIrOutcome st (stepIr prog sys st) := by
              unfold stepSuper
              simp only [liftIrToSuper, hcu, hpc, ↓reduceIte]
              have hop'' : (prog.ops.map (Option.map SuperOp.base))[st.vm.pc]! = some (.base op) := hop'
              rw [hop'']
              exact stepBaseOp_eq_stepIr (liftIrToSuper prog) prog sys rfl rfl hnone op st hcu hpc hop
            rw [hstep]
            cases stepIr prog sys st with
            | halt c vm => rfl
            | cont st' =>
              simp only [ofIrOutcome, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
              exact ih n st' (by omega)
            | contFused2 st' =>
              simp only [ofIrOutcome]
              cases n with
              | zero => simp
              | succ m =>
                simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, show m + 1 - 1 = m by omega]
                exact ih m st' (by omega)

/-! ## 3. The 5 Kops Hardware-Idiom Recognizers & Universal `superInsn_sound` -/

/-- Extract `(dst, SelectVal)` from a 64-bit `mov` (`alu64Reg .mov` or `alu64Imm .mov`). -/
def matchMov64 : Option IrOp → Option (Reg × SelectVal)
  | some (.sbpf (.alu64Reg .mov dst src)) => some (dst, .reg src)
  | some (.sbpf (.alu64Imm .mov dst imm)) => some (dst, .imm imm)
  | _ => none

/-- Extract `(cond, lhs, CmpRhs, off)` from a 64-bit conditional jump (`jcc64Reg` or `jcc64Imm`). -/
def matchJcc64 : Option IrOp → Option (JmpCond × Reg × CmpRhs × Int16)
  | some (.sbpf (.jcc64Reg cond lhs rhs off)) => some (cond, lhs, .reg rhs, off)
  | some (.sbpf (.jcc64Imm cond lhs off imm)) => some (cond, lhs, .imm imm, off)
  | _ => none

/-- Extract small positive immediate shift amount `k` (`1 ≤ k < maxSh`) from `Int32`. -/
def matchShiftImm (imm : Int32) (maxSh : Nat) : Option Nat :=
  let v := imm.toInt
  if 1 ≤ v ∧ v < (maxSh : Int) then some v.toNat else none

theorem matchShiftImm_spec {imm : Int32} {maxSh k : Nat} (hmax : maxSh ≤ 64)
    (h : matchShiftImm imm maxSh = some k) :
    1 ≤ k ∧ k < maxSh ∧ imm = Int32.ofNat k := by
  unfold matchShiftImm at h
  dsimp only at h
  split at h
  · rename_i hrange
    simp only [Option.some.injEq] at h; subst h
    refine ⟨by omega, by omega, ?_⟩
    cases imm with | ofUInt32 u =>
    congr 1; apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toInt_eq
    have hi : (Int32.ofNat (Int32.ofUInt32 u).toInt.toNat).toInt = ((Int32.ofUInt32 u).toInt.toNat : Int) :=
      int32_toInt_ofNat_lt _ (by omega)
    change (Int32.ofUInt32 u).toInt = (Int32.ofNat (Int32.ofUInt32 u).toInt.toNat).toInt
    rw [hi, Int.ofNat_toNat, Int.max_eq_left (by omega)]
  · cases h

/-- Whether a `SelectVal` reads register `r`. -/
@[inline] def selectValUsesReg (sv : SelectVal) (r : Reg) : Bool :=
  match sv with
  | .reg x => x == r
  | .imm _ => false

/-- Whether a `CmpRhs` reads register `r`. -/
@[inline] def cmpRhsUsesReg (rhs : CmpRhs) (r : Reg) : Bool :=
  match rhs with
  | .reg x => x == r
  | .imm _ => false

/-- **Recognizer 1a (`rot64`):** 4-slot in-place & 5-slot out-of-place 64-bit shift-or/shift-xor rotate
    with `O(1)` `RegMask` dead-temp verification! -/
def tryMatchRot64 (prog : IrProg) (lb : Array RegMask) (idx : Nat) : Option (SuperOp × Nat) :=
  let deadAt (pc : Nat) (r : Reg) : Bool := maskDead (liveBeforeAt lb pc) r
  -- 5-slot out-of-place: mov tmp, src; shift1 tmp, s1; mov dst, src; shift2 dst, s2; or/xor dst, tmp
  let match5 : Option (SuperOp × Nat) :=
    if idx + 5 ≤ prog.numSlots && idx + 5 ≤ prog.ops.size then
      match prog.ops[idx]!, prog.ops[idx + 1]!, prog.ops[idx + 2]!, prog.ops[idx + 3]!, prog.ops[idx + 4]! with
      | some (.sbpf (.alu64Reg .mov tmp src)),
        some (.sbpf (.alu64Imm sh1 tmp1 imm1)),
        some (.sbpf (.alu64Reg .mov dst src2)),
        some (.sbpf (.alu64Imm sh2 dst2 imm2)),
        some (.sbpf (.alu64Reg comb dst3 tmp3)) =>
        if tmp < 11 && dst < 11 && tmp1 == tmp && src2 == src && dst2 == dst && dst3 == dst && tmp3 == tmp &&
           tmp != src && tmp != dst && (comb == .or || comb == .xor) && deadAt (idx + 5) tmp then
          match matchShiftImm imm1 64, matchShiftImm imm2 64 with
          | some k1, some k2 =>
            if sh1 == .lsh && sh2 == .rsh && k1 + k2 == 64 then
              some (.rot64 dst src k1 5, 5)
            else if sh1 == .rsh && sh2 == .lsh && k1 + k2 == 64 then
              some (.rot64 dst src k2 5, 5)
            else none
          | _, _ => none
        else none
      | _, _, _, _, _ => none
    else none
  match match5 with
  | some r => some r
  | none =>
    -- 4-slot in-place: mov tmp, dst; shift1 tmp, s1; shift2 dst, s2; or/xor dst, tmp
    if idx + 4 ≤ prog.numSlots && idx + 4 ≤ prog.ops.size then
      match prog.ops[idx]!, prog.ops[idx + 1]!, prog.ops[idx + 2]!, prog.ops[idx + 3]! with
      | some (.sbpf (.alu64Reg .mov tmp dst)),
        some (.sbpf (.alu64Imm sh1 tmp1 imm1)),
        some (.sbpf (.alu64Imm sh2 dst2 imm2)),
        some (.sbpf (.alu64Reg comb dst3 tmp3)) =>
        if tmp < 11 && dst < 11 && tmp1 == tmp && dst2 == dst && dst3 == dst && tmp3 == tmp &&
           tmp != dst && (comb == .or || comb == .xor) && deadAt (idx + 4) tmp then
          match matchShiftImm imm1 64, matchShiftImm imm2 64 with
          | some k1, some k2 =>
            if sh1 == .lsh && sh2 == .rsh && k1 + k2 == 64 then
              some (.rot64 dst dst k1 4, 4)
            else if sh1 == .rsh && sh2 == .lsh && k1 + k2 == 64 then
              some (.rot64 dst dst k2 4, 4)
            else none
          | _, _ => none
        else none
      | _, _, _, _ => none
    else none

/-- **Recognizer 1b (`rot32`):** 4-slot in-place & 5-slot out-of-place 32-bit shift-or/shift-xor rotate
    with `O(1)` `RegMask` dead-temp verification! -/
def tryMatchRot32 (prog : IrProg) (lb : Array RegMask) (idx : Nat) : Option (SuperOp × Nat) :=
  let deadAt (pc : Nat) (r : Reg) : Bool := maskDead (liveBeforeAt lb pc) r
  let match5 : Option (SuperOp × Nat) :=
    if idx + 5 ≤ prog.numSlots && idx + 5 ≤ prog.ops.size then
      match prog.ops[idx]!, prog.ops[idx + 1]!, prog.ops[idx + 2]!, prog.ops[idx + 3]!, prog.ops[idx + 4]! with
      | some (.sbpf (.alu64Reg .mov tmp src)),
        some (.sbpf (.alu32Imm sh1 tmp1 imm1)),
        some (.sbpf (.alu64Reg .mov dst src2)),
        some (.sbpf (.alu32Imm sh2 dst2 imm2)),
        some (.sbpf (.alu32Reg comb dst3 tmp3)) =>
        if tmp < 11 && dst < 11 && tmp1 == tmp && src2 == src && dst2 == dst && dst3 == dst && tmp3 == tmp &&
           tmp != src && tmp != dst && (comb == .or || comb == .xor) && deadAt (idx + 5) tmp then
          match matchShiftImm imm1 32, matchShiftImm imm2 32 with
          | some k1, some k2 =>
            if sh1 == .lsh && sh2 == .rsh && k1 + k2 == 32 then
              some (.rot32 dst src k1 5, 5)
            else if sh1 == .rsh && sh2 == .lsh && k1 + k2 == 32 then
              some (.rot32 dst src k2 5, 5)
            else none
          | _, _ => none
        else none
      | _, _, _, _, _ => none
    else none
  match match5 with
  | some r => some r
  | none =>
    if idx + 4 ≤ prog.numSlots && idx + 4 ≤ prog.ops.size then
      match prog.ops[idx]!, prog.ops[idx + 1]!, prog.ops[idx + 2]!, prog.ops[idx + 3]! with
      | some (.sbpf (.alu64Reg .mov tmp dst)),
        some (.sbpf (.alu32Imm sh1 tmp1 imm1)),
        some (.sbpf (.alu32Imm sh2 dst2 imm2)),
        some (.sbpf (.alu32Reg comb dst3 tmp3)) =>
        if tmp < 11 && dst < 11 && tmp1 == tmp && dst2 == dst && dst3 == dst && tmp3 == tmp &&
           tmp != dst && (comb == .or || comb == .xor) && deadAt (idx + 4) tmp then
          match matchShiftImm imm1 32, matchShiftImm imm2 32 with
          | some k1, some k2 =>
            if sh1 == .lsh && sh2 == .rsh && k1 + k2 == 32 then
              some (.rot32 dst dst k1 4, 4)
            else if sh1 == .rsh && sh2 == .lsh && k1 + k2 == 32 then
              some (.rot32 dst dst k2 4, 4)
            else none
          | _, _ => none
        else none
      | _, _, _, _ => none
    else none

/-- **Recognizer 2 (`csel64`):** 4-slot 1-slot diamond & 3-slot branch-over-mov branchless select! -/
def tryMatchCsel64 (prog : IrProg) (idx : Nat) : Option (SuperOp × Nat) :=
  -- Form B (4-slot diamond): jcc cond lhs rhs +2; mov dst fallVal; ja +1; mov dst takenVal
  let matchDiamond : Option (SuperOp × Nat) :=
    if idx + 4 ≤ prog.numSlots && idx + 4 ≤ prog.ops.size then
      match matchJcc64 prog.ops[idx]!, matchMov64 prog.ops[idx + 1]!, prog.ops[idx + 2]!, matchMov64 prog.ops[idx + 3]! with
      | some (cond, lhs, rhs, off), some (dst1, fallVal), some (.sbpf (.ja jaOff)), some (dst2, takenVal) =>
        if off == 2 && jaOff == 1 && dst1 == dst2 && dst1 < 11 then
          some (.csel64 cond lhs rhs dst1 takenVal fallVal .diamond, 4)
        else none
      | _, _, _, _ => none
    else none
  match matchDiamond with
  | some r => some r
  | none =>
    -- Form A (3-slot branch-over-mov): mov dst takenVal; jcc cond lhs rhs +1; mov dst fallVal
    if idx + 3 ≤ prog.numSlots && idx + 3 ≤ prog.ops.size then
      match matchMov64 prog.ops[idx]!, matchJcc64 prog.ops[idx + 1]!, matchMov64 prog.ops[idx + 2]! with
      | some (dst1, takenVal), some (cond, lhs, rhs, off), some (dst2, fallVal) =>
        if off == 1 && dst1 == dst2 && dst1 < 11 && lhs != dst1 &&
           !cmpRhsUsesReg rhs dst1 && !selectValUsesReg fallVal dst1 then
          some (.csel64 cond lhs rhs dst1 takenVal fallVal .branchOverMov, 3)
        else none
      | _, _, _ => none
    else none

/-- **Recognizer 3 (`ubfx64`):** 3-slot out-of-place & 2-slot in-place unsigned bitfield extract! -/
def tryMatchUbfx64 (prog : IrProg) (idx : Nat) : Option (SuperOp × Nat) :=
  -- 3-slot out-of-place: mov dst, src; rsh dst, lsb; and dst, (1 << width) - 1
  let match3 : Option (SuperOp × Nat) :=
    if idx + 3 ≤ prog.numSlots && idx + 3 ≤ prog.ops.size then
      match prog.ops[idx]!, prog.ops[idx + 1]!, prog.ops[idx + 2]! with
      | some (.sbpf (.alu64Reg .mov dst src)),
        some (.sbpf (.alu64Imm .rsh dst1 immLsb)),
        some (.sbpf (.alu64Imm .and dst2 immMask)) =>
        if dst < 11 && dst1 == dst && dst2 == dst then
          match matchShiftImm immLsb 64, maskWidthOfInt32 immMask with
          | some lsb, some width =>
            if lsb + width ≤ 64 then some (.ubfx64 dst src lsb width 3, 3) else none
          | _, _ => none
        else none
      | _, _, _ => none
    else none
  match match3 with
  | some r => some r
  | none =>
    -- 2-slot in-place: rsh dst, lsb; and dst, (1 << width) - 1
    if idx + 2 ≤ prog.numSlots && idx + 2 ≤ prog.ops.size then
      match prog.ops[idx]!, prog.ops[idx + 1]! with
      | some (.sbpf (.alu64Imm .rsh dst immLsb)),
        some (.sbpf (.alu64Imm .and dst2 immMask)) =>
        if dst < 11 && dst2 == dst then
          match matchShiftImm immLsb 64, maskWidthOfInt32 immMask with
          | some lsb, some width =>
            if lsb + width ≤ 64 then some (.ubfx64 dst dst lsb width 2, 2) else none
          | _, _ => none
        else none
      | _, _ => none
    else none

/-- **Recognizer 4 (`shiftAdd64` / `LEA`):** Scaled index addition (`sh ∈ {1,2,3,4}`) with `O(1)`
    `RegMask` dead-temp verification (plus 3-address non-destructive `mov dst, idx; lsh; add dst, base`)! -/
def tryMatchShiftAdd64 (prog : IrProg) (lb : Array RegMask) (idx : Nat) : Option (SuperOp × Nat) :=
  let deadAt (pc : Nat) (r : Reg) : Bool := maskDead (liveBeforeAt lb pc) r
  -- 3-slot patterns
  let match3 : Option (SuperOp × Nat) :=
    if idx + 3 ≤ prog.numSlots && idx + 3 ≤ prog.ops.size then
      match prog.ops[idx]!, prog.ops[idx + 1]!, prog.ops[idx + 2]! with
      | some (.sbpf (.alu64Reg .mov t regIdx)),
        some (.sbpf (.alu64Imm .lsh t1 immSh)),
        some (.sbpf (.alu64Reg .add dst rhs)) =>
        match matchShiftImm immSh 5 with
        | some sh =>
          -- Shape B: mov tmp, idx; lsh tmp, sh; add dst, tmp (tmp dead after!)
          if t < 11 && dst < 11 && t1 == t && rhs == t && t != dst && t != regIdx && deadAt (idx + 3) t then
            some (.shiftAdd64 dst dst regIdx sh 3, 3)
          -- Shape C: mov dst, idx; lsh dst, sh; add dst, base (dst ≠ base, zero dead temps needed!)
          else if t < 11 && t1 == t && dst == t && rhs != t then
            some (.shiftAdd64 dst rhs regIdx sh 3, 3)
          else none
        | none => none
      | _, _, _ => none
    else none
  match match3 with
  | some r => some r
  | none =>
    -- Shape A (2-slot): lsh regIdx, sh; add dst, regIdx (regIdx dead after!)
    if idx + 2 ≤ prog.numSlots && idx + 2 ≤ prog.ops.size then
      match prog.ops[idx]!, prog.ops[idx + 1]! with
      | some (.sbpf (.alu64Imm .lsh regIdx immSh)),
        some (.sbpf (.alu64Reg .add dst regIdx2)) =>
        if regIdx < 11 && dst < 11 && regIdx2 == regIdx && dst != regIdx && deadAt (idx + 2) regIdx then
          match matchShiftImm immSh 5 with
          | some sh => some (.shiftAdd64 dst dst regIdx sh 2, 2)
          | none => none
        else none
      | _, _ => none
    else none

/-- **Recognizer 5 (`fastLoadPair64` / `fastStorePair64`):** Adjacent 8-byte `(off, off + 8)`
    128-bit pair load/store fusion inside `WindowedRce` / `DynamicFrame` runs (`LDP`/`STP`)! -/
def tryMatchPairMem (prog : IrProg) (idx : Nat) : Option (SuperOp × Nat) :=
  if idx + 2 ≤ prog.numSlots && idx + 2 ≤ prog.ops.size then
    match prog.ops[idx]!, prog.ops[idx + 1]! with
    | some (.fastMemLoad .b8 dst1 base1 off1), some (.fastMemLoad .b8 dst2 base2 off2) =>
      if base1 == base2 && dst1 < 11 && dst2 < 11 && dst1 != base1 && dst1 != dst2 &&
         decide (off2.toInt = off1.toInt + 8) then
        some (.fastLoadPair64 dst1 dst2 base1 off1 off2 false, 2)
      else none
    | some (.checkedWindow wbase minOff span wr (.load .b8 dst1 base1 off1)),
      some (.fastMemLoad .b8 dst2 base2 off2) =>
      if base1 == base2 && dst1 < 11 && dst2 < 11 && dst1 != base1 && dst1 != dst2 &&
         decide (off2.toInt = off1.toInt + 8) then
        some (.checkedLoadPair64 wbase minOff span wr dst1 dst2 base1 off1 off2, 2)
      else none
    | some (.fastStackLoad .b8 dst1 off1), some (.fastStackLoad .b8 dst2 off2) =>
      if dst1 < 11 && dst2 < 11 && dst1 != 10 && dst1 != dst2 &&
         decide (off2.toInt = off1.toInt + 8) then
        some (.fastLoadPair64 dst1 dst2 10 off1 off2 true, 2)
      else none
    | some (.fastMemStoreReg .b8 base1 src1 off1), some (.fastMemStoreReg .b8 base2 src2 off2) =>
      if base1 == base2 && decide (off2.toInt = off1.toInt + 8) then
        some (.fastStorePair64 base1 src1 src2 off1 off2 false, 2)
      else none
    | some (.checkedWindow wbase minOff span wr (.storeReg .b8 base1 src1 off1)),
      some (.fastMemStoreReg .b8 base2 src2 off2) =>
      if base1 == base2 && decide (off2.toInt = off1.toInt + 8) then
        some (.checkedStorePair64 wbase minOff span wr base1 src1 src2 off1 off2, 2)
      else none
    | some (.fastStackStoreReg .b8 src1 off1), some (.fastStackStoreReg .b8 src2 off2) =>
      if decide (off2.toInt = off1.toInt + 8) then
        some (.fastStorePair64 10 src1 src2 off1 off2 true, 2)
      else none
    | _, _ => none
  else none

/-- Combined Kops hardware-idiom matcher at slot `idx` (priority order: Rotate, CSEL, UBFX, ShiftAdd, PairMem). -/
def tryMatchSuperAt (prog : IrProg) (lb : Array RegMask) (idx : Nat) : Option (SuperOp × Nat) :=
  match tryMatchRot64 prog lb idx with
  | some r => some r
  | none =>
    match tryMatchRot32 prog lb idx with
    | some r => some r
    | none =>
      match tryMatchCsel64 prog idx with
      | some r => some r
      | none =>
        match tryMatchUbfx64 prog idx with
        | some r => some r
        | none =>
          match tryMatchShiftAdd64 prog lb idx with
          | some r => some r
          | none => tryMatchPairMem prog idx

/-- Greedy non-overlapping forward pass replacing matched idiom heads with `SuperOp`s while
    preserving interior slots verbatim as `.base` (ensuring external jumps / indirect `callReg`
    into any interior slot remain 100% sound with zero extra CFG preconditions!). -/
def superInsnPassAux (prog : IrProg) (lb : Array RegMask) :
    Nat → Nat → Array (Option SuperOp) → Array (Option SuperOp)
  | 0, _, acc => acc
  | fuel + 1, pc, acc =>
    if pc ≥ prog.ops.size then acc
    else
      match tryMatchSuperAt prog lb pc with
      | some (sup, skip) =>
        let acc1 := acc.set! pc (some sup)
        match skip with
        | 0 => superInsnPassAux prog lb fuel (pc + 1) acc1
        | s + 1 => superInsnPassAux prog lb (fuel - s) (pc + (s + 1)) acc1
      | none =>
        superInsnPassAux prog lb fuel (pc + 1) acc
termination_by fuel _ _ => fuel

/-- **Pass 4 (`superInsnPass`):** O(N) `BitVec 16` live-register analysis + Kops hardware-idiom
    superinstruction formation pass (`IrProg → SuperProg`). -/
def superInsnPass (prog : IrProg) : SuperProg :=
  let lb := liveRegsBefore prog
  let baseOps := prog.ops.map (Option.map SuperOp.base)
  let ops' := superInsnPassAux prog lb prog.ops.size 0 baseOps
  { version := prog.version, entryPc := prog.entryPc, numSlots := prog.numSlots,
    ops := ops', isLeader := prog.isLeader }

/-- **Full 4-Pass Verified Compiler Pipeline (`optimizeSbpfSuper`):**
    `liftSbpf >>> peephole >>> windowedRce >>> dynamicFrame >>> superInsnPass`. -/
def optimizeSbpfSuper (prog : VerifiedProgram) : SuperProg :=
  superInsnPass (optimizeSbpf prog)

/-- Telemetry summary of all 5 Kops hardware-idiom superinstructions emitted by `superInsnPass`. -/
structure SuperInsnStats where
  totalSlots        : Nat
  rot64Count        : Nat
  rot32Count        : Nat
  csel64Count       : Nat
  ubfx64Count       : Nat
  shiftAdd64Count   : Nat
  loadPair64Count   : Nat
  storePair64Count  : Nat
  fusedSlotsSaved   : Nat -- canonical sBPF slots absorbed into 1–2 native instructions
  deriving Repr, BEq, DecidableEq

/-- Collect exact Kops superinstruction telemetry from a `SuperProg`. -/
def collectSuperInsnStats (prog : SuperProg) : SuperInsnStats :=
  prog.ops.foldl (fun st slot =>
    match slot with
    | some (.rot64 _ _ _ n) =>
      { st with rot64Count := st.rot64Count + 1, fusedSlotsSaved := st.fusedSlotsSaved + (n - 1) }
    | some (.rot32 _ _ _ n) =>
      { st with rot32Count := st.rot32Count + 1, fusedSlotsSaved := st.fusedSlotsSaved + (n - 1) }
    | some (.csel64 _ _ _ _ _ _ shape) =>
      let span := match shape with | .branchOverMov => 3 | .diamond => 4
      { st with csel64Count := st.csel64Count + 1, fusedSlotsSaved := st.fusedSlotsSaved + (span - 1) }
    | some (.ubfx64 _ _ _ _ n) =>
      { st with ubfx64Count := st.ubfx64Count + 1, fusedSlotsSaved := st.fusedSlotsSaved + (n - 1) }
    | some (.shiftAdd64 _ _ _ _ n) =>
      { st with shiftAdd64Count := st.shiftAdd64Count + 1, fusedSlotsSaved := st.fusedSlotsSaved + (n - 1) }
    | some (.fastLoadPair64 _ _ _ _ _ _) | some (.checkedLoadPair64 _ _ _ _ _ _ _ _ _) =>
      { st with loadPair64Count := st.loadPair64Count + 1, fusedSlotsSaved := st.fusedSlotsSaved + 1 }
    | some (.fastStorePair64 _ _ _ _ _ _) | some (.checkedStorePair64 _ _ _ _ _ _ _ _ _) =>
      { st with storePair64Count := st.storePair64Count + 1, fusedSlotsSaved := st.fusedSlotsSaved + 1 }
    | _ => st)
    { totalSlots := prog.numSlots, rot64Count := 0, rot32Count := 0, csel64Count := 0,
      ubfx64Count := 0, shiftAdd64Count := 0, loadPair64Count := 0, storePair64Count := 0,
      fusedSlotsSaved := 0 }

/-! ### 3.1 Pass Structural Invariant (`superInsnPass_slot_spec`) -/

private theorem tryMatchSuperAt_some_op (prog : IrProg) (lb : Array RegMask) (idx : Nat)
    {sup : SuperOp} {skip : Nat} (hm : tryMatchSuperAt prog lb idx = some (sup, skip)) :
    idx < prog.ops.size ∧ prog.ops[idx]!.isNone = false := by
  have hcheck : ∀ {k : Nat}, idx + k ≤ prog.ops.size → 1 ≤ k → idx < prog.ops.size := fun h1 h2 => by omega
  unfold tryMatchSuperAt at hm
  cases h1 : tryMatchRot64 prog lb idx with
  | some r =>
    unfold tryMatchRot64 at h1
    dsimp only at h1
    split at h1
    · rename_i h5; revert h5; intro h5
      split at h5
      · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
        split at h5
        · rename_i h0 _ _ _ _
          exact ⟨by omega, by rw [h0]; rfl⟩
        · cases h5
      · cases h5
    · split at h1
      · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
        split at h1
        · rename_i h0 _ _ _
          exact ⟨by omega, by rw [h0]; rfl⟩
        · cases h1
      · cases h1
  | none =>
    simp only [h1] at hm
    cases h2 : tryMatchRot32 prog lb idx with
    | some r =>
      unfold tryMatchRot32 at h2
      dsimp only at h2
      split at h2
      · rename_i h5; revert h5; intro h5
        split at h5
        · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
          split at h5
          · rename_i h0 _ _ _ _
            exact ⟨by omega, by rw [h0]; rfl⟩
          · cases h5
        · cases h5
      · split at h2
        · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
          split at h2
          · rename_i h0 _ _ _
            exact ⟨by omega, by rw [h0]; rfl⟩
          · cases h2
        · cases h2
    | none =>
      simp only [h2] at hm
      cases h3 : tryMatchCsel64 prog idx with
      | some r =>
        unfold tryMatchCsel64 at h3
        dsimp only at h3
        split at h3
        · rename_i hd; revert hd; intro hd
          split at hd
          · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
            split at hd
            · rename_i hj _ _ _
              cases h0 : prog.ops[idx]! with
              | none => simp [matchJcc64, h0] at hj
              | some _ => exact ⟨by omega, rfl⟩
            · cases hd
          · cases hd
        · split at h3
          · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
            split at h3
            · rename_i hm0 _ _
              cases h0 : prog.ops[idx]! with
              | none => simp [matchMov64, h0] at hm0
              | some _ => exact ⟨by omega, rfl⟩
            · cases h3
          · cases h3
      | none =>
        simp only [h3] at hm
        cases h4 : tryMatchUbfx64 prog idx with
        | some r =>
          unfold tryMatchUbfx64 at h4
          dsimp only at h4
          split at h4
          · rename_i h3s; revert h3s; intro h3s
            split at h3s
            · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
              split at h3s
              · rename_i h0 _ _; exact ⟨by omega, by rw [h0]; rfl⟩
              · cases h3s
            · cases h3s
          · split at h4
            · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
              split at h4
              · rename_i h0 _; exact ⟨by omega, by rw [h0]; rfl⟩
              · cases h4
            · cases h4
        | none =>
          simp only [h4] at hm
          cases h5 : tryMatchShiftAdd64 prog lb idx with
          | some r =>
            unfold tryMatchShiftAdd64 at h5
            dsimp only at h5
            split at h5
            · rename_i h3s; revert h3s; intro h3s
              split at h3s
              · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
                split at h3s
                · rename_i h0 _ _; exact ⟨by omega, by rw [h0]; rfl⟩
                · cases h3s
              · cases h3s
            · split at h5
              · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
                split at h5
                · rename_i h0 _; exact ⟨by omega, by rw [h0]; rfl⟩
                · cases h5
              · cases h5
          | none =>
            simp only [h5] at hm
            unfold tryMatchPairMem at hm
            split at hm
            · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
              cases h0 : prog.ops[idx]! with
              | none => simp [h0] at hm
              | some _ => exact ⟨by omega, rfl⟩
            · cases hm

private theorem superInsnPassAux_spec (prog : IrProg) (lb : Array RegMask) :
    ∀ (fuel pc : Nat) (acc : Array (Option SuperOp)),
      acc.size = prog.ops.size →
      (∀ i : Nat,
        acc[i]! = prog.ops[i]!.map SuperOp.base ∨
        ∃ sup skip, tryMatchSuperAt prog lb i = some (sup, skip) ∧ acc[i]! = some sup) →
      let out := superInsnPassAux prog lb fuel pc acc
      out.size = prog.ops.size ∧
      (∀ i : Nat,
        out[i]! = prog.ops[i]!.map SuperOp.base ∨
        ∃ sup skip, tryMatchSuperAt prog lb i = some (sup, skip) ∧ out[i]! = some sup) := by
  intro fuel
  refine Nat.strongRecOn fuel (fun fuel ih => ?_)
  intro pc acc hsz hinv
  cases fuel with
  | zero => simp only [superInsnPassAux]; exact ⟨hsz, hinv⟩
  | succ f =>
    unfold superInsnPassAux
    split
    · exact ⟨hsz, hinv⟩
    · rename_i hnotge
      have hpc_lt : pc < prog.ops.size := by omega
      cases hm : tryMatchSuperAt prog lb pc with
      | none => exact ih f (by omega) (pc + 1) acc hsz hinv
      | some pair =>
        rcases pair with ⟨sup, skip⟩
        dsimp only
        let acc1 := acc.set! pc (some sup)
        have hsz1 : acc1.size = prog.ops.size := by simp [acc1, array_set_bang_size, hsz]
        have hinv1 : ∀ i : Nat,
            acc1[i]! = prog.ops[i]!.map SuperOp.base ∨
            ∃ s sk, tryMatchSuperAt prog lb i = some (s, sk) ∧ acc1[i]! = some s := by
          intro i
          by_cases heq : i = pc
          · subst heq
            right
            exact ⟨sup, skip, hm, getElem_bang_set_bang_self acc i _ (by omega)⟩
          · rw [getElem_bang_set_bang_ne acc pc i _ heq]
            exact hinv i
        cases skip with
        | zero => exact ih f (by omega) (pc + 1) acc1 hsz1 hinv1
        | succ s => exact ih (f - s) (by omega) (pc + (s + 1)) acc1 hsz1 hinv1

theorem superInsnPass_slot_spec (prog : IrProg) (i : Nat) :
    (superInsnPass prog).ops[i]! = prog.ops[i]!.map SuperOp.base ∨
    ∃ sup skip, tryMatchSuperAt prog (liveRegsBefore prog) i = some (sup, skip) ∧
      (superInsnPass prog).ops[i]! = some sup := by
  unfold superInsnPass
  have h := (superInsnPassAux_spec prog (liveRegsBefore prog) prog.ops.size 0
    (prog.ops.map (Option.map SuperOp.base)) (by simp)
    (fun j => Or.inl (array_map_get_bang_opt_super prog.ops SuperOp.base j))).2 i
  exact h

theorem superInsnPass_isNone_eq (prog : IrProg) (i : Nat) :
    (superInsnPass prog).ops[i]!.isNone = prog.ops[i]!.isNone := by
  rcases superInsnPass_slot_spec prog i with hbase | ⟨sup, skip, hm, hsup⟩
  · rw [hbase]; simp
  · rw [hsup]
    have ⟨_, hnn⟩ := tryMatchSuperAt_some_op prog (liveRegsBefore prog) i hm
    rw [hnn]; rfl

/-! ### 3.2 Pure-Chain & Per-Idiom Universal Simulation Lemmas -/

/-- Exact `EqExcept` lifting: changing one dead register `tmp` at `pc'` yields `EqExcept (maskDead (liveBeforeAt lb pc'))`. -/
theorem eqExcept_dead_temp_at (lb : Array RegMask) (pc' : Nat) (vm : VmState)
    (tmp : Reg) (v : UInt64) (hdead : maskDead (liveBeforeAt lb pc') tmp = true) :
    EqExcept (maskDead (liveBeforeAt lb pc')) vm (vm.setReg tmp v) := by
  apply EqExcept.symm
  refine ⟨rfl, rfl, rfl, rfl, by simp [VmState.setReg], fun i hi hd => ?_⟩
  simp only [VmState.setReg, array_set_bang_size] at hi ⊢
  have hne : i ≠ tmp.toNat := by
    intro heqi; subst heqi
    have hlt256 : tmp.toNat < 256 := tmp.toBitVec.isLt
    have hof : UInt8.ofNat tmp.toNat = tmp := by apply UInt8.eq_of_toBitVec_eq; simp
    have hf := hd hlt256
    rw [hof, hdead] at hf; cases hf
  exact getElem_bang_set_bang_ne vm.regs tmp.toNat i v hne

theorem vmState_setReg_comm (vm : VmState) (r1 r2 : Reg) (v1 v2 : UInt64) (hne : r1 ≠ r2) :
    (vm.setReg r1 v1).setReg r2 v2 = (vm.setReg r2 v2).setReg r1 v1 := by
  have hneNat : r1.toNat ≠ r2.toNat := fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
  cases vm with | mk regs pc cu fr mem =>
  simp only [VmState.setReg, VmState.mk.injEq, and_true]
  apply Array.ext
  · simp [array_set_bang_size]
  · intro i hi1 hi2
    have hi1' : i < regs.size := by simpa [array_set_bang_size] using hi1
    rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2]
    by_cases h1 : i = r1.toNat
    · subst h1
      rw [getElem_bang_set_bang_ne _ r2.toNat r1.toNat v2 hneNat,
          getElem_bang_set_bang_self regs r1.toNat v1 hi1',
          getElem_bang_set_bang_self _ r1.toNat v1 (by simpa [array_set_bang_size] using hi1')]
    · by_cases h2 : i = r2.toNat
      · subst h2
        rw [getElem_bang_set_bang_self _ r2.toNat v2 (by simpa [array_set_bang_size] using hi1'),
            getElem_bang_set_bang_ne _ r1.toNat r2.toNat v1 (Ne.symm hneNat),
            getElem_bang_set_bang_self regs r2.toNat v2 hi1']
      · rw [getElem_bang_set_bang_ne _ r2.toNat i v2 h2,
            getElem_bang_set_bang_ne regs r1.toNat i v1 h1,
            getElem_bang_set_bang_ne _ r1.toNat i v1 h1,
            getElem_bang_set_bang_ne regs r2.toNat i v2 h2]

theorem vmState_setReg_overwrite (vm : VmState) (r : Reg) (v1 v2 : UInt64) :
    (vm.setReg r v1).setReg r v2 = vm.setReg r v2 := by
  cases vm with | mk regs pc cu fr mem =>
  simp only [VmState.setReg, VmState.mk.injEq, and_true]
  apply Array.ext
  · simp [array_set_bang_size]
  · intro i hi1 hi2
    have hi' : i < regs.size := by simpa [array_set_bang_size] using hi2
    rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2]
    by_cases heq : i = r.toNat
    · subst heq
      rw [getElem_bang_set_bang_self _ r.toNat v2 (by simpa [array_set_bang_size] using hi'),
          getElem_bang_set_bang_self regs r.toNat v2 hi']
    · rw [getElem_bang_set_bang_ne _ r.toNat i v2 heq,
          getElem_bang_set_bang_ne regs r.toNat i v1 heq,
          getElem_bang_set_bang_ne regs r.toNat i v2 heq]

private theorem aluOp_beq_iff (a b : AluOp) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

/-- Helper: single pure-register step transition (keeps nested `let`-chains O(k) instead of O(5^k)). -/
@[inline] private def stepRegState (st : IrState) (r : Reg) (v : UInt64) (pc' : Nat) : IrState :=
  ({ st with vm := { st.vm with cu := st.vm.cu - 1 } }).setReg r v pc'

private theorem stepRegState_pc (st : IrState) (r : Reg) (v : UInt64) (pc' : Nat) :
    (stepRegState st r v pc').vm.pc = pc' := rfl

private theorem stepRegState_cu (st : IrState) (r : Reg) (v : UInt64) (pc' : Nat) :
    (stepRegState st r v pc').vm.cu = st.vm.cu - 1 := rfl

private theorem stepRegState_frames (st : IrState) (r : Reg) (v : UInt64) (pc' : Nat) :
    (stepRegState st r v pc').vm.frames = st.vm.frames := rfl

private theorem stepRegState_mem (st : IrState) (r : Reg) (v : UInt64) (pc' : Nat) :
    (stepRegState st r v pc').vm.mem = st.vm.mem := rfl

private theorem stepRegState_valid {st : IrState} (hv : IrStateValid st) (r : Reg) (v : UInt64) (pc' : Nat) :
    IrStateValid (stepRegState st r v pc') :=
  irState_setReg_valid (irStateValid_with_cu_pc hv (st.vm.cu - 1) st.vm.pc) r v pc'

/-- Helper: stepping a pure single-slot register update `prog.ops[st.vm.pc]! = some (.sbpf insn)`
    when `¬ (st.vm.cu ≤ 0)` and `st.vm.pc < prog.numSlots`. -/
private theorem stepIr_alu64Reg_total (prog : IrProg) (sys : SyscallHandler) (st : IrState)
    (aop : AluOp) (dst src : Reg) (v : UInt64)
    (hcu : ¬ (st.vm.cu ≤ 0)) (hpc : st.vm.pc < prog.numSlots)
    (hop : prog.ops[st.vm.pc]! = some (.sbpf (.alu64Reg aop dst src)))
    (hev : evalAlu64 prog.version aop false (st.vm.getReg dst) (st.vm.getReg src) = some v) :
    stepIr prog sys st =
      .cont ({ st with vm := { st.vm with cu := st.vm.cu - 1 } }.setReg dst v (st.vm.pc + 1)) := by
  unfold stepIr
  simp only [hcu, show ¬ (st.vm.pc ≥ prog.numSlots) by omega, hop, ↓reduceIte, stepSbpfIr, Insn.slots]
  change (match evalAlu64 prog.version aop false (st.vm.getReg dst) (st.vm.getReg src) with
    | none => _ | some v => _) = _
  rw [hev]

private theorem stepIr_alu64Imm_total (prog : IrProg) (sys : SyscallHandler) (st : IrState)
    (aop : AluOp) (dst : Reg) (imm : Int32) (v : UInt64)
    (hcu : ¬ (st.vm.cu ≤ 0)) (hpc : st.vm.pc < prog.numSlots)
    (hop : prog.ops[st.vm.pc]! = some (.sbpf (.alu64Imm aop dst imm)))
    (hev : evalAlu64 prog.version aop true (st.vm.getReg dst) (sext32To64 imm) = some v) :
    stepIr prog sys st =
      .cont ({ st with vm := { st.vm with cu := st.vm.cu - 1 } }.setReg dst v (st.vm.pc + 1)) := by
  unfold stepIr
  simp only [hcu, show ¬ (st.vm.pc ≥ prog.numSlots) by omega, hop, ↓reduceIte, stepSbpfIr, Insn.slots]
  change (match evalAlu64 prog.version aop true (st.vm.getReg dst) (sext32To64 imm) with
    | none => _ | some v => _) = _
  rw [hev]

private theorem stepIr_alu32Reg_total (prog : IrProg) (sys : SyscallHandler) (st : IrState)
    (aop : AluOp) (dst src : Reg) (v : UInt64)
    (hcu : ¬ (st.vm.cu ≤ 0)) (hpc : st.vm.pc < prog.numSlots)
    (hop : prog.ops[st.vm.pc]! = some (.sbpf (.alu32Reg aop dst src)))
    (hev : evalAlu32 prog.version aop false (st.vm.getReg dst) (st.vm.getReg src) = some v) :
    stepIr prog sys st =
      .cont ({ st with vm := { st.vm with cu := st.vm.cu - 1 } }.setReg dst v (st.vm.pc + 1)) := by
  unfold stepIr
  simp only [hcu, show ¬ (st.vm.pc ≥ prog.numSlots) by omega, hop, ↓reduceIte, stepSbpfIr, Insn.slots]
  change (match evalAlu32 prog.version aop false (st.vm.getReg dst) (st.vm.getReg src) with
    | none => _ | some v => _) = _
  rw [hev]

private theorem stepIr_alu32Imm_total (prog : IrProg) (sys : SyscallHandler) (st : IrState)
    (aop : AluOp) (dst : Reg) (imm : Int32) (v : UInt64)
    (hcu : ¬ (st.vm.cu ≤ 0)) (hpc : st.vm.pc < prog.numSlots)
    (hop : prog.ops[st.vm.pc]! = some (.sbpf (.alu32Imm aop dst imm)))
    (hev : evalAlu32 prog.version aop true (st.vm.getReg dst) (sext32To64 imm) = some v) :
    stepIr prog sys st =
      .cont ({ st with vm := { st.vm with cu := st.vm.cu - 1 } }.setReg dst v (st.vm.pc + 1)) := by
  unfold stepIr
  simp only [hcu, show ¬ (st.vm.pc ≥ prog.numSlots) by omega, hop, ↓reduceIte, stepSbpfIr, Insn.slots]
  change (match evalAlu32 prog.version aop true (st.vm.getReg dst) (sext32To64 imm) with
    | none => _ | some v => _) = _
  rw [hev]

/-- **Generic `k`-Step Straight-Line Pure-Register Simulation Combinator (`pureChain_sim`):**
    Given ANY sequence of `k` (`1 ≤ k ≤ 8`) non-faulting register-only steps from `st`
    (`st_0 = st, st_1, ..., st_k` with `st_{j+1}.vm.pc = pc0 + j + 1`, `cu = cu0 - (j+1)`,
    identical `frames` and `mem`), proves `stepPureSuper k dst res st` matches `runIrState prog`
    for **ALL** `fuel = n + 1` and **ALL** `st.vm.cu` (`¬ (st.vm.cu ≤ 0)`), reducing the entire
    goal directly to the continuation `rem = n - (k - 1)` when `k ≤ fuel ∧ k ≤ cu`! -/
private theorem pureChain_sim (prog : IrProg) (sprog : SuperProg) (sys : SyscallHandler)
    (k n : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (dst : Reg) (res : UInt64) (st : IrState)
    (hcu0 : ¬ (st.vm.cu ≤ 0))
    (hstep_sup : stepSuper sprog sys st = stepPureSuper k dst res st)
    (chain : Nat → IrState)
    (hchain0 : chain 0 = st)
    (hchain_step : ∀ j : Nat, j < k → ¬ ((chain j).vm.cu ≤ 0) →
      stepIr prog sys (chain j) = .cont (chain (j + 1)))
    (hchain_meta : ∀ j : Nat, j ≤ k →
      (chain j).vm.pc = st.vm.pc + j ∧
      (chain j).vm.cu = st.vm.cu - Int64.ofInt j ∧
      (chain j).vm.frames = st.vm.frames ∧
      (chain j).vm.mem = st.vm.mem)
    (hcont : k ≤ n + 1 → (k : Int) ≤ st.vm.cu.toInt →
      OutcomeObsEq
        (runSuperState sprog sys (n - (k - 1))
          ({ st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt k } }.setReg dst res (st.vm.pc + k)))
        (runIrState prog sys (n - (k - 1)) (chain k))) :
    OutcomeObsEq (runSuperState sprog sys (n + 1) st) (runIrState prog sys (n + 1) st) := by
  have hc_pos : 1 ≤ st.vm.cu.toInt := by
    have := mt (int64_le_zero_iff st.vm.cu).mpr hcu0; omega
  -- Helper: running `m` steps (`m ≤ k`, `m ≤ fuel`, `m ≤ cu`) advances `runIrState` from `chain 0` to `chain m`!
  have hrun_prefix : ∀ (j m : Nat), j + m ≤ k → (j + m : Int) ≤ st.vm.cu.toInt →
      ∀ (f : Nat), m ≤ f →
        runIrState prog sys f (chain j) = runIrState prog sys (f - m) (chain (j + m)) := by
    intro j m
    induction m generalizing j with
    | zero => intro _ _ f _; simp
    | succ m' ih =>
      intro hle hcu_le f hmf
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hmeta := hchain_meta j (by omega)
      have hnot0 : ¬ ((chain j).vm.cu ≤ 0) := by
        rw [hmeta.2.1, int64_sub_ofInt_le_zero_iff (by omega) (by omega)]; omega
      rw [runIrState, hchain_step j (by omega) hnot0]
      have hih := ih (j + 1) (by omega) (by omega) f' (by omega)
      rw [show j + 1 + m' = j + (m' + 1) by omega] at hih
      rw [show f' + 1 - (m' + 1) = f' - m' by omega]
      exact hih
  have hhalt_eq : ∀ (m : Nat), m ≤ k →
      OutcomeObsEq
        (.halt .outOfCompute { st.vm with cu := st.vm.cu - Int64.ofInt m, pc := st.vm.pc + m })
        (.halt .outOfCompute (chain m).vm) := by
    intro m hm
    obtain ⟨hpc, hcu, hfr, hmem⟩ := hchain_meta m hm
    exact ⟨rfl, hpc.symm, hcu.symm, hfr.symm, hmem.symm, fun hc => nomatch hc⟩
  unfold runSuperState
  rw [hstep_sup]
  unfold stepPureSuper
  dsimp only
  by_cases hcu_lt : st.vm.cu.toInt < (k : Int)
  · simp only [hcu_lt, ↓reduceIte]
    have hdone_eq : (st.vm.cu.toInt.toNat : Int) = st.vm.cu.toInt := by omega
    have hdone_lt : st.vm.cu.toInt.toNat < k := by omega
    by_cases hdn : st.vm.cu.toInt.toNat ≤ n
    · simp only [hdn, ↓reduceIte]
      have hpre := hrun_prefix 0 st.vm.cu.toInt.toNat (by omega) (by omega) (n + 1) (by omega)
      rw [hchain0, Nat.zero_add] at hpre
      rw [hpre]
      obtain ⟨rem', hrem'⟩ : ∃ rem', n + 1 - st.vm.cu.toInt.toNat = rem' + 1 := ⟨n - st.vm.cu.toInt.toNat, by omega⟩
      rw [hrem', runIrState]
      have hcu_done : (chain st.vm.cu.toInt.toNat).vm.cu ≤ 0 := by
        rw [(hchain_meta st.vm.cu.toInt.toNat (by omega)).2.1, int64_sub_ofInt_le_zero_iff (by omega) (by omega)]
        omega
      simp only [stepIr, hcu_done, ↓reduceIte]
      exact hhalt_eq st.vm.cu.toInt.toNat (by omega)
    · simp only [hdn, ↓reduceIte]
      have hpre := hrun_prefix 0 (n + 1) (by omega) (by omega) (n + 1) (Nat.le_refl _)
      rw [hchain0, Nat.zero_add, Nat.sub_self] at hpre
      rw [hpre, runIrState]
      exact hhalt_eq (n + 1) (by omega)
  · simp only [hcu_lt, ↓reduceIte]
    have hcu_ge : (k : Int) ≤ st.vm.cu.toInt := by omega
    by_cases hkn : k - 1 ≤ n
    · simp only [hkn, ↓reduceIte]
      have hpre := hrun_prefix 0 k (by omega) (by omega) (n + 1) (by omega)
      rw [hchain0, Nat.zero_add, show n + 1 - k = n - (k - 1) by omega] at hpre
      rw [hpre]
      exact hcont (by omega) hcu_ge
    · simp only [hkn, ↓reduceIte]
      have hpre := hrun_prefix 0 (n + 1) (by omega) (by omega) (n + 1) (Nat.le_refl _)
      rw [hchain0, Nat.zero_add, Nat.sub_self] at hpre
      rw [hpre, runIrState]
      exact hhalt_eq (n + 1) (by omega)

/-- Helper: finalize continuation when `stOrig'.vm = stSup'.vm` OR differs only at one dead temp `tmp`. -/
private theorem cont_finish_dead_temp (prog : IrProg) (sprog : SuperProg) (sys : SyscallHandler)
    (rem : Nat) (stSup' stOrig' : IrState)
    (hvSup : IrStateValid stSup') (hvOrig : IrStateValid stOrig')
    (hih : OutcomeObsEq (runSuperState sprog sys rem stSup') (runIrState prog sys rem stSup'))
    (heq : EqExcept (maskDead (liveBeforeAt (liveRegsBefore prog) stSup'.vm.pc)) stSup'.vm stOrig'.vm) :
    OutcomeObsEq (runSuperState sprog sys rem stSup') (runIrState prog sys rem stOrig') :=
  hih.trans (liveBefore_runIrState_sound prog (liveRegsBefore prog) sys
    (computeLiveness_valid prog) rem stSup' stOrig' hvSup hvOrig heq)

/-- Helper: `stepSuper` at an in-bounds `some sup` slot simplifies cleanly to `stepSuperOp`. -/
private theorem stepSuper_at_some (sprog : SuperProg) (sys : SyscallHandler) (st : IrState)
    (sup : SuperOp) (hcu : ¬ (st.vm.cu ≤ 0)) (hpc : st.vm.pc < sprog.numSlots)
    (hop : sprog.ops[st.vm.pc]! = some sup) :
    stepSuper sprog sys st = stepSuperOp sprog sys sup st := by
  unfold stepSuper
  simp only [hcu, show ¬ (st.vm.pc ≥ sprog.numSlots) by omega, hop, ↓reduceIte]

/-- **Idiom 1a Universal Simulation (`tryMatchRot64_sim`):** -/
private theorem tryMatchRot64_sim (prog : IrProg) (sys : SyscallHandler)
    (n : Nat) (st : IrState) (sup : SuperOp) (skip : Nat)
    (hv : IrStateValid st) (hwf : RegsWf st.vm) (hcu : ¬ (st.vm.cu ≤ 0))
    (hm : tryMatchRot64 prog (liveRegsBefore prog) st.vm.pc = some (sup, skip))
    (hsup : (superInsnPass prog).ops[st.vm.pc]! = some sup)
    (hih : ∀ (m : Nat) (st' : IrState), m ≤ n → IrStateValid st' → RegsWf st'.vm →
      OutcomeObsEq (runSuperState (superInsnPass prog) sys m st') (runIrState prog sys m st')) :
    OutcomeObsEq (runSuperState (superInsnPass prog) sys (n + 1) st) (runIrState prog sys (n + 1) st) := by
  have hreg_lt : ∀ r : Reg, r < 11 → r.toNat < st.vm.regs.size := by
    intro r hr; have : r.toNat < 11 := hr; unfold RegsWf at hwf; omega
  have hregsWf_set : ∀ (vm : VmState) (r : Reg) (v : UInt64), RegsWf vm → RegsWf (vm.setReg r v) := by
    intro vm r v h; simpa [RegsWf, VmState.setReg, array_set_bang_size] using h
  unfold tryMatchRot64 at hm
  dsimp only at hm
  split at hm
  · -- 5-slot out-of-place `rot64`
    rename_i h5; injection hm with hm; subst hm
    split at h5
    · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      obtain ⟨hslots, hsz⟩ := hbd
      cases h0 : prog.ops[st.vm.pc]! with
      | none => simp [h0] at h5
      | some o0 =>
      cases h1 : prog.ops[st.vm.pc + 1]! with
      | none => simp [h0, h1] at h5
      | some o1 =>
      cases h2 : prog.ops[st.vm.pc + 2]! with
      | none => simp [h0, h1, h2] at h5
      | some o2 =>
      cases h3 : prog.ops[st.vm.pc + 3]! with
      | none => simp [h0, h1, h2, h3] at h5
      | some o3 =>
      cases h4 : prog.ops[st.vm.pc + 4]! with
      | none => simp [h0, h1, h2, h3, h4] at h5
      | some o4 =>
      simp only [h0, h1, h2, h3, h4] at h5
      obtain ⟨tmp, src, rfl⟩ : ∃ tmp src, o0 = .sbpf (.alu64Reg .mov tmp src) := by
        cases o0 with
        | sbpf i => cases i with | alu64Reg op a b => (cases op <;> first | exact ⟨a, b, rfl⟩ | simp at h5) | _ => simp at h5
        | _ => simp at h5
      obtain ⟨sh1, tmp1, imm1, rfl⟩ : ∃ sh1 tmp1 imm1, o1 = .sbpf (.alu64Imm sh1 tmp1 imm1) := by
        cases o1 with
        | sbpf i => cases i with | alu64Imm s a im => exact ⟨s, a, im, rfl⟩ | _ => simp at h5
        | _ => simp at h5
      obtain ⟨dst, src2, rfl⟩ : ∃ dst src2, o2 = .sbpf (.alu64Reg .mov dst src2) := by
        cases o2 with
        | sbpf i => cases i with | alu64Reg op a b => (cases op <;> first | exact ⟨a, b, rfl⟩ | simp at h5) | _ => simp at h5
        | _ => simp at h5
      obtain ⟨sh2, dst2, imm2, rfl⟩ : ∃ sh2 dst2 imm2, o3 = .sbpf (.alu64Imm sh2 dst2 imm2) := by
        cases o3 with
        | sbpf i => cases i with | alu64Imm s a im => exact ⟨s, a, im, rfl⟩ | _ => simp at h5
        | _ => simp at h5
      obtain ⟨comb, dst3, tmp3, rfl⟩ : ∃ comb dst3 tmp3, o4 = .sbpf (.alu64Reg comb dst3 tmp3) := by
        cases o4 with
        | sbpf i => cases i with | alu64Reg c a b => exact ⟨c, a, b, rfl⟩ | _ => simp at h5
        | _ => simp at h5
      simp only at h5
      split at h5
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, aluOp_beq_iff] at hc
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht11, hd11⟩, ht1⟩, hs2⟩, hd2⟩, hd3⟩, ht3⟩, hts⟩, htd⟩, hcomb⟩, hdead⟩ := hc
        subst tmp1; subst src2; subst dst2; subst dst3; subst tmp3
        cases hs1 : matchShiftImm imm1 64 with
        | none => simp [hs1] at h5
        | some k1 =>
        cases hs2 : matchShiftImm imm2 64 with
        | none => simp [hs1, hs2] at h5
        | some k2 =>
        simp only [hs1, hs2] at h5
        obtain ⟨hk1_1, hk1_2, himm1⟩ := matchShiftImm_spec (by omega) hs1
        obtain ⟨hk2_1, hk2_2, himm2⟩ := matchShiftImm_spec (by omega) hs2
        subst himm1; subst himm2
        let x := st.vm.getReg src
        have hrun5 : ∀ (k : Nat) (v1 v2 : UInt64),
            sup = .rot64 dst src k 5 →
            evalAlu64 prog.version sh1 true x (sext32To64 (Int32.ofNat k1)) = some v1 →
            evalAlu64 prog.version sh2 true x (sext32To64 (Int32.ofNat k2)) = some v2 →
            evalAlu64 prog.version comb false v2 v1 = some (evalRotl64 x k) →
            OutcomeObsEq (runSuperState (superInsnPass prog) sys (n + 1) st) (runIrState prog sys (n + 1) st) := by
          intro k v1 v2 hsupEq hev1 hev2 hevC
          subst hsupEq
          let s1 := stepRegState st tmp x (st.vm.pc + 1)
          let s2 := stepRegState s1 tmp v1 (st.vm.pc + 2)
          let s3 := stepRegState s2 dst x (st.vm.pc + 3)
          let s4 := stepRegState s3 dst v2 (st.vm.pc + 4)
          let s5 := stepRegState s4 dst (evalRotl64 x k) (st.vm.pc + 5)
          let ch : Nat → IrState | 0 => st | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | _ => s5
          have htmp_lt : tmp.toNat < st.vm.regs.size := hreg_lt tmp ht11
          have hdst_lt : dst.toNat < st.vm.regs.size := hreg_lt dst hd11
          have hs1_t : s1.vm.getReg tmp = x := vmState_getReg_setReg_self _ tmp x htmp_lt
          have hs2_s : s2.vm.getReg src = x := by
            simp only [s2, s1, stepRegState, IrState.setReg, VmState.getReg, VmState.setReg]
            rw [getElem_bang_set_bang_ne _ tmp.toNat src.toNat v1 (fun h => hts (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm))),
                getElem_bang_set_bang_ne _ tmp.toNat src.toNat x (fun h => hts (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm)))]
            rfl
          have hs3_d : s3.vm.getReg dst = x := by
            simp only [s3, s2, s1, stepRegState, IrState.setReg]
            exact vmState_getReg_setReg_self _ dst x (by simp [VmState.setReg, array_set_bang_size, hdst_lt])
          have hs4_d : s4.vm.getReg dst = v2 := by
            simp only [s4, s3, s2, s1, stepRegState, IrState.setReg]
            exact vmState_getReg_setReg_self _ dst v2 (by simp [VmState.setReg, array_set_bang_size, hdst_lt])
          have hs4_t : s4.vm.getReg tmp = v1 := by
            simp only [s4, s3, s2, s1, stepRegState, IrState.setReg, VmState.getReg, VmState.setReg]
            have hneN : tmp.toNat ≠ dst.toNat := fun h => htd (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
            rw [getElem_bang_set_bang_ne _ dst.toNat tmp.toNat v2 hneN,
                getElem_bang_set_bang_ne _ dst.toNat tmp.toNat x hneN,
                getElem_bang_set_bang_self _ tmp.toNat v1 (by simp [array_set_bang_size, htmp_lt])]
          apply pureChain_sim prog (superInsnPass prog) sys 5 n (by omega) (by omega) dst (evalRotl64 x k) st hcu
            (stepSuper_at_some (superInsnPass prog) sys st _ hcu (by simp [superInsnPass]; omega) hsup) ch rfl
          · intro j hj hncu
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
            · exact stepIr_alu64Reg_total prog sys st .mov tmp src x hncu (by omega) h0 rfl
            · exact stepIr_alu64Imm_total prog sys s1 sh1 tmp (Int32.ofNat k1) v1 hncu (by simp only [s1, stepRegState_pc]; omega) h1 (by rw [hs1_t]; exact hev1)
            · exact stepIr_alu64Reg_total prog sys s2 .mov dst src x hncu (by simp only [s2, stepRegState_pc]; omega) h2 (by simp [evalAlu64, hs2_s])
            · exact stepIr_alu64Imm_total prog sys s3 sh2 dst (Int32.ofNat k2) v2 hncu (by simp only [s3, stepRegState_pc]; omega) h3 (by rw [hs3_d]; exact hev2)
            · exact stepIr_alu64Reg_total prog sys s4 comb dst tmp (evalRotl64 x k) hncu (by simp only [s4, stepRegState_pc]; omega) h4 (by rw [hs4_d, hs4_t]; exact hevC)
          · intro j hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by simp [ch], by simp [ch, int64_sub_ofInt_zero], rfl, rfl⟩
            · exact ⟨stepRegState_pc .., stepRegState_cu .., stepRegState_frames .., stepRegState_mem ..⟩
            · exact ⟨stepRegState_pc .., by simp only [ch, s2, s1, stepRegState_cu, int64_sub2],
                by simp only [ch, s2, s1, stepRegState_frames], by simp only [ch, s2, s1, stepRegState_mem]⟩
            · exact ⟨stepRegState_pc .., by simp only [ch, s3, s2, s1, stepRegState_cu, int64_sub3],
                by simp only [ch, s3, s2, s1, stepRegState_frames], by simp only [ch, s3, s2, s1, stepRegState_mem]⟩
            · exact ⟨stepRegState_pc .., by simp only [ch, s4, s3, s2, s1, stepRegState_cu, int64_sub4],
                by simp only [ch, s4, s3, s2, s1, stepRegState_frames], by simp only [ch, s4, s3, s2, s1, stepRegState_mem]⟩
            · exact ⟨stepRegState_pc .., by simp only [ch, s5, s4, s3, s2, s1, stepRegState_cu, int64_sub5],
                by simp only [ch, s5, s4, s3, s2, s1, stepRegState_frames], by simp only [ch, s5, s4, s3, s2, s1, stepRegState_mem]⟩
          · intro _ _
            let stSup' := ({ st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt 5 } }).setReg dst (evalRotl64 x k) (st.vm.pc + 5)
            have hvSup' : IrStateValid stSup' :=
              irState_setReg_valid (irStateValid_with_cu_pc hv _ _) dst _ _
            have hwfSup' : RegsWf stSup'.vm := hregsWf_set _ dst _ hwf
            have hvOrig' : IrStateValid s5 :=
              stepRegState_valid (stepRegState_valid (stepRegState_valid (stepRegState_valid (stepRegState_valid hv _ _ _) _ _ _) _ _ _) _ _ _) _ _ _
            have hs5_eq : s5.vm = stSup'.vm.setReg tmp v1 := by
              have hcu5 : s5.vm.cu = st.vm.cu - Int64.ofInt 5 := by
                simp only [s5, s4, s3, s2, s1, stepRegState_cu, int64_sub5]; rfl
              have hfr5 : s5.vm.frames = st.vm.frames := by simp only [s5, s4, s3, s2, s1, stepRegState_frames]
              have hmem5 : s5.vm.mem = st.vm.mem := by simp only [s5, s4, s3, s2, s1, stepRegState_mem]
              have hpc5 : s5.vm.pc = st.vm.pc + 5 := stepRegState_pc ..
              have hset : (((((st.vm.setReg tmp x).setReg tmp v1).setReg dst x).setReg dst v2).setReg dst (evalRotl64 x k)) =
                  (st.vm.setReg dst (evalRotl64 x k)).setReg tmp v1 := by
                rw [vmState_setReg_overwrite, vmState_setReg_overwrite, vmState_setReg_overwrite,
                    vmState_setReg_comm _ tmp dst v1 (evalRotl64 x k) htd]
              have hregs : s5.vm.regs = (stSup'.vm.setReg tmp v1).regs := by
                have hr := congrArg VmState.regs hset
                simpa only [s5, s4, s3, s2, s1, stSup', stepRegState, IrState.setReg, VmState.setReg] using hr
              cases h5vm : s5.vm
              simp only [h5vm] at hcu5 hfr5 hmem5 hpc5 hregs
              simp only [stSup', IrState.setReg, VmState.setReg] at hregs ⊢
              rw [hregs, hpc5, hcu5, hfr5, hmem5]
            apply cont_finish_dead_temp prog (superInsnPass prog) sys (n - 4) stSup' s5 hvSup' hvOrig'
              (hih (n - 4) stSup' (by omega) hvSup' hwfSup')
            rw [hs5_eq]
            exact eqExcept_dead_temp_at (liveRegsBefore prog) (st.vm.pc + 5) stSup'.vm tmp v1 hdead
        by_cases hlr : (sh1 == .lsh && sh2 == .rsh && k1 + k2 == 64) = true
        · simp only [hlr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h5
          simp only [Bool.and_eq_true, beq_iff_eq, aluOp_beq_iff] at hlr
          obtain ⟨⟨rfl, rfl⟩, hsum⟩ := hlr
          have hk2eq : k2 = 64 - k1 := by omega
          subst hk2eq
          apply hrun5 k1 (x <<< UInt64.ofNat k1) (x >>> UInt64.ofNat (64 - k1)) h5.1.symm
          · simp [evalAlu64, sext32To64_ofNat_and_63 k1 hk1_2]
          · simp [evalAlu64, sext32To64_ofNat_and_63 (64 - k1) (by omega)]
          · rcases hcomb with rfl | rfl
            · simp [evalAlu64, rotl64_or_comm x k1 hk1_1 hk1_2]
            · simp [evalAlu64, rotl64_xor_comm x k1 hk1_1 hk1_2]
        · simp only [hlr, Bool.false_eq_true, ↓reduceIte] at h5
          by_cases hrl : (sh1 == .rsh && sh2 == .lsh && k1 + k2 == 64) = true
          · simp only [hrl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h5
            simp only [Bool.and_eq_true, beq_iff_eq, aluOp_beq_iff] at hrl
            obtain ⟨⟨rfl, rfl⟩, hsum⟩ := hrl
            have hk1eq : k1 = 64 - k2 := by omega
            subst hk1eq
            apply hrun5 k2 (x >>> UInt64.ofNat (64 - k2)) (x <<< UInt64.ofNat k2) h5.1.symm
            · simp [evalAlu64, sext32To64_ofNat_and_63 (64 - k2) (by omega)]
            · simp [evalAlu64, sext32To64_ofNat_and_63 k2 hk2_2]
            · rcases hcomb with rfl | rfl
              · simp [evalAlu64, evalRotl64, Nat.mod_eq_of_lt hk2_2, Nat.mod_eq_of_lt (show 64 - k2 < 64 by omega)]
              · simp [evalAlu64, rotl64_xor_eq_or x k2 hk2_1 hk2_2]
          · simp [hrl] at h5
      · cases h5
    · cases h5
  · -- 4-slot in-place `rot64`
    split at hm
    · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      obtain ⟨hslots, hsz⟩ := hbd
      cases h0 : prog.ops[st.vm.pc]! with
      | none => simp [h0] at hm
      | some o0 =>
      cases h1 : prog.ops[st.vm.pc + 1]! with
      | none => simp [h0, h1] at hm
      | some o1 =>
      cases h2 : prog.ops[st.vm.pc + 2]! with
      | none => simp [h0, h1, h2] at hm
      | some o2 =>
      cases h3 : prog.ops[st.vm.pc + 3]! with
      | none => simp [h0, h1, h2, h3] at hm
      | some o3 =>
      simp only [h0, h1, h2, h3] at hm
      obtain ⟨tmp, dst, rfl⟩ : ∃ tmp dst, o0 = .sbpf (.alu64Reg .mov tmp dst) := by
        cases o0 with
        | sbpf i => cases i with | alu64Reg op a b => (cases op <;> first | exact ⟨a, b, rfl⟩ | simp at hm) | _ => simp at hm
        | _ => simp at hm
      obtain ⟨sh1, tmp1, imm1, rfl⟩ : ∃ sh1 tmp1 imm1, o1 = .sbpf (.alu64Imm sh1 tmp1 imm1) := by
        cases o1 with
        | sbpf i => cases i with | alu64Imm s a im => exact ⟨s, a, im, rfl⟩ | _ => simp at hm
        | _ => simp at hm
      obtain ⟨sh2, dst2, imm2, rfl⟩ : ∃ sh2 dst2 imm2, o2 = .sbpf (.alu64Imm sh2 dst2 imm2) := by
        cases o2 with
        | sbpf i => cases i with | alu64Imm s a im => exact ⟨s, a, im, rfl⟩ | _ => simp at hm
        | _ => simp at hm
      obtain ⟨comb, dst3, tmp3, rfl⟩ : ∃ comb dst3 tmp3, o3 = .sbpf (.alu64Reg comb dst3 tmp3) := by
        cases o3 with
        | sbpf i => cases i with | alu64Reg c a b => exact ⟨c, a, b, rfl⟩ | _ => simp at hm
        | _ => simp at hm
      simp only at hm
      split at hm
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, aluOp_beq_iff] at hc
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht11, hd11⟩, ht1⟩, hd2⟩, hd3⟩, ht3⟩, htd⟩, hcomb⟩, hdead⟩ := hc
        subst tmp1; subst dst2; subst dst3; subst tmp3
        cases hs1 : matchShiftImm imm1 64 with
        | none => simp [hs1] at hm
        | some k1 =>
        cases hs2 : matchShiftImm imm2 64 with
        | none => simp [hs1, hs2] at hm
        | some k2 =>
        simp only [hs1, hs2] at hm
        obtain ⟨hk1_1, hk1_2, himm1⟩ := matchShiftImm_spec (by omega) hs1
        obtain ⟨hk2_1, hk2_2, himm2⟩ := matchShiftImm_spec (by omega) hs2
        subst himm1; subst himm2
        let x := st.vm.getReg dst
        have hrun4 : ∀ (k : Nat) (v1 v2 : UInt64),
            sup = .rot64 dst dst k 4 →
            evalAlu64 prog.version sh1 true x (sext32To64 (Int32.ofNat k1)) = some v1 →
            evalAlu64 prog.version sh2 true x (sext32To64 (Int32.ofNat k2)) = some v2 →
            evalAlu64 prog.version comb false v2 v1 = some (evalRotl64 x k) →
            OutcomeObsEq (runSuperState (superInsnPass prog) sys (n + 1) st) (runIrState prog sys (n + 1) st) := by
          intro k v1 v2 hsupEq hev1 hev2 hevC
          subst hsupEq
          let s1 := ({ st with vm := { st.vm with cu := st.vm.cu - 1 } }).setReg tmp x (st.vm.pc + 1)
          let s2 := ({ s1 with vm := { s1.vm with cu := s1.vm.cu - 1 } }).setReg tmp v1 (st.vm.pc + 2)
          let s3 := ({ s2 with vm := { s2.vm with cu := s2.vm.cu - 1 } }).setReg dst v2 (st.vm.pc + 3)
          let s4 := ({ s3 with vm := { s3.vm with cu := s3.vm.cu - 1 } }).setReg dst (evalRotl64 x k) (st.vm.pc + 4)
          let ch : Nat → IrState | 0 => st | 1 => s1 | 2 => s2 | 3 => s3 | _ => s4
          have htmp_lt : tmp.toNat < st.vm.regs.size := hreg_lt tmp ht11
          have hdst_lt : dst.toNat < st.vm.regs.size := hreg_lt dst hd11
          have hneN : tmp.toNat ≠ dst.toNat := fun h => htd (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
          have hs1_t : s1.vm.getReg tmp = x := vmState_getReg_setReg_self _ tmp x htmp_lt
          have hs2_d : s2.vm.getReg dst = x := by
            simp only [s2, s1, IrState.setReg, VmState.getReg, VmState.setReg]
            rw [getElem_bang_set_bang_ne _ tmp.toNat dst.toNat v1 (Ne.symm hneN),
                getElem_bang_set_bang_ne _ tmp.toNat dst.toNat x (Ne.symm hneN)]
            rfl
          have hs3_d : s3.vm.getReg dst = v2 := by
            simp only [s3, s2, s1, IrState.setReg]
            exact vmState_getReg_setReg_self _ dst v2 (by simp [VmState.setReg, array_set_bang_size, hdst_lt])
          have hs3_t : s3.vm.getReg tmp = v1 := by
            simp only [s3, s2, s1, IrState.setReg, VmState.getReg, VmState.setReg]
            rw [getElem_bang_set_bang_ne _ dst.toNat tmp.toNat v2 hneN,
                getElem_bang_set_bang_self _ tmp.toNat v1 (by simp [array_set_bang_size, htmp_lt])]
          apply pureChain_sim prog (superInsnPass prog) sys 4 n (by omega) (by omega) dst (evalRotl64 x k) st hcu
            (stepSuper_at_some (superInsnPass prog) sys st _ hcu (by simp [superInsnPass]; omega) hsup) ch rfl
          · intro j hj hncu
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
            · exact stepIr_alu64Reg_total prog sys st .mov tmp dst x hncu (by omega) h0 rfl
            · exact stepIr_alu64Imm_total prog sys s1 sh1 tmp (Int32.ofNat k1) v1 hncu (by simp only [s1, IrState.setReg]; omega) h1 (by rw [hs1_t]; exact hev1)
            · exact stepIr_alu64Imm_total prog sys s2 sh2 dst (Int32.ofNat k2) v2 hncu (by simp only [s2, IrState.setReg]; omega) h2 (by rw [hs2_d]; exact hev2)
            · exact stepIr_alu64Reg_total prog sys s3 comb dst tmp (evalRotl64 x k) hncu (by simp only [s3, IrState.setReg]; omega) h3 (by rw [hs3_d, hs3_t]; exact hevC)
          · intro j hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by simp [ch], by simp [ch, int64_sub_ofInt_zero], rfl, rfl⟩
            · exact ⟨rfl, rfl, rfl, rfl⟩
            · exact ⟨rfl, int64_sub2 st.vm.cu, rfl, rfl⟩
            · exact ⟨rfl, int64_sub3 st.vm.cu, rfl, rfl⟩
            · exact ⟨rfl, int64_sub4 st.vm.cu, rfl, rfl⟩
          · intro _ _
            let stSup' := ({ st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt 4 } }).setReg dst (evalRotl64 x k) (st.vm.pc + 4)
            have hvSup' : IrStateValid stSup' :=
              irState_setReg_valid (irStateValid_with_cu_pc hv _ _) dst _ _
            have hwfSup' : RegsWf stSup'.vm := hregsWf_set _ dst _ hwf
            have hvOrig' : IrStateValid s4 := by
              have h1v : IrStateValid s1 := irState_setReg_valid (irStateValid_with_cu_pc hv (st.vm.cu - 1) st.vm.pc) tmp x (st.vm.pc + 1)
              have h2v : IrStateValid s2 := irState_setReg_valid (irStateValid_with_cu_pc h1v (s1.vm.cu - 1) s1.vm.pc) tmp v1 (st.vm.pc + 2)
              have h3v : IrStateValid s3 := irState_setReg_valid (irStateValid_with_cu_pc h2v (s2.vm.cu - 1) s2.vm.pc) dst v2 (st.vm.pc + 3)
              exact irState_setReg_valid (irStateValid_with_cu_pc h3v (s3.vm.cu - 1) s3.vm.pc) dst (evalRotl64 x k) (st.vm.pc + 4)
            have hs4_eq : s4.vm = stSup'.vm.setReg tmp v1 := by
              have hcu4 : (((st.vm.cu - 1) - 1) - 1) - 1 = st.vm.cu - Int64.ofInt 4 := int64_sub4 st.vm.cu
              simp only [s4, s3, s2, s1, stSup', IrState.setReg, VmState.setReg, hcu4]
              have hset : ((((st.vm.setReg tmp x).setReg tmp v1).setReg dst v2).setReg dst (evalRotl64 x k)) =
                  (st.vm.setReg dst (evalRotl64 x k)).setReg tmp v1 := by
                rw [vmState_setReg_overwrite, vmState_setReg_overwrite,
                    vmState_setReg_comm _ tmp dst v1 (evalRotl64 x k) htd]
              have hregs := congrArg VmState.regs hset
              simp only [VmState.setReg] at hregs
              simp only [hregs]
            apply cont_finish_dead_temp prog (superInsnPass prog) sys (n - 3) stSup' s4 hvSup' hvOrig'
              (hih (n - 3) stSup' (by omega) hvSup' hwfSup')
            rw [hs4_eq]
            exact eqExcept_dead_temp_at (liveRegsBefore prog) (st.vm.pc + 4) stSup'.vm tmp v1 hdead
        by_cases hlr : (sh1 == .lsh && sh2 == .rsh && k1 + k2 == 64) = true
        · simp only [hlr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
          simp only [Bool.and_eq_true, beq_iff_eq, aluOp_beq_iff] at hlr
          obtain ⟨⟨rfl, rfl⟩, hsum⟩ := hlr
          have hk2eq : k2 = 64 - k1 := by omega
          subst hk2eq
          apply hrun4 k1 (x <<< UInt64.ofNat k1) (x >>> UInt64.ofNat (64 - k1)) hm.1.symm
          · simp [evalAlu64, sext32To64_ofNat_and_63 k1 hk1_2]
          · simp [evalAlu64, sext32To64_ofNat_and_63 (64 - k1) (by omega)]
          · rcases hcomb with rfl | rfl
            · simp [evalAlu64, rotl64_or_comm x k1 hk1_1 hk1_2]
            · simp [evalAlu64, rotl64_xor_comm x k1 hk1_1 hk1_2]
        · simp only [hlr, Bool.false_eq_true, ↓reduceIte] at hm
          by_cases hrl : (sh1 == .rsh && sh2 == .lsh && k1 + k2 == 64) = true
          · simp only [hrl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
            simp only [Bool.and_eq_true, beq_iff_eq, aluOp_beq_iff] at hrl
            obtain ⟨⟨rfl, rfl⟩, hsum⟩ := hrl
            have hk1eq : k1 = 64 - k2 := by omega
            subst hk1eq
            apply hrun4 k2 (x >>> UInt64.ofNat (64 - k2)) (x <<< UInt64.ofNat k2) hm.1.symm
            · simp [evalAlu64, sext32To64_ofNat_and_63 (64 - k2) (by omega)]
            · simp [evalAlu64, sext32To64_ofNat_and_63 k2 hk2_2]
            · rcases hcomb with rfl | rfl
              · simp [evalAlu64, evalRotl64, Nat.mod_eq_of_lt hk2_2, Nat.mod_eq_of_lt (show 64 - k2 < 64 by omega)]
              · simp [evalAlu64, rotl64_xor_eq_or x k2 hk2_1 hk2_2]
          · simp [hrl] at hm
      · cases hm
    · cases hm

/-- **Idiom 1b Universal Simulation (`tryMatchRot32_sim`):** -/
private theorem tryMatchRot32_sim (prog : IrProg) (sys : SyscallHandler)
    (n : Nat) (st : IrState) (sup : SuperOp) (skip : Nat)
    (hv : IrStateValid st) (hwf : RegsWf st.vm) (hcu : ¬ (st.vm.cu ≤ 0))
    (hm : tryMatchRot32 prog (liveRegsBefore prog) st.vm.pc = some (sup, skip))
    (hsup : (superInsnPass prog).ops[st.vm.pc]! = some sup)
    (hih : ∀ (m : Nat) (st' : IrState), m ≤ n → IrStateValid st' → RegsWf st'.vm →
      OutcomeObsEq (runSuperState (superInsnPass prog) sys m st') (runIrState prog sys m st')) :
    OutcomeObsEq (runSuperState (superInsnPass prog) sys (n + 1) st) (runIrState prog sys (n + 1) st) := by
  have hreg_lt : ∀ r : Reg, r < 11 → r.toNat < st.vm.regs.size := by
    intro r hr; have : r.toNat < 11 := hr; unfold RegsWf at hwf; omega
  have hregsWf_set : ∀ (vm : VmState) (r : Reg) (v : UInt64), RegsWf vm → RegsWf (vm.setReg r v) := by
    intro vm r v h; simpa [RegsWf, VmState.setReg, array_set_bang_size] using h
  have hu32_rt : ∀ u : UInt32, u.toUInt64.toUInt32 = u := fun u => by
    apply UInt32.eq_of_toBitVec_eq; simp
  unfold tryMatchRot32 at hm
  dsimp only at hm
  split at hm
  · -- 5-slot out-of-place `rot32`
    rename_i h5; injection hm with hm; subst hm
    split at h5
    · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      obtain ⟨hslots, hsz⟩ := hbd
      cases h0 : prog.ops[st.vm.pc]! with
      | none => simp [h0] at h5
      | some o0 =>
      cases h1 : prog.ops[st.vm.pc + 1]! with
      | none => simp [h0, h1] at h5
      | some o1 =>
      cases h2 : prog.ops[st.vm.pc + 2]! with
      | none => simp [h0, h1, h2] at h5
      | some o2 =>
      cases h3 : prog.ops[st.vm.pc + 3]! with
      | none => simp [h0, h1, h2, h3] at h5
      | some o3 =>
      cases h4 : prog.ops[st.vm.pc + 4]! with
      | none => simp [h0, h1, h2, h3, h4] at h5
      | some o4 =>
      simp only [h0, h1, h2, h3, h4] at h5
      obtain ⟨tmp, src, rfl⟩ : ∃ tmp src, o0 = .sbpf (.alu64Reg .mov tmp src) := by
        cases o0 with
        | sbpf i => cases i with | alu64Reg op a b => (cases op <;> first | exact ⟨a, b, rfl⟩ | simp at h5) | _ => simp at h5
        | _ => simp at h5
      obtain ⟨sh1, tmp1, imm1, rfl⟩ : ∃ sh1 tmp1 imm1, o1 = .sbpf (.alu32Imm sh1 tmp1 imm1) := by
        cases o1 with
        | sbpf i => cases i with | alu32Imm s a im => exact ⟨s, a, im, rfl⟩ | _ => simp at h5
        | _ => simp at h5
      obtain ⟨dst, src2, rfl⟩ : ∃ dst src2, o2 = .sbpf (.alu64Reg .mov dst src2) := by
        cases o2 with
        | sbpf i => cases i with | alu64Reg op a b => (cases op <;> first | exact ⟨a, b, rfl⟩ | simp at h5) | _ => simp at h5
        | _ => simp at h5
      obtain ⟨sh2, dst2, imm2, rfl⟩ : ∃ sh2 dst2 imm2, o3 = .sbpf (.alu32Imm sh2 dst2 imm2) := by
        cases o3 with
        | sbpf i => cases i with | alu32Imm s a im => exact ⟨s, a, im, rfl⟩ | _ => simp at h5
        | _ => simp at h5
      obtain ⟨comb, dst3, tmp3, rfl⟩ : ∃ comb dst3 tmp3, o4 = .sbpf (.alu32Reg comb dst3 tmp3) := by
        cases o4 with
        | sbpf i => cases i with | alu32Reg c a b => exact ⟨c, a, b, rfl⟩ | _ => simp at h5
        | _ => simp at h5
      simp only at h5
      split at h5
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, aluOp_beq_iff] at hc
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht11, hd11⟩, ht1⟩, hs2⟩, hd2⟩, hd3⟩, ht3⟩, hts⟩, htd⟩, hcomb⟩, hdead⟩ := hc
        subst tmp1; subst src2; subst dst2; subst dst3; subst tmp3
        cases hs1 : matchShiftImm imm1 32 with
        | none => simp [hs1] at h5
        | some k1 =>
        cases hs2 : matchShiftImm imm2 32 with
        | none => simp [hs1, hs2] at h5
        | some k2 =>
        simp only [hs1, hs2] at h5
        obtain ⟨hk1_1, hk1_2, himm1⟩ := matchShiftImm_spec (by omega) hs1
        obtain ⟨hk2_1, hk2_2, himm2⟩ := matchShiftImm_spec (by omega) hs2
        subst himm1; subst himm2
        let x := st.vm.getReg src
        have hrun5 : ∀ (k : Nat) (v1 v2 : UInt64),
            sup = .rot32 dst src k 5 →
            evalAlu32 prog.version sh1 true x (sext32To64 (Int32.ofNat k1)) = some v1 →
            evalAlu32 prog.version sh2 true x (sext32To64 (Int32.ofNat k2)) = some v2 →
            evalAlu32 prog.version comb false v2 v1 = some (evalRotl32 x k) →
            OutcomeObsEq (runSuperState (superInsnPass prog) sys (n + 1) st) (runIrState prog sys (n + 1) st) := by
          intro k v1 v2 hsupEq hev1 hev2 hevC
          subst hsupEq
          let s1 := stepRegState st tmp x (st.vm.pc + 1)
          let s2 := stepRegState s1 tmp v1 (st.vm.pc + 2)
          let s3 := stepRegState s2 dst x (st.vm.pc + 3)
          let s4 := stepRegState s3 dst v2 (st.vm.pc + 4)
          let s5 := stepRegState s4 dst (evalRotl32 x k) (st.vm.pc + 5)
          let ch : Nat → IrState | 0 => st | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | _ => s5
          have htmp_lt : tmp.toNat < st.vm.regs.size := hreg_lt tmp ht11
          have hdst_lt : dst.toNat < st.vm.regs.size := hreg_lt dst hd11
          have hs1_t : s1.vm.getReg tmp = x := vmState_getReg_setReg_self _ tmp x htmp_lt
          have hs2_s : s2.vm.getReg src = x := by
            simp only [s2, s1, stepRegState, IrState.setReg, VmState.getReg, VmState.setReg]
            rw [getElem_bang_set_bang_ne _ tmp.toNat src.toNat v1 (fun h => hts (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm))),
                getElem_bang_set_bang_ne _ tmp.toNat src.toNat x (fun h => hts (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm)))]
            rfl
          have hs3_d : s3.vm.getReg dst = x := by
            simp only [s3, s2, s1, stepRegState, IrState.setReg]
            exact vmState_getReg_setReg_self _ dst x (by simp [VmState.setReg, array_set_bang_size, hdst_lt])
          have hs4_d : s4.vm.getReg dst = v2 := by
            simp only [s4, s3, s2, s1, stepRegState, IrState.setReg]
            exact vmState_getReg_setReg_self _ dst v2 (by simp [VmState.setReg, array_set_bang_size, hdst_lt])
          have hs4_t : s4.vm.getReg tmp = v1 := by
            simp only [s4, s3, s2, s1, stepRegState, IrState.setReg, VmState.getReg, VmState.setReg]
            have hneN : tmp.toNat ≠ dst.toNat := fun h => htd (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
            rw [getElem_bang_set_bang_ne _ dst.toNat tmp.toNat v2 hneN,
                getElem_bang_set_bang_ne _ dst.toNat tmp.toNat x hneN,
                getElem_bang_set_bang_self _ tmp.toNat v1 (by simp [array_set_bang_size, htmp_lt])]
          apply pureChain_sim prog (superInsnPass prog) sys 5 n (by omega) (by omega) dst (evalRotl32 x k) st hcu
            (stepSuper_at_some (superInsnPass prog) sys st _ hcu (by simp [superInsnPass]; omega) hsup) ch rfl
          · intro j hj hncu
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
            · exact stepIr_alu64Reg_total prog sys st .mov tmp src x hncu (by omega) h0 rfl
            · exact stepIr_alu32Imm_total prog sys s1 sh1 tmp (Int32.ofNat k1) v1 hncu (by simp only [s1, stepRegState_pc]; omega) h1 (by rw [hs1_t]; exact hev1)
            · exact stepIr_alu64Reg_total prog sys s2 .mov dst src x hncu (by simp only [s2, stepRegState_pc]; omega) h2 (by simp [evalAlu64, hs2_s])
            · exact stepIr_alu32Imm_total prog sys s3 sh2 dst (Int32.ofNat k2) v2 hncu (by simp only [s3, stepRegState_pc]; omega) h3 (by rw [hs3_d]; exact hev2)
            · exact stepIr_alu32Reg_total prog sys s4 comb dst tmp (evalRotl32 x k) hncu (by simp only [s4, stepRegState_pc]; omega) h4 (by rw [hs4_d, hs4_t]; exact hevC)
          · intro j hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by simp [ch], by simp [ch, int64_sub_ofInt_zero], rfl, rfl⟩
            · exact ⟨stepRegState_pc .., stepRegState_cu .., stepRegState_frames .., stepRegState_mem ..⟩
            · exact ⟨stepRegState_pc .., by simp only [ch, s2, s1, stepRegState_cu, int64_sub2],
                by simp only [ch, s2, s1, stepRegState_frames], by simp only [ch, s2, s1, stepRegState_mem]⟩
            · exact ⟨stepRegState_pc .., by simp only [ch, s3, s2, s1, stepRegState_cu, int64_sub3],
                by simp only [ch, s3, s2, s1, stepRegState_frames], by simp only [ch, s3, s2, s1, stepRegState_mem]⟩
            · exact ⟨stepRegState_pc .., by simp only [ch, s4, s3, s2, s1, stepRegState_cu, int64_sub4],
                by simp only [ch, s4, s3, s2, s1, stepRegState_frames], by simp only [ch, s4, s3, s2, s1, stepRegState_mem]⟩
            · exact ⟨stepRegState_pc .., by simp only [ch, s5, s4, s3, s2, s1, stepRegState_cu, int64_sub5],
                by simp only [ch, s5, s4, s3, s2, s1, stepRegState_frames], by simp only [ch, s5, s4, s3, s2, s1, stepRegState_mem]⟩
          · intro _ _
            let stSup' := ({ st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt 5 } }).setReg dst (evalRotl32 x k) (st.vm.pc + 5)
            have hvSup' : IrStateValid stSup' :=
              irState_setReg_valid (irStateValid_with_cu_pc hv _ _) dst _ _
            have hwfSup' : RegsWf stSup'.vm := hregsWf_set _ dst _ hwf
            have hvOrig' : IrStateValid s5 :=
              stepRegState_valid (stepRegState_valid (stepRegState_valid (stepRegState_valid (stepRegState_valid hv _ _ _) _ _ _) _ _ _) _ _ _) _ _ _
            have hs5_eq : s5.vm = stSup'.vm.setReg tmp v1 := by
              have hcu5 : s5.vm.cu = st.vm.cu - Int64.ofInt 5 := by
                simp only [s5, s4, s3, s2, s1, stepRegState_cu, int64_sub5]; rfl
              have hfr5 : s5.vm.frames = st.vm.frames := by simp only [s5, s4, s3, s2, s1, stepRegState_frames]
              have hmem5 : s5.vm.mem = st.vm.mem := by simp only [s5, s4, s3, s2, s1, stepRegState_mem]
              have hpc5 : s5.vm.pc = st.vm.pc + 5 := stepRegState_pc ..
              have hset : (((((st.vm.setReg tmp x).setReg tmp v1).setReg dst x).setReg dst v2).setReg dst (evalRotl32 x k)) =
                  (st.vm.setReg dst (evalRotl32 x k)).setReg tmp v1 := by
                rw [vmState_setReg_overwrite, vmState_setReg_overwrite, vmState_setReg_overwrite,
                    vmState_setReg_comm _ tmp dst v1 (evalRotl32 x k) htd]
              have hregs : s5.vm.regs = (stSup'.vm.setReg tmp v1).regs := by
                have hr := congrArg VmState.regs hset
                simpa only [s5, s4, s3, s2, s1, stSup', stepRegState, IrState.setReg, VmState.setReg] using hr
              cases h5vm : s5.vm
              simp only [h5vm] at hcu5 hfr5 hmem5 hpc5 hregs
              simp only [stSup', IrState.setReg, VmState.setReg] at hregs ⊢
              rw [hregs, hpc5, hcu5, hfr5, hmem5]
            apply cont_finish_dead_temp prog (superInsnPass prog) sys (n - 4) stSup' s5 hvSup' hvOrig'
              (hih (n - 4) stSup' (by omega) hvSup' hwfSup')
            rw [hs5_eq]
            exact eqExcept_dead_temp_at (liveRegsBefore prog) (st.vm.pc + 5) stSup'.vm tmp v1 hdead
        by_cases hlr : (sh1 == .lsh && sh2 == .rsh && k1 + k2 == 32) = true
        · simp only [hlr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h5
          simp only [Bool.and_eq_true, beq_iff_eq, aluOp_beq_iff] at hlr
          obtain ⟨⟨rfl, rfl⟩, hsum⟩ := hlr
          have hk2eq : k2 = 32 - k1 := by omega
          subst hk2eq
          apply hrun5 k1 (x.toUInt32 <<< UInt32.ofNat k1).toUInt64 (x.toUInt32 >>> UInt32.ofNat (32 - k1)).toUInt64 h5.1.symm
          · simp only [evalAlu32, sext32To64_ofNat_toUInt32_and_31 k1 hk1_2]
          · simp only [evalAlu32, sext32To64_ofNat_toUInt32_and_31 (32 - k1) (by omega)]
          · rcases hcomb with rfl | rfl
            · simp only [evalAlu32, hu32_rt, rotl32_or_comm x k1 hk1_1 hk1_2]
            · simp only [evalAlu32, hu32_rt, rotl32_xor_comm x k1 hk1_1 hk1_2]
        · simp only [hlr, Bool.false_eq_true, ↓reduceIte] at h5
          by_cases hrl : (sh1 == .rsh && sh2 == .lsh && k1 + k2 == 32) = true
          · simp only [hrl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h5
            simp only [Bool.and_eq_true, beq_iff_eq, aluOp_beq_iff] at hrl
            obtain ⟨⟨rfl, rfl⟩, hsum⟩ := hrl
            have hk1eq : k1 = 32 - k2 := by omega
            subst hk1eq
            apply hrun5 k2 (x.toUInt32 >>> UInt32.ofNat (32 - k2)).toUInt64 (x.toUInt32 <<< UInt32.ofNat k2).toUInt64 h5.1.symm
            · simp only [evalAlu32, sext32To64_ofNat_toUInt32_and_31 (32 - k2) (by omega)]
            · simp only [evalAlu32, sext32To64_ofNat_toUInt32_and_31 k2 hk2_2]
            · rcases hcomb with rfl | rfl
              · simp only [evalAlu32, hu32_rt, evalRotl32, Nat.mod_eq_of_lt hk2_2, Nat.mod_eq_of_lt (show 32 - k2 < 32 by omega)]
              · simp only [evalAlu32, hu32_rt, rotl32_xor_eq_or x k2 hk2_1 hk2_2]
          · simp [hrl] at h5
      · cases h5
    · cases h5
  · -- 4-slot in-place `rot32`
    split at hm
    · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      obtain ⟨hslots, hsz⟩ := hbd
      cases h0 : prog.ops[st.vm.pc]! with
      | none => simp [h0] at hm
      | some o0 =>
      cases h1 : prog.ops[st.vm.pc + 1]! with
      | none => simp [h0, h1] at hm
      | some o1 =>
      cases h2 : prog.ops[st.vm.pc + 2]! with
      | none => simp [h0, h1, h2] at hm
      | some o2 =>
      cases h3 : prog.ops[st.vm.pc + 3]! with
      | none => simp [h0, h1, h2, h3] at hm
      | some o3 =>
      simp only [h0, h1, h2, h3] at hm
      obtain ⟨tmp, dst, rfl⟩ : ∃ tmp dst, o0 = .sbpf (.alu64Reg .mov tmp dst) := by
        cases o0 with
        | sbpf i => cases i with | alu64Reg op a b => (cases op <;> first | exact ⟨a, b, rfl⟩ | simp at hm) | _ => simp at hm
        | _ => simp at hm
      obtain ⟨sh1, tmp1, imm1, rfl⟩ : ∃ sh1 tmp1 imm1, o1 = .sbpf (.alu32Imm sh1 tmp1 imm1) := by
        cases o1 with
        | sbpf i => cases i with | alu32Imm s a im => exact ⟨s, a, im, rfl⟩ | _ => simp at hm
        | _ => simp at hm
      obtain ⟨sh2, dst2, imm2, rfl⟩ : ∃ sh2 dst2 imm2, o2 = .sbpf (.alu32Imm sh2 dst2 imm2) := by
        cases o2 with
        | sbpf i => cases i with | alu32Imm s a im => exact ⟨s, a, im, rfl⟩ | _ => simp at hm
        | _ => simp at hm
      obtain ⟨comb, dst3, tmp3, rfl⟩ : ∃ comb dst3 tmp3, o3 = .sbpf (.alu32Reg comb dst3 tmp3) := by
        cases o3 with
        | sbpf i => cases i with | alu32Reg c a b => exact ⟨c, a, b, rfl⟩ | _ => simp at hm
        | _ => simp at hm
      simp only at hm
      split at hm
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, aluOp_beq_iff] at hc
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht11, hd11⟩, ht1⟩, hd2⟩, hd3⟩, ht3⟩, htd⟩, hcomb⟩, hdead⟩ := hc
        subst tmp1; subst dst2; subst dst3; subst tmp3
        cases hs1 : matchShiftImm imm1 32 with
        | none => simp [hs1] at hm
        | some k1 =>
        cases hs2 : matchShiftImm imm2 32 with
        | none => simp [hs1, hs2] at hm
        | some k2 =>
        simp only [hs1, hs2] at hm
        obtain ⟨hk1_1, hk1_2, himm1⟩ := matchShiftImm_spec (by omega) hs1
        obtain ⟨hk2_1, hk2_2, himm2⟩ := matchShiftImm_spec (by omega) hs2
        subst himm1; subst himm2
        let x := st.vm.getReg dst
        have hrun4 : ∀ (k : Nat) (v1 v2 : UInt64),
            sup = .rot32 dst dst k 4 →
            evalAlu32 prog.version sh1 true x (sext32To64 (Int32.ofNat k1)) = some v1 →
            evalAlu32 prog.version sh2 true x (sext32To64 (Int32.ofNat k2)) = some v2 →
            evalAlu32 prog.version comb false v2 v1 = some (evalRotl32 x k) →
            OutcomeObsEq (runSuperState (superInsnPass prog) sys (n + 1) st) (runIrState prog sys (n + 1) st) := by
          intro k v1 v2 hsupEq hev1 hev2 hevC
          subst hsupEq
          let s1 := ({ st with vm := { st.vm with cu := st.vm.cu - 1 } }).setReg tmp x (st.vm.pc + 1)
          let s2 := ({ s1 with vm := { s1.vm with cu := s1.vm.cu - 1 } }).setReg tmp v1 (st.vm.pc + 2)
          let s3 := ({ s2 with vm := { s2.vm with cu := s2.vm.cu - 1 } }).setReg dst v2 (st.vm.pc + 3)
          let s4 := ({ s3 with vm := { s3.vm with cu := s3.vm.cu - 1 } }).setReg dst (evalRotl32 x k) (st.vm.pc + 4)
          let ch : Nat → IrState | 0 => st | 1 => s1 | 2 => s2 | 3 => s3 | _ => s4
          have htmp_lt : tmp.toNat < st.vm.regs.size := hreg_lt tmp ht11
          have hdst_lt : dst.toNat < st.vm.regs.size := hreg_lt dst hd11
          have hneN : tmp.toNat ≠ dst.toNat := fun h => htd (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
          have hs1_t : s1.vm.getReg tmp = x := vmState_getReg_setReg_self _ tmp x htmp_lt
          have hs2_d : s2.vm.getReg dst = x := by
            simp only [s2, s1, IrState.setReg, VmState.getReg, VmState.setReg]
            rw [getElem_bang_set_bang_ne _ tmp.toNat dst.toNat v1 (Ne.symm hneN),
                getElem_bang_set_bang_ne _ tmp.toNat dst.toNat x (Ne.symm hneN)]
            rfl
          have hs3_d : s3.vm.getReg dst = v2 := by
            simp only [s3, s2, s1, IrState.setReg]
            exact vmState_getReg_setReg_self _ dst v2 (by simp [VmState.setReg, array_set_bang_size, hdst_lt])
          have hs3_t : s3.vm.getReg tmp = v1 := by
            simp only [s3, s2, s1, IrState.setReg, VmState.getReg, VmState.setReg]
            rw [getElem_bang_set_bang_ne _ dst.toNat tmp.toNat v2 hneN,
                getElem_bang_set_bang_self _ tmp.toNat v1 (by simp [array_set_bang_size, htmp_lt])]
          apply pureChain_sim prog (superInsnPass prog) sys 4 n (by omega) (by omega) dst (evalRotl32 x k) st hcu
            (stepSuper_at_some (superInsnPass prog) sys st _ hcu (by simp [superInsnPass]; omega) hsup) ch rfl
          · intro j hj hncu
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
            · exact stepIr_alu64Reg_total prog sys st .mov tmp dst x hncu (by omega) h0 rfl
            · exact stepIr_alu32Imm_total prog sys s1 sh1 tmp (Int32.ofNat k1) v1 hncu (by simp only [s1, IrState.setReg]; omega) h1 (by rw [hs1_t]; exact hev1)
            · exact stepIr_alu32Imm_total prog sys s2 sh2 dst (Int32.ofNat k2) v2 hncu (by simp only [s2, IrState.setReg]; omega) h2 (by rw [hs2_d]; exact hev2)
            · exact stepIr_alu32Reg_total prog sys s3 comb dst tmp (evalRotl32 x k) hncu (by simp only [s3, IrState.setReg]; omega) h3 (by rw [hs3_d, hs3_t]; exact hevC)
          · intro j hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by simp [ch], by simp [ch, int64_sub_ofInt_zero], rfl, rfl⟩
            · exact ⟨rfl, rfl, rfl, rfl⟩
            · exact ⟨rfl, int64_sub2 st.vm.cu, rfl, rfl⟩
            · exact ⟨rfl, int64_sub3 st.vm.cu, rfl, rfl⟩
            · exact ⟨rfl, int64_sub4 st.vm.cu, rfl, rfl⟩
          · intro _ _
            let stSup' := ({ st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt 4 } }).setReg dst (evalRotl32 x k) (st.vm.pc + 4)
            have hvSup' : IrStateValid stSup' :=
              irState_setReg_valid (irStateValid_with_cu_pc hv _ _) dst _ _
            have hwfSup' : RegsWf stSup'.vm := hregsWf_set _ dst _ hwf
            have hvOrig' : IrStateValid s4 := by
              have h1v : IrStateValid s1 := irState_setReg_valid (irStateValid_with_cu_pc hv (st.vm.cu - 1) st.vm.pc) tmp x (st.vm.pc + 1)
              have h2v : IrStateValid s2 := irState_setReg_valid (irStateValid_with_cu_pc h1v (s1.vm.cu - 1) s1.vm.pc) tmp v1 (st.vm.pc + 2)
              have h3v : IrStateValid s3 := irState_setReg_valid (irStateValid_with_cu_pc h2v (s2.vm.cu - 1) s2.vm.pc) dst v2 (st.vm.pc + 3)
              exact irState_setReg_valid (irStateValid_with_cu_pc h3v (s3.vm.cu - 1) s3.vm.pc) dst (evalRotl32 x k) (st.vm.pc + 4)
            have hs4_eq : s4.vm = stSup'.vm.setReg tmp v1 := by
              have hcu4 : (((st.vm.cu - 1) - 1) - 1) - 1 = st.vm.cu - Int64.ofInt 4 := int64_sub4 st.vm.cu
              simp only [s4, s3, s2, s1, stSup', IrState.setReg, VmState.setReg, hcu4]
              have hset : ((((st.vm.setReg tmp x).setReg tmp v1).setReg dst v2).setReg dst (evalRotl32 x k)) =
                  (st.vm.setReg dst (evalRotl32 x k)).setReg tmp v1 := by
                rw [vmState_setReg_overwrite, vmState_setReg_overwrite,
                    vmState_setReg_comm _ tmp dst v1 (evalRotl32 x k) htd]
              have hregs := congrArg VmState.regs hset
              simp only [VmState.setReg] at hregs
              simp only [hregs]
            apply cont_finish_dead_temp prog (superInsnPass prog) sys (n - 3) stSup' s4 hvSup' hvOrig'
              (hih (n - 3) stSup' (by omega) hvSup' hwfSup')
            rw [hs4_eq]
            exact eqExcept_dead_temp_at (liveRegsBefore prog) (st.vm.pc + 4) stSup'.vm tmp v1 hdead
        by_cases hlr : (sh1 == .lsh && sh2 == .rsh && k1 + k2 == 32) = true
        · simp only [hlr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
          simp only [Bool.and_eq_true, beq_iff_eq, aluOp_beq_iff] at hlr
          obtain ⟨⟨rfl, rfl⟩, hsum⟩ := hlr
          have hk2eq : k2 = 32 - k1 := by omega
          subst hk2eq
          apply hrun4 k1 (x.toUInt32 <<< UInt32.ofNat k1).toUInt64 (x.toUInt32 >>> UInt32.ofNat (32 - k1)).toUInt64 hm.1.symm
          · simp only [evalAlu32, sext32To64_ofNat_toUInt32_and_31 k1 hk1_2]
          · simp only [evalAlu32, sext32To64_ofNat_toUInt32_and_31 (32 - k1) (by omega)]
          · rcases hcomb with rfl | rfl
            · simp only [evalAlu32, hu32_rt, rotl32_or_comm x k1 hk1_1 hk1_2]
            · simp only [evalAlu32, hu32_rt, rotl32_xor_comm x k1 hk1_1 hk1_2]
        · simp only [hlr, Bool.false_eq_true, ↓reduceIte] at hm
          by_cases hrl : (sh1 == .rsh && sh2 == .lsh && k1 + k2 == 32) = true
          · simp only [hrl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
            simp only [Bool.and_eq_true, beq_iff_eq, aluOp_beq_iff] at hrl
            obtain ⟨⟨rfl, rfl⟩, hsum⟩ := hrl
            have hk1eq : k1 = 32 - k2 := by omega
            subst hk1eq
            apply hrun4 k2 (x.toUInt32 >>> UInt32.ofNat (32 - k2)).toUInt64 (x.toUInt32 <<< UInt32.ofNat k2).toUInt64 hm.1.symm
            · simp only [evalAlu32, sext32To64_ofNat_toUInt32_and_31 (32 - k2) (by omega)]
            · simp only [evalAlu32, sext32To64_ofNat_toUInt32_and_31 k2 hk2_2]
            · rcases hcomb with rfl | rfl
              · simp only [evalAlu32, hu32_rt, evalRotl32, Nat.mod_eq_of_lt hk2_2, Nat.mod_eq_of_lt (show 32 - k2 < 32 by omega)]
              · simp only [evalAlu32, hu32_rt, rotl32_xor_eq_or x k2 hk2_1 hk2_2]
          · simp [hrl] at hm
      · cases hm
    · cases hm

private theorem stepIr_matchMov64 (prog : IrProg) (sys : SyscallHandler) (st : IrState)
    (dst : Reg) (sv : SelectVal)
    (hcu : ¬ (st.vm.cu ≤ 0)) (hpc : st.vm.pc < prog.numSlots)
    (hm : matchMov64 prog.ops[st.vm.pc]! = some (dst, sv)) :
    stepIr prog sys st =
      .cont ({ st with vm := { st.vm with cu := st.vm.cu - 1 } }.setReg dst (sv.eval st.vm) (st.vm.pc + 1)) := by
  cases hop : prog.ops[st.vm.pc]! with
  | none => simp [matchMov64, hop] at hm
  | some op =>
    simp only [hop] at hm
    cases op with
    | sbpf insn =>
      cases insn with
      | alu64Reg aop d s =>
        cases aop <;> simp [matchMov64] at hm
        obtain ⟨hd, rfl⟩ := hm; subst d
        exact stepIr_alu64Reg_total prog sys st .mov dst s (st.vm.getReg s) hcu hpc hop rfl
      | alu64Imm aop d imm =>
        cases aop <;> simp [matchMov64] at hm
        obtain ⟨hd, rfl⟩ := hm; subst d
        exact stepIr_alu64Imm_total prog sys st .mov dst imm (sext32To64 imm) hcu hpc hop rfl
      | _ => simp [matchMov64] at hm
    | _ => simp [matchMov64] at hm

private theorem stepIr_matchJcc64 (prog : IrProg) (sys : SyscallHandler) (st : IrState)
    (cond : JmpCond) (lhs : Reg) (rhs : CmpRhs) (off : Int16)
    (hcu : ¬ (st.vm.cu ≤ 0)) (hpc : st.vm.pc < prog.numSlots)
    (hm : matchJcc64 prog.ops[st.vm.pc]! = some (cond, lhs, rhs, off)) :
    stepIr prog sys st =
      .cont (IrState.clearWins { st.vm with
        cu := st.vm.cu - 1,
        pc := if evalJcc64 cond (st.vm.getReg lhs) (rhs.eval st.vm) then jumpTargetPc st.vm.pc off else st.vm.pc + 1 }) := by
  cases hop : prog.ops[st.vm.pc]! with
  | none => simp [matchJcc64, hop] at hm
  | some op =>
    simp only [hop] at hm
    cases op with
    | sbpf insn =>
      cases insn with
      | jcc64Reg c d s o =>
        simp only [matchJcc64, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
        unfold stepIr; simp only [hcu, show ¬ (st.vm.pc ≥ prog.numSlots) by omega, hop, ↓reduceIte,
          stepSbpfIr, Insn.slots, CmpRhs.eval]; rfl
      | jcc64Imm c d o imm =>
        simp only [matchJcc64, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
        unfold stepIr; simp only [hcu, show ¬ (st.vm.pc ≥ prog.numSlots) by omega, hop, ↓reduceIte,
          stepSbpfIr, Insn.slots, CmpRhs.eval]; rfl
      | _ => simp [matchJcc64] at hm
    | _ => simp [matchJcc64] at hm

/-- **Idiom 2 Universal Simulation (`tryMatchCsel64_sim`):**
    Exact path-sensitive CU metering (2 CU taken / 3 CU fallthrough) across BOTH 4-slot diamond
    and 3-slot branch-over-mov shapes, including all mid-idiom CU and fuel exhaustion boundaries! -/
private theorem tryMatchCsel64_sim (prog : IrProg) (sys : SyscallHandler)
    (n : Nat) (st : IrState) (sup : SuperOp) (skip : Nat)
    (hv : IrStateValid st) (hwf : RegsWf st.vm) (hcu : ¬ (st.vm.cu ≤ 0))
    (hm : tryMatchCsel64 prog st.vm.pc = some (sup, skip))
    (hsup : (superInsnPass prog).ops[st.vm.pc]! = some sup)
    (hih : ∀ (m : Nat) (st' : IrState), m ≤ n → IrStateValid st' → RegsWf st'.vm →
      OutcomeObsEq (runSuperState (superInsnPass prog) sys m st') (runIrState prog sys m st')) :
    OutcomeObsEq (runSuperState (superInsnPass prog) sys (n + 1) st) (runIrState prog sys (n + 1) st) := by
  have hc_pos : 1 ≤ st.vm.cu.toInt := by
    have := mt (int64_le_zero_iff st.vm.cu).mpr hcu; omega
  have hregsWf_set : ∀ (vm : VmState) (r : Reg) (v : UInt64), RegsWf vm → RegsWf (vm.setReg r v) := by
    intro vm r v h; simpa [RegsWf, VmState.setReg, array_set_bang_size] using h
  have hj1 : ∀ p : Nat, jumpTargetPc p (1 : Int16) = p + 2 := fun p => by
    unfold jumpTargetPc; change ((p : Int) + 1 + 1).toNat = p + 2; omega
  have hj2 : ∀ p : Nat, jumpTargetPc p (2 : Int16) = p + 3 := fun p => by
    unfold jumpTargetPc; change ((p : Int) + 1 + 2).toNat = p + 3; omega
  unfold tryMatchCsel64 at hm
  dsimp only at hm
  split at hm
  · -- Form B: 4-slot diamond
    rename_i hd; injection hm with hm; subst hm
    split at hd
    · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      obtain ⟨hslots, _⟩ := hbd
      cases hjcc : matchJcc64 prog.ops[st.vm.pc]! with
      | none => simp [hjcc] at hd
      | some t0 =>
      rcases t0 with ⟨cond, lhs, rhs, off⟩
      cases hmv1 : matchMov64 prog.ops[st.vm.pc + 1]! with
      | none => simp [hjcc, hmv1] at hd
      | some t1 =>
      rcases t1 with ⟨dst1, fallVal⟩
      cases hja : prog.ops[st.vm.pc + 2]! with
      | none => simp [hjcc, hmv1, hja] at hd
      | some o2 =>
      obtain ⟨jaOff, rfl⟩ : ∃ jaOff, o2 = .sbpf (.ja jaOff) := by
        cases o2 with
        | sbpf i => cases i with | ja o => exact ⟨o, rfl⟩ | _ => simp [hjcc, hmv1, hja] at hd
        | _ => simp [hjcc, hmv1, hja] at hd
      cases hmv3 : matchMov64 prog.ops[st.vm.pc + 3]! with
      | none => simp [hjcc, hmv1, hja, hmv3] at hd
      | some t3 =>
      rcases t3 with ⟨dst2, takenVal⟩
      simp only [hjcc, hmv1, hja, hmv3] at hd
      split at hd
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨hoff, hjaOff⟩, hdst⟩, hd11⟩ := hc
        subst off; subst jaOff; subst dst2
        obtain ⟨hsupEq, _⟩ := hd; subst hsupEq
        have hstepS := stepSuper_at_some (superInsnPass prog) sys st _ hcu (by simp [superInsnPass]; omega) hsup
        unfold runSuperState; rw [hstepS]; dsimp only [stepSuperOp]
        have hstep0 := stepIr_matchJcc64 prog sys st cond lhs rhs 2 hcu (by omega) hjcc
        by_cases htk : evalJcc64 cond (st.vm.getReg lhs) (rhs.eval st.vm) = true
        · -- Taken path (2 CUs): `jcc +2 -> pc+3; mov dst, takenVal -> pc+4`
          simp only [htk, ↓reduceIte, hj2] at hstep0 ⊢
          let s1 := IrState.clearWins { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 3 }
          by_cases hcu2 : st.vm.cu.toInt < ((2 : Nat) : Int)
          · have hdone1 : st.vm.cu.toInt.toNat = 1 := by omega
            have hcu1_le : s1.vm.cu ≤ 0 := by
              change st.vm.cu - Int64.ofInt ((1 : Nat) : Int) ≤ 0
              rw [int64_sub_ofInt_le_zero_iff (k := 1) (by omega) (by omega)]; omega
            simp only [hcu2, hdone1, ↓reduceIte]
            rw [runIrState, hstep0]
            cases n with
            | zero =>
              simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, runIrState]
              exact OutcomeObsEq.refl _
            | succ m =>
              have hst1_halt : stepIr prog sys s1 = .halt .outOfCompute s1.vm := by
                unfold stepIr; simp only [hcu1_le, ↓reduceIte]
              dsimp only [s1] at hst1_halt
              simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, runIrState]
              rw [hst1_halt]
              exact OutcomeObsEq.refl _
          · simp only [hcu2, ↓reduceIte]
            have hcu1_pos : ¬ (s1.vm.cu ≤ 0) := by
              change ¬ (st.vm.cu - Int64.ofInt ((1 : Nat) : Int) ≤ 0)
              rw [int64_sub_ofInt_le_zero_iff (k := 1) (by omega) (by omega)]; omega
            rw [runIrState, hstep0]
            cases n with
            | zero =>
              simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, runIrState]
              exact OutcomeObsEq.refl _
            | succ m =>
              simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, show m + 1 - 1 = m by omega]
              have hstep1 := stepIr_matchMov64 prog sys s1 dst1 takenVal hcu1_pos (by simp only [s1, IrState.clearWins]; omega) hmv3
              dsimp only [s1] at hstep1
              rw [runIrState, hstep1]
              let st' := IrState.clearWins { st.vm.setReg dst1 (takenVal.eval st.vm) with cu := st.vm.cu - Int64.ofInt 2, pc := st.vm.pc + 4 }
              have hs2_eq : ({ s1 with vm := { s1.vm with cu := s1.vm.cu - 1 } }).setReg dst1 (takenVal.eval s1.vm) (s1.vm.pc + 1) = st' := by
                have hcu2e : st.vm.cu - 1 - 1 = st.vm.cu - Int64.ofInt 2 := int64_sub2 st.vm.cu
                have hev : takenVal.eval s1.vm = takenVal.eval st.vm := by cases takenVal <;> rfl
                have hpc4 : st.vm.pc + 3 + 1 = st.vm.pc + 4 := by omega
                rw [hev]
                simp only [s1, st', IrState.clearWins, IrState.setReg, VmState.setReg, hcu2e, hpc4, ite_self]
              dsimp only [s1] at hs2_eq
              rw [hs2_eq]
              exact hih m st' (by omega) (irStateValid_init _) (hregsWf_set _ dst1 _ hwf)
        · -- Not-taken path (3 CUs): `jcc +2 (fall) -> pc+1; mov dst, fallVal -> pc+2; ja +1 -> pc+4`
          simp only [htk, Bool.false_eq_true, ↓reduceIte] at hstep0 ⊢
          let s1 := IrState.clearWins { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 }
          let s2 := ({ s1 with vm := { s1.vm with cu := s1.vm.cu - 1 } }).setReg dst1 (fallVal.eval st.vm) (st.vm.pc + 2)
          let s3 := IrState.clearWins { s2.vm with cu := s2.vm.cu - 1, pc := st.vm.pc + 4 }
          have hs3_eq : s3 = IrState.clearWins { st.vm.setReg dst1 (fallVal.eval st.vm) with cu := st.vm.cu - Int64.ofInt 3, pc := st.vm.pc + 4 } := by
            have hcu3e : st.vm.cu - 1 - 1 - 1 = st.vm.cu - Int64.ofInt 3 := int64_sub3 st.vm.cu
            simp only [s3, s2, s1, IrState.clearWins, IrState.setReg, VmState.setReg, hcu3e]
          by_cases hcu3 : st.vm.cu.toInt < ((3 : Nat) : Int)
          · simp only [hcu3, ↓reduceIte]
            by_cases hcu1 : st.vm.cu.toInt = 1
            · have hdone1 : st.vm.cu.toInt.toNat = 1 := by omega
              have hcu1_le : s1.vm.cu ≤ 0 := by
                change st.vm.cu - Int64.ofInt ((1 : Nat) : Int) ≤ 0
                rw [int64_sub_ofInt_le_zero_iff (k := 1) (by omega) (by omega)]; omega
              simp only [hdone1]
              rw [runIrState, hstep0]
              cases n with
              | zero => simp [runIrState]; exact OutcomeObsEq.refl _
              | succ m =>
                have hst1_halt : stepIr prog sys s1 = .halt .outOfCompute s1.vm := by
                  unfold stepIr; simp only [hcu1_le, ↓reduceIte]
                dsimp only [s1] at hst1_halt
                simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, runIrState]
                rw [hst1_halt]
                exact OutcomeObsEq.refl _
            · have hdone2 : st.vm.cu.toInt.toNat = 2 := by omega
              have hcu1_pos : ¬ (s1.vm.cu ≤ 0) := by
                change ¬ (st.vm.cu - Int64.ofInt ((1 : Nat) : Int) ≤ 0)
                rw [int64_sub_ofInt_le_zero_iff (k := 1) (by omega) (by omega)]; omega
              have hcu2_le : s2.vm.cu ≤ 0 := by
                change (st.vm.cu - 1) - 1 ≤ 0
                rw [int64_sub2, int64_sub_ofInt_le_zero_iff (k := 2) (by omega) (by omega)]; omega
              simp only [hdone2]
              rw [runIrState, hstep0]
              cases n with
              | zero => simp [runIrState]; exact OutcomeObsEq.refl _
              | succ m =>
                have hstep1 := stepIr_matchMov64 prog sys s1 dst1 fallVal hcu1_pos (by simp only [s1, IrState.clearWins]; omega) hmv1
                have hevf : fallVal.eval s1.vm = fallVal.eval st.vm := by cases fallVal <;> rfl
                rw [hevf] at hstep1
                have hstep1' : stepIr prog sys s1 = .cont s2 := by
                  simpa only [s2, s1, IrState.clearWins, show st.vm.pc + 1 + 1 = st.vm.pc + 2 by omega] using hstep1
                dsimp only [s1] at hstep1'
                simp only [runIrState]; rw [hstep1']
                cases m with
                | zero =>
                  simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, runIrState]
                  have hcu2e : st.vm.cu - 1 - 1 = st.vm.cu - Int64.ofInt 2 := int64_sub2 st.vm.cu
                  exact ⟨rfl, rfl, by simp [s2, s1, IrState.setReg, IrState.clearWins, VmState.setReg, hcu2e], rfl, rfl, fun h => nomatch h⟩
                | succ m' =>
                  have hst2_halt : stepIr prog sys s2 = .halt .outOfCompute s2.vm := by
                    unfold stepIr; simp only [hcu2_le, ↓reduceIte]
                  simp only [show 2 ≤ m' + 2 by omega, ↓reduceIte, runIrState]
                  rw [hst2_halt]
                  have hcu2e : st.vm.cu - 1 - 1 = st.vm.cu - Int64.ofInt 2 := int64_sub2 st.vm.cu
                  exact ⟨rfl, rfl, by simp [s2, s1, IrState.setReg, IrState.clearWins, VmState.setReg, hcu2e], rfl, rfl, fun h => nomatch h⟩
          · simp only [hcu3, ↓reduceIte]
            have hcu1_pos : ¬ (s1.vm.cu ≤ 0) := by
              change ¬ (st.vm.cu - Int64.ofInt ((1 : Nat) : Int) ≤ 0)
              rw [int64_sub_ofInt_le_zero_iff (k := 1) (by omega) (by omega)]; omega
            have hcu2_pos : ¬ (s2.vm.cu ≤ 0) := by
              change ¬ ((st.vm.cu - 1) - 1 ≤ 0)
              rw [int64_sub2, int64_sub_ofInt_le_zero_iff (k := 2) (by omega) (by omega)]; omega
            rw [runIrState, hstep0]
            cases n with
            | zero => simp [runIrState]; exact OutcomeObsEq.refl _
            | succ m =>
              have hstep1 := stepIr_matchMov64 prog sys s1 dst1 fallVal hcu1_pos (by simp only [s1, IrState.clearWins]; omega) hmv1
              have hevf : fallVal.eval s1.vm = fallVal.eval st.vm := by cases fallVal <;> rfl
              rw [hevf] at hstep1
              have hstep1' : stepIr prog sys s1 = .cont s2 := by
                simpa only [s2, s1, IrState.clearWins, show st.vm.pc + 1 + 1 = st.vm.pc + 2 by omega] using hstep1
              dsimp only [s1] at hstep1'
              simp only [runIrState]; rw [hstep1']
              cases m with
              | zero =>
                simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, runIrState]
                have hcu2e : st.vm.cu - 1 - 1 = st.vm.cu - Int64.ofInt 2 := int64_sub2 st.vm.cu
                exact ⟨rfl, rfl, by simp [s2, s1, IrState.setReg, IrState.clearWins, VmState.setReg, hcu2e], rfl, rfl, fun h => nomatch h⟩
              | succ m' =>
                simp only [show 2 ≤ m' + 2 by omega, ↓reduceIte, show m' + 2 - 2 = m' by omega]
                have hstep2 : stepIr prog sys s2 = .cont s3 := by
                  unfold stepIr
                  simp only [hcu2_pos, show s2.vm.pc = st.vm.pc + 2 from rfl,
                    show ¬ (st.vm.pc + 2 ≥ prog.numSlots) by omega, hja, ↓reduceIte, stepSbpfIr, hj1,
                    show st.vm.pc + 2 + 2 = st.vm.pc + 4 by omega]
                  rfl
                simp only [runIrState]; rw [hstep2, hs3_eq]
                exact hih m' _ (by omega) (irStateValid_init _) (hregsWf_set _ dst1 _ hwf)
      · cases hd
    · cases hd
  · -- Form A: 3-slot branch-over-mov
    split at hm
    · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      obtain ⟨hslots, _⟩ := hbd
      cases hmv0 : matchMov64 prog.ops[st.vm.pc]! with
      | none => simp [hmv0] at hm
      | some t0 =>
      rcases t0 with ⟨dst1, takenVal⟩
      cases hjcc : matchJcc64 prog.ops[st.vm.pc + 1]! with
      | none => simp [hmv0, hjcc] at hm
      | some t1 =>
      rcases t1 with ⟨cond, lhs, rhs, off⟩
      cases hmv2 : matchMov64 prog.ops[st.vm.pc + 2]! with
      | none => simp [hmv0, hjcc, hmv2] at hm
      | some t2 =>
      rcases t2 with ⟨dst2, fallVal⟩
      simp only [hmv0, hjcc, hmv2] at hm
      split at hm
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨hoff, hdst⟩, hd11⟩, hne_l⟩, hne_r⟩, hne_f⟩ := hc
        subst off; subst dst2
        obtain ⟨hsupEq, _⟩ := hm; subst hsupEq
        have hstepS := stepSuper_at_some (superInsnPass prog) sys st _ hcu (by simp [superInsnPass]; omega) hsup
        unfold runSuperState; rw [hstepS]; dsimp only [stepSuperOp]
        have hstep0 := stepIr_matchMov64 prog sys st dst1 takenVal hcu (by omega) hmv0
        let s1 := ({ st with vm := { st.vm with cu := st.vm.cu - 1 } }).setReg dst1 (takenVal.eval st.vm) (st.vm.pc + 1)
        have hs1_lhs : s1.vm.getReg lhs = st.vm.getReg lhs := by
          simp only [s1, IrState.setReg]
          exact vmState_getReg_setReg_ne _ dst1 lhs _ hne_l
        have hs1_rhs : rhs.eval s1.vm = rhs.eval st.vm := by
          cases rhs with
          | imm _ => rfl
          | reg rr =>
            simp only [cmpRhsUsesReg, beq_eq_false_iff_ne] at hne_r
            simp only [CmpRhs.eval, s1, IrState.setReg]
            exact vmState_getReg_setReg_ne _ dst1 rr _ hne_r
        have hs1_fall : fallVal.eval s1.vm = fallVal.eval st.vm := by
          cases fallVal with
          | imm _ => rfl
          | reg rf =>
            simp only [selectValUsesReg, beq_eq_false_iff_ne] at hne_f
            simp only [SelectVal.eval, s1, IrState.setReg]
            exact vmState_getReg_setReg_ne _ dst1 rf _ hne_f
        by_cases htk : evalJcc64 cond (st.vm.getReg lhs) (rhs.eval st.vm) = true
        · -- Taken path (2 CUs): `mov dst, takenVal; jcc +1 -> pc+3`
          simp only [htk, ↓reduceIte]
          by_cases hcu2 : st.vm.cu.toInt < ((2 : Nat) : Int)
          · have hdone1 : st.vm.cu.toInt.toNat = 1 := by omega
            have hcu1_le : s1.vm.cu ≤ 0 := by
              change st.vm.cu - Int64.ofInt ((1 : Nat) : Int) ≤ 0
              rw [int64_sub_ofInt_le_zero_iff (k := 1) (by omega) (by omega)]; omega
            simp only [hcu2, hdone1, ↓reduceIte]
            rw [runIrState, hstep0]
            cases n with
            | zero =>
              simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, runIrState]
              exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => nomatch h⟩
            | succ m =>
              have hst1_halt : stepIr prog sys s1 = .halt .outOfCompute s1.vm := by
                unfold stepIr; simp only [hcu1_le, ↓reduceIte]
              dsimp only [s1] at hst1_halt
              simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, runIrState]
              rw [hst1_halt]
              exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => nomatch h⟩
          · simp only [hcu2, ↓reduceIte]
            have hcu1_pos : ¬ (s1.vm.cu ≤ 0) := by
              change ¬ (st.vm.cu - Int64.ofInt ((1 : Nat) : Int) ≤ 0)
              rw [int64_sub_ofInt_le_zero_iff (k := 1) (by omega) (by omega)]; omega
            rw [runIrState, hstep0]
            cases n with
            | zero =>
              simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, runIrState]
              exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => nomatch h⟩
            | succ m =>
              simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, show m + 1 - 1 = m by omega]
              have hstep1 := stepIr_matchJcc64 prog sys s1 cond lhs rhs 1 hcu1_pos (by simp only [s1, IrState.setReg]; omega) hjcc
              simp only [hs1_lhs, hs1_rhs, htk, ↓reduceIte, show s1.vm.pc = st.vm.pc + 1 from rfl, hj1] at hstep1
              dsimp only [s1] at hstep1
              simp only [runIrState]; rw [hstep1]
              have hs2_eq : IrState.clearWins { s1.vm with cu := s1.vm.cu - 1, pc := st.vm.pc + 1 + 2 } =
                  IrState.clearWins { st.vm.setReg dst1 (takenVal.eval st.vm) with cu := st.vm.cu - Int64.ofInt 2, pc := st.vm.pc + 3 } := by
                have hcu2e : st.vm.cu - 1 - 1 = st.vm.cu - Int64.ofInt 2 := int64_sub2 st.vm.cu
                have hpc3 : st.vm.pc + 1 + 2 = st.vm.pc + 3 := by omega
                simp only [s1, IrState.setReg, IrState.clearWins, VmState.setReg, hcu2e, hpc3]
              dsimp only [s1] at hs2_eq
              rw [hs2_eq]
              exact hih m _ (by omega) (irStateValid_init _) (hregsWf_set _ dst1 _ hwf)
        · -- Not-taken path (3 CUs): `mov dst, takenVal; jcc +1 (fall); mov dst, fallVal -> pc+3`
          simp only [htk, Bool.false_eq_true, ↓reduceIte]
          let s2 := IrState.clearWins { s1.vm with cu := s1.vm.cu - 1, pc := st.vm.pc + 2 }
          let s3 := ({ s2 with vm := { s2.vm with cu := s2.vm.cu - 1 } }).setReg dst1 (fallVal.eval st.vm) (st.vm.pc + 3)
          have hs3_eq : s3 = IrState.clearWins { st.vm.setReg dst1 (fallVal.eval st.vm) with cu := st.vm.cu - Int64.ofInt 3, pc := st.vm.pc + 3 } := by
            have hcu3e : st.vm.cu - 1 - 1 - 1 = st.vm.cu - Int64.ofInt 3 := int64_sub3 st.vm.cu
            have hregs := congrArg VmState.regs (vmState_setReg_overwrite st.vm dst1 (takenVal.eval st.vm) (fallVal.eval st.vm))
            simp only [VmState.setReg] at hregs
            simp only [s3, s2, s1, IrState.setReg, IrState.clearWins, VmState.setReg, ite_self]
            rw [hcu3e, hregs]
          by_cases hcu3 : st.vm.cu.toInt < ((3 : Nat) : Int)
          · simp only [hcu3, ↓reduceIte]
            by_cases hcu1 : st.vm.cu.toInt = 1
            · have hdone1 : st.vm.cu.toInt.toNat = 1 := by omega
              have hcu1_le : s1.vm.cu ≤ 0 := by
                change st.vm.cu - Int64.ofInt ((1 : Nat) : Int) ≤ 0
                rw [int64_sub_ofInt_le_zero_iff (k := 1) (by omega) (by omega)]; omega
              simp only [hdone1]
              rw [runIrState, hstep0]
              cases n with
              | zero => simp [runIrState]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => nomatch h⟩
              | succ m =>
                have hst1_halt : stepIr prog sys s1 = .halt .outOfCompute s1.vm := by
                  unfold stepIr; simp only [hcu1_le, ↓reduceIte]
                dsimp only [s1] at hst1_halt
                simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, runIrState]
                rw [hst1_halt]
                exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => nomatch h⟩
            · have hdone2 : st.vm.cu.toInt.toNat = 2 := by omega
              have hcu1_pos : ¬ (s1.vm.cu ≤ 0) := by
                change ¬ (st.vm.cu - Int64.ofInt ((1 : Nat) : Int) ≤ 0)
                rw [int64_sub_ofInt_le_zero_iff (k := 1) (by omega) (by omega)]; omega
              have hcu2_le : s2.vm.cu ≤ 0 := by
                change (st.vm.cu - 1) - 1 ≤ 0
                rw [int64_sub2, int64_sub_ofInt_le_zero_iff (k := 2) (by omega) (by omega)]; omega
              simp only [hdone2]
              rw [runIrState, hstep0]
              cases n with
              | zero => simp [runIrState]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => nomatch h⟩
              | succ m =>
                have hstep1 := stepIr_matchJcc64 prog sys s1 cond lhs rhs 1 hcu1_pos (by simp only [s1, IrState.setReg]; omega) hjcc
                simp only [hs1_lhs, hs1_rhs, htk, Bool.false_eq_true, ↓reduceIte,
                  show s1.vm.pc = st.vm.pc + 1 from rfl] at hstep1
                dsimp only [s1] at hstep1
                simp only [runIrState]; rw [hstep1]
                cases m with
                | zero =>
                  simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, runIrState]
                  have hcu2e : st.vm.cu - 1 - 1 = st.vm.cu - Int64.ofInt 2 := int64_sub2 st.vm.cu
                  exact ⟨rfl, rfl, by simp [s1, IrState.setReg, IrState.clearWins, VmState.setReg, hcu2e], rfl, rfl, fun h => nomatch h⟩
                | succ m' =>
                  have hst2_halt : stepIr prog sys s2 = .halt .outOfCompute s2.vm := by
                    unfold stepIr; simp only [hcu2_le, ↓reduceIte]
                  dsimp only [s2, s1] at hst2_halt
                  simp only [show 2 ≤ m' + 2 by omega, ↓reduceIte, runIrState]
                  rw [hst2_halt]
                  have hcu2e : st.vm.cu - 1 - 1 = st.vm.cu - Int64.ofInt 2 := int64_sub2 st.vm.cu
                  exact ⟨rfl, rfl, by simp [s1, IrState.setReg, IrState.clearWins, VmState.setReg, hcu2e], rfl, rfl, fun h => nomatch h⟩
          · simp only [hcu3, ↓reduceIte]
            have hcu1_pos : ¬ (s1.vm.cu ≤ 0) := by
              change ¬ (st.vm.cu - Int64.ofInt ((1 : Nat) : Int) ≤ 0)
              rw [int64_sub_ofInt_le_zero_iff (k := 1) (by omega) (by omega)]; omega
            have hcu2_pos : ¬ (s2.vm.cu ≤ 0) := by
              change ¬ ((st.vm.cu - 1) - 1 ≤ 0)
              rw [int64_sub2, int64_sub_ofInt_le_zero_iff (k := 2) (by omega) (by omega)]; omega
            rw [runIrState, hstep0]
            cases n with
            | zero => simp [runIrState]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => nomatch h⟩
            | succ m =>
              have hstep1 := stepIr_matchJcc64 prog sys s1 cond lhs rhs 1 hcu1_pos (by simp only [s1, IrState.setReg]; omega) hjcc
              simp only [hs1_lhs, hs1_rhs, htk, Bool.false_eq_true, ↓reduceIte,
                show s1.vm.pc = st.vm.pc + 1 from rfl] at hstep1
              have hstep1' : stepIr prog sys s1 = .cont s2 := by
                simpa only [s2, show st.vm.pc + 1 + 1 = st.vm.pc + 2 by omega] using hstep1
              dsimp only [s1] at hstep1'
              simp only [runIrState]; rw [hstep1']
              cases m with
              | zero =>
                simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, runIrState]
                have hcu2e : st.vm.cu - 1 - 1 = st.vm.cu - Int64.ofInt 2 := int64_sub2 st.vm.cu
                exact ⟨rfl, rfl, by simp [s2, s1, IrState.setReg, IrState.clearWins, VmState.setReg, hcu2e], rfl, rfl, fun h => nomatch h⟩
              | succ m' =>
                simp only [show 2 ≤ m' + 2 by omega, ↓reduceIte, show m' + 2 - 2 = m' by omega]
                have hstep2 := stepIr_matchMov64 prog sys s2 dst1 fallVal hcu2_pos (by simp only [s2, IrState.clearWins]; omega) hmv2
                have hevf : fallVal.eval s2.vm = fallVal.eval st.vm := by
                  change fallVal.eval s1.vm = fallVal.eval st.vm; exact hs1_fall
                rw [hevf] at hstep2
                have hstep2' : stepIr prog sys s2 = .cont s3 := by
                  simpa only [s3, s2, IrState.clearWins, show st.vm.pc + 2 + 1 = st.vm.pc + 3 by omega] using hstep2
                simp only [runIrState]; rw [hstep2', hs3_eq]
                exact hih m' _ (by omega) (irStateValid_init _) (hregsWf_set _ dst1 _ hwf)
      · cases hm
    · cases hm

/-- **Idiom 3 Universal Simulation (`tryMatchUbfx64_sim`):** -/
private theorem tryMatchUbfx64_sim (prog : IrProg) (sys : SyscallHandler)
    (n : Nat) (st : IrState) (sup : SuperOp) (skip : Nat)
    (hv : IrStateValid st) (hwf : RegsWf st.vm) (hcu : ¬ (st.vm.cu ≤ 0))
    (hm : tryMatchUbfx64 prog st.vm.pc = some (sup, skip))
    (hsup : (superInsnPass prog).ops[st.vm.pc]! = some sup)
    (hih : ∀ (m : Nat) (st' : IrState), m ≤ n → IrStateValid st' → RegsWf st'.vm →
      OutcomeObsEq (runSuperState (superInsnPass prog) sys m st') (runIrState prog sys m st')) :
    OutcomeObsEq (runSuperState (superInsnPass prog) sys (n + 1) st) (runIrState prog sys (n + 1) st) := by
  have hreg_lt : ∀ r : Reg, r < 11 → r.toNat < st.vm.regs.size := by
    intro r hr; have : r.toNat < 11 := hr; unfold RegsWf at hwf; omega
  have hregsWf_set : ∀ (vm : VmState) (r : Reg) (v : UInt64), RegsWf vm → RegsWf (vm.setReg r v) := by
    intro vm r v h; simpa [RegsWf, VmState.setReg, array_set_bang_size] using h
  unfold tryMatchUbfx64 at hm
  dsimp only at hm
  split at hm
  · -- 3-slot out-of-place `ubfx64`
    rename_i h3; injection hm with hm; subst hm
    split at h3
    · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      obtain ⟨hslots, _⟩ := hbd
      cases h0 : prog.ops[st.vm.pc]! with
      | none => simp [h0] at h3
      | some o0 =>
      cases h1 : prog.ops[st.vm.pc + 1]! with
      | none => simp [h0, h1] at h3
      | some o1 =>
      cases h2 : prog.ops[st.vm.pc + 2]! with
      | none => simp [h0, h1, h2] at h3
      | some o2 =>
      simp only [h0, h1, h2] at h3
      obtain ⟨dst, src, rfl⟩ : ∃ dst src, o0 = .sbpf (.alu64Reg .mov dst src) := by
        cases o0 with
        | sbpf i => cases i with | alu64Reg op a b => (cases op <;> first | exact ⟨a, b, rfl⟩ | simp at h3) | _ => simp at h3
        | _ => simp at h3
      obtain ⟨dst1, immLsb, rfl⟩ : ∃ dst1 immLsb, o1 = .sbpf (.alu64Imm .rsh dst1 immLsb) := by
        cases o1 with
        | sbpf i => cases i with | alu64Imm op a b => (cases op <;> first | exact ⟨a, b, rfl⟩ | simp at h3) | _ => simp at h3
        | _ => simp at h3
      obtain ⟨dst2, immMask, rfl⟩ : ∃ dst2 immMask, o2 = .sbpf (.alu64Imm .and dst2 immMask) := by
        cases o2 with
        | sbpf i => cases i with | alu64Imm op a b => (cases op <;> first | exact ⟨a, b, rfl⟩ | simp at h3) | _ => simp at h3
        | _ => simp at h3
      simp only at h3
      split at h3
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨hd11, hd1⟩, hd2⟩ := hc
        subst dst1; subst dst2
        cases hsl : matchShiftImm immLsb 64 with
        | none => simp [hsl] at h3
        | some lsb =>
        cases hsw : maskWidthOfInt32 immMask with
        | none => simp [hsl, hsw] at h3
        | some width =>
        simp only [hsl, hsw] at h3
        split at h3
        · rename_i hlw
          simp only [Option.some.injEq, Prod.mk.injEq] at h3
          obtain ⟨rfl, _⟩ := h3
          obtain ⟨hlsb1, hlsb2, himmLsb⟩ := matchShiftImm_spec (by omega) hsl
          obtain ⟨hw1, hw2, hmask⟩ := maskWidthOfInt32_spec hsw
          subst himmLsb
          let x := st.vm.getReg src
          let v1 := x >>> UInt64.ofNat lsb
          let v2 := evalUbfx64 x lsb width
          let s1 := ({ st with vm := { st.vm with cu := st.vm.cu - 1 } }).setReg dst x (st.vm.pc + 1)
          let s2 := ({ s1 with vm := { s1.vm with cu := s1.vm.cu - 1 } }).setReg dst v1 (st.vm.pc + 2)
          let s3 := ({ s2 with vm := { s2.vm with cu := s2.vm.cu - 1 } }).setReg dst v2 (st.vm.pc + 3)
          let ch : Nat → IrState | 0 => st | 1 => s1 | 2 => s2 | _ => s3
          have hdst_lt : dst.toNat < st.vm.regs.size := hreg_lt dst hd11
          have hs1_d : s1.vm.getReg dst = x := vmState_getReg_setReg_self _ dst x hdst_lt
          have hs2_d : s2.vm.getReg dst = v1 := by
            simp only [s2, s1, IrState.setReg]
            exact vmState_getReg_setReg_self _ dst v1 (by simp [VmState.setReg, array_set_bang_size, hdst_lt])
          apply pureChain_sim prog (superInsnPass prog) sys 3 n (by omega) (by omega) dst v2 st hcu
            (stepSuper_at_some (superInsnPass prog) sys st _ hcu (by simp [superInsnPass]; omega) hsup) ch rfl
          · intro j hj hncu
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
            · exact stepIr_alu64Reg_total prog sys st .mov dst src x hncu (by omega) h0 rfl
            · exact stepIr_alu64Imm_total prog sys s1 .rsh dst (Int32.ofNat lsb) v1 hncu (by simp only [s1, IrState.setReg]; omega) h1
                (by rw [hs1_d]; simp [evalAlu64, sext32To64_ofNat_and_63 lsb hlsb2, v1])
            · exact stepIr_alu64Imm_total prog sys s2 .and dst immMask v2 hncu (by simp only [s2, IrState.setReg]; omega) h2
                (by rw [hs2_d]; simp [evalAlu64, hmask, evalUbfx64, v1, v2])
          · intro j hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
            · exact ⟨by simp [ch], by simp [ch, int64_sub_ofInt_zero], rfl, rfl⟩
            · exact ⟨rfl, rfl, rfl, rfl⟩
            · exact ⟨rfl, int64_sub2 st.vm.cu, rfl, rfl⟩
            · exact ⟨rfl, int64_sub3 st.vm.cu, rfl, rfl⟩
          · intro _ _
            let stSup' := ({ st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt 3 } }).setReg dst v2 (st.vm.pc + 3)
            have hvSup' : IrStateValid stSup' := irState_setReg_valid (irStateValid_with_cu_pc hv _ _) dst _ _
            have hwfSup' : RegsWf stSup'.vm := hregsWf_set _ dst _ hwf
            have hvOrig' : IrStateValid s3 := by
              have h1v : IrStateValid s1 := irState_setReg_valid (irStateValid_with_cu_pc hv (st.vm.cu - 1) st.vm.pc) dst x (st.vm.pc + 1)
              have h2v : IrStateValid s2 := irState_setReg_valid (irStateValid_with_cu_pc h1v (s1.vm.cu - 1) s1.vm.pc) dst v1 (st.vm.pc + 2)
              exact irState_setReg_valid (irStateValid_with_cu_pc h2v (s2.vm.cu - 1) s2.vm.pc) dst v2 (st.vm.pc + 3)
            have hs3_eq : s3.vm = stSup'.vm := by
              have hcu3 : ((st.vm.cu - 1) - 1) - 1 = st.vm.cu - Int64.ofInt 3 := int64_sub3 st.vm.cu
              have hset : ((st.vm.setReg dst x).setReg dst v1).setReg dst v2 = st.vm.setReg dst v2 := by
                rw [vmState_setReg_overwrite, vmState_setReg_overwrite]
              have hregs := congrArg VmState.regs hset
              simp only [VmState.setReg] at hregs
              simp only [s3, s2, s1, stSup', IrState.setReg, VmState.setReg, hcu3, hregs]
            exact cont_finish_dead_temp prog (superInsnPass prog) sys (n - 2) stSup' s3 hvSup' hvOrig'
              (hih (n - 2) stSup' (by omega) hvSup' hwfSup') (EqExcept.of_eq hs3_eq.symm)
        · cases h3
      · cases h3
    · cases h3
  · -- 2-slot in-place `ubfx64`
    split at hm
    · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      obtain ⟨hslots, _⟩ := hbd
      cases h0 : prog.ops[st.vm.pc]! with
      | none => simp [h0] at hm
      | some o0 =>
      cases h1 : prog.ops[st.vm.pc + 1]! with
      | none => simp [h0, h1] at hm
      | some o1 =>
      simp only [h0, h1] at hm
      obtain ⟨dst, immLsb, rfl⟩ : ∃ dst immLsb, o0 = .sbpf (.alu64Imm .rsh dst immLsb) := by
        cases o0 with
        | sbpf i => cases i with | alu64Imm op a b => (cases op <;> first | exact ⟨a, b, rfl⟩ | simp at hm) | _ => simp at hm
        | _ => simp at hm
      obtain ⟨dst2, immMask, rfl⟩ : ∃ dst2 immMask, o1 = .sbpf (.alu64Imm .and dst2 immMask) := by
        cases o1 with
        | sbpf i => cases i with | alu64Imm op a b => (cases op <;> first | exact ⟨a, b, rfl⟩ | simp at hm) | _ => simp at hm
        | _ => simp at hm
      simp only at hm
      split at hm
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨hd11, hd2⟩ := hc
        subst dst2
        cases hsl : matchShiftImm immLsb 64 with
        | none => simp [hsl] at hm
        | some lsb =>
        cases hsw : maskWidthOfInt32 immMask with
        | none => simp [hsl, hsw] at hm
        | some width =>
        simp only [hsl, hsw] at hm
        split at hm
        · rename_i hlw
          simp only [Option.some.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, _⟩ := hm
          obtain ⟨hlsb1, hlsb2, himmLsb⟩ := matchShiftImm_spec (by omega) hsl
          obtain ⟨hw1, hw2, hmask⟩ := maskWidthOfInt32_spec hsw
          subst himmLsb
          let x := st.vm.getReg dst
          let v1 := x >>> UInt64.ofNat lsb
          let v2 := evalUbfx64 x lsb width
          let s1 := ({ st with vm := { st.vm with cu := st.vm.cu - 1 } }).setReg dst v1 (st.vm.pc + 1)
          let s2 := ({ s1 with vm := { s1.vm with cu := s1.vm.cu - 1 } }).setReg dst v2 (st.vm.pc + 2)
          let ch : Nat → IrState | 0 => st | 1 => s1 | _ => s2
          have hdst_lt : dst.toNat < st.vm.regs.size := hreg_lt dst hd11
          have hs1_d : s1.vm.getReg dst = v1 := vmState_getReg_setReg_self _ dst v1 hdst_lt
          apply pureChain_sim prog (superInsnPass prog) sys 2 n (by omega) (by omega) dst v2 st hcu
            (stepSuper_at_some (superInsnPass prog) sys st _ hcu (by simp [superInsnPass]; omega) hsup) ch rfl
          · intro j hj hncu
            rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
            · exact stepIr_alu64Imm_total prog sys st .rsh dst (Int32.ofNat lsb) v1 hncu (by omega) h0
                (by simp [evalAlu64, sext32To64_ofNat_and_63 lsb hlsb2, x, v1])
            · exact stepIr_alu64Imm_total prog sys s1 .and dst immMask v2 hncu (by simp only [s1, IrState.setReg]; omega) h1
                (by rw [hs1_d]; simp [evalAlu64, hmask, evalUbfx64, v1, v2])
          · intro j hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
            · exact ⟨by simp [ch], by simp [ch, int64_sub_ofInt_zero], rfl, rfl⟩
            · exact ⟨rfl, rfl, rfl, rfl⟩
            · exact ⟨rfl, int64_sub2 st.vm.cu, rfl, rfl⟩
          · intro _ _
            let stSup' := ({ st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt 2 } }).setReg dst v2 (st.vm.pc + 2)
            have hvSup' : IrStateValid stSup' := irState_setReg_valid (irStateValid_with_cu_pc hv _ _) dst _ _
            have hwfSup' : RegsWf stSup'.vm := hregsWf_set _ dst _ hwf
            have hvOrig' : IrStateValid s2 :=
              irState_setReg_valid (irStateValid_with_cu_pc (irState_setReg_valid (irStateValid_with_cu_pc hv _ _) dst v1 (st.vm.pc + 1)) _ _) dst v2 (st.vm.pc + 2)
            have hs2_eq : s2.vm = stSup'.vm := by
              have hcu2 : (st.vm.cu - 1) - 1 = st.vm.cu - Int64.ofInt 2 := int64_sub_ofInt_step st.vm.cu 1
              have hset : (st.vm.setReg dst v1).setReg dst v2 = st.vm.setReg dst v2 := vmState_setReg_overwrite _ _ _ _
              have hregs := congrArg VmState.regs hset
              simp only [VmState.setReg] at hregs
              simp only [s2, s1, stSup', IrState.setReg, VmState.setReg, hcu2, hregs]
            exact cont_finish_dead_temp prog (superInsnPass prog) sys (n - 1) stSup' s2 hvSup' hvOrig'
              (hih (n - 1) stSup' (by omega) hvSup' hwfSup') (EqExcept.of_eq hs2_eq.symm)
        · cases hm
      · cases hm
    · cases hm

/-- **Idiom 4 Universal Simulation (`tryMatchShiftAdd64_sim`):** -/
private theorem tryMatchShiftAdd64_sim (prog : IrProg) (sys : SyscallHandler)
    (n : Nat) (st : IrState) (sup : SuperOp) (skip : Nat)
    (hv : IrStateValid st) (hwf : RegsWf st.vm) (hcu : ¬ (st.vm.cu ≤ 0))
    (hm : tryMatchShiftAdd64 prog (liveRegsBefore prog) st.vm.pc = some (sup, skip))
    (hsup : (superInsnPass prog).ops[st.vm.pc]! = some sup)
    (hih : ∀ (m : Nat) (st' : IrState), m ≤ n → IrStateValid st' → RegsWf st'.vm →
      OutcomeObsEq (runSuperState (superInsnPass prog) sys m st') (runIrState prog sys m st')) :
    OutcomeObsEq (runSuperState (superInsnPass prog) sys (n + 1) st) (runIrState prog sys (n + 1) st) := by
  have hreg_lt : ∀ r : Reg, r < 11 → r.toNat < st.vm.regs.size := by
    intro r hr; have : r.toNat < 11 := hr; unfold RegsWf at hwf; omega
  have hregsWf_set : ∀ (vm : VmState) (r : Reg) (v : UInt64), RegsWf vm → RegsWf (vm.setReg r v) := by
    intro vm r v h; simpa [RegsWf, VmState.setReg, array_set_bang_size] using h
  unfold tryMatchShiftAdd64 at hm
  dsimp only at hm
  split at hm
  · -- 3-slot Shape B or Shape C
    rename_i h3; injection hm with hm; subst hm
    split at h3
    · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      obtain ⟨hslots, _⟩ := hbd
      cases h0 : prog.ops[st.vm.pc]! with
      | none => simp [h0] at h3
      | some o0 =>
      cases h1 : prog.ops[st.vm.pc + 1]! with
      | none => simp [h0, h1] at h3
      | some o1 =>
      cases h2 : prog.ops[st.vm.pc + 2]! with
      | none => simp [h0, h1, h2] at h3
      | some o2 =>
      simp only [h0, h1, h2] at h3
      obtain ⟨t, regIdx, rfl⟩ : ∃ t regIdx, o0 = .sbpf (.alu64Reg .mov t regIdx) := by
        cases o0 with
        | sbpf i => cases i with | alu64Reg op a b => (cases op <;> first | exact ⟨a, b, rfl⟩ | simp at h3) | _ => simp at h3
        | _ => simp at h3
      obtain ⟨t1, immSh, rfl⟩ : ∃ t1 immSh, o1 = .sbpf (.alu64Imm .lsh t1 immSh) := by
        cases o1 with
        | sbpf i => cases i with | alu64Imm op a b => (cases op <;> first | exact ⟨a, b, rfl⟩ | simp at h3) | _ => simp at h3
        | _ => simp at h3
      obtain ⟨dst, rhs, rfl⟩ : ∃ dst rhs, o2 = .sbpf (.alu64Reg .add dst rhs) := by
        cases o2 with
        | sbpf i => cases i with | alu64Reg op a b => (cases op <;> first | exact ⟨a, b, rfl⟩ | simp at h3) | _ => simp at h3
        | _ => simp at h3
      cases hsh : matchShiftImm immSh 5 with
      | none => simp [hsh] at h3
      | some sh =>
      simp only [hsh] at h3
      obtain ⟨hsh1, hsh2, himmSh⟩ := matchShiftImm_spec (by omega) hsh
      subst himmSh
      by_cases hshapeB : (t < 11 && dst < 11 && t1 == t && rhs == t && t != dst && t != regIdx &&
          maskDead (liveBeforeAt (liveRegsBefore prog) (st.vm.pc + 3)) t) = true
      · -- Shape B: `mov t, regIdx; lsh t, sh; add dst, t` (`t` dead after!)
        simp only [hshapeB, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h3
        obtain ⟨rfl, _⟩ := h3
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hshapeB
        obtain ⟨⟨⟨⟨⟨⟨ht11, hd11⟩, ht1⟩, hrhs⟩, htd⟩, hti⟩, hdead⟩ := hshapeB
        subst t1; subst rhs
        let iv := st.vm.getReg regIdx
        let bv := st.vm.getReg dst
        let sv := iv <<< UInt64.ofNat sh
        let res := evalShiftAdd64 bv iv sh
        let s1 := ({ st with vm := { st.vm with cu := st.vm.cu - 1 } }).setReg t iv (st.vm.pc + 1)
        let s2 := ({ s1 with vm := { s1.vm with cu := s1.vm.cu - 1 } }).setReg t sv (st.vm.pc + 2)
        let s3 := ({ s2 with vm := { s2.vm with cu := s2.vm.cu - 1 } }).setReg dst res (st.vm.pc + 3)
        let ch : Nat → IrState | 0 => st | 1 => s1 | 2 => s2 | _ => s3
        have ht_lt : t.toNat < st.vm.regs.size := hreg_lt t ht11
        have hs1_t : s1.vm.getReg t = iv := vmState_getReg_setReg_self _ t iv ht_lt
        have hs2_t : s2.vm.getReg t = sv := by
          simp only [s2, s1, IrState.setReg]
          exact vmState_getReg_setReg_self _ t sv (by simp [VmState.setReg, array_set_bang_size, ht_lt])
        have hs2_d : s2.vm.getReg dst = bv := by
          simp only [s2, s1, IrState.setReg, VmState.getReg, VmState.setReg]
          have hneN : dst.toNat ≠ t.toNat := fun h => htd (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm))
          rw [getElem_bang_set_bang_ne _ t.toNat dst.toNat sv hneN,
              getElem_bang_set_bang_ne _ t.toNat dst.toNat iv hneN]; rfl
        apply pureChain_sim prog (superInsnPass prog) sys 3 n (by omega) (by omega) dst res st hcu
          (stepSuper_at_some (superInsnPass prog) sys st _ hcu (by simp [superInsnPass]; omega) hsup) ch rfl
        · intro j hj hncu
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
          · exact stepIr_alu64Reg_total prog sys st .mov t regIdx iv hncu (by omega) h0 rfl
          · exact stepIr_alu64Imm_total prog sys s1 .lsh t (Int32.ofNat sh) sv hncu (by simp only [s1, IrState.setReg]; omega) h1
              (by rw [hs1_t]; simp [evalAlu64, sext32To64_ofNat_and_63 sh (by omega), sv])
          · exact stepIr_alu64Reg_total prog sys s2 .add dst t res hncu (by simp only [s2, IrState.setReg]; omega) h2
              (by rw [hs2_d, hs2_t]; rfl)
        · intro j hj
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
          · exact ⟨by simp [ch], by simp [ch, int64_sub_ofInt_zero], rfl, rfl⟩
          · exact ⟨rfl, rfl, rfl, rfl⟩
          · exact ⟨rfl, int64_sub2 st.vm.cu, rfl, rfl⟩
          · exact ⟨rfl, int64_sub3 st.vm.cu, rfl, rfl⟩
        · intro _ _
          let stSup' := ({ st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt 3 } }).setReg dst res (st.vm.pc + 3)
          have hvSup' : IrStateValid stSup' := irState_setReg_valid (irStateValid_with_cu_pc hv _ _) dst _ _
          have hwfSup' : RegsWf stSup'.vm := hregsWf_set _ dst _ hwf
          have hvOrig' : IrStateValid s3 := by
            have h1v : IrStateValid s1 := irState_setReg_valid (irStateValid_with_cu_pc hv (st.vm.cu - 1) st.vm.pc) t iv (st.vm.pc + 1)
            have h2v : IrStateValid s2 := irState_setReg_valid (irStateValid_with_cu_pc h1v (s1.vm.cu - 1) s1.vm.pc) t sv (st.vm.pc + 2)
            exact irState_setReg_valid (irStateValid_with_cu_pc h2v (s2.vm.cu - 1) s2.vm.pc) dst res (st.vm.pc + 3)
          have hs3_eq : s3.vm = stSup'.vm.setReg t sv := by
            have hcu3 : ((st.vm.cu - 1) - 1) - 1 = st.vm.cu - Int64.ofInt 3 := int64_sub3 st.vm.cu
            have hset : ((st.vm.setReg t iv).setReg t sv).setReg dst res = (st.vm.setReg dst res).setReg t sv := by
              rw [vmState_setReg_overwrite, vmState_setReg_comm _ t dst sv res htd]
            have hregs := congrArg VmState.regs hset
            simp only [VmState.setReg] at hregs
            simp only [s3, s2, s1, stSup', IrState.setReg, VmState.setReg, hcu3, hregs]
          apply cont_finish_dead_temp prog (superInsnPass prog) sys (n - 2) stSup' s3 hvSup' hvOrig'
            (hih (n - 2) stSup' (by omega) hvSup' hwfSup')
          rw [hs3_eq]
          exact eqExcept_dead_temp_at (liveRegsBefore prog) (st.vm.pc + 3) stSup'.vm t sv hdead
      · -- Shape C: `mov dst, idx; lsh dst, sh; add dst, base` (`dst ≠ base`)
        simp only [hshapeB, Bool.false_eq_true, ↓reduceIte] at h3
        split at h3
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h3
          obtain ⟨rfl, _⟩ := h3
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨ht11, ht1⟩, hdt⟩, hne_rb⟩ := hc
          subst t1; subst t
          let iv := st.vm.getReg regIdx
          let bv := st.vm.getReg rhs
          let sv := iv <<< UInt64.ofNat sh
          let res := evalShiftAdd64 bv iv sh
          let s1 := ({ st with vm := { st.vm with cu := st.vm.cu - 1 } }).setReg dst iv (st.vm.pc + 1)
          let s2 := ({ s1 with vm := { s1.vm with cu := s1.vm.cu - 1 } }).setReg dst sv (st.vm.pc + 2)
          let s3 := ({ s2 with vm := { s2.vm with cu := s2.vm.cu - 1 } }).setReg dst res (st.vm.pc + 3)
          let ch : Nat → IrState | 0 => st | 1 => s1 | 2 => s2 | _ => s3
          have hd_lt : dst.toNat < st.vm.regs.size := hreg_lt dst ht11
          have hs1_d : s1.vm.getReg dst = iv := vmState_getReg_setReg_self _ dst iv hd_lt
          have hs2_d : s2.vm.getReg dst = sv := by
            simp only [s2, s1, IrState.setReg]
            exact vmState_getReg_setReg_self _ dst sv (by simp [VmState.setReg, array_set_bang_size, hd_lt])
          have hs2_b : s2.vm.getReg rhs = bv := by
            simp only [s2, s1, IrState.setReg, VmState.getReg, VmState.setReg]
            have hneN : rhs.toNat ≠ dst.toNat := fun h => hne_rb (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
            rw [getElem_bang_set_bang_ne _ dst.toNat rhs.toNat sv hneN,
                getElem_bang_set_bang_ne _ dst.toNat rhs.toNat iv hneN]; rfl
          apply pureChain_sim prog (superInsnPass prog) sys 3 n (by omega) (by omega) dst res st hcu
            (stepSuper_at_some (superInsnPass prog) sys st _ hcu (by simp [superInsnPass]; omega) hsup) ch rfl
          · intro j hj hncu
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
            · exact stepIr_alu64Reg_total prog sys st .mov dst regIdx iv hncu (by omega) h0 rfl
            · exact stepIr_alu64Imm_total prog sys s1 .lsh dst (Int32.ofNat sh) sv hncu (by simp only [s1, IrState.setReg]; omega) h1
                (by rw [hs1_d]; simp [evalAlu64, sext32To64_ofNat_and_63 sh (by omega), sv])
            · exact stepIr_alu64Reg_total prog sys s2 .add dst rhs res hncu (by simp only [s2, IrState.setReg]; omega) h2
                (by rw [hs2_d, hs2_b]; simp only [evalAlu64, res, evalShiftAdd64, sv]; congr 1; apply UInt64.eq_of_toBitVec_eq; exact BitVec.add_comm _ _)
          · intro j hj
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
            · exact ⟨by simp [ch], by simp [ch, int64_sub_ofInt_zero], rfl, rfl⟩
            · exact ⟨rfl, rfl, rfl, rfl⟩
            · exact ⟨rfl, int64_sub2 st.vm.cu, rfl, rfl⟩
            · exact ⟨rfl, int64_sub3 st.vm.cu, rfl, rfl⟩
          · intro _ _
            let stSup' := ({ st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt 3 } }).setReg dst res (st.vm.pc + 3)
            have hvSup' : IrStateValid stSup' := irState_setReg_valid (irStateValid_with_cu_pc hv _ _) dst _ _
            have hwfSup' : RegsWf stSup'.vm := hregsWf_set _ dst _ hwf
            have hvOrig' : IrStateValid s3 := by
              have h1v : IrStateValid s1 := irState_setReg_valid (irStateValid_with_cu_pc hv (st.vm.cu - 1) st.vm.pc) dst iv (st.vm.pc + 1)
              have h2v : IrStateValid s2 := irState_setReg_valid (irStateValid_with_cu_pc h1v (s1.vm.cu - 1) s1.vm.pc) dst sv (st.vm.pc + 2)
              exact irState_setReg_valid (irStateValid_with_cu_pc h2v (s2.vm.cu - 1) s2.vm.pc) dst res (st.vm.pc + 3)
            have hs3_eq : s3.vm = stSup'.vm := by
              have hcu3 : ((st.vm.cu - 1) - 1) - 1 = st.vm.cu - Int64.ofInt 3 := int64_sub3 st.vm.cu
              have hset : ((st.vm.setReg dst iv).setReg dst sv).setReg dst res = st.vm.setReg dst res := by
                rw [vmState_setReg_overwrite, vmState_setReg_overwrite]
              have hregs := congrArg VmState.regs hset
              simp only [VmState.setReg] at hregs
              simp only [s3, s2, s1, stSup', IrState.setReg, VmState.setReg, hcu3, hregs]
            exact cont_finish_dead_temp prog (superInsnPass prog) sys (n - 2) stSup' s3 hvSup' hvOrig'
              (hih (n - 2) stSup' (by omega) hvSup' hwfSup') (EqExcept.of_eq hs3_eq.symm)
        · cases h3
    · cases h3
  · -- Shape A (2-slot): `lsh regIdx, sh; add dst, regIdx` (`regIdx` dead after!)
    split at hm
    · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      obtain ⟨hslots, _⟩ := hbd
      cases h0 : prog.ops[st.vm.pc]! with
      | none => simp [h0] at hm
      | some o0 =>
      cases h1 : prog.ops[st.vm.pc + 1]! with
      | none => simp [h0, h1] at hm
      | some o1 =>
      simp only [h0, h1] at hm
      obtain ⟨regIdx, immSh, rfl⟩ : ∃ regIdx immSh, o0 = .sbpf (.alu64Imm .lsh regIdx immSh) := by
        cases o0 with
        | sbpf i => cases i with | alu64Imm op a b => (cases op <;> first | exact ⟨a, b, rfl⟩ | simp at hm) | _ => simp at hm
        | _ => simp at hm
      obtain ⟨dst, regIdx2, rfl⟩ : ∃ dst regIdx2, o1 = .sbpf (.alu64Reg .add dst regIdx2) := by
        cases o1 with
        | sbpf i => cases i with | alu64Reg op a b => (cases op <;> first | exact ⟨a, b, rfl⟩ | simp at hm) | _ => simp at hm
        | _ => simp at hm
      simp only at hm
      split at hm
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨hi11, hd11⟩, hr2⟩, hdi⟩, hdead⟩ := hc
        subst regIdx2
        cases hsh : matchShiftImm immSh 5 with
        | none => simp [hsh] at hm
        | some sh =>
        simp only [hsh, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, _⟩ := hm
        obtain ⟨hsh1, hsh2, himmSh⟩ := matchShiftImm_spec (by omega) hsh
        subst himmSh
        let iv := st.vm.getReg regIdx
        let bv := st.vm.getReg dst
        let sv := iv <<< UInt64.ofNat sh
        let res := evalShiftAdd64 bv iv sh
        let s1 := ({ st with vm := { st.vm with cu := st.vm.cu - 1 } }).setReg regIdx sv (st.vm.pc + 1)
        let s2 := ({ s1 with vm := { s1.vm with cu := s1.vm.cu - 1 } }).setReg dst res (st.vm.pc + 2)
        let ch : Nat → IrState | 0 => st | 1 => s1 | _ => s2
        have hi_lt : regIdx.toNat < st.vm.regs.size := hreg_lt regIdx hi11
        have hs1_i : s1.vm.getReg regIdx = sv := vmState_getReg_setReg_self _ regIdx sv hi_lt
        have hs1_d : s1.vm.getReg dst = bv := by
          simp only [s1, IrState.setReg]
          exact vmState_getReg_setReg_ne _ regIdx dst sv hdi
        apply pureChain_sim prog (superInsnPass prog) sys 2 n (by omega) (by omega) dst res st hcu
          (stepSuper_at_some (superInsnPass prog) sys st _ hcu (by simp [superInsnPass]; omega) hsup) ch rfl
        · intro j hj hncu
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
          · exact stepIr_alu64Imm_total prog sys st .lsh regIdx (Int32.ofNat sh) sv hncu (by omega) h0
              (by simp [evalAlu64, sext32To64_ofNat_and_63 sh (by omega), iv, sv])
          · exact stepIr_alu64Reg_total prog sys s1 .add dst regIdx res hncu (by simp only [s1, IrState.setReg]; omega) h1
              (by rw [hs1_d, hs1_i]; rfl)
        · intro j hj
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
          · exact ⟨by simp [ch], by simp [ch, int64_sub_ofInt_zero], rfl, rfl⟩
          · exact ⟨rfl, rfl, rfl, rfl⟩
          · exact ⟨rfl, int64_sub2 st.vm.cu, rfl, rfl⟩
        · intro _ _
          let stSup' := ({ st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt 2 } }).setReg dst res (st.vm.pc + 2)
          have hvSup' : IrStateValid stSup' := irState_setReg_valid (irStateValid_with_cu_pc hv _ _) dst _ _
          have hwfSup' : RegsWf stSup'.vm := hregsWf_set _ dst _ hwf
          have hvOrig' : IrStateValid s2 :=
            irState_setReg_valid (irStateValid_with_cu_pc (irState_setReg_valid (irStateValid_with_cu_pc hv _ _) regIdx sv (st.vm.pc + 1)) _ _) dst res (st.vm.pc + 2)
          have hs2_eq : s2.vm = stSup'.vm.setReg regIdx sv := by
            have hcu2 : (st.vm.cu - 1) - 1 = st.vm.cu - Int64.ofInt 2 := int64_sub_ofInt_step st.vm.cu 1
            have hset : (st.vm.setReg regIdx sv).setReg dst res = (st.vm.setReg dst res).setReg regIdx sv :=
              vmState_setReg_comm _ regIdx dst sv res (Ne.symm hdi)
            have hregs := congrArg VmState.regs hset
            simp only [VmState.setReg] at hregs
            simp only [s2, s1, stSup', IrState.setReg, VmState.setReg, hcu2, hregs]
          apply cont_finish_dead_temp prog (superInsnPass prog) sys (n - 1) stSup' s2 hvSup' hvOrig'
            (hih (n - 1) stSup' (by omega) hvSup' hwfSup')
          rw [hs2_eq]
          exact eqExcept_dead_temp_at (liveRegsBefore prog) (st.vm.pc + 2) stSup'.vm regIdx sv hdead
      · cases hm
    · cases hm

/-- Shared helper discharging `stepLoadPair` vs 2 slow-equivalent sequential `stepIr` loads. -/
private theorem loadPair_core_sim (prog : IrProg) (sys : SyscallHandler)
    (n : Nat) (st stW : IrState) (dst1 dst2 base : Reg) (off1 off2 : Int16) (isStack : Bool)
    (hvW : IrStateValid stW) (hwf : RegsWf st.vm) (hcu : ¬ (st.vm.cu ≤ 0))
    (hvmW : stW.vm = st.vm)
    (hne_db : dst1 ≠ base)
    (hstep_sup : stepSuper (superInsnPass prog) sys st = stepLoadPair dst1 dst2 base off1 off2 isStack stW)
    (hstep0 : stepIr prog sys st =
      match st.vm.mem.load .b8 (st.vm.getReg base + sextInt64 off1.toInt) with
      | none => .halt .accessViolation { st.vm with cu := st.vm.cu - 1 }
      | some v1 => .cont ({ stW with vm := { st.vm with cu := st.vm.cu - 1 } }.setReg dst1 v1 (st.vm.pc + 1)))
    (hstep1 : ∀ (v1 : UInt64),
      let s1 := ({ stW with vm := { st.vm with cu := st.vm.cu - 1 } }).setReg dst1 v1 (st.vm.pc + 1)
      ¬ (s1.vm.cu ≤ 0) →
      stepIr prog sys s1 =
        match st.vm.mem.load .b8 (st.vm.getReg base + sextInt64 off2.toInt) with
        | none => .halt .accessViolation { s1.vm with cu := s1.vm.cu - 1 }
        | some v2 => .cont ({ s1 with vm := { s1.vm with cu := s1.vm.cu - 1 } }.setReg dst2 v2 (st.vm.pc + 2)))
    (hisStack : isStack = true → base = 10)
    (hih : ∀ (m : Nat) (st' : IrState), m ≤ n → IrStateValid st' → RegsWf st'.vm →
      OutcomeObsEq (runSuperState (superInsnPass prog) sys m st') (runIrState prog sys m st')) :
    OutcomeObsEq (runSuperState (superInsnPass prog) sys (n + 1) st) (runIrState prog sys (n + 1) st) := by
  have hregsWf_set : ∀ (vm : VmState) (r : Reg) (v : UInt64), RegsWf vm → RegsWf (vm.setReg r v) := by
    intro vm r v h; simpa [RegsWf, VmState.setReg, array_set_bang_size] using h
  have hvW1 : IrStateValid { stW with vm := { stW.vm with cu := stW.vm.cu - 1 } } :=
    irStateValid_with_cu_pc hvW (stW.vm.cu - 1) stW.vm.pc
  have hpair_slow :
      (if isStack then execFastStackLoadPair64 { stW.vm with cu := stW.vm.cu - 1 } stW.stackWin off1 off2
       else execFastLoadPair64 { stW.vm with cu := stW.vm.cu - 1 } stW.win base off1 off2) =
      slowLoadPair64 st.vm.mem (st.vm.getReg base) off1 off2 := by
    cases his : isStack with
    | true =>
      have hb10 := hisStack his; subst hb10
      simp only [↓reduceIte]
      rw [execFastStackLoadPair64_eq_slow _ _ hvW1.2, hvmW]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [execFastLoadPair64_eq_slow _ _ hvW1.1, hvmW]; rfl
  unfold runSuperState
  rw [hstep_sup]
  unfold stepLoadPair
  dsimp only
  rw [hpair_slow, runIrState, hstep0]
  unfold slowLoadPair64
  cases hl1 : st.vm.mem.load .b8 (st.vm.getReg base + sextInt64 off1.toInt) with
  | none =>
    simp only [hvmW]
    exact OutcomeObsEq.refl _
  | some v1 =>
    dsimp only
    let s1 := ({ stW with vm := { st.vm with cu := st.vm.cu - 1 } }).setReg dst1 v1 (st.vm.pc + 1)
    cases hl2 : st.vm.mem.load .b8 (st.vm.getReg base + sextInt64 off2.toInt) with
    | none =>
      by_cases hcu1 : ({ stW.vm with cu := stW.vm.cu - 1 } : VmState).cu ≤ 0
      · have hcu1' : s1.vm.cu ≤ 0 := by simpa [s1, IrState.setReg, VmState.setReg, hvmW] using hcu1
        simp only [hcu1, ↓reduceIte]
        cases n with
        | zero =>
          simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, runIrState, hvmW]
          exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => nomatch h⟩
        | succ m =>
          have hst1_halt : stepIr prog sys s1 = .halt .outOfCompute s1.vm := by
            unfold stepIr; simp only [hcu1', ↓reduceIte]
          dsimp only [s1] at hst1_halt
          simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, runIrState, hvmW]
          rw [hst1_halt]
          exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => nomatch h⟩
      · have hcu1' : ¬ (s1.vm.cu ≤ 0) := by simpa [s1, IrState.setReg, VmState.setReg, hvmW] using hcu1
        simp only [hcu1, ↓reduceIte]
        cases n with
        | zero =>
          simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, runIrState, hvmW]
          exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => nomatch h⟩
        | succ m =>
          simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, runIrState]
          have hs1 := hstep1 v1 hcu1'
          rw [hl2] at hs1
          rw [hs1, hvmW]
          exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => nomatch h⟩
    | some v2 =>
      by_cases hcu1 : ({ stW.vm with cu := stW.vm.cu - 1 } : VmState).cu ≤ 0
      · have hcu1' : s1.vm.cu ≤ 0 := by simpa [s1, IrState.setReg, VmState.setReg, hvmW] using hcu1
        simp only [hcu1, ↓reduceIte]
        cases n with
        | zero =>
          simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, runIrState, hvmW]
          exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => nomatch h⟩
        | succ m =>
          have hst1_halt : stepIr prog sys s1 = .halt .outOfCompute s1.vm := by
            unfold stepIr; simp only [hcu1', ↓reduceIte]
          dsimp only [s1] at hst1_halt
          simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, runIrState, hvmW]
          rw [hst1_halt]
          exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => nomatch h⟩
      · have hcu1' : ¬ (s1.vm.cu ≤ 0) := by simpa [s1, IrState.setReg, VmState.setReg, hvmW] using hcu1
        simp only [hcu1, ↓reduceIte]
        cases n with
        | zero =>
          simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, runIrState, hvmW]
          exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => nomatch h⟩
        | succ m =>
          simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, show m + 1 - 1 = m by omega, runIrState]
          have hs1 := hstep1 v1 hcu1'
          rw [hl2] at hs1
          rw [hs1]
          let s2 := ({ s1 with vm := { s1.vm with cu := s1.vm.cu - 1 } }).setReg dst2 v2 (st.vm.pc + 2)
          have hv2 : IrStateValid s2 :=
            irState_setReg_valid (irStateValid_with_cu_pc (irState_setReg_valid (by simpa [hvmW] using hvW1) dst1 v1 _) _ _) dst2 v2 _
          have hwf2 : RegsWf s2.vm := hregsWf_set _ dst2 _ (hregsWf_set _ dst1 _ hwf)
          have heq_s2 :
              (({ ({ stW with vm := { stW.vm with cu := stW.vm.cu - 1 } }.setReg dst1 v1 (stW.vm.pc + 1)) with
                vm := { ({ stW with vm := { stW.vm with cu := stW.vm.cu - 1 } }.setReg dst1 v1 (stW.vm.pc + 1)).vm with
                        cu := ({ stW with vm := { stW.vm with cu := stW.vm.cu - 1 } }.setReg dst1 v1 (stW.vm.pc + 1)).vm.cu - 1 } }).setReg dst2 v2 (stW.vm.pc + 2)) = s2 := by
            simp only [s2, s1, hvmW]
          rw [heq_s2]
          exact hih m s2 (by omega) hv2 hwf2

/-- Shared helper discharging `stepStorePair` vs 2 slow-equivalent sequential `stepIr` stores. -/
private theorem storePair_core_sim (prog : IrProg) (sys : SyscallHandler)
    (n : Nat) (st stW : IrState) (base src1 src2 : Reg) (off1 off2 : Int16) (isStack : Bool)
    (hvW : IrStateValid stW) (hwf : RegsWf st.vm) (hcu : ¬ (st.vm.cu ≤ 0))
    (hvmW : stW.vm = st.vm)
    (hstep_sup : stepSuper (superInsnPass prog) sys st = stepStorePair base src1 src2 off1 off2 isStack stW)
    (hstep0 : stepIr prog sys st =
      match st.vm.mem.store .b8 (st.vm.getReg base + sextInt64 off1.toInt) (st.vm.getReg src1) with
      | none => .halt .accessViolation { st.vm with cu := st.vm.cu - 1 }
      | some mem1 => .cont { stW with vm := { st.vm with cu := st.vm.cu - 1, mem := mem1, pc := st.vm.pc + 1 } })
    (hstep1 : ∀ (mem1 : GuestMem),
      st.vm.mem.store .b8 (st.vm.getReg base + sextInt64 off1.toInt) (st.vm.getReg src1) = some mem1 →
      let s1 : IrState := { stW with vm := { st.vm with cu := st.vm.cu - 1, mem := mem1, pc := st.vm.pc + 1 } }
      ¬ (s1.vm.cu ≤ 0) →
      stepIr prog sys s1 =
        match mem1.store .b8 (st.vm.getReg base + sextInt64 off2.toInt) (st.vm.getReg src2) with
        | none => .halt .accessViolation { s1.vm with cu := s1.vm.cu - 1 }
        | some mem2 => .cont { s1 with vm := { s1.vm with cu := s1.vm.cu - 1, mem := mem2, pc := st.vm.pc + 2 } })
    (hisStack : isStack = true → base = 10)
    (hih : ∀ (m : Nat) (st' : IrState), m ≤ n → IrStateValid st' → RegsWf st'.vm →
      OutcomeObsEq (runSuperState (superInsnPass prog) sys m st') (runIrState prog sys m st')) :
    OutcomeObsEq (runSuperState (superInsnPass prog) sys (n + 1) st) (runIrState prog sys (n + 1) st) := by
  have hvW1 : IrStateValid { stW with vm := { stW.vm with cu := stW.vm.cu - 1 } } :=
    irStateValid_with_cu_pc hvW (stW.vm.cu - 1) stW.vm.pc
  have hpair_slow :
      (if isStack then execFastStackStorePair64 { stW.vm with cu := stW.vm.cu - 1 } stW.stackWin off1 off2
          (({ stW.vm with cu := stW.vm.cu - 1 } : VmState).getReg src1)
          (({ stW.vm with cu := stW.vm.cu - 1 } : VmState).getReg src2)
       else execFastStorePair64 { stW.vm with cu := stW.vm.cu - 1 } stW.win base off1 off2
          (({ stW.vm with cu := stW.vm.cu - 1 } : VmState).getReg src1)
          (({ stW.vm with cu := stW.vm.cu - 1 } : VmState).getReg src2)) =
      slowStorePair64 st.vm.mem (st.vm.getReg base) off1 off2 (st.vm.getReg src1) (st.vm.getReg src2) := by
    cases his : isStack with
    | true =>
      have hb10 := hisStack his; subst hb10
      simp only [↓reduceIte]
      rw [execFastStackStorePair64_eq_slow _ _ hvW1.2, hvmW]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [execFastStorePair64_eq_slow _ _ hvW1.1, hvmW]; rfl
  unfold runSuperState
  rw [hstep_sup]
  unfold stepStorePair
  dsimp only
  rw [hpair_slow, runIrState, hstep0]
  unfold slowStorePair64
  cases hs1 : st.vm.mem.store .b8 (st.vm.getReg base + sextInt64 off1.toInt) (st.vm.getReg src1) with
  | none =>
    simp only [hvmW]
    exact OutcomeObsEq.refl _
  | some mem1 =>
    dsimp only
    let s1 : IrState := { stW with vm := { st.vm with cu := st.vm.cu - 1, mem := mem1, pc := st.vm.pc + 1 } }
    cases hs2 : mem1.store .b8 (st.vm.getReg base + sextInt64 off2.toInt) (st.vm.getReg src2) with
    | none =>
      by_cases hcu1 : ({ stW.vm with cu := stW.vm.cu - 1 } : VmState).cu ≤ 0
      · have hcu1' : s1.vm.cu ≤ 0 := by simpa [s1, hvmW] using hcu1
        simp only [hcu1, ↓reduceIte]
        cases n with
        | zero => simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, runIrState, hvmW]; exact OutcomeObsEq.refl _
        | succ m =>
          have hst1_halt : stepIr prog sys s1 = .halt .outOfCompute s1.vm := by
            unfold stepIr; simp only [hcu1', ↓reduceIte]
          dsimp only [s1] at hst1_halt
          simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, runIrState, hvmW]
          rw [hst1_halt]; exact OutcomeObsEq.refl _
      · have hcu1' : ¬ (s1.vm.cu ≤ 0) := by simpa [s1, hvmW] using hcu1
        simp only [hcu1, ↓reduceIte]
        cases n with
        | zero => simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, runIrState, hvmW]; exact OutcomeObsEq.refl _
        | succ m =>
          simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, runIrState]
          have hst1 := hstep1 mem1 hs1 hcu1'
          rw [hs2] at hst1
          rw [hst1, hvmW]; exact OutcomeObsEq.refl _
    | some mem2 =>
      by_cases hcu1 : ({ stW.vm with cu := stW.vm.cu - 1 } : VmState).cu ≤ 0
      · have hcu1' : s1.vm.cu ≤ 0 := by simpa [s1, hvmW] using hcu1
        simp only [hcu1, ↓reduceIte]
        cases n with
        | zero => simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, runIrState, hvmW]; exact OutcomeObsEq.refl _
        | succ m =>
          have hst1_halt : stepIr prog sys s1 = .halt .outOfCompute s1.vm := by
            unfold stepIr; simp only [hcu1', ↓reduceIte]
          dsimp only [s1] at hst1_halt
          simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, runIrState, hvmW]
          rw [hst1_halt]; exact OutcomeObsEq.refl _
      · have hcu1' : ¬ (s1.vm.cu ≤ 0) := by simpa [s1, hvmW] using hcu1
        simp only [hcu1, ↓reduceIte]
        cases n with
        | zero => simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, runIrState, hvmW]; exact OutcomeObsEq.refl _
        | succ m =>
          simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, show m + 1 - 1 = m by omega, runIrState]
          have hst1 := hstep1 mem1 hs1 hcu1'
          rw [hs2] at hst1
          rw [hst1]
          let s2 : IrState := { stW with vm := { st.vm with cu := st.vm.cu - 1 - 1, mem := mem2, pc := st.vm.pc + 2 } }
          have hvW1' : IrStateValid { stW with vm := { st.vm with cu := st.vm.cu - 1 } } := by
            simpa [hvmW] using hvW1
          have hv1 : IrStateValid s1 :=
            irStateValid_with_mem hvW1' (st.vm.pc + 1) (memLayoutEq_guestMem_store hs1)
          have hv2 : IrStateValid s2 :=
            irStateValid_with_mem (irStateValid_with_cu_pc hv1 (s1.vm.cu - 1) s1.vm.pc) (st.vm.pc + 2) (memLayoutEq_guestMem_store hs2)
          have hwf2 : RegsWf s2.vm := hwf
          have heq_s2 : ({ stW with vm := { ({ stW.vm with cu := stW.vm.cu - 1 } : VmState) with
              cu := ({ stW.vm with cu := stW.vm.cu - 1 } : VmState).cu - 1, mem := mem2, pc := stW.vm.pc + 2 } }) = s2 := by
            simp only [s2, hvmW]
          rw [heq_s2]
          exact hih m s2 (by omega) hv2 hwf2

/-- **Idiom 5 Universal Simulation (`tryMatchPairMem_sim`):** -/
private theorem tryMatchPairMem_sim (prog : IrProg) (sys : SyscallHandler)
    (n : Nat) (st : IrState) (sup : SuperOp) (skip : Nat)
    (hv : IrStateValid st) (hwf : RegsWf st.vm) (hcu : ¬ (st.vm.cu ≤ 0))
    (hm : tryMatchPairMem prog st.vm.pc = some (sup, skip))
    (hsup : (superInsnPass prog).ops[st.vm.pc]! = some sup)
    (hih : ∀ (m : Nat) (st' : IrState), m ≤ n → IrStateValid st' → RegsWf st'.vm →
      OutcomeObsEq (runSuperState (superInsnPass prog) sys m st') (runIrState prog sys m st')) :
    OutcomeObsEq (runSuperState (superInsnPass prog) sys (n + 1) st) (runIrState prog sys (n + 1) st) := by
  have hv1 : IrStateValid { st with vm := { st.vm with cu := st.vm.cu - 1 } } :=
    irStateValid_with_cu_pc hv (st.vm.cu - 1) st.vm.pc
  unfold tryMatchPairMem at hm
  split at hm
  · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
    obtain ⟨hslots, _⟩ := hbd
    cases h0 : prog.ops[st.vm.pc]! with
    | none => simp [h0] at hm
    | some o0 =>
    cases h1 : prog.ops[st.vm.pc + 1]! with
    | none => simp [h0, h1] at hm
    | some o1 =>
    simp only [h0, h1] at hm
    cases o0 with
    | fastMemLoad w1 dst1 base1 off1 =>
      cases w1 <;> (try simp at hm)
      cases o1 with
      | fastMemLoad w2 dst2 base2 off2 =>
        cases w2 <;> (try simp at hm)
        obtain ⟨⟨⟨⟨⟨⟨hb, hd1⟩, hd2⟩, hne_db⟩, hne_dd⟩, hoff⟩, hsupEq, _⟩ := hm
        subst base2; subst hsupEq
        apply loadPair_core_sim prog sys n st st dst1 dst2 base1 off1 off2 false hv hwf hcu rfl hne_db
          (stepSuper_at_some (superInsnPass prog) sys st _ hcu (by simp [superInsnPass]; omega) hsup)
        · unfold stepIr
          simp only [hcu, show ¬ (st.vm.pc ≥ prog.numSlots) by omega, h0, ↓reduceIte, stepFastMemOp]
          rw [fastMemLoad_eq_slow _ _ hv1.1]; rfl
        · intro v1 s1 hcu1
          have hvs1 : IrStateValid s1 := irState_setReg_valid hv1 dst1 v1 (st.vm.pc + 1)
          have hvs1' : IrStateValid { s1 with vm := { regs := s1.vm.regs, pc := st.vm.pc + 1, cu := s1.vm.cu - 1, frames := s1.vm.frames, mem := s1.vm.mem } } :=
            irStateValid_with_cu_pc hvs1 (s1.vm.cu - 1) (st.vm.pc + 1)
          have hgb : ({ regs := s1.vm.regs, pc := st.vm.pc + 1, cu := s1.vm.cu - 1, frames := s1.vm.frames, mem := s1.vm.mem } : VmState).getReg base1 = st.vm.getReg base1 := by
            change s1.vm.getReg base1 = st.vm.getReg base1
            exact vmState_getReg_setReg_ne _ dst1 base1 v1 (Ne.symm hne_db)
          unfold stepIr
          simp only [hcu1, show s1.vm.pc = st.vm.pc + 1 from rfl,
            show ¬ (st.vm.pc + 1 ≥ prog.numSlots) by omega, h1, ↓reduceIte, stepFastMemOp]
          rw [fastMemLoad_eq_slow _ _ hvs1'.1, hgb]
          simp only [show st.vm.pc + 1 + 1 = st.vm.pc + 2 by omega]; rfl
        · intro hc; cases hc
        · exact hih
      | _ => simp at hm
    | checkedWindow wbase minOff span wr body =>
      cases body with
      | load w1 dst1 base1 off1 =>
        cases w1 <;> (try simp at hm)
        cases o1 with
        | fastMemLoad w2 dst2 base2 off2 =>
          cases w2 <;> (try simp at hm)
          obtain ⟨⟨⟨⟨⟨⟨hb, hd1⟩, hd2⟩, hne_db⟩, hne_dd⟩, hoff⟩, hsupEq, _⟩ := hm
          subst base2; subst hsupEq
          let stW : IrState := { st with win := checkWindow st.vm.mem wbase (st.vm.getReg wbase) minOff span wr }
          have hvW : IrStateValid stW := ⟨fun lw hlw => checkWindow_valid st.vm wbase minOff span wr hlw, hv.2⟩
          have hvW1 : IrStateValid { stW with vm := { st.vm with cu := st.vm.cu - 1 } } :=
            irStateValid_with_cu_pc hvW _ _
          apply loadPair_core_sim prog sys n st stW dst1 dst2 base1 off1 off2 false hvW hwf hcu rfl hne_db
            (stepSuper_at_some (superInsnPass prog) sys st _ hcu (by simp [superInsnPass]; omega) hsup)
          · unfold stepIr
            simp only [hcu, show ¬ (st.vm.pc ≥ prog.numSlots) by omega, h0, ↓reduceIte, stepFastMemOp]
            have hw0 : checkWindow { st.vm with cu := st.vm.cu - 1 }.mem wbase (({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg wbase) minOff span wr = stW.win := rfl
            rw [hw0, fastMemLoad_eq_slow _ _ hvW1.1]; rfl
          · intro v1 s1 hcu1
            have hvs1 : IrStateValid s1 := irState_setReg_valid hvW1 dst1 v1 (st.vm.pc + 1)
            have hvs1' : IrStateValid { s1 with vm := { regs := s1.vm.regs, pc := st.vm.pc + 1, cu := s1.vm.cu - 1, frames := s1.vm.frames, mem := s1.vm.mem } } :=
              irStateValid_with_cu_pc hvs1 (s1.vm.cu - 1) (st.vm.pc + 1)
            have hgb : ({ regs := s1.vm.regs, pc := st.vm.pc + 1, cu := s1.vm.cu - 1, frames := s1.vm.frames, mem := s1.vm.mem } : VmState).getReg base1 = st.vm.getReg base1 := by
              change s1.vm.getReg base1 = st.vm.getReg base1
              exact vmState_getReg_setReg_ne _ dst1 base1 v1 (Ne.symm hne_db)
            unfold stepIr
            simp only [hcu1, show s1.vm.pc = st.vm.pc + 1 from rfl,
              show ¬ (st.vm.pc + 1 ≥ prog.numSlots) by omega, h1, ↓reduceIte, stepFastMemOp]
            rw [fastMemLoad_eq_slow _ _ hvs1'.1, hgb]
            simp only [show st.vm.pc + 1 + 1 = st.vm.pc + 2 by omega]; rfl
          · intro hc; cases hc
          · exact hih
        | _ => simp at hm
      | storeReg w1 base1 src1 off1 =>
        cases w1 <;> (try simp at hm)
        cases o1 with
        | fastMemStoreReg w2 base2 src2 off2 =>
          cases w2 <;> (try simp at hm)
          obtain ⟨⟨hb, hoff⟩, hsupEq, _⟩ := hm
          subst base2; subst hsupEq
          let stW : IrState := { st with win := checkWindow st.vm.mem wbase (st.vm.getReg wbase) minOff span wr }
          have hvW : IrStateValid stW := ⟨fun lw hlw => checkWindow_valid st.vm wbase minOff span wr hlw, hv.2⟩
          have hvW1 : IrStateValid { stW with vm := { st.vm with cu := st.vm.cu - 1 } } :=
            irStateValid_with_cu_pc hvW _ _
          apply storePair_core_sim prog sys n st stW base1 src1 src2 off1 off2 false hvW hwf hcu rfl
            (stepSuper_at_some (superInsnPass prog) sys st _ hcu (by simp [superInsnPass]; omega) hsup)
          · unfold stepIr
            simp only [hcu, show ¬ (st.vm.pc ≥ prog.numSlots) by omega, h0, ↓reduceIte, stepFastMemOp]
            have hw0 : checkWindow { st.vm with cu := st.vm.cu - 1 }.mem wbase (({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg wbase) minOff span wr = stW.win := rfl
            rw [hw0, fastMemStore_eq_slow _ _ hvW1.1]; rfl
          · intro mem1 hst1 s1 hcu1
            have hvs1 : IrStateValid s1 :=
              irStateValid_with_mem hvW1 (st.vm.pc + 1) (memLayoutEq_guestMem_store hst1)
            have hvs1' : IrStateValid { s1 with vm := { regs := s1.vm.regs, pc := st.vm.pc + 1, cu := s1.vm.cu - 1, frames := s1.vm.frames, mem := s1.vm.mem } } :=
              irStateValid_with_cu_pc hvs1 (s1.vm.cu - 1) (st.vm.pc + 1)
            unfold stepIr
            simp only [hcu1, show s1.vm.pc = st.vm.pc + 1 from rfl,
              show ¬ (st.vm.pc + 1 ≥ prog.numSlots) by omega, h1, ↓reduceIte, stepFastMemOp]
            rw [fastMemStore_eq_slow _ _ hvs1'.1]
            simp only [show st.vm.pc + 1 + 1 = st.vm.pc + 2 by omega]; rfl
          · intro hc; cases hc
          · exact hih
        | _ => simp at hm
      | storeImm _ _ _ _ => simp at hm
    | fastStackLoad w1 dst1 off1 =>
      cases w1 <;> (try simp at hm)
      cases o1 with
      | fastStackLoad w2 dst2 off2 =>
        cases w2 <;> (try simp at hm)
        obtain ⟨⟨⟨⟨⟨hd1, hd2⟩, hne_d10⟩, hne_dd⟩, hoff⟩, hsupEq, _⟩ := hm
        subst hsupEq
        apply loadPair_core_sim prog sys n st st dst1 dst2 10 off1 off2 true hv hwf hcu rfl hne_d10
          (stepSuper_at_some (superInsnPass prog) sys st _ hcu (by simp [superInsnPass]; omega) hsup)
        · unfold stepIr
          simp only [hcu, show ¬ (st.vm.pc ≥ prog.numSlots) by omega, h0, ↓reduceIte]
          rw [fastStackLoad_eq_slow _ _ hv1.2]; rfl
        · intro v1 s1 hcu1
          have hvs1 : IrStateValid s1 := irState_setReg_valid hv1 dst1 v1 (st.vm.pc + 1)
          have hvs1' : IrStateValid { s1 with vm := { regs := s1.vm.regs, pc := st.vm.pc + 1, cu := s1.vm.cu - 1, frames := s1.vm.frames, mem := s1.vm.mem } } :=
            irStateValid_with_cu_pc hvs1 (s1.vm.cu - 1) (st.vm.pc + 1)
          have hgb : ({ regs := s1.vm.regs, pc := st.vm.pc + 1, cu := s1.vm.cu - 1, frames := s1.vm.frames, mem := s1.vm.mem } : VmState).getReg 10 = st.vm.getReg 10 := by
            change s1.vm.getReg 10 = st.vm.getReg 10
            exact vmState_getReg_setReg_ne _ dst1 10 v1 (Ne.symm hne_d10)
          unfold stepIr
          simp only [hcu1, show s1.vm.pc = st.vm.pc + 1 from rfl,
            show ¬ (st.vm.pc + 1 ≥ prog.numSlots) by omega, h1, ↓reduceIte]
          rw [fastStackLoad_eq_slow _ _ hvs1'.2, hgb]
          simp only [show st.vm.pc + 1 + 1 = st.vm.pc + 2 by omega]; rfl
        · intro _; rfl
        · exact hih
      | _ => simp at hm
    | fastMemStoreReg w1 base1 src1 off1 =>
      cases w1 <;> (try simp at hm)
      cases o1 with
      | fastMemStoreReg w2 base2 src2 off2 =>
        cases w2 <;> (try simp at hm)
        obtain ⟨⟨hb, hoff⟩, hsupEq, _⟩ := hm
        subst base2; subst hsupEq
        apply storePair_core_sim prog sys n st st base1 src1 src2 off1 off2 false hv hwf hcu rfl
          (stepSuper_at_some (superInsnPass prog) sys st _ hcu (by simp [superInsnPass]; omega) hsup)
        · unfold stepIr
          simp only [hcu, show ¬ (st.vm.pc ≥ prog.numSlots) by omega, h0, ↓reduceIte, stepFastMemOp]
          rw [fastMemStore_eq_slow _ _ hv1.1]; rfl
        · intro mem1 hst1 s1 hcu1
          have hvs1 : IrStateValid s1 :=
            irStateValid_with_mem hv1 (st.vm.pc + 1) (memLayoutEq_guestMem_store hst1)
          have hvs1' : IrStateValid { s1 with vm := { regs := s1.vm.regs, pc := st.vm.pc + 1, cu := s1.vm.cu - 1, frames := s1.vm.frames, mem := s1.vm.mem } } :=
            irStateValid_with_cu_pc hvs1 (s1.vm.cu - 1) (st.vm.pc + 1)
          unfold stepIr
          simp only [hcu1, show s1.vm.pc = st.vm.pc + 1 from rfl,
            show ¬ (st.vm.pc + 1 ≥ prog.numSlots) by omega, h1, ↓reduceIte, stepFastMemOp]
          rw [fastMemStore_eq_slow _ _ hvs1'.1]
          simp only [show st.vm.pc + 1 + 1 = st.vm.pc + 2 by omega]; rfl
        · intro hc; cases hc
        · exact hih
      | _ => simp at hm
    | fastStackStoreReg w1 src1 off1 =>
      cases w1 <;> (try simp at hm)
      cases o1 with
      | fastStackStoreReg w2 src2 off2 =>
        cases w2 <;> (try simp at hm)
        obtain ⟨hoff, hsupEq, _⟩ := hm
        subst hsupEq
        apply storePair_core_sim prog sys n st st 10 src1 src2 off1 off2 true hv hwf hcu rfl
          (stepSuper_at_some (superInsnPass prog) sys st _ hcu (by simp [superInsnPass]; omega) hsup)
        · unfold stepIr
          simp only [hcu, show ¬ (st.vm.pc ≥ prog.numSlots) by omega, h0, ↓reduceIte]
          rw [fastStackStore_eq_slow _ _ hv1.2]; rfl
        · intro mem1 hst1 s1 hcu1
          have hvs1 : IrStateValid s1 :=
            irStateValid_with_mem hv1 (st.vm.pc + 1) (memLayoutEq_guestMem_store hst1)
          have hvs1' : IrStateValid { s1 with vm := { regs := s1.vm.regs, pc := st.vm.pc + 1, cu := s1.vm.cu - 1, frames := s1.vm.frames, mem := s1.vm.mem } } :=
            irStateValid_with_cu_pc hvs1 (s1.vm.cu - 1) (st.vm.pc + 1)
          unfold stepIr
          simp only [hcu1, show s1.vm.pc = st.vm.pc + 1 from rfl,
            show ¬ (st.vm.pc + 1 ≥ prog.numSlots) by omega, h1, ↓reduceIte]
          rw [fastStackStore_eq_slow _ _ hvs1'.2]
          simp only [show st.vm.pc + 1 + 1 = st.vm.pc + 2 by omega]; rfl
        · intro _; rfl
        · exact hih
      | _ => simp at hm
    | _ => simp at hm
  · cases hm

/-! ### 3.3 Universal All-Programs Soundness Theorems (`superInsn_sound`, `optimizeSbpfSuper_sound`) -/

/-- **Universal Pass 4 Soundness (`superInsn_sound`):**
    For ALL `prog : IrProg`, ALL well-formed syscall handlers `sys`, ALL `fuel : Nat`, and
    ALL well-formed VM states `st`, executing `superInsnPass prog` produces the EXACT same
    observable outcome (`ExitCode`, `pc`, remaining Solana consensus `cu`, `frames`, `mem`,
    and return register `r0` on `.ok`) as `runIrFuel prog`! -/
theorem superInsn_sound (prog : IrProg) {sys : SyscallHandler} (hsys : SyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) :
    OutcomeObsEq (runSuperFuel (superInsnPass prog) sys fuel st) (runIrFuel prog sys fuel st) := by
  suffices hstrong : ∀ (bound fuel : Nat) (st : IrState),
      fuel ≤ bound → IrStateValid st → RegsWf st.vm →
      OutcomeObsEq (runSuperState (superInsnPass prog) sys fuel st) (runIrState prog sys fuel st) from
    hstrong fuel fuel { vm := st } (Nat.le_refl _) (irStateValid_init st) hwf
  intro bound
  induction bound with
  | zero =>
    intro fuel st hle _ _
    have h0 : fuel = 0 := by omega
    subst h0; simp [runSuperState, runIrState]; exact OutcomeObsEq.refl _
  | succ b ih =>
    intro fuel st hle hv hwf
    cases fuel with
    | zero => simp [runSuperState, runIrState]; exact OutcomeObsEq.refl _
    | succ n =>
      have hih : ∀ (m : Nat) (st' : IrState), m ≤ n → IrStateValid st' → RegsWf st'.vm →
          OutcomeObsEq (runSuperState (superInsnPass prog) sys m st') (runIrState prog sys m st') :=
        fun m st' hm hv' hwf' => ih m st' (by omega) hv' hwf'
      by_cases hcu : st.vm.cu ≤ 0
      · simp [runSuperState, runIrState, stepSuper, stepIr, hcu]; exact OutcomeObsEq.refl _
      · by_cases hpc : st.vm.pc ≥ prog.numSlots
        · simp [runSuperState, runIrState, stepSuper, stepIr, superInsnPass, hcu, hpc]
          exact OutcomeObsEq.refl _
        · rcases superInsnPass_slot_spec prog st.vm.pc with hbase | ⟨sup, skip, hm, hsup⟩
          · -- Unrewritten `.base` slot: identical single-step transition!
            cases hop : prog.ops[st.vm.pc]! with
            | none =>
              have hnone' : (superInsnPass prog).ops[st.vm.pc]! = none := by rw [hbase, hop]; rfl
              have hss : stepSuper (superInsnPass prog) sys st = .halt .invalidCallTarget st.vm := by
                unfold stepSuper
                simp only [hcu, show ¬ (st.vm.pc ≥ (superInsnPass prog).numSlots) by simp [superInsnPass]; omega, hnone', ↓reduceIte]
              have hsi : stepIr prog sys st = .halt .invalidCallTarget st.vm := by
                unfold stepIr; simp only [hcu, hpc, hop, ↓reduceIte]
              unfold runSuperState runIrState
              rw [hss, hsi]
              exact OutcomeObsEq.refl _
            | some op =>
              have hbase' : (superInsnPass prog).ops[st.vm.pc]! = some (.base op) := by rw [hbase, hop]; rfl
              have hstepS : stepSuper (superInsnPass prog) sys st = ofIrOutcome st (stepIr prog sys st) := by
                rw [stepSuper_at_some (superInsnPass prog) sys st (.base op) hcu (by simp [superInsnPass]; omega) hbase']
                exact stepBaseOp_eq_stepIr (superInsnPass prog) prog sys rfl rfl
                  (superInsnPass_isNone_eq prog) op st hcu hpc hop
              unfold runSuperState runIrState
              rw [hstepS]
              cases hst : stepIr prog sys st with
              | halt c vm => exact OutcomeObsEq.refl _
              | cont st' =>
                simp only [ofIrOutcome, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
                exact hih n st' (Nat.le_refl _) ((stepIr_preserves_valid prog sys hv).1 hst)
                  ((stepIr_preserves_regsWf prog hsys hwf).1 hst)
              | contFused2 st' =>
                simp only [ofIrOutcome]
                cases n with
                | zero => simp; exact OutcomeObsEq.refl _
                | succ m =>
                  simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, show m + 1 - 1 = m by omega]
                  exact hih m st' (by omega) ((stepIr_preserves_valid prog sys hv).2 hst)
                    ((stepIr_preserves_regsWf prog hsys hwf).2 hst)
          · -- Matched Kops superinstruction: dispatch to the matching idiom simulation lemma!
            unfold tryMatchSuperAt at hm
            cases h1 : tryMatchRot64 prog (liveRegsBefore prog) st.vm.pc with
            | some pair =>
              simp only [h1, Option.some.injEq] at hm; subst hm
              exact tryMatchRot64_sim prog sys n st sup skip hv hwf hcu h1 hsup hih
            | none =>
              simp only [h1] at hm
              cases h2 : tryMatchRot32 prog (liveRegsBefore prog) st.vm.pc with
              | some pair =>
                simp only [h2, Option.some.injEq] at hm; subst hm
                exact tryMatchRot32_sim prog sys n st sup skip hv hwf hcu h2 hsup hih
              | none =>
                simp only [h2] at hm
                cases h3 : tryMatchCsel64 prog st.vm.pc with
                | some pair =>
                  simp only [h3, Option.some.injEq] at hm; subst hm
                  exact tryMatchCsel64_sim prog sys n st sup skip hv hwf hcu h3 hsup hih
                | none =>
                  simp only [h3] at hm
                  cases h4 : tryMatchUbfx64 prog st.vm.pc with
                  | some pair =>
                    simp only [h4, Option.some.injEq] at hm; subst hm
                    exact tryMatchUbfx64_sim prog sys n st sup skip hv hwf hcu h4 hsup hih
                  | none =>
                    simp only [h4] at hm
                    cases h5 : tryMatchShiftAdd64 prog (liveRegsBefore prog) st.vm.pc with
                    | some pair =>
                      simp only [h5, Option.some.injEq] at hm; subst hm
                      exact tryMatchShiftAdd64_sim prog sys n st sup skip hv hwf hcu h5 hsup hih
                    | none =>
                      simp only [h5] at hm
                      exact tryMatchPairMem_sim prog sys n st sup skip hv hwf hcu hm hsup hih

/-- **Crown End-to-End 4-Pass Optimizer Soundness (`optimizeSbpfSuper_sound`):**
    For ALL sBPF `v0..v3` programs `prog : VerifiedProgram`, ALL well-formed syscall handlers
    `sys`, ALL `fuel : Nat`, and ALL architectural VM states `st`, executing
    `optimizeSbpf >>> superInsnPass` produces the EXACT same `ExitCode`, Solana `cu`,
    `GuestMem`, `frames`, `pc`, and `r0` (`OutcomeObsEq`) as `Sbpf.runFuel prog`! -/
theorem optimizeSbpfSuper_sound (prog : VerifiedProgram) {sys : SyscallHandler} (hsys : SyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) :
    OutcomeObsEq (runSuperFuel (optimizeSbpfSuper prog) sys fuel st) (Sbpf.runFuel prog sys fuel st) := by
  unfold optimizeSbpfSuper
  exact (superInsn_sound (optimizeSbpf prog) hsys fuel st hwf).trans
    (optimizeSbpf_sound prog hsys fuel st hwf)

/-- Explicit Solana consensus corollary for `optimizeSbpfSuper`. -/
theorem optimizeSbpfSuper_preserves_halt (prog : VerifiedProgram) {sys : SyscallHandler}
    (hsys : SyscallWf sys) (fuel : Nat) (st : VmState) (hwf : RegsWf st)
    {code : ExitCode} {sOrig : VmState}
    (hrun : Sbpf.runFuel prog sys fuel st = .halt code sOrig) :
    ∃ sOpt : VmState,
      runSuperFuel (optimizeSbpfSuper prog) sys fuel st = .halt code sOpt ∧
      sOpt.pc = sOrig.pc ∧
      sOpt.cu = sOrig.cu ∧
      sOpt.frames = sOrig.frames ∧
      sOpt.mem = sOrig.mem ∧
      (code = .ok → sOpt.getReg 0 = sOrig.getReg 0) := by
  have hobs := optimizeSbpfSuper_sound prog hsys fuel st hwf
  rw [hrun] at hobs
  cases hopt : runSuperFuel (optimizeSbpfSuper prog) sys fuel st with
  | cont _ => simp [hopt, OutcomeObsEq] at hobs
  | halt cOpt sOpt =>
    simp only [hopt, OutcomeObsEq] at hobs
    obtain ⟨hc, hpc, hcu, hfr, hmem, hr0⟩ := hobs
    subst hc
    exact ⟨sOpt, rfl, hpc, hcu, hfr, hmem, hr0⟩

#trjitt_verify_axioms computeLiveness_valid
#trjitt_verify_axioms liveBefore_runIrState_sound
#trjitt_verify_axioms regDeadMask_sound
#trjitt_verify_axioms regDeadAfterMask_sound
#trjitt_verify_axioms liftIrToSuper_exact
#trjitt_verify_axioms execFastLoadPair64_eq_slow
#trjitt_verify_axioms execFastStorePair64_eq_slow
#trjitt_verify_axioms superInsn_sound
#trjitt_verify_axioms optimizeSbpfSuper_sound
#trjitt_verify_axioms optimizeSbpfSuper_preserves_halt

end Trjitt.Pass.SuperInsn
