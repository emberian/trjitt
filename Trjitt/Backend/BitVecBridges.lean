import Arm.BitVec
import ZellicX86.Spec.Step
import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Tactics.Core
import Trjitt.Tactics.ZellicX86Sim

/-!
# Pure-Kernel `sBPF ↔ BitVec` & Hardware-Idiom Algebraic Bridges (`Trjitt.Backend.BitVecBridges`)

Target-independent 64-bit / 32-bit `BitVec` semantic bridge lemmas (`0 sorry`, `0 bv_decide`,
`0 native_decide`, strictly standard 3 axioms):
- Sign/zero extension (`sext32To64_toBitVec`, `zext32_toBitVec`, `sextInt64_*`, shift-pair collapse)
- Arithmetic/logical shifts, `uhmul`/`shmul`, `hor64`, `bswap16`/`32`/`64`
- 256-bit `Pubkey` equality algebra & branchless `satSub64` / `uMin64` / `uMax64` identities
-/

namespace Trjitt.Backend.BitVecBridges

open BitVec
open ZellicX86
open Trjitt.Sbpf
open Trjitt.Tactics
open Trjitt.Tactics.ZellicX86Sim

/-! ## 3. Pure-Kernel sBPF ↔ `BitVec` Semantic Bridge Lemmas (ZERO `bv_decide`) -/

section SemanticBridges

theorem sext32To64_toBitVec (imm : Int32) :
    (sext32To64 imm).toBitVec = imm.toBitVec.signExtend 64 := by
  unfold sext32To64
  change BitVec.ofInt 64 imm.toInt = imm.toBitVec.signExtend 64
  rw [← BitVec.ofInt_toInt (x := imm.toBitVec.signExtend 64),
      BitVec.toInt_signExtend_of_le (by omega)]
  rfl

theorem zext32_toBitVec (x : UInt64) :
    (zext32 x).toBitVec = (x.toBitVec.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [zext32, BitVec.toNat_setWidth]
  have hmod : (x.toBitVec.toNat % 2 ^ 32) % 2 ^ 64 = x.toBitVec.toNat % 2 ^ 32 :=
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega))
  rw [hmod]
  have hmask : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
  change (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32
  rw [UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]

theorem uint32_toUInt64_toBitVec (x : UInt32) :
    x.toUInt64.toBitVec = x.toBitVec.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  change x.toUInt64.toNat = x.toBitVec.toNat % 2 ^ 64
  rw [UInt32.toNat_toUInt64]
  exact (Nat.mod_eq_of_lt (Nat.lt_trans x.toBitVec.isLt (by omega))).symm

theorem uint64_toUInt32_toBitVec (x : UInt64) :
    x.toUInt32.toBitVec = x.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  change x.toUInt32.toNat = x.toBitVec.toNat % 2 ^ 32
  rw [UInt64.toNat_toUInt32]
  rfl

theorem sext32_ofUInt32_toBitVec (x : UInt32) :
    (sext32To64 (Int32.ofUInt32 x)).toBitVec = x.toBitVec.signExtend 64 := by
  rw [sext32To64_toBitVec]; rfl

theorem uint64_and63_eq_cl_mod64 (b : UInt64) :
    (b &&& 63).toNat = ((b.toBitVec.setWidth 8).toNat % 64) := by
  have h63 : (63 : UInt64).toNat = 2 ^ 6 - 1 := by decide
  rw [UInt64.toNat_and, h63, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth]
  change b.toNat % 64 = (b.toNat % 256) % 64
  have hdvd : 64 ∣ 256 := by decide
  rw [Nat.mod_mod_of_dvd _ hdvd]

theorem uint64_and31_eq_cl_mod32 (b : UInt64) :
    (b &&& 31).toNat = ((b.toBitVec.setWidth 8).toNat % 32) := by
  have h31 : (31 : UInt64).toNat = 2 ^ 5 - 1 := by decide
  rw [UInt64.toNat_and, h31, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth]
  change b.toNat % 32 = (b.toNat % 256) % 32
  have hdvd : 32 ∣ 256 := by decide
  rw [Nat.mod_mod_of_dvd _ hdvd]

theorem uint32_and31_eq_cl_mod32 (b : UInt64) :
    (b.toUInt32 &&& 31).toNat = ((b.toBitVec.setWidth 8).toNat % 32) := by
  have h31 : (31 : UInt32).toNat = 2 ^ 5 - 1 := by decide
  rw [UInt32.toNat_and, h31, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_toUInt32, BitVec.toNat_setWidth]
  change (b.toNat % 2 ^ 32) % 32 = (b.toNat % 2 ^ 8) % 32
  have h1 : 32 ∣ 2 ^ 32 := by decide
  have h2 : 32 ∣ 2 ^ 8 := by decide
  rw [Nat.mod_mod_of_dvd _ h1, Nat.mod_mod_of_dvd _ h2]

theorem sext32_and63_eq_u8_mod64 (imm : Int32) :
    ((sext32To64 imm) &&& 63).toNat = imm.toUInt32.toUInt8.toNat % 64 := by
  rw [uint64_and63_eq_cl_mod64, sext32To64_toBitVec]
  have h8 : (imm.toBitVec.signExtend 64).setWidth 8 = imm.toBitVec.setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_setWidth, BitVec.getElem_signExtend, hi, show i < 32 by omega, show i < 64 by omega]
  rw [h8]
  have hu8 : imm.toUInt32.toUInt8.toNat = (imm.toBitVec.setWidth 8).toNat := by
    rw [UInt32.toNat_toUInt8, BitVec.toNat_setWidth]; rfl
  rw [hu8]

theorem sext32_and31_eq_u8_mod32 (imm : Int32) :
    ((sext32To64 imm).toUInt32 &&& 31).toNat = imm.toUInt32.toUInt8.toNat % 32 := by
  rw [uint32_and31_eq_cl_mod32, sext32To64_toBitVec]
  have h8 : (imm.toBitVec.signExtend 64).setWidth 8 = imm.toBitVec.setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_setWidth, BitVec.getElem_signExtend, hi, show i < 32 by omega, show i < 64 by omega]
  rw [h8]
  have hu8 : imm.toUInt32.toUInt8.toNat = (imm.toBitVec.setWidth 8).toNat := by
    rw [UInt32.toNat_toUInt8, BitVec.toNat_setWidth]; rfl
  rw [hu8]

theorem uint64_shl_and63_toBitVec (a b : UInt64) :
    (a <<< (b &&& 63)).toBitVec = a.toBitVec <<< ((b.toBitVec.setWidth 8).toNat % 64) := by
  rw [UInt64.toBitVec_shiftLeft]
  have hlt : (b &&& 63).toNat < 64 := by
    rw [uint64_and63_eq_cl_mod64]; exact Nat.mod_lt _ (by omega)
  have hmod : (b &&& 63).toBitVec.toNat % 64 = ((b.toBitVec.setWidth 8).toNat % 64) := by
    change (b &&& 63).toNat % 64 = _
    rw [Nat.mod_eq_of_lt hlt, uint64_and63_eq_cl_mod64]
  change a.toBitVec <<< ((b &&& 63).toBitVec.toNat % 64) = _
  rw [hmod]

theorem uint64_shr_and63_toBitVec (a b : UInt64) :
    (a >>> (b &&& 63)).toBitVec = a.toBitVec >>> ((b.toBitVec.setWidth 8).toNat % 64) := by
  rw [UInt64.toBitVec_shiftRight]
  have hlt : (b &&& 63).toNat < 64 := by
    rw [uint64_and63_eq_cl_mod64]; exact Nat.mod_lt _ (by omega)
  have hmod : (b &&& 63).toBitVec.toNat % 64 = ((b.toBitVec.setWidth 8).toNat % 64) := by
    change (b &&& 63).toNat % 64 = _
    rw [Nat.mod_eq_of_lt hlt, uint64_and63_eq_cl_mod64]
  change a.toBitVec >>> ((b &&& 63).toBitVec.toNat % 64) = _
  rw [hmod]

theorem uint32_shl_and31_toBitVec (a b : UInt64) :
    ((a.toUInt32 <<< (b.toUInt32 &&& 31)).toUInt64).toBitVec =
      ((a.toBitVec.setWidth 32) <<< ((b.toBitVec.setWidth 8).toNat % 32)).setWidth 64 := by
  rw [uint32_toUInt64_toBitVec, UInt32.toBitVec_shiftLeft, uint64_toUInt32_toBitVec]
  have hlt : (b.toUInt32 &&& 31).toNat < 32 := by
    rw [uint32_and31_eq_cl_mod32]; exact Nat.mod_lt _ (by omega)
  have hmod : (b.toUInt32 &&& 31).toBitVec.toNat % 32 = ((b.toBitVec.setWidth 8).toNat % 32) := by
    change (b.toUInt32 &&& 31).toNat % 32 = _
    rw [Nat.mod_eq_of_lt hlt, uint32_and31_eq_cl_mod32]
  change ((a.toBitVec.setWidth 32) <<< ((b.toUInt32 &&& 31).toBitVec.toNat % 32)).setWidth 64 = _
  rw [hmod]

theorem uint32_shr_and31_toBitVec (a b : UInt64) :
    ((a.toUInt32 >>> (b.toUInt32 &&& 31)).toUInt64).toBitVec =
      ((a.toBitVec.setWidth 32) >>> ((b.toBitVec.setWidth 8).toNat % 32)).setWidth 64 := by
  rw [uint32_toUInt64_toBitVec, UInt32.toBitVec_shiftRight, uint64_toUInt32_toBitVec]
  have hlt : (b.toUInt32 &&& 31).toNat < 32 := by
    rw [uint32_and31_eq_cl_mod32]; exact Nat.mod_lt _ (by omega)
  have hmod : (b.toUInt32 &&& 31).toBitVec.toNat % 32 = ((b.toBitVec.setWidth 8).toNat % 32) := by
    change (b.toUInt32 &&& 31).toNat % 32 = _
    rw [Nat.mod_eq_of_lt hlt, uint32_and31_eq_cl_mod32]
  change ((a.toBitVec.setWidth 32) >>> ((b.toUInt32 &&& 31).toBitVec.toNat % 32)).setWidth 64 = _
  rw [hmod]

/-- Pure-kernel bit-by-bit proof that `Sbpf.arsh64` equals `BitVec.sshiftRight` by `cl % 64`. -/
theorem arsh64_toBitVec (x sh : UInt64) :
    (arsh64 x sh).toBitVec = x.toBitVec.sshiftRight ((sh.toBitVec.setWidth 8).toNat % 64) := by
  unfold arsh64
  dsimp only
  rw [← uint64_and63_eq_cl_mod64 sh]
  have hsLt : (sh &&& 63).toNat < 64 := by
    rw [uint64_and63_eq_cl_mod64]; exact Nat.mod_lt _ (by omega)
  generalize (sh &&& 63).toNat = s at hsLt ⊢
  have hsign : ((x &&& 0x8000000000000000) != 0) = x.toBitVec.msb := by
    rw [BitVec.msb_eq_getLsbD_last]
    cases hbit : x.toBitVec.getLsbD 63 with
    | false =>
      have h0 : x &&& 0x8000000000000000 = 0 := by
        apply UInt64.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
        by_cases h63 : i = 63
        · subst h63; rw [hbit]; rfl
        · have hm : (0x8000000000000000 : UInt64).toBitVec.getLsbD i = false := by
            have : (0x8000000000000000 : UInt64).toBitVec = (1#64 <<< 63) := by decide
            rw [this, BitVec.getLsbD_shiftLeft]
            simp [hi, show ¬ (63 ≤ i) by omega]
          rw [hm]; simp
      simp [h0]
    | true =>
      have hne : x &&& 0x8000000000000000 ≠ 0 := by
        intro h0
        have := congrArg (fun u : UInt64 => u.toBitVec.getLsbD 63) h0
        rw [UInt64.toBitVec_and, BitVec.getLsbD_and, hbit] at this
        have hm : (0x8000000000000000 : UInt64).toBitVec.getLsbD 63 = true := by decide
        rw [hm] at this
        simp at this
      simp [bne, beq_eq_false_iff_ne.mpr hne]
  have hsMod : s.toUInt64.toNat % 64 = s := by
    simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt hsLt]
  have hhi_bv : (x >>> s.toUInt64).toBitVec = x.toBitVec >>> s := by
    rw [UInt64.toBitVec_shiftRight]
    change x.toBitVec >>> (s.toUInt64.toNat % 64) = _
    rw [hsMod]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, hsign]
  by_cases hcond : x.toBitVec.msb = true ∧ 0 < s
  · obtain ⟨hmsb, hsPos⟩ := hcond
    have h64s : (64 - s).toUInt64.toNat % 64 = 64 - s := by
      simp [Nat.toUInt64, UInt64.toNat_ofNat,
            Nat.mod_eq_of_lt (show 64 - s < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show 64 - s < 64 by omega)]
    have hcondB : (x.toBitVec.msb && decide (s > 0)) = true := by simp [hmsb, hsPos]
    simp only [hcondB, ↓reduceIte, UInt64.toBitVec_or, BitVec.getLsbD_or, hhi_bv,
               UInt64.toBitVec_shiftLeft, BitVec.getLsbD_ushiftRight]
    change (x.toBitVec.getLsbD (s + i) ||
            ((0xFFFFFFFFFFFFFFFF : UInt64).toBitVec <<< ((64 - s).toUInt64.toNat % 64)).getLsbD i) = _
    rw [h64s, BitVec.getLsbD_shiftLeft]
    have hall : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 := by decide
    rw [hall, BitVec.getLsbD_allOnes]
    by_cases hlt : i + s < 64
    · have hnotge : ¬ (64 - s ≤ i) := by omega
      simp [hlt, hnotge, show s + i < 64 by omega, show ¬ (64 ≤ i) by omega, Nat.add_comm]
    · have hge : 64 - s ≤ i := by omega
      have hsub : i - (64 - s) < 64 := by omega
      simp [hlt, hge, hsub, hi, hmsb, show ¬ (64 ≤ i) by omega, show ¬ (s + i < 64) by omega]
  · have hcondB : (x.toBitVec.msb && decide (s > 0)) = false := by
      cases hm : x.toBitVec.msb with
      | false => rfl
      | true =>
        have hs0 : s = 0 := by
          cases hsz : s with
          | zero => rfl
          | succ k => exfalso; exact hcond ⟨hm, by omega⟩
        simp [hs0]
    simp only [hcondB, Bool.false_eq_true, ↓reduceIte, hhi_bv, BitVec.getLsbD_ushiftRight]
    by_cases hlt : s + i < 64
    · simp [hlt, show ¬ (64 ≤ i) by omega]
    · have hm : x.toBitVec.msb = false := by
        cases hm : x.toBitVec.msb with
        | false => rfl
        | true =>
          have hs0 : s = 0 := by
            cases hsz : s with
            | zero => rfl
            | succ k => exfalso; exact hcond ⟨hm, by omega⟩
          omega
      have hge64 : 64 ≤ s + i := by omega
      simp [hlt, hm, show ¬ (64 ≤ i) by omega, BitVec.getLsbD_of_ge _ _ hge64]

/-- Pure-kernel bit-by-bit proof that `Sbpf.arsh32` equals zero-extended 32-bit `sshiftRight`. -/
theorem arsh32_toBitVec (x sh : UInt64) :
    (arsh32 x sh).toBitVec =
      ((x.toBitVec.setWidth 32).sshiftRight ((sh.toBitVec.setWidth 8).toNat % 32)).setWidth 64 := by
  unfold arsh32
  dsimp only
  rw [← uint64_and31_eq_cl_mod32 sh, uint32_toUInt64_toBitVec]
  congr 1
  have hsLt : (sh &&& 31).toNat < 32 := by
    rw [uint64_and31_eq_cl_mod32]; exact Nat.mod_lt _ (by omega)
  generalize (sh &&& 31).toNat = s at hsLt ⊢
  rw [← uint64_toUInt32_toBitVec x]
  generalize x.toUInt32 = x32
  have hsign : ((x32 &&& 0x80000000) != 0) = x32.toBitVec.msb := by
    rw [BitVec.msb_eq_getLsbD_last]
    cases hbit : x32.toBitVec.getLsbD 31 with
    | false =>
      have h0 : x32 &&& 0x80000000 = 0 := by
        apply UInt32.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
        by_cases h31 : i = 31
        · subst h31; rw [hbit]; rfl
        · have hm : (0x80000000 : UInt32).toBitVec.getLsbD i = false := by
            have : (0x80000000 : UInt32).toBitVec = (1#32 <<< 31) := by decide
            rw [this, BitVec.getLsbD_shiftLeft]
            simp [hi, show ¬ (31 ≤ i) by omega]
          rw [hm]; simp
      simp [h0]
    | true =>
      have hne : x32 &&& 0x80000000 ≠ 0 := by
        intro h0
        have := congrArg (fun u : UInt32 => u.toBitVec.getLsbD 31) h0
        rw [UInt32.toBitVec_and, BitVec.getLsbD_and, hbit] at this
        have hm : (0x80000000 : UInt32).toBitVec.getLsbD 31 = true := by decide
        rw [hm] at this
        simp at this
      simp [bne, beq_eq_false_iff_ne.mpr hne]
  have hsMod : s.toUInt32.toNat % 32 = s := by
    simp [Nat.toUInt32, UInt32.toNat_ofNat, Nat.mod_eq_of_lt (show s < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt hsLt]
  have hhi_bv : (x32 >>> s.toUInt32).toBitVec = x32.toBitVec >>> s := by
    rw [UInt32.toBitVec_shiftRight]
    change x32.toBitVec >>> (s.toUInt32.toNat % 32) = _
    rw [hsMod]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, hsign]
  by_cases hcond : x32.toBitVec.msb = true ∧ 0 < s
  · obtain ⟨hmsb, hsPos⟩ := hcond
    have h32s : (32 - s).toUInt32.toNat % 32 = 32 - s := by
      simp [Nat.toUInt32, UInt32.toNat_ofNat,
            Nat.mod_eq_of_lt (show 32 - s < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show 32 - s < 32 by omega)]
    have hcondB : (x32.toBitVec.msb && decide (s > 0)) = true := by simp [hmsb, hsPos]
    simp only [hcondB, ↓reduceIte, UInt32.toBitVec_or, BitVec.getLsbD_or, hhi_bv,
               UInt32.toBitVec_shiftLeft, BitVec.getLsbD_ushiftRight]
    change (x32.toBitVec.getLsbD (s + i) ||
            ((0xFFFFFFFF : UInt32).toBitVec <<< ((32 - s).toUInt32.toNat % 32)).getLsbD i) = _
    rw [h32s, BitVec.getLsbD_shiftLeft]
    have hall : (0xFFFFFFFF : UInt32).toBitVec = BitVec.allOnes 32 := by decide
    rw [hall, BitVec.getLsbD_allOnes]
    by_cases hlt : i + s < 32
    · have hnotge : ¬ (32 - s ≤ i) := by omega
      simp [hlt, hnotge, show s + i < 32 by omega, show ¬ (32 ≤ i) by omega, Nat.add_comm]
    · have hge : 32 - s ≤ i := by omega
      have hsub : i - (32 - s) < 32 := by omega
      simp [hlt, hge, hsub, hi, hmsb, show ¬ (32 ≤ i) by omega, show ¬ (s + i < 32) by omega]
  · have hcondB : (x32.toBitVec.msb && decide (s > 0)) = false := by
      cases hm : x32.toBitVec.msb with
      | false => rfl
      | true =>
        have hs0 : s = 0 := by
          cases hsz : s with
          | zero => rfl
          | succ k => exfalso; exact hcond ⟨hm, by omega⟩
        simp [hs0]
    simp only [hcondB, Bool.false_eq_true, ↓reduceIte, hhi_bv, BitVec.getLsbD_ushiftRight]
    by_cases hlt : s + i < 32
    · simp [hlt, show ¬ (32 ≤ i) by omega]
    · have hm : x32.toBitVec.msb = false := by
        cases hm : x32.toBitVec.msb with
        | false => rfl
        | true =>
          have hs0 : s = 0 := by
            cases hsz : s with
            | zero => rfl
            | succ k => exfalso; exact hcond ⟨hm, by omega⟩
          omega
      have hge32 : 32 ≤ s + i := by omega
      simp [hlt, hm, show ¬ (32 ≤ i) by omega, BitVec.getLsbD_of_ge _ _ hge32]

/-- Pure-kernel proof that `uhmul` matches the high 64 bits of unsigned 128-bit `MUL r64`. -/
theorem uhmul_toBitVec (a b : UInt64) :
    (UInt64.ofNat (a.toNat * b.toNat / 2 ^ 64)).toBitVec =
      (a.toBitVec.setWidth 128 * b.toBitVec.setWidth 128).extractLsb' 64 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have haLt : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hbLt : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  have h1 : a.toNat % 2 ^ 128 = a.toNat := Nat.mod_eq_of_lt (by omega)
  have h2 : b.toNat % 2 ^ 128 = b.toNat := Nat.mod_eq_of_lt (by omega)
  change (a.toNat * b.toNat / 2 ^ 64) % 2 ^ 64 =
    (a.toNat % 2 ^ 128 * (b.toNat % 2 ^ 128) % 2 ^ 128) / 2 ^ 64 % 2 ^ 64
  rw [h1, h2]
  have hprodLt : a.toNat * b.toNat < 2 ^ 128 := by
    have := Nat.mul_lt_mul_of_lt_of_lt haLt hbLt
    simpa [show (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 by decide] using this
  rw [Nat.mod_eq_of_lt hprodLt]

/-- Pure-kernel proof that `shmul` matches the high 64 bits of 1-operand signed `IMUL r64`. -/
theorem shmul_toBitVec (a b : UInt64) :
    (Int64.toUInt64 (Int64.ofInt ((Int64.ofUInt64 a).toInt * (Int64.ofUInt64 b).toInt / (2 ^ 64 : Int)))).toBitVec =
      (a.toBitVec.signExtend 128 * b.toBitVec.signExtend 128).extractLsb' 64 64 := by
  have hsa : (Int64.ofUInt64 a).toInt = a.toBitVec.toInt := rfl
  have hsb : (Int64.ofUInt64 b).toInt = b.toBitVec.toInt := rfl
  rw [hsa, hsb]
  have hprod : a.toBitVec.signExtend 128 * b.toBitVec.signExtend 128 =
      BitVec.ofInt 128 (a.toBitVec.toInt * b.toBitVec.toInt) := by
    have h1 : a.toBitVec.signExtend 128 = BitVec.ofInt 128 a.toBitVec.toInt := by
      rw [← BitVec.ofInt_toInt (x := a.toBitVec.signExtend 128),
          BitVec.toInt_signExtend_of_le (by omega)]
    have h2 : b.toBitVec.signExtend 128 = BitVec.ofInt 128 b.toBitVec.toInt := by
      rw [← BitVec.ofInt_toInt (x := b.toBitVec.signExtend 128),
          BitVec.toInt_signExtend_of_le (by omega)]
    rw [h1, h2, ← BitVec.ofInt_mul]
  rw [hprod]
  generalize a.toBitVec.toInt * b.toBitVec.toInt = z
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  change (BitVec.ofInt 64 (z / (2 ^ 64 : Int))).toNat =
    (BitVec.ofInt 128 z).toNat / 2 ^ 64 % 2 ^ 64
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hM64 : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
  have hM128 : ((2 ^ 128 : Nat) : Int) = (2 ^ 64 : Int) * (2 ^ 64 : Int) := by decide
  have hge0 : 0 ≤ z % ((2 ^ 128 : Nat) : Int) := Int.emod_nonneg z (by decide)
  have hgeL : 0 ≤ (z / (2 ^ 64 : Int)) % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg _ (by decide)
  apply Int.ofNat.inj
  change (((z / (2 ^ 64 : Int)) % ((2 ^ 64 : Nat) : Int)).toNat : Int) =
    (((z % ((2 ^ 128 : Nat) : Int)).toNat / 2 ^ 64 % 2 ^ 64 : Nat) : Int)
  rw [Int.toNat_of_nonneg hgeL, Int.natCast_emod, Int.natCast_ediv, Int.toNat_of_nonneg hge0, hM64, hM128]
  omega

/-- Pure-kernel proof that `hor64` matches `or dst, (zext32(imm) <<< 32)`. -/
theorem hor64_toBitVec (a b : UInt64) :
    (a ||| ((zext32 b) <<< 32)).toBitVec =
      a.toBitVec ||| (((b.toBitVec.setWidth 32).setWidth 64) <<< 32) := by
  rw [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, zext32_toBitVec]
  rfl

/-- Pure-kernel bit-by-bit proof that `Sbpf.bswap16` matches `AND dst32, 0xFFFF` + `ROR dst16, 8`. -/
theorem bswap16_toBitVec (x : UInt64) :
    (Sbpf.bswap16 x).toBitVec =
      ((((x.toBitVec.setWidth 32 &&& (BitVec.ofNat 32 0xFFFF)).setWidth 64) &&&
        BitVec.ofNat 64 0xFFFFFFFFFFFF0000) |||
       ((((x.toBitVec.setWidth 32 &&& (BitVec.ofNat 32 0xFFFF)).setWidth 64).setWidth 16).rotateRight 8).setWidth 64) := by
  unfold Sbpf.bswap16
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm0 : (0x00FF : UInt64).toBitVec.getLsbD i = decide (i < 8) := by
    have : (0x00FF : UInt64).toBitVec = BitVec.ofNat 64 0xFF := rfl
    rw [this]; match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    | n + 8 => simp [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
                     Nat.div_eq_of_lt (show 0xFF < 2 ^ (n + 8) by
                       have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 8 ≤ n + 8 by omega)
                       omega)]
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
             UInt64.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and,
             BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  have hclear : (x.toBitVec.setWidth 32 &&& BitVec.ofNat 32 0xFFFF).setWidth 64 &&&
      BitVec.ofNat 64 0xFFFFFFFFFFFF0000 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hj, decide_true, Bool.true_and]
    by_cases h16 : j < 16
    · have : (BitVec.ofNat 64 0xFFFFFFFFFFFF0000).getLsbD j = false := by
        match j with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
        | n + 16 => omega
      simp [this]
    · have : (BitVec.ofNat 32 0xFFFF).getLsbD j = false := by
        simp [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
              Nat.div_eq_of_lt (show 0xFFFF < 2 ^ j by
                have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 16 ≤ j by omega)
                omega)]
      simp [this]
  -- Simplify RHS directly using `hclear`
  have hrhs : ∀ k (hk : k < 64),
      (((((x.toBitVec.setWidth 32 &&& BitVec.ofNat 32 0xFFFF).setWidth 64) &&&
        BitVec.ofNat 64 0xFFFFFFFFFFFF0000) |||
       ((((x.toBitVec.setWidth 32 &&& BitVec.ofNat 32 0xFFFF).setWidth 64).setWidth 16).rotateRight 8).setWidth 64).getLsbD k) =
      if k < 8 then x.toBitVec.getLsbD (k + 8)
      else if k < 16 then x.toBitVec.getLsbD (k - 8)
      else false := by
    intro k hk
    rw [hclear, BitVec.zero_or, BitVec.getLsbD_setWidth]
    simp only [hk, decide_true, Bool.true_and]
    by_cases h16 : k < 16
    · have hm16 : ∀ m, m < 16 → (65535#16 : BitVec 16).getLsbD m = true := by
        intro m hm
        match m with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
        | n + 16 => omega
      have hm16e : ∀ m (hm : m < 16), (65535#16 : BitVec 16)[m] = true := fun m hm => by
        rw [← BitVec.getLsbD_eq_getElem hm]
        exact hm16 m hm
      rw [BitVec.getLsbD_rotateRight]
      by_cases h8 : k < 8
      · have hlt : k < 16 - 8 % 16 := by omega
        have hk8 : k + 8 < 16 := by omega
        simp [h8, hlt, h16, hk8, show 8 % 16 + k < 32 by omega, show 8 % 16 + k < 64 by omega,
              BitVec.getLsbD_setWidth, BitVec.getLsbD_and, Nat.add_comm, hm16 (k + 8) hk8]
      · have hnotlt : ¬ (k < 16 - 8 % 16) := by omega
        have hksub : k - 8 < 16 := by omega
        have heq : k - (16 - 8 % 16) = k - 8 := by omega
        simp [h8, hnotlt, h16, hksub, show k - (16 - 8 % 16) < 32 by omega, show k - (16 - 8 % 16) < 64 by omega,
              BitVec.getLsbD_setWidth, BitVec.getLsbD_and, heq, hm16e (k - 8) hksub]
    · simp [h16, show ¬ (k < 8) by omega]
  have hr := hrhs i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and] at hr
  rw [hr]
  -- Simplify LHS for `i < 8`, `8 ≤ i < 16`, `16 ≤ i < 64`
  change (((((x.toBitVec &&& (0x00FF : UInt64).toBitVec) <<< 8).getLsbD i) ||
          (((x.toBitVec &&& (0xFF00 : UInt64).toBitVec) >>> 8).getLsbD i))) = _
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_and]
  by_cases h8 : i < 8
  · have hnot8 : ¬ (8 ≤ i) := by omega
    have hff00 : (0xFF00 : UInt64).toBitVec.getLsbD (8 + i) = true := by
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
      | n + 8 => omega
    rw [hff00]
    simp [h8, hnot8, hi, Nat.add_comm]
  · by_cases h16 : i < 16
    · have hge8 : 8 ≤ i := by omega
      have hsub8 : i - 8 < 8 := by omega
      have h00ff : (0x00FF : UInt64).toBitVec.getLsbD (i - 8) = true := by
        generalize i - 8 = m at hsub8
        match m with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
        | n + 8 => omega
      have hff00 : (0xFF00 : UInt64).toBitVec.getLsbD (8 + i) = false := by
        simp [show (0xFF00 : UInt64).toBitVec = BitVec.ofNat 64 0xFF00 from rfl,
              BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
              Nat.div_eq_of_lt (show 0xFF00 < 2 ^ (8 + i) by
                have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 16 ≤ 8 + i by omega)
                omega)]
      rw [h00ff, hff00]
      simp [h8, h16, hge8, hi]
    · have h00ff : (0x00FF : UInt64).toBitVec.getLsbD (i - 8) = false := by
        simp [show (0x00FF : UInt64).toBitVec = BitVec.ofNat 64 0x00FF from rfl,
              BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
              Nat.div_eq_of_lt (show 0x00FF < 2 ^ (i - 8) by
                have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 8 ≤ i - 8 by omega)
                omega)]
      have hff00 : (0xFF00 : UInt64).toBitVec.getLsbD (8 + i) = false := by
        simp [show (0xFF00 : UInt64).toBitVec = BitVec.ofNat 64 0xFF00 from rfl,
              BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
              Nat.div_eq_of_lt (show 0xFF00 < 2 ^ (8 + i) by
                have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 16 ≤ 8 + i by omega)
                omega)]
      rw [h00ff, hff00]
      simp [h8, h16, hi]

/-- Helper: bit `i < 32` of `ZellicX86.bswap (v : BitVec 32)`. -/
private theorem zellic_bswap32_getLsbD (v : BitVec 32) (i : Nat) (hi : i < 32) :
    (ZellicX86.bswap v).getLsbD i =
      if i < 8 then v.getLsbD (24 + i)
      else if i < 16 then v.getLsbD (16 + (i - 8))
      else if i < 24 then v.getLsbD (8 + (i - 16))
      else v.getLsbD (i - 24) := by
  unfold ZellicX86.bswap ZellicX86.toBytesLE
  simp only [show 32 / 8 = 4 by rfl, List.range_succ, List.range_zero, List.map_append,
             List.map_cons, List.map_nil, List.nil_append, List.cons_append,
             List.reverse_cons, List.reverse_nil, ofBytesLE]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, Bool.or_false,
             hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8, show ¬ (8 ≤ i) by omega, Nat.add_comm]
  · by_cases h16 : i < 16
    · have h1 : ¬ (i < 8) := h8
      have h2 : 8 ≤ i := by omega
      have h3 : i - 8 < 8 := by omega
      have h4 : ¬ (8 ≤ i - 8) := by omega
      simp [h1, h16, h2, h3, h4, show i - 8 < 32 by omega, Nat.add_comm]
    · by_cases h24 : i < 24
      · have h1 : ¬ (i < 8) := h8
        have h2 : ¬ (i < 16) := h16
        have h3 : 8 ≤ i := by omega
        have h4 : 8 ≤ i - 8 := by omega
        have h5 : i - 8 - 8 < 8 := by omega
        have h6 : ¬ (8 ≤ i - 8 - 8) := by omega
        have hsub : i - 8 - 8 = i - 16 := by omega
        simp [h1, h2, h24, h3, h4, h5, h6, hsub, show i - 8 < 32 by omega, show i - 16 < 32 by omega,
              show i - 16 < 8 by omega, show ¬ (8 ≤ i - 16) by omega,
              show ¬ (i - 8 < 8) by omega, show 8 + (i - 16) = i - 8 by omega, Nat.add_comm]
      · have h1 : ¬ (i < 8) := h8
        have h2 : ¬ (i < 16) := h16
        have h3 : ¬ (i < 24) := h24
        have h4 : 8 ≤ i := by omega
        have h5 : 8 ≤ i - 8 := by omega
        have h6 : 8 ≤ i - 8 - 8 := by omega
        have h7 : i - 8 - 8 - 8 < 8 := by omega
        have hsub : i - 8 - 8 - 8 = i - 24 := by omega
        simp [h1, h2, h3, h4, h5, h6, h7, hsub,
              show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
              show i - 8 < 32 by omega, show i - 8 - 8 < 32 by omega, show i - 24 < 32 by omega]
        try (congr 1; omega)

/-- Helper: bit `i < 64` of `Sbpf.bswap32 x`. -/
private theorem sbpf_bswap32_getLsbD (x : UInt64) (i : Nat) (hi : i < 64) :
    (Sbpf.bswap32 x).toBitVec.getLsbD i =
      if i < 8 then x.toBitVec.getLsbD (24 + i)
      else if i < 16 then x.toBitVec.getLsbD (16 + (i - 8))
      else if i < 24 then x.toBitVec.getLsbD (8 + (i - 16))
      else if i < 32 then x.toBitVec.getLsbD (i - 24)
      else false := by
  unfold Sbpf.bswap32
  have hbyte : ∀ (lo : Nat) (m : UInt64) (hm : m.toBitVec = (BitVec.ofNat 64 0xFF) <<< lo) (k : Nat),
      m.toBitVec.getLsbD k = decide (lo ≤ k ∧ k < lo + 8 ∧ k < 64) := by
    intro lo m hm k
    rw [hm, BitVec.getLsbD_shiftLeft]
    by_cases h1 : k < 64
    · by_cases h2 : lo ≤ k
      · by_cases h3 : k - lo < 8
        · have : (BitVec.ofNat 64 0xFF).getLsbD (k - lo) = true := by
            generalize k - lo = d at h3
            match d with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
            | n + 8 => omega
          simp [h1, h2, this, show k < lo + 8 by omega]
        · have : (BitVec.ofNat 64 0xFF).getLsbD (k - lo) = false := by
            simp [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq,
                  Nat.div_eq_of_lt (show 0xFF < 2 ^ (k - lo) by
                    have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 8 ≤ k - lo by omega)
                    omega)]
          simp [h1, h2, this, show ¬ (k < lo + 8) by omega]
      · simp [h1, h2]
    · simp [h1]
  have hm0 : ∀ k, (0x000000FF : UInt64).toBitVec.getLsbD k = decide (0 ≤ k ∧ k < 8 ∧ k < 64) :=
    hbyte 0 0x000000FF (by decide)
  have hm1 : ∀ k, (0x0000FF00 : UInt64).toBitVec.getLsbD k = decide (8 ≤ k ∧ k < 16 ∧ k < 64) :=
    hbyte 8 0x0000FF00 (by decide)
  have hm2 : ∀ k, (0x00FF0000 : UInt64).toBitVec.getLsbD k = decide (16 ≤ k ∧ k < 24 ∧ k < 64) :=
    hbyte 16 0x00FF0000 (by decide)
  have hm3 : ∀ k, (0xFF000000 : UInt64).toBitVec.getLsbD k = decide (24 ≤ k ∧ k < 32 ∧ k < 64) :=
    hbyte 24 0xFF000000 (by decide)
  change ((((x.toBitVec &&& (0x000000FF : UInt64).toBitVec) <<< 24) |||
           ((x.toBitVec &&& (0x0000FF00 : UInt64).toBitVec) <<< 8) |||
           ((x.toBitVec &&& (0x00FF0000 : UInt64).toBitVec) >>> 8) |||
           ((x.toBitVec &&& (0xFF000000 : UInt64).toBitVec) >>> 24)).getLsbD i) = _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_and, hm0, hm1, hm2, hm3, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8, show ¬ (24 ≤ i) by omega, show ¬ (8 ≤ i) by omega,
          show ¬ (16 ≤ 8 + i) by omega, show 24 ≤ 24 + i by omega,
          show 24 + i < 32 by omega, show 24 + i < 64 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show ¬ (24 ≤ i) by omega, show 8 ≤ i by omega,
            show ¬ (8 ≤ i - 8) by omega, show 16 ≤ 8 + i by omega, show 8 + i < 24 by omega,
            show 8 + i < 64 by omega, show ¬ (24 + i < 32) by omega,
            show 16 + (i - 8) = 8 + i by omega]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show ¬ (24 ≤ i) by omega, show 8 ≤ i by omega,
              show 8 ≤ i - 8 by omega, show i - 8 < 16 by omega, show i - 8 < 64 by omega,
              show ¬ (8 + i < 24) by omega, show ¬ (24 + i < 32) by omega,
              show 8 + (i - 16) = i - 8 by omega]
      · by_cases h32 : i < 32
        · simp [h8, h16, h24, h32, show 24 ≤ i by omega, show i - 24 < 8 by omega,
                show i - 24 < 64 by omega, show ¬ (i - 8 < 16) by omega,
                show ¬ (8 + i < 24) by omega, show ¬ (24 + i < 32) by omega]
        · simp [h8, h16, h24, h32, show ¬ (i - 24 < 8) by omega, show ¬ (i - 8 < 16) by omega,
                show ¬ (8 + i < 24) by omega, show ¬ (24 + i < 32) by omega]

theorem bswap32_toBitVec (x : UInt64) :
    (Sbpf.bswap32 x).toBitVec = (ZellicX86.bswap (x.toBitVec.setWidth 32)).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [sbpf_bswap32_getLsbD x i hi, BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · rw [zellic_bswap32_getLsbD _ i h32]
    by_cases h8 : i < 8
    · simp [h8, h32, BitVec.getLsbD_setWidth, show 24 + i < 32 by omega]
    · by_cases h16 : i < 16
      · simp [h8, h16, h32, BitVec.getLsbD_setWidth, show 16 + (i - 8) < 32 by omega]
      · by_cases h24 : i < 24
        · simp [h8, h16, h24, h32, BitVec.getLsbD_setWidth, show 8 + (i - 16) < 32 by omega]
        · simp [h8, h16, h24, h32, BitVec.getLsbD_setWidth, show i - 24 < 32 by omega]
  · have hge : (ZellicX86.bswap (x.toBitVec.setWidth 32)).getLsbD i = false :=
      BitVec.getLsbD_of_ge _ _ (by omega)
    simp [hge, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega,
          show ¬ (i < 24) by omega, h32]

theorem bswap64_toBitVec (x : UInt64) :
    (Sbpf.bswap64 x).toBitVec = ZellicX86.bswap x.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold Sbpf.bswap64 ZellicX86.bswap ZellicX86.toBytesLE
  simp only [show 64 / 8 = 8 by rfl, List.range_succ, List.range_zero, List.map_append,
             List.map_cons, List.map_nil, List.nil_append, List.cons_append,
             List.reverse_cons, List.reverse_nil, ofBytesLE]
  -- Simplify LHS via `sbpf_bswap32_getLsbD`
  change ((((Sbpf.bswap32 (x &&& 0xFFFFFFFF)).toBitVec <<< 32) |||
           (Sbpf.bswap32 (x >>> 32)).toBitVec).getLsbD i) = _
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, sbpf_bswap32_getLsbD _ i hi]
  simp only [hi, decide_true, Bool.true_and,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, Bool.or_false]
  have hlo32 : ∀ k, k < 32 → (x &&& 0xFFFFFFFF).toBitVec.getLsbD k = x.toBitVec.getLsbD k := by
    intro k hk
    rw [show (x &&& 0xFFFFFFFF) = zext32 x from rfl, zext32_toBitVec,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    simp [hk, show k < 64 by omega]
  have hhi32 : ∀ k, (x >>> 32).toBitVec.getLsbD k = x.toBitVec.getLsbD (32 + k) := by
    intro k
    change (x.toBitVec >>> 32).getLsbD k = _
    rw [BitVec.getLsbD_ushiftRight]
  by_cases h32 : i < 32
  · have hnot32 : ¬ (32 ≤ i) := by omega
    simp only [hnot32, decide_false, Bool.false_and, Bool.false_or, hhi32]
    by_cases h8 : i < 8
    · simp [h8, h32, show ¬ (8 ≤ i) by omega, show 32 + (24 + i) = 56 + i by omega, Nat.add_comm]
    · by_cases h16 : i < 16
      · simp [h8, h16, h32, show 8 ≤ i by omega, show i - 8 < 8 by omega,
              show ¬ (8 ≤ i - 8) by omega, show i - 8 < 64 by omega,
              show 32 + (16 + (i - 8)) = 48 + (i - 8) by omega, Nat.add_comm]
      · by_cases h24 : i < 24
        · simp [h8, h16, h24, h32, show 8 ≤ i by omega, show 8 ≤ i - 8 by omega,
                show ¬ (i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
                show ¬ (8 ≤ i - 8 - 8) by omega, show i - 8 < 64 by omega,
                show i - 8 - 8 < 64 by omega,
                show 32 + (8 + (i - 16)) = 40 + (i - 8 - 8) by omega, Nat.add_comm]
        · simp [h8, h16, h24, h32, show 8 ≤ i by omega, show 8 ≤ i - 8 by omega,
                show 8 ≤ i - 8 - 8 by omega, show ¬ (i - 8 < 8) by omega,
                show ¬ (i - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 < 8 by omega,
                show ¬ (8 ≤ i - 8 - 8 - 8) by omega, show i - 8 < 64 by omega,
                show i - 8 - 8 < 64 by omega, show i - 8 - 8 - 8 < 64 by omega,
                show 32 + (i - 24) = 32 + (i - 8 - 8 - 8) by omega, Nat.add_comm]
  · have hge32 : 32 ≤ i := by omega
    have hsub32 : i - 32 < 32 := by omega
    simp only [hge32, decide_true, Bool.true_and, sbpf_bswap32_getLsbD _ (i - 32) (by omega),
               show ¬ (i < 8) by omega, show ¬ (i < 16) by omega,
               show ¬ (i < 24) by omega, h32, ↓reduceIte, Bool.or_false]
    by_cases h40 : i < 40
    · simp only [show i - 32 < 8 by omega, ↓reduceIte]
      rw [hlo32 _ (show 24 + (i - 32) < 32 by omega)]
      simp [show 8 ≤ i by omega, show 8 ≤ i - 8 by omega, show 8 ≤ i - 8 - 8 by omega,
            show 8 ≤ i - 8 - 8 - 8 by omega, show ¬ (i < 8) by omega,
            show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
            show ¬ (i - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
            show ¬ (8 ≤ i - 8 - 8 - 8 - 8) by omega,
            show i - 8 < 64 by omega, show i - 8 - 8 < 64 by omega,
            show i - 8 - 8 - 8 < 64 by omega, show i - 8 - 8 - 8 - 8 < 64 by omega,
            show 24 + (i - 32) = 24 + (i - 8 - 8 - 8 - 8) by omega]
    · by_cases h48 : i < 48
      · simp only [show ¬ (i - 32 < 8) by omega, show i - 32 < 16 by omega, ↓reduceIte]
        rw [hlo32 _ (show 16 + (i - 32 - 8) < 32 by omega)]
        simp [show 8 ≤ i by omega, show 8 ≤ i - 8 by omega, show 8 ≤ i - 8 - 8 by omega,
              show 8 ≤ i - 8 - 8 - 8 by omega, show 8 ≤ i - 8 - 8 - 8 - 8 by omega,
              show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega,
              show ¬ (i - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 < 8) by omega,
              show ¬ (i - 8 - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
              show ¬ (8 ≤ i - 8 - 8 - 8 - 8 - 8) by omega,
              show i - 8 < 64 by omega, show i - 8 - 8 < 64 by omega,
              show i - 8 - 8 - 8 < 64 by omega, show i - 8 - 8 - 8 - 8 < 64 by omega,
              show i - 8 - 8 - 8 - 8 - 8 < 64 by omega,
              show 16 + (i - 32 - 8) = 16 + (i - 8 - 8 - 8 - 8 - 8) by omega]
      · by_cases h56 : i < 56
        · simp only [show ¬ (i - 32 < 8) by omega, show ¬ (i - 32 < 16) by omega,
                     show i - 32 < 24 by omega, ↓reduceIte]
          rw [hlo32 _ (show 8 + (i - 32 - 16) < 32 by omega)]
          simp [show 8 ≤ i by omega, show 8 ≤ i - 8 by omega, show 8 ≤ i - 8 - 8 by omega,
                show 8 ≤ i - 8 - 8 - 8 by omega, show 8 ≤ i - 8 - 8 - 8 - 8 by omega,
                show 8 ≤ i - 8 - 8 - 8 - 8 - 8 by omega,
                show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega,
                show ¬ (i - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 < 8) by omega,
                show ¬ (i - 8 - 8 - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                show ¬ (8 ≤ i - 8 - 8 - 8 - 8 - 8 - 8) by omega,
                show i - 8 < 64 by omega, show i - 8 - 8 < 64 by omega,
                show i - 8 - 8 - 8 < 64 by omega, show i - 8 - 8 - 8 - 8 < 64 by omega,
                show i - 8 - 8 - 8 - 8 - 8 < 64 by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 64 by omega,
                show 8 + (i - 32 - 16) = 8 + (i - 8 - 8 - 8 - 8 - 8 - 8) by omega]
        · simp only [show ¬ (i - 32 < 8) by omega, show ¬ (i - 32 < 16) by omega,
                     show ¬ (i - 32 < 24) by omega, hsub32, ↓reduceIte]
          rw [hlo32 _ (show i - 32 - 24 < 32 by omega)]
          simp [show 8 ≤ i by omega, show 8 ≤ i - 8 by omega, show 8 ≤ i - 8 - 8 by omega,
                show 8 ≤ i - 8 - 8 - 8 by omega, show 8 ≤ i - 8 - 8 - 8 - 8 by omega,
                show 8 ≤ i - 8 - 8 - 8 - 8 - 8 by omega, show 8 ≤ i - 8 - 8 - 8 - 8 - 8 - 8 by omega,
                show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega,
                show ¬ (i - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 < 8) by omega,
                show ¬ (i - 8 - 8 - 8 - 8 < 8) by omega, show ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                show ¬ (i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                show i - 8 < 64 by omega, show i - 8 - 8 < 64 by omega,
                show i - 8 - 8 - 8 < 64 by omega, show i - 8 - 8 - 8 - 8 < 64 by omega,
                show i - 8 - 8 - 8 - 8 - 8 < 64 by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 64 by omega,
                show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 64 by omega,
                show i - 32 - 24 = i - 8 - 8 - 8 - 8 - 8 - 8 - 8 by omega,
                BitVec.getLsbD_eq_getElem]

end SemanticBridges


/-! ### 1.1 Pure-Kernel 64-Bit Modular Offset Associativity (Zero Wraparound Hypotheses) -/

/-- Sign-extending `0` yields `0 : UInt64`. -/
theorem sextInt64_zero : sextInt64 0 = 0 := by decide

/-- Sign-extension is an additive homomorphism into modular `UInt64` (`BitVec 64`). -/
theorem sextInt64_add (a b : Int) :
    sextInt64 (a + b) = sextInt64 a + sextInt64 b := by
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofInt 64 (a + b) = BitVec.ofInt 64 a + BitVec.ofInt 64 b
  exact BitVec.ofInt_add a b

/-- Sign-extension commutes with unary negation in modular `UInt64`. -/
theorem sextInt64_neg (a : Int) :
    sextInt64 (-a) = -sextInt64 a := by
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofInt 64 (-a) = -(BitVec.ofInt 64 a)
  exact BitVec.ofInt_neg

/-- Sign-extending `a - b` equals modular subtraction `sextInt64 a - sextInt64 b`. -/
theorem sextInt64_sub (a b : Int) :
    sextInt64 (a - b) = sextInt64 a - sextInt64 b := by
  rw [Int.sub_eq_add_neg, sextInt64_add, sextInt64_neg]
  apply UInt64.eq_of_toBitVec_eq
  exact (BitVec.sub_eq_add_neg ..).symm

/-- `sext32To64 imm` equals `sextInt64 imm.toInt` definitionally. -/
theorem sext32To64_eq_sextInt64 (imm : Int32) :
    sext32To64 imm = sextInt64 imm.toInt := rfl

/-- Exact round-trip: for any integer `x ∈ [-32768, 32767]`, `(Int16.ofInt x).toInt = x`. -/
theorem int16_ofInt_toInt_eq (x : Int) (hlo : -32768 ≤ x) (hhi : x ≤ 32767) :
    (Int16.ofInt x).toInt = x := by
  change (BitVec.ofInt 16 x).toInt = x
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  have hdiv : ((2 ^ 16 : Nat) + 1 : Int) / 2 = 32768 := by decide
  rw [hdiv]
  by_cases hnonneg : 0 ≤ x
  · have hm : x % (2 ^ 16 : Nat) = x := Int.emod_eq_of_lt hnonneg (by omega)
    rw [hm]
    have hlt : x < 32768 := by omega
    simp [hlt]
  · have hm : x % (2 ^ 16 : Nat) = x + (2 ^ 16 : Nat) := by
      have h1 : (x + (2 ^ 16 : Nat)) % (2 ^ 16 : Nat) = x + (2 ^ 16 : Nat) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rwa [Int.add_emod_right] at h1
    rw [hm]
    have hnot : ¬ (x + (2 ^ 16 : Nat) < 32768) := by omega
    simp only [hnot, ↓reduceIte]
    omega

/-- **Zero-Wraparound Modular Virtual-Address Equivalence:**
    If `baseVal = rootVal + sextInt64 d` and `d + off.toInt ∈ [-32768, 32767]`, then
    `baseVal + sextInt64 off.toInt = rootVal + sextInt64 (Int16.ofInt (d + off.toInt)).toInt`
    unconditionally in `UInt64` (NO pointer-no-wrap hypothesis needed!). -/
theorem affine_mem_vaddr_eq (baseVal rootVal : UInt64) (d : Int) (off : Int16)
    (horig : baseVal = rootVal + sextInt64 d)
    (hlo : -32768 ≤ d + off.toInt) (hhi : d + off.toInt ≤ 32767) :
    baseVal + sextInt64 off.toInt =
      rootVal + sextInt64 (Int16.ofInt (d + off.toInt)).toInt := by
  rw [int16_ofInt_toInt_eq (d + off.toInt) hlo hhi, horig, UInt64.add_assoc, ← sextInt64_add]

/-! ## Pure-Kernel BitVec Helper Lemmas -/

theorem bv_extractLsb'_zero_eq_setWidth {n m : Nat} (x : BitVec n) :
    BitVec.extractLsb' 0 m x = x.setWidth m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi]

private theorem bv_ror_zero {n : Nat} (x : BitVec n) : BitVec.ror x 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.ror, BitVec.getLsbD_rotateRight, hi, Nat.mod_eq_of_lt hi]

/-! ## Section 1: Idiom Family 1 — 16-Byte & 32-Byte (`Pubkey`) Multi-Word Equality -/

section PubkeyEquality

/-! ### 1.1 Pure-Kernel 256-Bit Bitwise Equality Algebra (`0 bv_decide`) -/

/-- Pure-kernel helper: `x ||| y = 0 ↔ x = 0 ∧ y = 0`. -/
theorem bv_or_eq_zero_iff {n : Nat} (x y : BitVec n) :
    (x ||| y) = 0#n ↔ x = 0#n ∧ y = 0#n := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hb := congrArg (fun b => b.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
      simp [hb.1]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hb := congrArg (fun b => b.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
      simp [hb.2]
  · rintro ⟨rfl, rfl⟩
    simp

/-- Pure-kernel helper: `x ^^^ y = 0 ↔ x = y`. -/
theorem bv_xor_eq_zero_iff {n : Nat} (x y : BitVec n) :
    (x ^^^ y) = 0#n ↔ x = y := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hb := congrArg (fun b => b.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hb
    cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all
  · intro h
    subst h
    simp

/-- **Universal 4-Word 256-Bit (`Pubkey`) XOR/OR Reduction Identity:**
    `((a0 ^^^ b0) ||| (a1 ^^^ b1) ||| (a2 ^^^ b2) ||| (a3 ^^^ b3)) = 0` iff all 4 words match. -/
theorem pubkey_eq_iff_xor_or_zero (a0 b0 a1 b1 a2 b2 a3 b3 : BitVec 64) :
    (((a0 ^^^ b0) ||| (a1 ^^^ b1) ||| (a2 ^^^ b2) ||| (a3 ^^^ b3)) = 0#64) ↔
      (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3) := by
  rw [bv_or_eq_zero_iff, bv_or_eq_zero_iff, bv_or_eq_zero_iff,
      bv_xor_eq_zero_iff, bv_xor_eq_zero_iff, bv_xor_eq_zero_iff, bv_xor_eq_zero_iff]
  exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => ⟨h0, h1, h2, h3⟩,
         fun ⟨h0, h1, h2, h3⟩ => ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩⟩

/-- `UInt64` version of the 4-word 256-bit `Pubkey` equality identity. -/
theorem pubkey_eq_u64_iff_xor_or_zero (a0 b0 a1 b1 a2 b2 a3 b3 : UInt64) :
    (((a0 ^^^ b0) ||| (a1 ^^^ b1) ||| (a2 ^^^ b2) ||| (a3 ^^^ b3)) = 0) ↔
      (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3) := by
  have h := pubkey_eq_iff_xor_or_zero
    a0.toBitVec b0.toBitVec a1.toBitVec b1.toBitVec
    a2.toBitVec b2.toBitVec a3.toBitVec b3.toBitVec
  constructor
  · intro heq
    have hbv : ((a0.toBitVec ^^^ b0.toBitVec) ||| (a1.toBitVec ^^^ b1.toBitVec) |||
                (a2.toBitVec ^^^ b2.toBitVec) ||| (a3.toBitVec ^^^ b3.toBitVec)) = 0#64 :=
      congrArg UInt64.toBitVec heq
    obtain ⟨h0, h1, h2, h3⟩ := h.mp hbv
    exact ⟨UInt64.eq_of_toBitVec_eq h0, UInt64.eq_of_toBitVec_eq h1,
           UInt64.eq_of_toBitVec_eq h2, UInt64.eq_of_toBitVec_eq h3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    apply UInt64.eq_of_toBitVec_eq
    exact h.mpr ⟨rfl, rfl, rfl, rfl⟩

/-- **Universal 2×128-Bit NEON SIMD 256-Bit (`Pubkey`) Equality Identity:**
    `((vA0 ^^^ vB0) ||| (vA1 ^^^ vB1)) = 0#128` iff both 128-bit halves match. -/
theorem pubkey_neon_eq_iff (vA0 vB0 vA1 vB1 : BitVec 128) :
    (((vA0 ^^^ vB0) ||| (vA1 ^^^ vB1)) = 0#128) ↔ (vA0 = vB0 ∧ vA1 = vB1) := by
  rw [bv_or_eq_zero_iff, bv_xor_eq_zero_iff, bv_xor_eq_zero_iff]


/-! ### 2.1 Pure-Kernel 64-Bit Saturating Subtraction, Min, and Max Identities -/

/-- Exact 64-bit unsigned saturating subtraction `a.saturating_sub(b)`. -/
@[inline] def satSub64 (a b : BitVec 64) : BitVec 64 :=
  if b ≤ a then a - b else 0#64

/-- Exact 64-bit unsigned minimum `min(a, b)`. -/
@[inline] def uMin64 (a b : BitVec 64) : BitVec 64 :=
  if a < b then a else b

/-- Exact 64-bit unsigned maximum `max(a, b)`. -/
@[inline] def uMax64 (a b : BitVec 64) : BitVec 64 :=
  if b < a then a else b

/-- Exact natural-number specification of `satSub64`: `(satSub64 a b).toNat = a.toNat - b.toNat`. -/
theorem satSub64_toNat (a b : BitVec 64) :
    (satSub64 a b).toNat = a.toNat - b.toNat := by
  unfold satSub64
  by_cases h : b ≤ a
  · have hle : b.toNat ≤ a.toNat := BitVec.le_def.mp h
    simp only [h, ↓reduceIte, BitVec.toNat_sub]
    have ha := a.isLt
    have hrew : 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hlt : a.toNat < b.toNat := by
      have := mt BitVec.le_def.mpr h; omega
    simp only [h, ↓reduceIte, BitVec.toNat_ofNat]
    omega

/-- Equivalence with LLVM's `max(a, b) - b` lowering of `a.saturating_sub(b)`. -/
theorem satSub64_eq_max_sub (a b : BitVec 64) :
    satSub64 a b = uMax64 a b - b := by
  unfold satSub64 uMax64
  by_cases h : b < a
  · have hle : b ≤ a := BitVec.le_def.mpr (Nat.le_of_lt (BitVec.lt_def.mp h))
    simp [h, hle]
  · by_cases heq : b = a
    · subst heq; simp [BitVec.sub_self]
    · have hnle : ¬ (b ≤ a) := by
        intro hle
        have hlt_le := BitVec.le_def.mp hle
        have hnotlt : ¬ (b.toNat < a.toNat) := fun hlt => h (BitVec.lt_def.mpr hlt)
        exact heq (BitVec.eq_of_toNat_eq (by omega))
      simp [h, hnle, BitVec.sub_self]

/-- `UInt64` saturating subtraction helper matching `satSub64`. -/
@[inline] def evalSatSub64 (a b : UInt64) : UInt64 :=
  if a ≥ b then a - b else 0

theorem evalSatSub64_toBitVec (a b : UInt64) :
    (evalSatSub64 a b).toBitVec = satSub64 a.toBitVec b.toBitVec := by
  unfold evalSatSub64 satSub64
  have hiff : (a ≥ b) ↔ (b.toBitVec ≤ a.toBitVec) := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, BitVec.le_def]; rfl
  by_cases h : a ≥ b
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]


/-! ### 3.1 Pure-Kernel Shift-Pair Algebraic Identities (`0 bv_decide`) -/

/-- General pure-kernel zero-extension shift-collapse identity:
    for `0 < w < 64`, `(x <<< (64 - w)) >>> (64 - w) = (x.extractLsb' 0 w).setWidth 64`. -/
theorem bv64_shl_shr_eq_zext (x : BitVec 64) (w : Nat) (hw1 : 0 < w) (hw2 : w < 64) :
    (x <<< (64 - w)) >>> (64 - w) = (x.extractLsb' 0 w).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases hlt : i < w
  · have h1 : 64 - w + i < 64 := by omega
    have h2 : ¬ (64 - w + i < 64 - w) := by omega
    have h3 : 64 - w + i - (64 - w) = i := by omega
    simp [hlt, h1, h2, h3]
  · have h1 : ¬ (64 - w + i < 64) := by omega
    simp [hlt, h1]

/-- Exact sBPF `lsh64 x, 32; rsh64 x, 32` equals `x.toUInt32.toUInt64` (`zext32 x`). -/
theorem sbpf_zext32_eq_shl32_shr32 (x : UInt64) :
    (x <<< (sext32To64 32 &&& 63)) >>> (sext32To64 32 &&& 63) = x.toUInt32.toUInt64 := by
  have h32 : (sext32To64 32 &&& 63) = (32 : UInt64) := by decide
  rw [h32]
  apply UInt64.eq_of_toBitVec_eq
  change (x.toBitVec <<< 32) >>> 32 = (x.toBitVec.setWidth 32).setWidth 64
  have h := bv64_shl_shr_eq_zext x.toBitVec 32 (by omega) (by omega)
  rwa [bv_extractLsb'_zero_eq_setWidth] at h

/-- Exact sBPF `lsh64 x, 48; rsh64 x, 48` equals `x &&& 0xFFFF`. -/
theorem sbpf_zext16_eq_shl48_shr48 (x : UInt64) :
    (x <<< (sext32To64 48 &&& 63)) >>> (sext32To64 48 &&& 63) = x &&& sext32To64 0xFFFF := by
  have h48 : (sext32To64 48 &&& 63) = (48 : UInt64) := by decide
  have hm : sext32To64 0xFFFF = (0xFFFF : UInt64) := by decide
  rw [h48, hm]
  apply UInt64.eq_of_toBitVec_eq
  change (x.toBitVec <<< 48) >>> 48 = x.toBitVec &&& 0xFFFF#64
  rw [bv64_shl_shr_eq_zext x.toBitVec 16 (by omega) (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and,
             hi, decide_true, Bool.true_and, Nat.zero_add]
  have hmask : (0xFFFF#64 : BitVec 64).getLsbD i = decide (i < 16) := by
    have : ∀ k : Fin 64, (0xFFFF#64 : BitVec 64).getLsbD k.val = decide (k.val < 16) := by decide
    exact this ⟨i, hi⟩
  rw [hmask]; cases decide (i < 16) <;> simp

/-- Exact sBPF `lsh64 x, 56; rsh64 x, 56` equals `x &&& 0xFF`. -/
theorem sbpf_zext8_eq_shl56_shr56 (x : UInt64) :
    (x <<< (sext32To64 56 &&& 63)) >>> (sext32To64 56 &&& 63) = x &&& sext32To64 0xFF := by
  have h56 : (sext32To64 56 &&& 63) = (56 : UInt64) := by decide
  have hm : sext32To64 0xFF = (0xFF : UInt64) := by decide
  rw [h56, hm]
  apply UInt64.eq_of_toBitVec_eq
  change (x.toBitVec <<< 56) >>> 56 = x.toBitVec &&& 0xFF#64
  rw [bv64_shl_shr_eq_zext x.toBitVec 8 (by omega) (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and,
             hi, decide_true, Bool.true_and, Nat.zero_add]
  have hmask : (0xFF#64 : BitVec 64).getLsbD i = decide (i < 8) := by
    have : ∀ k : Fin 64, (0xFF#64 : BitVec 64).getLsbD k.val = decide (k.val < 8) := by decide
    exact this ⟨i, hi⟩
  rw [hmask]; cases decide (i < 8) <;> simp

/-- General pure-kernel sign-extension shift-collapse identity:
    for `0 < w < 64`, `BitVec.sshiftRight (x <<< (64 - w)) (64 - w) = (x.extractLsb' 0 w).signExtend 64`. -/
theorem bv64_shl_ashr_eq_sext (x : BitVec 64) (w : Nat) (hw1 : 0 < w) (hw2 : w < 64) :
    BitVec.sshiftRight (x <<< (64 - w)) (64 - w) = (x.extractLsb' 0 w).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmsb : (x <<< (64 - w)).msb = (x.extractLsb' 0 w).msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
               show 64 - 1 < 64 by omega, show ¬ (64 - 1 < 64 - w) by omega,
               show w - 1 < w by omega, decide_true, decide_false, Bool.not_false, Bool.true_and,
               Nat.zero_add, show 64 - 1 - (64 - w) = w - 1 by omega]
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  have hnot64 : ¬ (64 ≤ i) := by omega
  by_cases hlt : i < w
  · have h1 : ¬ (64 ≤ 64 - w + i) := by omega
    have h2 : 64 - w + i < 64 := by omega
    have h3 : ¬ (64 - w + i < 64 - w) := by omega
    have h4 : 64 - w + i - (64 - w) = i := by omega
    simp only [hlt, h1, hnot64, decide_true, decide_false, Bool.not_false, Bool.true_and,
               ↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
               h2, h3, h4, Nat.zero_add]
  · have h1 : 64 ≤ 64 - w + i := by omega
    have h2 : ¬ (64 - w + i < 64) := by omega
    simp only [hlt, h1, h2, hnot64, decide_false, decide_true, Bool.not_false, Bool.true_and,
               ↓reduceIte, hmsb]

/-- Exact bridge from `Sbpf.arsh64` to `BitVec.sshiftRight` for constant shifts `0 < s < 64`. -/
theorem arsh64_toBitVec_eq_sshiftRight (x : UInt64) (s : Nat) (hs1 : 0 < s) (hs2 : s < 64) :
    (arsh64 x (UInt64.ofNat s)).toBitVec = BitVec.sshiftRight x.toBitVec s := by
  unfold arsh64
  have hmask : ((UInt64.ofNat s) &&& 63).toNat = s := by
    have hbv : (BitVec.ofNat 64 s &&& 63#64).toNat = s := by
      have : ∀ k : Fin 64, (BitVec.ofNat 64 k.val &&& 63#64).toNat = k.val := by decide
      exact this ⟨s, hs2⟩
    exact hbv
  simp only [hmask, hs1, decide_true, Bool.and_true]
  have hsgn : ((x &&& 0x8000000000000000) != 0) = x.toBitVec.msb := by
    rw [BitVec.msb_eq_getLsbD_last]
    have hb63 : (0x8000000000000000#64 : BitVec 64).getLsbD 63 = true := by decide
    have hbne : ∀ j : Nat, j < 64 → j ≠ 63 → (0x8000000000000000#64 : BitVec 64).getLsbD j = false := by
      intro j hj hne
      have : ∀ k : Fin 64, k.val ≠ 63 → (0x8000000000000000#64 : BitVec 64).getLsbD k.val = false := by decide
      exact this ⟨j, hj⟩ hne
    cases hm : x.toBitVec.getLsbD 63 with
    | true =>
      have hne : (x &&& 0x8000000000000000) ≠ 0 := by
        intro heq
        have h63 := congrArg (fun u => u.toBitVec.getLsbD 63) heq
        simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, hm, hb63, Bool.and_true] at h63
        have h0 : (0 : UInt64).toBitVec.getLsbD 63 = false := by decide
        rw [h0] at h63; cases h63
      simp [bne_iff_ne, hne]
    | false =>
      have heq : (x &&& 0x8000000000000000) = 0 := by
        apply UInt64.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        have hU : (0x8000000000000000 : UInt64).toBitVec = 0x8000000000000000#64 := rfl
        have h0 : (0 : UInt64).toBitVec.getLsbD j = false := by
          change (0#64 : BitVec 64).getLsbD j = false; simp
        simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, hU, h0]
        by_cases hj63 : j = 63
        · subst hj63; rw [hm]; rfl
        · rw [hbne j hj hj63]; simp
      simp [heq]
  rw [hsgn]
  have hu_s : s.toUInt64.toNat % 64 = s := by
    have : s.toUInt64.toNat = s := by
      simp [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : s < 2 ^ 64)]
    rw [this, Nat.mod_eq_of_lt hs2]
  have hu_64s : (64 - s).toUInt64.toNat % 64 = 64 - s := by
    have : (64 - s).toUInt64.toNat = 64 - s := by
      simp [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 64 - s < 2 ^ 64)]
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hshr_eq : (x >>> s.toUInt64).toBitVec = x.toBitVec >>> s := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (x >>> s.toUInt64).toBitVec.toNat = x.toNat >>> (s.toUInt64.toNat % 64) := by
      change (x >>> s.toUInt64).toNat = _
      rw [UInt64.toNat_shiftRight]
    rw [h1, hu_s, BitVec.toNat_ushiftRight]; rfl
  have hshl_eq : ((0xFFFFFFFFFFFFFFFF : UInt64) <<< (64 - s).toUInt64).toBitVec =
      (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) <<< (64 - s) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : ((0xFFFFFFFFFFFFFFFF : UInt64) <<< (64 - s).toUInt64).toBitVec.toNat =
        ((0xFFFFFFFFFFFFFFFF : UInt64).toNat <<< ((64 - s).toUInt64.toNat % 64)) % 2 ^ 64 := by
      change ((0xFFFFFFFFFFFFFFFF : UInt64) <<< (64 - s).toUInt64).toNat = _
      rw [UInt64.toNat_shiftLeft]
    rw [h1, hu_64s, BitVec.toNat_shiftLeft]; rfl
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hnot64 : ¬ (64 ≤ i) := by omega
  cases hm : x.toBitVec.msb with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hshr_eq,
               BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight, hi, hnot64,
               decide_true, decide_false, Bool.not_false, Bool.true_and, hm]
    by_cases hlt : s + i < 64
    · simp [hlt, show ¬ (64 ≤ s + i) by omega]
    · have hge : 64 ≤ s + i := by omega
      simp [hlt, hge, Trjitt.Tactics.bv_getLsbD_of_ge x.toBitVec hge]
  | true =>
    simp only [↓reduceIte, UInt64.toBitVec_or, hshr_eq, hshl_eq,
               BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
               BitVec.getLsbD_sshiftRight, hi, hnot64, decide_true, decide_false,
               Bool.not_false, Bool.true_and, hm]
    by_cases hlt : s + i < 64
    · have h1 : i < 64 - s := by omega
      have h2 : ¬ (64 ≤ s + i) := by omega
      simp [hlt, h1, h2]
    · have h1 : ¬ (i < 64 - s) := by omega
      have h2 : 64 ≤ s + i := by omega
      have hall : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD (i - (64 - s)) = true := by
        have : ∀ k : Fin 64, (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD k.val = true := by decide
        exact this ⟨i - (64 - s), by omega⟩
      simp [hlt, h1, h2, hall]

/-- Exact sBPF `lsh64 x, 32; arsh64 x, 32` equals `sextLow32 x` (`sext32To64 (Int32.ofUInt32 x.toUInt32)`). -/
theorem sbpf_sext32_eq_shl32_arsh32 (x : UInt64) :
    arsh64 (x <<< (sext32To64 32 &&& 63)) (sext32To64 32) = sextLow32 x := by
  have h32m : (sext32To64 32 &&& 63) = (32 : UInt64) := by decide
  have h32 : sext32To64 32 = UInt64.ofNat 32 := by decide
  rw [h32m, h32]
  apply UInt64.eq_of_toBitVec_eq
  rw [arsh64_toBitVec_eq_sshiftRight _ 32 (by omega) (by omega)]
  have hshl : (x <<< (32 : UInt64)).toBitVec = x.toBitVec <<< 32 := rfl
  rw [hshl, bv64_shl_ashr_eq_sext x.toBitVec 32 (by omega) (by omega)]
  change (x.toBitVec.extractLsb' 0 32).signExtend 64 = BitVec.ofInt 64 (x.toBitVec.setWidth 32).toInt
  rw [bv_extractLsb'_zero_eq_setWidth, BitVec.signExtend]

/-- Exact sBPF `lsh64 x, 48; arsh64 x, 48` equals 16-bit sign-extension to 64 bits. -/
theorem sbpf_sext16_eq_shl48_arsh48 (x : UInt64) :
    (arsh64 (x <<< (sext32To64 48 &&& 63)) (sext32To64 48)).toBitVec =
      (x.toBitVec.extractLsb' 0 16).signExtend 64 := by
  have h48m : (sext32To64 48 &&& 63) = (48 : UInt64) := by decide
  have h48 : sext32To64 48 = UInt64.ofNat 48 := by decide
  rw [h48m, h48, arsh64_toBitVec_eq_sshiftRight _ 48 (by omega) (by omega)]
  exact bv64_shl_ashr_eq_sext x.toBitVec 16 (by omega) (by omega)

/-- Exact sBPF `lsh64 x, 56; arsh64 x, 56` equals 8-bit sign-extension to 64 bits. -/
theorem sbpf_sext8_eq_shl56_arsh56 (x : UInt64) :
    (arsh64 (x <<< (sext32To64 56 &&& 63)) (sext32To64 56)).toBitVec =
      (x.toBitVec.extractLsb' 0 8).signExtend 64 := by
  have h56m : (sext32To64 56 &&& 63) = (56 : UInt64) := by decide
  have h56 : sext32To64 56 = UInt64.ofNat 56 := by decide
  rw [h56m, h56, arsh64_toBitVec_eq_sshiftRight _ 56 (by omega) (by omega)]
  exact bv64_shl_ashr_eq_sext x.toBitVec 8 (by omega) (by omega)


end PubkeyEquality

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


end Trjitt.Backend.BitVecBridges
