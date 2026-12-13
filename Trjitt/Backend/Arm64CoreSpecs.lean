import Trjitt.Backend.Arm64ProofBase

/-!
# Single-Source Direct `Arm64StepSpec` Proofs on `Arm64EmitCore` & `Arm64Emit` Primitives

Zero mirror functions, zero `sorry`, zero `bv_decide`/`native_decide`, strictly
`[propext, Classical.choice, Quot.sound]`:

1. **`emitMovImm64ToBuf_spec`**: All 6 branches (1-word `MOVN`, 2-word `MOVN+MOVK`,
   3 single-lane shifted `MOVZ` paths, general 1..4-word `MOVZ+MOVK`).
2. **`emitAddImm64DeltaToBuf_spec`** & **`emitAlu32ImmToBuf_add_imm12_spec`**:
   Direct 64-bit delta & 32-bit `ADD Wd, Wd, #imm12` (+ optional `SXTW`) specs.
3. **Zero-Check `xFrameTop` & Windowed 1-Insn Accesses:**
   `emitFastFrameLoadToBuf_spec`, `emitFastFrameStoreRegToBuf_stur_spec`,
   `emitFastWinLoadToBuf_spec`, `emitFastWinStoreRegToBuf_scaled_spec`.
4. **Flags & CU Delta Refunds:**
   `emitCmp64FlagsToBuf_spec` (all 11 `JmpCond`s) & `emitCuDeltaToBuf_spec` (`CSINC xCu`).
5. **Callee-Pop `RET` Helper & Patched `imm19`/`imm26` Branches:**
   `emitCalleeRetHelperToBuf_spec` (exact 5-step `SUB; LDP; LDP; LDP[SP],#48; RET`)
   and `stepSpec_{b,bl,bcond,cbz64,cbnz64}_patched` directly on `patchArm64Word`!
-/

namespace Trjitt.Backend.Arm64CoreSpecs

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase

/-- Lift any 1-step `Arm64StepSpec` directly onto `CodeBuf.LoadedArm64` + `CodeBuf.IsPrefix` with
    zero type-inference ambiguity. -/
theorem liftLoaded1 {zones : ZoneMap} {rMod : UInt32} {zMod : UInt8}
    {base : BitVec 64} {finalBuf : ByteArray} {b : CodeBuf} {wOff : Nat} {insn : BitVec 32}
    {Q : ArmState → ArmState → Prop}
    (sp : Arm64StepSpec stepi_arm64_ext zones 1 rMod zMod
      (fun s => r .PC s = wordAddr base wOff ∧ fetch_inst (wordAddr base wOff) s = some insn) Q)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (b.emitArm64Word insn).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones 1 rMod zMod
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧ Q s s') :=
  sp.conseq
    (fun _ ⟨hl, hpc⟩ => ⟨hpc, fetch_inst_of_emitArm64Word hl hpre hsz⟩)
    (fun _ _ _ ⟨hl, _⟩ hf hq => ⟨loadedArm64_of_program_eq hl hf.prog, hq⟩)

/-- Memory equality implies identical `read_mem_bytes` at every width `n` and address `a`. -/
theorem read_mem_bytes_eq_of_mem_eq {s1 s2 : ArmState} (h : s1.mem = s2.mem) (n : Nat) (a : BitVec 64) :
    read_mem_bytes n a s1 = read_mem_bytes n a s2 := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih =>
    unfold read_mem_bytes
    dsimp only [read_mem]
    rw [h, ih]

/-- Weaken the register-modification mask of an `Arm64StepSpec`. -/
theorem weakenRegs {zones : ZoneMap} {n : Nat} {r1 r2 : UInt32} {zMod : UInt8}
    {P : ArmState → Prop} {Q : ArmState → ArmState → Prop}
    (sp : Arm64StepSpec stepi_arm64_ext zones n r1 zMod P Q)
    (hsub : ((r1 &&& r2) == r1) = true) :
    Arm64StepSpec stepi_arm64_ext zones n r2 zMod P Q :=
  ⟨fun s herr hp =>
    let ⟨hf, hq⟩ := sp.sound s herr hp
    ⟨hf.weaken hsub (by simp), hq⟩⟩

/-! ## 1. `emitMovImm64ToBuf_spec` (All 6 Branches Including `MOVN` & `MOVN+MOVK`) -/

private theorem getLsbD_ffff16 (k : Nat) (hk : k < 16) :
    (0xFFFF#16 : BitVec 16).getLsbD k = true := by
  revert k hk; decide

private theorem getLsbD_lane16_imm (imm : UInt64) (lane i : Nat) (_hl : lane < 4) (hi : i < 16) :
    (BitVec.ofNat 16 ((imm.toNat / (2 ^ (16 * lane))) % 65536)).getLsbD i =
      imm.toBitVec.getLsbD (16 * lane + i) := by
  have h16 : 65536 = 2 ^ 16 := by decide
  rw [BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and, h16]
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]
  rfl

private theorem getLsbD_partInstall16 (pos : Nat) (imm16 : BitVec 16) (base : BitVec 64)
    (i : Nat) (hi : i < 64) :
    (BitVec.partInstall pos 16 imm16 base).getLsbD i =
      if pos ≤ i ∧ i < pos + 16 then imm16.getLsbD (i - pos) else base.getLsbD i := by
  unfold BitVec.partInstall
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_allOnes, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
             hi, decide_true, Bool.true_and]
  by_cases h1 : pos ≤ i
  · by_cases h2 : i < pos + 16
    · have hlt : ¬(i < pos) := by omega
      have hsub16 : i - pos < 16 := by omega
      have hsub64 : i - pos < 64 := by omega
      simp [h1, h2, hlt, hsub16, hsub64]
    · have hlt : ¬(i < pos) := by omega
      have hge : ¬(i - pos < 16) := by omega
      have h0 : imm16.getLsbD (i - pos) = false := BitVec.getLsbD_of_ge imm16 (i - pos) (by omega)
      simp [h1, h2, hlt, hge, h0]
  · have hlt : i < pos := by omega
    simp [h1, hlt]

private theorem movn_lane0_eq (imm : UInt64)
    (h1 : BitVec.ofNat 16 ((imm.toNat / 65536) % 65536) = 0xFFFF#16)
    (h2 : BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536) = 0xFFFF#16)
    (h3 : BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536) = 0xFFFF#16) :
    ~~~(BitVec.partInstall (0#2 ++ 0b0000#4).toNat 16
        (~~~BitVec.ofNat 16 (imm.toNat % 65536)) 0#64) = imm.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_not, getLsbD_partInstall16 _ _ _ i hi]
  have hpos : (0#2 ++ 0b0000#4).toNat = 0 := by decide
  rw [hpos]
  by_cases c0 : i < 16
  · have hl := getLsbD_lane16_imm imm 0 i (by omega) c0
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.zero_add] at hl
    rw [ite_eq_left_iff.mpr (fun hc => absurd (show 0 ≤ i ∧ i < 0 + 16 by omega) hc)]
    simp only [Nat.sub_zero, BitVec.getLsbD_not, c0, hi, decide_true, Bool.true_and, Bool.not_not]
    exact hl
  · rw [ite_eq_right_iff.mpr (fun hc => absurd hc (show ¬(0 ≤ i ∧ i < 0 + 16) by omega))]
    simp only [BitVec.getLsbD_zero, Bool.not_false, hi, decide_true, Bool.true_and]
    have hcase : (16 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 64) := by omega
    rcases hcase with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · have hl := getLsbD_lane16_imm imm 1 (i - 16) (by omega) (by omega)
      have heq : 16 * 1 + (i - 16) = i := by omega
      rw [heq] at hl; rw [← hl]
      change true = (BitVec.ofNat 16 (imm.toNat / 65536 % 65536)).getLsbD (i - 16)
      rw [h1, getLsbD_ffff16 (i - 16) (by omega)]
    · have hl := getLsbD_lane16_imm imm 2 (i - 32) (by omega) (by omega)
      have heq : 16 * 2 + (i - 32) = i := by omega
      rw [heq] at hl; rw [← hl]
      change true = (BitVec.ofNat 16 (imm.toNat / 4294967296 % 65536)).getLsbD (i - 32)
      rw [h2, getLsbD_ffff16 (i - 32) (by omega)]
    · have hl := getLsbD_lane16_imm imm 3 (i - 48) (by omega) (by omega)
      have heq : 16 * 3 + (i - 48) = i := by omega
      rw [heq] at hl; rw [← hl]
      change true = (BitVec.ofNat 16 (imm.toNat / 281474976710656 % 65536)).getLsbD (i - 48)
      rw [h3, getLsbD_ffff16 (i - 48) (by omega)]

private theorem movn_lane1_movk0_eq (imm : UInt64)
    (h2 : BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536) = 0xFFFF#16)
    (h3 : BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536) = 0xFFFF#16) :
    BitVec.partInstall (0#2 ++ 0b0000#4).toNat 16 (BitVec.ofNat 16 (imm.toNat % 65536))
      (~~~BitVec.partInstall (1#2 ++ 0b0000#4).toNat 16
        (~~~BitVec.ofNat 16 ((imm.toNat / 65536) % 65536)) 0#64) = imm.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_partInstall16 _ _ _ i hi]
  have hp0 : (0#2 ++ 0b0000#4).toNat = 0 := by decide
  have hp1 : (1#2 ++ 0b0000#4).toNat = 16 := by decide
  rw [hp0, hp1]
  by_cases c0 : i < 16
  · have hl := getLsbD_lane16_imm imm 0 i (by omega) c0
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.zero_add] at hl
    rw [ite_eq_left_iff.mpr (fun hc => absurd (show 0 ≤ i ∧ i < 0 + 16 by omega) hc), Nat.sub_zero]
    exact hl
  · rw [ite_eq_right_iff.mpr (fun hc => absurd hc (show ¬(0 ≤ i ∧ i < 0 + 16) by omega)), BitVec.getLsbD_not]
    simp only [hi, decide_true, Bool.true_and]
    rw [getLsbD_partInstall16 16 _ _ i hi]
    by_cases c1 : i < 32
    · have hl := getLsbD_lane16_imm imm 1 (i - 16) (by omega) (by omega)
      have heq : 16 * 1 + (i - 16) = i := by omega
      rw [heq] at hl
      rw [ite_eq_left_iff.mpr (fun hc => absurd (show 16 ≤ i ∧ i < 16 + 16 by omega) hc), BitVec.getLsbD_not]
      have hsub16 : i - 16 < 16 := by omega
      simp only [hsub16, decide_true, Bool.true_and, Bool.not_not]
      simpa [show (2 ^ (16 * 1) : Nat) = 65536 by decide] using hl
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc (show ¬(16 ≤ i ∧ i < 16 + 16) by omega))]
      simp only [BitVec.getLsbD_zero, Bool.not_false]
      by_cases c2 : i < 48
      · have hl := getLsbD_lane16_imm imm 2 (i - 32) (by omega) (by omega)
        have heq : 16 * 2 + (i - 32) = i := by omega
        rw [heq] at hl; rw [← hl]
        change true = (BitVec.ofNat 16 (imm.toNat / 4294967296 % 65536)).getLsbD (i - 32)
        rw [h2, getLsbD_ffff16 (i - 32) (by omega)]
      · have hl := getLsbD_lane16_imm imm 3 (i - 48) (by omega) (by omega)
        have heq : 16 * 3 + (i - 48) = i := by omega
        rw [heq] at hl; rw [← hl]
        change true = (BitVec.ofNat 16 (imm.toNat / 281474976710656 % 65536)).getLsbD (i - 48)
        rw [h3, getLsbD_ffff16 (i - 48) (by omega)]

private theorem movz_single_lane_eq (imm : UInt64) (lane : Nat) (hw : BitVec 2)
    (hlane : lane < 4) (hhw : (hw ++ 0b0000#4).toNat = 16 * lane)
    (hother : ∀ l : Nat, l < 4 → l ≠ lane →
      BitVec.ofNat 16 ((imm.toNat / (2 ^ (16 * l))) % 65536) = 0#16) :
    BitVec.partInstall (hw ++ 0b0000#4).toNat 16
      (BitVec.ofNat 16 ((imm.toNat / (2 ^ (16 * lane))) % 65536)) 0#64 = imm.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_partInstall16 _ _ _ i hi, hhw]
  by_cases hhit : 16 * lane ≤ i ∧ i < 16 * lane + 16
  · rw [ite_eq_left_iff.mpr (fun hc => absurd hhit hc)]
    have hl := getLsbD_lane16_imm imm lane (i - 16 * lane) hlane (by omega)
    have heq : 16 * lane + (i - 16 * lane) = i := by omega
    rwa [heq] at hl
  · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hhit), BitVec.getLsbD_zero]
    let l := i / 16
    have hl4 : l < 4 := by omega
    have hne : l ≠ lane := by omega
    have hr : i % 16 < 16 := Nat.mod_lt i (by omega)
    have hgl := getLsbD_lane16_imm imm l (i % 16) hl4 hr
    have heq : 16 * l + i % 16 = i := by omega
    rw [heq] at hgl
    rw [← hgl, hother l hl4 hne, BitVec.getLsbD_zero]

private theorem movz_movk_4lanes_eq (imm : UInt64) :
    let h0 : BitVec 16 := BitVec.ofNat 16 (imm.toNat % 65536)
    let h1 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 65536) % 65536)
    let h2 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536)
    let h3 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536)
    let v0 := BitVec.partInstall (0#2 ++ 0b0000#4).toNat 16 h0 0#64
    let v1 := if h1 == 0#16 then v0 else BitVec.partInstall (1#2 ++ 0b0000#4).toNat 16 h1 v0
    let v2 := if h2 == 0#16 then v1 else BitVec.partInstall (2#2 ++ 0b0000#4).toNat 16 h2 v1
    let v3 := if h3 == 0#16 then v2 else BitVec.partInstall (3#2 ++ 0b0000#4).toNat 16 h3 v2
    v3 = imm.toBitVec := by
  dsimp only
  let h0 : BitVec 16 := BitVec.ofNat 16 (imm.toNat % 65536)
  let h1 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 65536) % 65536)
  let h2 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536)
  let h3 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536)
  let v0 := BitVec.partInstall (0#2 ++ 0b0000#4).toNat 16 h0 0#64
  let v1 := if h1 == 0#16 then v0 else BitVec.partInstall (1#2 ++ 0b0000#4).toNat 16 h1 v0
  let v2 := if h2 == 0#16 then v1 else BitVec.partInstall (2#2 ++ 0b0000#4).toNat 16 h2 v1
  let v3 := if h3 == 0#16 then v2 else BitVec.partInstall (3#2 ++ 0b0000#4).toNat 16 h3 v2
  change v3 = imm.toBitVec
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hp0 : (0#2 ++ 0b0000#4).toNat = 0 := by decide
  have hp1 : (1#2 ++ 0b0000#4).toNat = 16 := by decide
  have hp2 : (2#2 ++ 0b0000#4).toNat = 32 := by decide
  have hp3 : (3#2 ++ 0b0000#4).toNat = 48 := by decide
  have hcase : i < 16 ∨ (16 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 64) := by omega
  rcases hcase with c0 | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · have h3i : v3.getLsbD i = v2.getLsbD i := by
      dsimp only [v3]; split; · rfl
      · rw [getLsbD_partInstall16 _ _ _ i hi, hp3, ite_eq_right_iff.mpr (by omega)]
    have h2i : v2.getLsbD i = v1.getLsbD i := by
      dsimp only [v2]; split; · rfl
      · rw [getLsbD_partInstall16 _ _ _ i hi, hp2, ite_eq_right_iff.mpr (by omega)]
    have h1i : v1.getLsbD i = v0.getLsbD i := by
      dsimp only [v1]; split; · rfl
      · rw [getLsbD_partInstall16 _ _ _ i hi, hp1, ite_eq_right_iff.mpr (by omega)]
    rw [h3i, h2i, h1i]; dsimp only [v0]
    rw [getLsbD_partInstall16 _ _ _ i hi, hp0, ite_eq_left_iff.mpr (by omega), Nat.sub_zero]
    simpa [h0] using getLsbD_lane16_imm imm 0 i (by omega) c0
  · have h3i : v3.getLsbD i = v2.getLsbD i := by
      dsimp only [v3]; split; · rfl
      · rw [getLsbD_partInstall16 _ _ _ i hi, hp3, ite_eq_right_iff.mpr (by omega)]
    have h2i : v2.getLsbD i = v1.getLsbD i := by
      dsimp only [v2]; split; · rfl
      · rw [getLsbD_partInstall16 _ _ _ i hi, hp2, ite_eq_right_iff.mpr (by omega)]
    rw [h3i, h2i]; dsimp only [v1]
    have hl := getLsbD_lane16_imm imm 1 (i - 16) (by omega) (by omega)
    have heq : 16 * 1 + (i - 16) = i := by omega
    rw [heq] at hl
    by_cases hz : (h1 == 0#16) = true
    · rw [ite_eq_left_iff.mpr (fun hc => absurd hz hc)]; dsimp only [v0]
      rw [getLsbD_partInstall16 _ _ _ i hi, hp0, ite_eq_right_iff.mpr (by omega), BitVec.getLsbD_zero]
      have hz' : h1 = 0#16 := beq_iff_eq.mp hz
      rw [← hl]; change false = h1.getLsbD (i - 16); rw [hz', BitVec.getLsbD_zero]
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hz), getLsbD_partInstall16 _ _ _ i hi, hp1, ite_eq_left_iff.mpr (by omega)]
      simpa [h1] using hl
  · have h3i : v3.getLsbD i = v2.getLsbD i := by
      dsimp only [v3]; split; · rfl
      · rw [getLsbD_partInstall16 _ _ _ i hi, hp3, ite_eq_right_iff.mpr (by omega)]
    rw [h3i]; dsimp only [v2]
    have hl := getLsbD_lane16_imm imm 2 (i - 32) (by omega) (by omega)
    have heq : 16 * 2 + (i - 32) = i := by omega
    rw [heq] at hl
    by_cases hz : (h2 == 0#16) = true
    · rw [ite_eq_left_iff.mpr (fun hc => absurd hz hc)]
      have h1i : v1.getLsbD i = v0.getLsbD i := by
        dsimp only [v1]; split; · rfl
        · rw [getLsbD_partInstall16 _ _ _ i hi, hp1, ite_eq_right_iff.mpr (by omega)]
      rw [h1i]; dsimp only [v0]
      rw [getLsbD_partInstall16 _ _ _ i hi, hp0, ite_eq_right_iff.mpr (by omega), BitVec.getLsbD_zero]
      have hz' : h2 = 0#16 := beq_iff_eq.mp hz
      rw [← hl]; change false = h2.getLsbD (i - 32); rw [hz', BitVec.getLsbD_zero]
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hz), getLsbD_partInstall16 _ _ _ i hi, hp2, ite_eq_left_iff.mpr (by omega)]
      simpa [h2] using hl
  · dsimp only [v3]
    have hl := getLsbD_lane16_imm imm 3 (i - 48) (by omega) (by omega)
    have heq : 16 * 3 + (i - 48) = i := by omega
    rw [heq] at hl
    by_cases hz : (h3 == 0#16) = true
    · rw [ite_eq_left_iff.mpr (fun hc => absurd hz hc)]
      have h2i : v2.getLsbD i = v1.getLsbD i := by
        dsimp only [v2]; split; · rfl
        · rw [getLsbD_partInstall16 _ _ _ i hi, hp2, ite_eq_right_iff.mpr (by omega)]
      have h1i : v1.getLsbD i = v0.getLsbD i := by
        dsimp only [v1]; split; · rfl
        · rw [getLsbD_partInstall16 _ _ _ i hi, hp1, ite_eq_right_iff.mpr (by omega)]
      rw [h2i, h1i]; dsimp only [v0]
      rw [getLsbD_partInstall16 _ _ _ i hi, hp0, ite_eq_right_iff.mpr (by omega), BitVec.getLsbD_zero]
      have hz' : h3 = 0#16 := beq_iff_eq.mp hz
      rw [← hl]; change false = h3.getLsbD (i - 48); rw [hz', BitVec.getLsbD_zero]
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hz), getLsbD_partInstall16 _ _ _ i hi, hp3, ite_eq_left_iff.mpr (by omega)]
      simpa [h3] using hl

/-- **Single-Source Direct `Arm64StepSpec` on `emitMovImm64ToBuf` (ZERO Mirror Functions!):**
    Proves that the EXACT production `emitMovImm64ToBuf b rd imm` (across all 6 branches:
    1-word `MOVN`, 2-word `MOVN+MOVK`, 3 single-lane shifted `MOVZ` paths, and 1..4-word `MOVZ+MOVK`)
    loads `imm.toBitVec` into `rd` in exactly `measureMovImm64Words imm` steps of `stepi_arm64_ext`! -/
theorem emitMovImm64ToBuf_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (rd : BitVec 5) (imm : UInt64)
    (h_rd : rd ≠ 31#5) (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMovImm64ToBuf b rd imm).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones (measureMovImm64Words imm) (regBit rd.toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun _ s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureMovImm64Words imm) ∧
        r (.GPR rd) s' = imm.toBitVec) := by
  unfold emitMovImm64ToBuf at hpre
  unfold measureMovImm64Words
  dsimp only at hpre ⊢
  let h0 : BitVec 16 := BitVec.ofNat 16 (imm.toNat % 65536)
  let h1 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 65536) % 65536)
  let h2 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536)
  let h3 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536)
  change CodeBuf.IsPrefix
    (if h1 == 0xFFFF#16 && h2 == 0xFFFF#16 && h3 == 0xFFFF#16 then
       b.emitArm64Word (encodeMovn64 rd (~~~h0) 0#2)
     else if h2 == 0xFFFF#16 && h3 == 0xFFFF#16 then
       (b.emitArm64Word (encodeMovn64 rd (~~~h1) 1#2)).emitArm64Word (encodeMovk64 rd h0 0#2)
     else if h0 == 0#16 && h1 == 0#16 && h3 == 0#16 && h2 != 0#16 then
       b.emitArm64Word (encodeMovz64 rd h2 2#2)
     else if h0 == 0#16 && h2 == 0#16 && h3 == 0#16 && h1 != 0#16 then
       b.emitArm64Word (encodeMovz64 rd h1 1#2)
     else if h0 == 0#16 && h1 == 0#16 && h2 == 0#16 && h3 != 0#16 then
       b.emitArm64Word (encodeMovz64 rd h3 3#2)
     else
       let b0 := b.emitArm64Word (encodeMovz64 rd h0 0#2)
       let b1 := if h1 == 0#16 then b0 else b0.emitArm64Word (encodeMovk64 rd h1 1#2)
       let b2 := if h2 == 0#16 then b1 else b1.emitArm64Word (encodeMovk64 rd h2 2#2)
       if h3 == 0#16 then b2 else b2.emitArm64Word (encodeMovk64 rd h3 3#2)).bytes finalBuf at hpre
  let nw : Nat :=
    if h1 == 0xFFFF#16 && h2 == 0xFFFF#16 && h3 == 0xFFFF#16 then 1
    else if h2 == 0xFFFF#16 && h3 == 0xFFFF#16 then 2
    else if h0 == 0#16 && h1 == 0#16 && h3 == 0#16 && h2 != 0#16 then 1
    else if h0 == 0#16 && h2 == 0#16 && h3 == 0#16 && h1 != 0#16 then 1
    else if h0 == 0#16 && h1 == 0#16 && h2 == 0#16 && h3 != 0#16 then 1
    else 1 + (if h1 == 0#16 then 0 else 1) + (if h2 == 0#16 then 0 else 1) + (if h3 == 0#16 then 0 else 1)
  change Arm64StepSpec stepi_arm64_ext zones nw (regBit rd.toNat) 0
    (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
    (fun _ s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
      r .PC s' = wordAddr base (wOff + nw) ∧ r (.GPR rd) s' = imm.toBitVec)
  dsimp only [nw]
  by_cases hc1 : (h1 == 0xFFFF#16 && h2 == 0xFFFF#16 && h3 == 0xFFFF#16) = true
  · simp only [hc1, ↓reduceIte] at hpre ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hc1
    obtain ⟨⟨hh1, hh2⟩, hh3⟩ := hc1
    exact (liftLoaded1 (stepSpec_movn64 zones (wordAddr base wOff) rd (~~~h0) 0#2 h_rd) hsz hpre).conseq
      (fun _ h => h)
      (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ =>
        ⟨hl', by rw [hpc', wordAddr_succ], by rw [hrd']; exact movn_lane0_eq imm hh1 hh2 hh3⟩)
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
    by_cases hc2 : (h2 == 0xFFFF#16 && h3 == 0xFFFF#16) = true
    · simp only [hc2, ↓reduceIte] at hpre ⊢
      simp only [Bool.and_eq_true, beq_iff_eq] at hc2
      obtain ⟨hh2, hh3⟩ := hc2
      let b1 := b.emitArm64Word (encodeMovn64 rd (~~~h1) 1#2)
      have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre
      have hsz1 : b1.bytes.size = 4 * (wOff + 1) := by simp [b1, hsz]; omega
      have sp1 := liftLoaded1 (stepSpec_movn64 zones (wordAddr base wOff) rd (~~~h1) 1#2 h_rd) hsz hpre1
      have sp2 := liftLoaded1 (stepSpec_movk64 zones (wordAddr base (wOff + 1)) rd h0 0#2 h_rd) hsz1 hpre
      have hor : (regBit rd.toNat ||| regBit rd.toNat) = regBit rd.toNat := by
        apply UInt32.toBitVec_inj.mp; simp
      rw [← hor]
      exact sp1.seq sp2
        (fun _ _ _ _ _ ⟨hl1, hpc1, _⟩ => ⟨hl1, by rw [hpc1, wordAddr_succ]⟩)
        (fun _ _ _ _ _ _ ⟨_, _, hv1⟩ _ ⟨hl2, hpc2, hrd2⟩ =>
          ⟨hl2, by rw [hpc2, wordAddr_succ, Nat.add_assoc],
           by rw [hrd2, hv1]; exact movn_lane1_movk0_eq imm hh2 hh3⟩)
    · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
      by_cases hc3 : (h0 == 0#16 && h1 == 0#16 && h3 == 0#16 && h2 != 0#16) = true
      · simp only [hc3, ↓reduceIte] at hpre ⊢
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc3
        obtain ⟨⟨⟨hh0, hh1⟩, hh3⟩, _⟩ := hc3
        exact (liftLoaded1 (stepSpec_movz64 zones (wordAddr base wOff) rd h2 2#2 h_rd) hsz hpre).conseq
          (fun _ h => h)
          (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ =>
            ⟨hl', by rw [hpc', wordAddr_succ], by
              rw [hrd']
              exact movz_single_lane_eq imm 2 2#2 (by omega) (by decide) fun l hl hne => by
                have hl3 : l = 0 ∨ l = 1 ∨ l = 3 := by omega
                rcases hl3 with rfl | rfl | rfl
                · simpa using hh0
                · simpa using hh1
                · simpa using hh3⟩)
      · simp only [hc3, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
        by_cases hc4 : (h0 == 0#16 && h2 == 0#16 && h3 == 0#16 && h1 != 0#16) = true
        · simp only [hc4, ↓reduceIte] at hpre ⊢
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc4
          obtain ⟨⟨⟨hh0, hh2⟩, hh3⟩, _⟩ := hc4
          exact (liftLoaded1 (stepSpec_movz64 zones (wordAddr base wOff) rd h1 1#2 h_rd) hsz hpre).conseq
            (fun _ h => h)
            (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ =>
              ⟨hl', by rw [hpc', wordAddr_succ], by
                rw [hrd']
                exact movz_single_lane_eq imm 1 1#2 (by omega) (by decide) fun l hl hne => by
                  have hl3 : l = 0 ∨ l = 2 ∨ l = 3 := by omega
                  rcases hl3 with rfl | rfl | rfl
                  · simpa using hh0
                  · simpa using hh2
                  · simpa using hh3⟩)
        · simp only [hc4, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
          by_cases hc5 : (h0 == 0#16 && h1 == 0#16 && h2 == 0#16 && h3 != 0#16) = true
          · simp only [hc5, ↓reduceIte] at hpre ⊢
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc5
            obtain ⟨⟨⟨hh0, hh1⟩, hh2⟩, _⟩ := hc5
            exact (liftLoaded1 (stepSpec_movz64 zones (wordAddr base wOff) rd h3 3#2 h_rd) hsz hpre).conseq
              (fun _ h => h)
              (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ =>
                ⟨hl', by rw [hpc', wordAddr_succ], by
                  rw [hrd']
                  exact movz_single_lane_eq imm 3 3#2 (by omega) (by decide) fun l hl hne => by
                    have hl3 : l = 0 ∨ l = 1 ∨ l = 2 := by omega
                    rcases hl3 with rfl | rfl | rfl
                    · simpa using hh0
                    · simpa using hh1
                    · simpa using hh2⟩)
          · simp only [hc5, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
            let b0 := b.emitArm64Word (encodeMovz64 rd h0 0#2)
            let b1 := if h1 == 0#16 then b0 else b0.emitArm64Word (encodeMovk64 rd h1 1#2)
            let b2 := if h2 == 0#16 then b1 else b1.emitArm64Word (encodeMovk64 rd h2 2#2)
            let n1 := if h1 == 0#16 then 0 else 1
            let n2 := if h2 == 0#16 then 0 else 1
            let n3 := if h3 == 0#16 then 0 else 1
            have hpre2 : CodeBuf.IsPrefix b2.bytes finalBuf := by
              by_cases hz3 : (h3 == 0#16) = true
              · simp only [hz3, ↓reduceIte] at hpre; exact hpre
              · simp only [hz3, Bool.false_eq_true, ↓reduceIte] at hpre; exact (isPrefix_emitArm64Word b2 _).trans hpre
            have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := by
              by_cases hz2 : (h2 == 0#16) = true
              · dsimp only [b2] at hpre2; simp only [hz2, ↓reduceIte] at hpre2; exact hpre2
              · dsimp only [b2] at hpre2; simp only [hz2, Bool.false_eq_true, ↓reduceIte] at hpre2
                exact (isPrefix_emitArm64Word b1 _).trans hpre2
            have hpre0 : CodeBuf.IsPrefix b0.bytes finalBuf := by
              by_cases hz1 : (h1 == 0#16) = true
              · dsimp only [b1] at hpre1; simp only [hz1, ↓reduceIte] at hpre1; exact hpre1
              · dsimp only [b1] at hpre1; simp only [hz1, Bool.false_eq_true, ↓reduceIte] at hpre1
                exact (isPrefix_emitArm64Word b0 _).trans hpre1
            have hsz0 : b0.bytes.size = 4 * (wOff + 1) := by simp [b0, hsz]; omega
            have hsz1 : b1.bytes.size = 4 * (wOff + 1 + n1) := by
              dsimp only [b1, n1]; split <;> simp [hsz0] <;> omega
            have hsz2 : b2.bytes.size = 4 * (wOff + 1 + n1 + n2) := by
              dsimp only [b2, n2]; split <;> simp [hsz1] <;> omega
            have hor : (regBit rd.toNat ||| regBit rd.toNat) = regBit rd.toNat := by
              apply UInt32.toBitVec_inj.mp; simp
            let v0 := BitVec.partInstall (0#2 ++ 0b0000#4).toNat 16 h0 0#64
            let v1 := if h1 == 0#16 then v0 else BitVec.partInstall (1#2 ++ 0b0000#4).toNat 16 h1 v0
            let v2 := if h2 == 0#16 then v1 else BitVec.partInstall (2#2 ++ 0b0000#4).toNat 16 h2 v1
            have hv3eq : (if h3 == 0#16 then v2 else BitVec.partInstall (3#2 ++ 0b0000#4).toNat 16 h3 v2) = imm.toBitVec :=
              movz_movk_4lanes_eq imm
            have sp0 : Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
                (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
                (fun _ s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
                  r .PC s' = wordAddr base (wOff + 1) ∧ r (.GPR rd) s' = v0) :=
              (liftLoaded1 (stepSpec_movz64 zones (wordAddr base wOff) rd h0 0#2 h_rd) hsz hpre0).conseq
                (fun _ h => h) (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ => ⟨hl', by rw [hpc', wordAddr_succ], hrd'⟩)
            have sp1 : Arm64StepSpec stepi_arm64_ext zones n1 (regBit rd.toNat) 0
                (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧
                  r .PC s = wordAddr base (wOff + 1) ∧ r (.GPR rd) s = v0)
                (fun _ s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
                  r .PC s' = wordAddr base (wOff + 1 + n1) ∧ r (.GPR rd) s' = v1) := by
              dsimp only [n1, v1, b1] at hpre1 ⊢
              by_cases hh : (h1 == 0#16) = true
              · simp only [hh, ↓reduceIte, Nat.add_zero]
                exact ⟨fun s herr hp => ⟨(Arm64Frame.refl zones s herr).weaken (by simp) (by simp), hp⟩⟩
              · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hpre1 ⊢
                exact (liftLoaded1 (stepSpec_movk64 zones (wordAddr base (wOff + 1)) rd h1 1#2 h_rd) hsz0 hpre1).conseq
                  (fun _ ⟨hl, hpc, _⟩ => ⟨hl, hpc⟩)
                  (fun _ _ _ ⟨_, _, hv⟩ _ ⟨hl', hpc', hrd'⟩ =>
                    ⟨hl', by rw [hpc', wordAddr_succ], by rw [hrd', hv]⟩)
            have sp2 : Arm64StepSpec stepi_arm64_ext zones n2 (regBit rd.toNat) 0
                (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧
                  r .PC s = wordAddr base (wOff + 1 + n1) ∧ r (.GPR rd) s = v1)
                (fun _ s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
                  r .PC s' = wordAddr base (wOff + 1 + n1 + n2) ∧ r (.GPR rd) s' = v2) := by
              dsimp only [n2, v2, b2] at hpre2 ⊢
              by_cases hh : (h2 == 0#16) = true
              · simp only [hh, ↓reduceIte, Nat.add_zero]
                exact ⟨fun s herr hp => ⟨(Arm64Frame.refl zones s herr).weaken (by simp) (by simp), hp⟩⟩
              · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hpre2 ⊢
                exact (liftLoaded1 (stepSpec_movk64 zones (wordAddr base (wOff + 1 + n1)) rd h2 2#2 h_rd) hsz1 hpre2).conseq
                  (fun _ ⟨hl, hpc, _⟩ => ⟨hl, hpc⟩)
                  (fun _ _ _ ⟨_, _, hv⟩ _ ⟨hl', hpc', hrd'⟩ =>
                    ⟨hl', by rw [hpc', wordAddr_succ], by rw [hrd', hv]⟩)
            have sp3 : Arm64StepSpec stepi_arm64_ext zones n3 (regBit rd.toNat) 0
                (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧
                  r .PC s = wordAddr base (wOff + 1 + n1 + n2) ∧ r (.GPR rd) s = v2)
                (fun _ s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
                  r .PC s' = wordAddr base (wOff + (1 + n1 + n2 + n3)) ∧ r (.GPR rd) s' = imm.toBitVec) := by
              dsimp only [n3] at *
              by_cases hh : (h3 == 0#16) = true
              · simp only [hh, ↓reduceIte] at hv3eq ⊢
                exact ⟨fun s herr ⟨hl, hpc, hv⟩ =>
                  ⟨(Arm64Frame.refl zones s herr).weaken (by simp) (by simp),
                   hl, by simp only [runSteps, hpc]; congr 1; dsimp only [n1, n2]; omega,
                   by simp only [runSteps, hv, hv3eq]⟩⟩
              · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hpre hv3eq ⊢
                exact (liftLoaded1 (stepSpec_movk64 zones (wordAddr base (wOff + 1 + n1 + n2)) rd h3 3#2 h_rd) hsz2 hpre).conseq
                  (fun _ ⟨hl, hpc, _⟩ => ⟨hl, hpc⟩)
                  (fun _ _ _ ⟨_, _, hv⟩ _ ⟨hl', hpc', hrd'⟩ =>
                    ⟨hl', by rw [hpc', wordAddr_succ]; congr 1; dsimp only [n1, n2]; omega, by rw [hrd', hv]; exact hv3eq⟩)
            have s01 := sp0.seq sp1 (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
            have s012 := s01.seq sp2 (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
            have s0123 := s012.seq sp3 (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
            simpa [hor, n1, n2, n3] using s0123

/-! ## 2. `emitAddImm64DeltaToBuf_spec` & `emitAlu32ImmToBuf_add_imm12_spec` -/

private theorem neg_int32_toBitVec_eq (delta : Int32) (hlo : -4096 < delta.toInt) (hhi : delta.toInt < 0) :
    (sext32To64 delta).toBitVec = -(BitVec.zeroExtend 64 (BitVec.ofNat 12 (-delta.toInt).toNat)) := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofInt 64 delta.toInt).toNat = (-(BitVec.setWidth 64 (BitVec.ofNat 12 (-delta.toInt).toNat))).toNat
  rw [BitVec.toNat_ofInt, BitVec.toNat_neg, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hm : delta.toInt % (2 ^ 64 : Nat) = delta.toInt + (2 ^ 64 : Int) := by
    have h' : (delta.toInt + (2 ^ 64 : Int)) % (2 ^ 64 : Int) = delta.toInt + (2 ^ 64 : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rwa [Int.add_emod_right] at h'
  rw [hm]; omega

/-- **Single-Source Direct `Arm64StepSpec` on `emitAddImm64DeltaToBuf`:** -/
theorem emitAddImm64DeltaToBuf_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (rd rn : BitVec 5) (delta : Int32)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rn_t1 : rn ≠ xTmp1)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitAddImm64DeltaToBuf b rd rn delta).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones (measureAddImm64DeltaWords rd rn delta)
      (regBit rd.toNat ||| regBit xTmp1.toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureAddImm64DeltaWords rd rn delta) ∧
        r (.GPR rd) s' = r (.GPR rn) s + (sext32To64 delta).toBitVec) := by
  unfold emitAddImm64DeltaToBuf at hpre
  unfold measureAddImm64DeltaWords
  dsimp only at hpre ⊢
  have hsubR : ((regBit rd.toNat &&& (regBit rd.toNat ||| regBit xTmp1.toNat)) == regBit rd.toNat) = true := by
    rw [beq_iff_eq]; apply UInt32.toBitVec_inj.mp; simp [UInt32.toBitVec_and, UInt32.toBitVec_or]
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp; cases (regBit rd.toNat).toBitVec.getLsbD i <;> simp
  by_cases hz : (delta.toInt == 0) = true
  · simp only [hz, ↓reduceIte] at hpre ⊢
    have hd0 : delta = 0 := by
      simp only [beq_iff_eq] at hz
      apply Int32.toBitVec_inj.mp; apply BitVec.eq_of_toInt_eq; exact hz
    have hsext0 : (sext32To64 delta).toBitVec = 0#64 := by subst hd0; decide
    by_cases heq : (rd == rn) = true
    · simp only [heq, ↓reduceIte, Nat.add_zero] at hpre ⊢
      have hrdn : rd = rn := beq_iff_eq.mp heq
      subst hrdn
      exact ⟨fun s herr ⟨hl, hpc⟩ =>
        ⟨(Arm64Frame.refl zones s herr).weaken (by simp) (by simp),
         hl, hpc, by simp only [runSteps, hsext0, BitVec.add_zero]⟩⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
      exact weakenRegs
        ((liftLoaded1 (stepSpec_movReg64 zones (wordAddr base wOff) rd rn h_rd h_rn) hsz hpre).conseq
          (fun _ h => h)
          (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ =>
            ⟨hl', by rw [hpc', wordAddr_succ], by rw [hrd', hsext0, BitVec.add_zero]⟩))
        hsubR
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
    by_cases hpos : (decide (0 < delta.toInt) && decide (delta.toInt < 4096)) = true
    · simp only [hpos, ↓reduceIte] at hpre ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos
      have hsext := zeroExtend_imm12_eq_sext delta (by omega) hpos.2
      exact weakenRegs
        ((liftLoaded1 (stepSpec_addImm64 zones (wordAddr base wOff) rd rn (BitVec.ofNat 12 delta.toInt.toNat) h_rd) hsz hpre).conseq
          (fun _ h => h)
          (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ =>
            ⟨hl', by rw [hpc', wordAddr_succ], by rw [hrd', hsext]⟩))
        hsubR
    · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
      by_cases hneg : (decide (-4096 < delta.toInt) && decide (delta.toInt < 0)) = true
      · simp only [hneg, ↓reduceIte] at hpre ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hneg
        have hsext := neg_int32_toBitVec_eq delta hneg.1 hneg.2
        exact weakenRegs
          ((liftLoaded1 (stepSpec_subImm64 zones (wordAddr base wOff) rd rn (BitVec.ofNat 12 (-delta.toInt).toNat) h_rd) hsz hpre).conseq
            (fun _ h => h)
            (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ =>
              ⟨hl', by rw [hpc', wordAddr_succ], by rw [hrd', hsext, BitVec.sub_eq_add_neg]⟩))
          hsubR
      · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
        let b1 := emitMovImm64ToBuf b xTmp1 (sext32To64 delta)
        have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre
        have hsz1 : b1.bytes.size = 4 * (wOff + measureMovImm64Words (sext32To64 delta)) := by
          simp [b1, hsz]; omega
        have sp1 := emitMovImm64ToBuf_spec zones base finalBuf b wOff xTmp1 (sext32To64 delta)
          (by decide) hsz hpre1
        have sp2 := liftLoaded1
          (stepSpec_addReg64 zones (wordAddr base (wOff + measureMovImm64Words (sext32To64 delta)))
            rd rn xTmp1 h_rd h_rn (by decide))
          hsz1 hpre
        have hcomm : (regBit xTmp1.toNat ||| regBit rd.toNat) = (regBit rd.toNat ||| regBit xTmp1.toNat) := by
          apply UInt32.toBitVec_inj.mp; simp [UInt32.toBitVec_or, BitVec.or_comm]
        rw [← hcomm]
        exact sp1.seq sp2
          (fun _ _ _ _ _ ⟨hl1, hpc1, _⟩ => ⟨hl1, hpc1⟩)
          (fun s s1 _ _ _ hf1 ⟨_, _, ht1⟩ _ ⟨hl2, hpc2, hrd2⟩ => by
            have hrn1 : r (.GPR rn) s1 = r (.GPR rn) s := hf1.gpr rn (regBit_disj_of_ne h_rn_t1.symm)
            exact ⟨hl2, by rw [hpc2, wordAddr_succ, Nat.add_assoc], by rw [hrd2, hrn1, ht1]⟩)

private theorem zext64_add32_eq_evalAlu32_add (ver : Version) (a : UInt64) (imm : Int32)
    (h0 : 0 ≤ imm.toInt) (h1 : imm.toInt < 4096) :
    let w32 := BitVec.setWidth 32 a.toBitVec + BitVec.zeroExtend 32 (BitVec.ofNat 12 imm.toInt.toNat)
    (if alu32NeedsSext ver .add true then BitVec.signExtend 64 w32 else BitVec.zeroExtend 64 w32) =
      (match evalAlu32 ver .add true a (sext32To64 imm) with | some v => v.toBitVec | none => 0#64) := by
  have himm32 : BitVec.zeroExtend 32 (BitVec.ofNat 12 imm.toInt.toNat) = (sext32To64 imm).toUInt32.toBitVec := by
    have h64 := zeroExtend_imm12_eq_sext imm h0 h1
    have := congrArg (BitVec.setWidth 32) h64
    simpa [UInt64.toBitVec_toUInt32, BitVec.zeroExtend_eq_setWidth] using this
  dsimp only [evalAlu32, alu32NeedsSext]
  rw [himm32]
  cases ver with
  | v0 | v1 =>
    simp only [Version.explicitSignExt, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
               sext32To64, UInt64.toBitVec_toUInt32]
    rfl
  | v2 | v3 =>
    simp only [Version.explicitSignExt, Bool.not_true, ↓reduceIte, UInt32.toBitVec_toUInt64, BitVec.zeroExtend_eq_setWidth]
    rfl

/-- **Single-Source Direct `Arm64StepSpec` on `emitAlu32ImmToBuf` (`ADD #imm12` fast path):** -/
theorem emitAlu32ImmToBuf_add_imm12_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (ver : Version) (dst : Reg) (imm : Int32)
    (dz ov : UInt32) (hdst : dst.toNat < 11) (hpos : 0 < imm.toInt) (hlt : imm.toInt < 4096)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitAlu32ImmToBuf b ver .add dst imm dz ov).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones (measureAlu32ImmWords ver .add imm)
      (regBit (gprOf dst).toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureAlu32ImmWords ver .add imm) ∧
        evalAlu32 ver .add true (UInt64.ofBitVec (r (.GPR (gprOf dst)) s)) (sext32To64 imm) =
          some (UInt64.ofBitVec (r (.GPR (gprOf dst)) s'))) := by
  have hrd : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 hdst
  have hne0 : (imm.toInt == 0) = false := by simp; omega
  have hcond : (0 < imm.toInt && imm.toInt < 4096) = true := by simp [hpos, hlt]
  unfold emitAlu32ImmToBuf at hpre
  unfold measureAlu32ImmWords
  simp only [hne0, hcond, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
  cases hsext : alu32NeedsSext ver .add true with
  | false =>
    simp only [hsext, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpre ⊢
    exact (liftLoaded1 (stepSpec_addImm32 zones (wordAddr base wOff) (gprOf dst) (gprOf dst)
        (BitVec.ofNat 12 imm.toInt.toNat) hrd) hsz hpre).conseq
      (fun _ h => h)
      (fun s _ _ _ _ ⟨hl', hpc', hrd'⟩ => by
        refine ⟨hl', by rw [hpc', wordAddr_succ], ?_⟩
        have hev := zext64_add32_eq_evalAlu32_add ver (UInt64.ofBitVec (r (.GPR (gprOf dst)) s)) imm (by omega) hlt
        simp only [hsext, Bool.false_eq_true, ↓reduceIte] at hev
        unfold evalAlu32 at hev ⊢
        cases hve : ver.explicitSignExt <;> simp only [hve, ↓reduceIte] at hev ⊢
        · rw [hrd']; congr 1; exact UInt64.toBitVec_inj.mp hev.symm
        · rw [hrd']; congr 1; exact UInt64.toBitVec_inj.mp hev.symm)
  | true =>
    simp only [hsext, ↓reduceIte] at hpre ⊢
    let b1 := b.emitArm64Word (encodeAddImm32 (gprOf dst) (gprOf dst) (BitVec.ofNat 12 imm.toInt.toNat))
    have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre
    have hsz1 : b1.bytes.size = 4 * (wOff + 1) := by simp [b1, hsz]; omega
    have sp1 := liftLoaded1 (stepSpec_addImm32 zones (wordAddr base wOff) (gprOf dst) (gprOf dst)
        (BitVec.ofNat 12 imm.toInt.toNat) hrd) hsz hpre1
    have sp2 := liftLoaded1 (stepSpec_sxtw zones (wordAddr base (wOff + 1)) (gprOf dst) (gprOf dst) hrd hrd) hsz1 hpre
    have hor : (regBit (gprOf dst).toNat ||| regBit (gprOf dst).toNat) = regBit (gprOf dst).toNat := by
      apply UInt32.toBitVec_inj.mp; simp
    rw [← hor]
    exact sp1.seq sp2
      (fun _ _ _ _ _ ⟨hl1, hpc1, _⟩ => ⟨hl1, by rw [hpc1, wordAddr_succ]⟩)
      (fun s s1 _ _ _ _ ⟨_, _, hv1⟩ _ ⟨hl2, hpc2, hv2⟩ => by
        refine ⟨hl2, by rw [hpc2, wordAddr_succ, Nat.add_assoc], ?_⟩
        have hsw : BitVec.setWidth 32 (r (.GPR (gprOf dst)) s1) =
            BitVec.setWidth 32 (r (.GPR (gprOf dst)) s) + BitVec.zeroExtend 32 (BitVec.ofNat 12 imm.toInt.toNat) := by
          rw [hv1]; simp
        rw [hsw] at hv2
        have hev := zext64_add32_eq_evalAlu32_add ver (UInt64.ofBitVec (r (.GPR (gprOf dst)) s)) imm (by omega) hlt
        simp only [hsext, ↓reduceIte] at hev
        unfold evalAlu32 at hev ⊢
        cases hve : ver.explicitSignExt <;> simp only [hve, ↓reduceIte] at hev ⊢
        · rw [hv2]; congr 1; exact UInt64.toBitVec_inj.mp hev.symm
        · rw [hv2]; congr 1; exact UInt64.toBitVec_inj.mp hev.symm)

/-! ## 3. Zero-Check `xFrameTop` & Windowed 1-Insn Access Direct Specs -/

private theorem signExtend_imm9_eq_ofInt (v : Int) (hlo : -256 ≤ v) (hhi : v ≤ 255) :
    BitVec.signExtend 64 (BitVec.ofInt 9 v) = BitVec.ofInt 64 v := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  have hb9 : v.bmod (2 ^ 9) = v := by
    rw [Int.bmod_def]
    by_cases hnn : 0 ≤ v
    · rw [Int.emod_eq_of_lt hnn (by omega)]; split <;> omega
    · have hm : v % (2 ^ 9 : Nat) = v + 512 := by
        have h1 : (v + 512) % (512 : Int) = v + 512 := Int.emod_eq_of_lt (by omega) (by omega)
        rwa [Int.add_emod_right] at h1
      rw [hm]; split <;> omega
  have hb64 : v.bmod (2 ^ 64) = v := by
    rw [Int.bmod_def]
    by_cases hnn : 0 ≤ v
    · rw [Int.emod_eq_of_lt hnn (by omega)]; split <;> omega
    · have hm : v % (2 ^ 64 : Nat) = v + (2 ^ 64 : Int) := by
        have h1 : (v + (2 ^ 64 : Int)) % (2 ^ 64 : Int) = v + (2 ^ 64 : Int) :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rwa [Int.add_emod_right] at h1
      rw [hm]; split <;> omega
  rw [hb9, hb64]

private theorem sub_imm12_eq_add_ofInt (x : BitVec 64) (v : Int) (hlo : -4095 ≤ v) (hhi : v < 0) :
    x - BitVec.zeroExtend 64 (BitVec.ofNat 12 (-v).toNat) = x + BitVec.ofInt 64 v := by
  rw [BitVec.sub_eq_add_neg]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have hm : v % (2 ^ 64 : Nat) = v + (2 ^ 64 : Int) := by
    have h1 : (v + (2 ^ 64 : Int)) % (2 ^ 64 : Int) = v + (2 ^ 64 : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rwa [Int.add_emod_right] at h1
  rw [hm]; omega

private theorem add_imm12_eq_add_ofInt (x : BitVec 64) (v : Int) (hlo : 0 ≤ v) (hhi : v ≤ 4095) :
    x + BitVec.zeroExtend 64 (BitVec.ofNat 12 v.toNat) = x + BitVec.ofInt 64 v := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have hm : v % (2 ^ 64 : Nat) = v := Int.emod_eq_of_lt hlo (by omega)
  rw [hm]; omega

/-- **Single-Source Direct `Arm64StepSpec` on `emitFastFrameLoadToBuf` (Zero Bounds Checks!):** -/
theorem emitFastFrameLoadToBuf_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (mw : MemWidth) (dst : Reg) (off : Int16)
    (hdst : dst.toNat < 11) (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitFastFrameLoadToBuf b mw dst off).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones (measureFastFrameLoadWords off)
      (regBit (gprOf dst).toNat ||| regBit xTmp1.toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureFastFrameLoadWords off) ∧
        r (.GPR (gprOf dst)) s' = BitVec.setWidth 64
          (read_mem_bytes mw.bytes.toNat (r (.GPR xFrameTop) s + BitVec.ofInt 64 off.toInt) s)) := by
  have hrd : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 hdst
  have hsubR : ((regBit (gprOf dst).toNat &&& (regBit (gprOf dst).toNat ||| regBit xTmp1.toNat)) ==
      regBit (gprOf dst).toNat) = true := by
    rw [beq_iff_eq]; apply UInt32.toBitVec_inj.mp; simp [UInt32.toBitVec_and, UInt32.toBitVec_or]
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp; cases (regBit (gprOf dst).toNat).toBitVec.getLsbD i <;> simp
  have hcomm : (regBit xTmp1.toNat ||| regBit (gprOf dst).toNat) =
      (regBit (gprOf dst).toNat ||| regBit xTmp1.toNat) := by
    apply UInt32.toBitVec_inj.mp; simp [UInt32.toBitVec_or, BitVec.or_comm]
  have hzeroOff : ∀ (w' : MemWidth),
      BitVec.zeroExtend 64 0#12 <<< (match w' with | .b1 => 0 | .b2 => 1 | .b4 => 2 | .b8 => 3) = 0#64 := by
    intro w'; cases w' <;> decide
  unfold emitFastFrameLoadToBuf at hpre
  unfold measureFastFrameLoadWords
  dsimp only at hpre ⊢
  by_cases h9 : (decide (-256 ≤ off.toInt) && decide (off.toInt ≤ 255)) = true
  · simp only [h9, ↓reduceIte] at hpre ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h9
    exact weakenRegs
      ((liftLoaded1 (stepSpec_ldurWidth zones (wordAddr base wOff) mw (gprOf dst) xFrameTop
          (BitVec.ofInt 9 off.toInt) hrd (by decide)) hsz hpre).conseq
        (fun _ h => h)
        (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ =>
          ⟨hl', by rw [hpc', wordAddr_succ], by rw [hrd', signExtend_imm9_eq_ofInt off.toInt h9.1 h9.2]⟩))
      hsubR
  · simp only [h9, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
    by_cases hneg : (decide (-4095 ≤ off.toInt) && decide (off.toInt < -256)) = true
    · simp only [hneg, ↓reduceIte] at hpre ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hneg
      let b1 := b.emitArm64Word (encodeSubImm64 xTmp1 xFrameTop (BitVec.ofNat 12 (-off.toInt).toNat))
      have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre
      have hsz1 : b1.bytes.size = 4 * (wOff + 1) := by simp [b1, hsz]; omega
      have sp1 := liftLoaded1 (stepSpec_subImm64 zones (wordAddr base wOff) xTmp1 xFrameTop
          (BitVec.ofNat 12 (-off.toInt).toNat) (by decide)) hsz hpre1
      have sp2 := liftLoaded1 (stepSpec_loadWidth zones (wordAddr base (wOff + 1)) mw (gprOf dst) xTmp1 0#12 hrd (by decide)) hsz1 hpre
      rw [← hcomm]
      exact sp1.seq sp2
        (fun _ _ _ _ _ ⟨hl1, hpc1, _⟩ => ⟨hl1, by rw [hpc1, wordAddr_succ]⟩)
        (fun s s1 _ _ _ hf1 ⟨_, _, ht1⟩ _ ⟨hl2, hpc2, hrd2⟩ => by
          refine ⟨hl2, by rw [hpc2, wordAddr_succ, Nat.add_assoc], ?_⟩
          rw [hrd2, ht1, sub_imm12_eq_add_ofInt _ off.toInt hneg.1 (by omega),
              read_mem_bytes_eq_of_mem_eq hf1.mem_eq_of_pure]
          cases mw <;> simp)
    · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
      by_cases hpos : (decide (256 ≤ off.toInt) && decide (off.toInt ≤ 4095)) = true
      · simp only [hpos, ↓reduceIte] at hpre ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos
        let b1 := b.emitArm64Word (encodeAddImm64 xTmp1 xFrameTop (BitVec.ofNat 12 off.toInt.toNat))
        have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre
        have hsz1 : b1.bytes.size = 4 * (wOff + 1) := by simp [b1, hsz]; omega
        have sp1 := liftLoaded1 (stepSpec_addImm64 zones (wordAddr base wOff) xTmp1 xFrameTop
            (BitVec.ofNat 12 off.toInt.toNat) (by decide)) hsz hpre1
        have sp2 := liftLoaded1 (stepSpec_loadWidth zones (wordAddr base (wOff + 1)) mw (gprOf dst) xTmp1 0#12 hrd (by decide)) hsz1 hpre
        rw [← hcomm]
        exact sp1.seq sp2
          (fun _ _ _ _ _ ⟨hl1, hpc1, _⟩ => ⟨hl1, by rw [hpc1, wordAddr_succ]⟩)
          (fun s s1 _ _ _ hf1 ⟨_, _, ht1⟩ _ ⟨hl2, hpc2, hrd2⟩ => by
            refine ⟨hl2, by rw [hpc2, wordAddr_succ, Nat.add_assoc], ?_⟩
            rw [hrd2, ht1, add_imm12_eq_add_ofInt _ off.toInt (by omega) hpos.2,
                read_mem_bytes_eq_of_mem_eq hf1.mem_eq_of_pure]
            cases mw <;> simp)
      · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
        let b1 := emitMovImm64ToBuf b xTmp1 (sextInt64 off.toInt)
        let b2 := b1.emitArm64Word (encodeAddReg64 xTmp1 xFrameTop xTmp1)
        have hpre2 : CodeBuf.IsPrefix b2.bytes finalBuf := (isPrefix_emitArm64Word b2 _).trans hpre
        have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre2
        have hsz1 : b1.bytes.size = 4 * (wOff + measureMovImm64Words (sextInt64 off.toInt)) := by
          simp [b1, hsz]; omega
        have hsz2 : b2.bytes.size = 4 * (wOff + measureMovImm64Words (sextInt64 off.toInt) + 1) := by
          simp [b2, hsz1]; omega
        have sp1 := emitMovImm64ToBuf_spec zones base finalBuf b wOff xTmp1 (sextInt64 off.toInt)
          (by decide) hsz hpre1
        have sp2 := liftLoaded1 (stepSpec_addReg64 zones (wordAddr base (wOff + measureMovImm64Words (sextInt64 off.toInt)))
            xTmp1 xFrameTop xTmp1 (by decide) (by decide) (by decide)) hsz1 hpre2
        have sp12 := sp1.seq sp2
          (fun _ _ _ _ _ ⟨hl1, hpc1, _⟩ => ⟨hl1, hpc1⟩)
          (fun s s1 s2 _ _ hf1 ⟨_, _, hm1⟩ hf2 ⟨hl2, hpc2, ht1⟩ => by
            have hft1 : r (.GPR xFrameTop) s1 = r (.GPR xFrameTop) s := hf1.gpr xFrameTop (by decide)
            have hsext : (sextInt64 off.toInt).toBitVec = BitVec.ofInt 64 off.toInt := rfl
            exact (⟨hl2, by rw [hpc2, wordAddr_succ], by rw [ht1, hft1, hm1, hsext],
              hf2.mem_eq_of_pure.trans hf1.mem_eq_of_pure⟩ :
              CodeBuf.LoadedArm64 s2 base finalBuf ∧
              r .PC s2 = wordAddr base (wOff + measureMovImm64Words (sextInt64 off.toInt) + 1) ∧
              r (.GPR xTmp1) s2 = r (.GPR xFrameTop) s + BitVec.ofInt 64 off.toInt ∧ s2.mem = s.mem))
        have sp3 := liftLoaded1 (stepSpec_loadWidth zones
            (wordAddr base (wOff + measureMovImm64Words (sextInt64 off.toInt) + 1))
            mw (gprOf dst) xTmp1 0#12 hrd (by decide)) hsz2 hpre
        have hor : ((regBit xTmp1.toNat ||| regBit xTmp1.toNat) ||| regBit (gprOf dst).toNat) =
            (regBit (gprOf dst).toNat ||| regBit xTmp1.toNat) := by
          apply UInt32.toBitVec_inj.mp; simp [UInt32.toBitVec_or, BitVec.or_comm]
        have hadd : measureMovImm64Words (sextInt64 off.toInt) + 1 + 1 =
            measureMovImm64Words (sextInt64 off.toInt) + 2 := by omega
        rw [← hor, ← hadd]
        exact sp12.seq sp3
          (fun _ _ _ _ _ ⟨hl2, hpc2, _, _⟩ => ⟨hl2, hpc2⟩)
          (fun s s2 _ _ _ _ ⟨_, _, ht1, hm2⟩ _ ⟨hl3, hpc3, hrd3⟩ => by
            refine ⟨hl3, by rw [hpc3, wordAddr_succ]; congr 1, ?_⟩
            rw [hrd3, ht1, read_mem_bytes_eq_of_mem_eq hm2]
            cases mw <;> simp)

/-- **Single-Source Direct `Arm64StepSpec` on `emitFastFrameStoreRegToBuf` (1-insn `STUR`):** -/
theorem emitFastFrameStoreRegToBuf_stur_spec (zones : ZoneMap) (zMod : UInt8)
    (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (mw : MemWidth) (src : Reg) (off : Int16)
    (hsrc : src.toNat < 11) (hlo : -256 ≤ off.toInt) (hhi : off.toInt ≤ 255)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitFastFrameStoreRegToBuf b mw src off).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 zMod
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff ∧
        ∀ a : BitVec 64, (zMod &&& zones a == 0) = true →
          (write_mem_bytes mw.bytes.toNat (r (.GPR xFrameTop) s + BitVec.ofInt 64 off.toInt)
            (BitVec.setWidth (mw.bytes.toNat * 8) (r (.GPR (gprOf src)) s)) s).mem a = s.mem a)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + 1) ∧
        s' = w .PC (wordAddr base (wOff + 1))
          (write_mem_bytes mw.bytes.toNat (r (.GPR xFrameTop) s + BitVec.ofInt 64 off.toInt)
            (BitVec.setWidth (mw.bytes.toNat * 8) (r (.GPR (gprOf src)) s)) s)) := by
  have hcond : (decide (-256 ≤ off.toInt) && decide (off.toInt ≤ 255)) = true := by simp [hlo, hhi]
  unfold emitFastFrameStoreRegToBuf at hpre
  simp only [hcond, ↓reduceIte] at hpre
  have h9 := signExtend_imm9_eq_ofInt off.toInt hlo hhi
  exact (stepSpec_sturWidth zones zMod (wordAddr base wOff) mw (gprOf src) xFrameTop
      (BitVec.ofInt 9 off.toInt) (sbpfGpr_ne_31 hsrc) (by decide)).conseq
    (fun s ⟨hl, hpc, hz⟩ => ⟨hpc, fetch_inst_of_emitArm64Word hl hpre hsz, by simpa [h9] using hz⟩)
    (fun s s' _ ⟨hl, _, _⟩ hf ⟨hpc', hst⟩ =>
      ⟨loadedArm64_of_program_eq hl hf.prog, by rw [hpc', wordAddr_succ],
       by rw [hst, h9, wordAddr_succ]⟩)

private theorem scaled_imm12_eq_ofNat (mw : MemWidth) (delta : Nat)
    (halign : delta % memWidthScale mw = 0) (hlt : delta / memWidthScale mw < 4096) :
    BitVec.zeroExtend 64 (BitVec.ofNat 12 (delta / memWidthScale mw)) <<<
      (match mw with | .b1 => 0 | .b2 => 1 | .b4 => 2 | .b8 => 3) = BitVec.ofNat 64 delta := by
  apply BitVec.eq_of_toNat_eq
  cases mw <;>
    (simp only [memWidthScale] at halign hlt ⊢;
     simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
                BitVec.toNat_ofNat, Nat.shiftLeft_eq];
     omega)

/-- **Single-Source Direct `Arm64StepSpec` on `emitFastWinLoadToBuf` (Zero `xTmp1` Clobber!):**
    Loads `[winReg + delta]` into `dst` (using `dst` itself as scratch when `dst ≠ winReg`)
    with footprint strictly `regBit dst.toNat` across ALL 4 widths and ALL offsets! -/
theorem emitFastWinLoadToBuf_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (winReg : BitVec 5) (mw : MemWidth) (dst : BitVec 5) (delta : Nat)
    (h_dst : dst ≠ 31#5) (h_win : winReg ≠ 31#5) (h_dst_win : dst ≠ winReg)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitFastWinLoadToBuf b winReg mw dst delta).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones (measureFastWinAccessWords mw delta)
      (regBit dst.toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureFastWinAccessWords mw delta) ∧
        r (.GPR dst) s' = BitVec.setWidth 64
          (read_mem_bytes mw.bytes.toNat (r (.GPR winReg) s + BitVec.ofNat 64 delta) s)) := by
  have hneB : (dst == winReg) = false := beq_false_of_ne h_dst_win
  have hor2 : (regBit dst.toNat ||| regBit dst.toNat) = regBit dst.toNat := by
    apply UInt32.toBitVec_inj.mp; simp
  unfold emitFastWinLoadToBuf at hpre
  unfold measureFastWinAccessWords
  simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
  by_cases hsc : (delta % memWidthScale mw == 0 && decide (delta / memWidthScale mw < 4096)) = true
  · simp only [hsc, ↓reduceIte] at hpre ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsc
    exact (liftLoaded1 (stepSpec_loadWidth zones (wordAddr base wOff) mw dst winReg
        (BitVec.ofNat 12 (delta / memWidthScale mw)) h_dst h_win) hsz hpre).conseq
      (fun _ h => h)
      (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ =>
        ⟨hl', by rw [hpc', wordAddr_succ], by
          rw [hrd']; congr 2
          have heq := scaled_imm12_eq_ofNat mw delta hsc.1 hsc.2
          cases mw <;> exact congrArg (r (.GPR winReg) _ + ·) heq⟩)
  · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
    by_cases hlt : delta < 4096
    · simp only [hlt, ↓reduceIte] at hpre ⊢
      let b1 := b.emitArm64Word (encodeAddImm64 dst winReg (BitVec.ofNat 12 delta))
      have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre
      have hsz1 : b1.bytes.size = 4 * (wOff + 1) := by simp [b1, hsz]; omega
      have himm : BitVec.zeroExtend 64 (BitVec.ofNat 12 delta) = BitVec.ofNat 64 delta := by
        apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (show delta < 2 ^ 12 by omega)]
      have sp1 := liftLoaded1 (stepSpec_addImm64 zones (wordAddr base wOff) dst winReg (BitVec.ofNat 12 delta) h_dst) hsz hpre1
      have sp2 := liftLoaded1 (stepSpec_loadWidth zones (wordAddr base (wOff + 1)) mw dst dst 0#12 h_dst h_dst) hsz1 hpre
      rw [← hor2]
      exact sp1.seq sp2
        (fun _ _ _ _ _ ⟨hl1, hpc1, _⟩ => ⟨hl1, by rw [hpc1, wordAddr_succ]⟩)
        (fun s s1 _ _ _ hf1 ⟨_, _, ht1⟩ _ ⟨hl2, hpc2, hrd2⟩ => by
          refine ⟨hl2, by rw [hpc2, wordAddr_succ, Nat.add_assoc], ?_⟩
          rw [hrd2, ht1, himm, read_mem_bytes_eq_of_mem_eq hf1.mem_eq_of_pure]
          cases mw <;> simp)
    · simp only [hlt, ↓reduceIte] at hpre ⊢
      let b1 := emitMovImm64ToBuf b dst (UInt64.ofNat delta)
      let b2 := b1.emitArm64Word (encodeAddReg64 dst winReg dst)
      have hpre2 : CodeBuf.IsPrefix b2.bytes finalBuf := (isPrefix_emitArm64Word b2 _).trans hpre
      have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre2
      have hsz1 : b1.bytes.size = 4 * (wOff + measureMovImm64Words (UInt64.ofNat delta)) := by
        simp [b1, hsz]; omega
      have hsz2 : b2.bytes.size = 4 * (wOff + measureMovImm64Words (UInt64.ofNat delta) + 1) := by
        simp [b2, hsz1]; omega
      have sp1 := emitMovImm64ToBuf_spec zones base finalBuf b wOff dst (UInt64.ofNat delta) h_dst hsz hpre1
      have sp2 := liftLoaded1 (stepSpec_addReg64 zones (wordAddr base (wOff + measureMovImm64Words (UInt64.ofNat delta)))
          dst winReg dst h_dst h_win h_dst) hsz1 hpre2
      have sp12 := sp1.seq sp2
        (fun _ _ _ _ _ ⟨hl1, hpc1, _⟩ => ⟨hl1, hpc1⟩)
        (fun s s1 s2 _ _ hf1 ⟨_, _, hm1⟩ hf2 ⟨hl2, hpc2, ht1⟩ => by
          have hwin1 : r (.GPR winReg) s1 = r (.GPR winReg) s := hf1.gpr winReg (regBit_disj_of_ne h_dst_win)
          exact (⟨hl2, by rw [hpc2, wordAddr_succ], by rw [ht1, hwin1, hm1]; rfl,
            hf2.mem_eq_of_pure.trans hf1.mem_eq_of_pure⟩ :
            CodeBuf.LoadedArm64 s2 base finalBuf ∧
            r .PC s2 = wordAddr base (wOff + measureMovImm64Words (UInt64.ofNat delta) + 1) ∧
            r (.GPR dst) s2 = r (.GPR winReg) s + BitVec.ofNat 64 delta ∧ s2.mem = s.mem))
      have sp3 := liftLoaded1 (stepSpec_loadWidth zones
          (wordAddr base (wOff + measureMovImm64Words (UInt64.ofNat delta) + 1))
          mw dst dst 0#12 h_dst h_dst) hsz2 hpre
      have hor3 : ((regBit dst.toNat ||| regBit dst.toNat) ||| regBit dst.toNat) = regBit dst.toNat := by
        apply UInt32.toBitVec_inj.mp; simp
      have hadd : measureMovImm64Words (UInt64.ofNat delta) + 1 + 1 =
          measureMovImm64Words (UInt64.ofNat delta) + 2 := by omega
      rw [← hor3, ← hadd]
      exact sp12.seq sp3
        (fun _ _ _ _ _ ⟨hl2, hpc2, _, _⟩ => ⟨hl2, hpc2⟩)
        (fun s s2 _ _ _ _ ⟨_, _, ht1, hm2⟩ _ ⟨hl3, hpc3, hrd3⟩ => by
          refine ⟨hl3, by rw [hpc3, wordAddr_succ]; congr 1, ?_⟩
          rw [hrd3, ht1, read_mem_bytes_eq_of_mem_eq hm2]
          cases mw <;> simp)

/-- **Single-Source Direct `Arm64StepSpec` on `emitFastWinStoreRegToBuf` (1-insn scaled `STR`):** -/
theorem emitFastWinStoreRegToBuf_scaled_spec (zones : ZoneMap) (zMod : UInt8)
    (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (winReg : BitVec 5) (mw : MemWidth) (src : BitVec 5) (delta : Nat)
    (h_src : src ≠ 31#5) (h_win : winReg ≠ 31#5)
    (halign : delta % memWidthScale mw = 0) (hlt : delta / memWidthScale mw < 4096)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitFastWinStoreRegToBuf b winReg mw src delta).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 zMod
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff ∧
        ∀ a : BitVec 64, (zMod &&& zones a == 0) = true →
          (write_mem_bytes mw.bytes.toNat (r (.GPR winReg) s + BitVec.ofNat 64 delta)
            (BitVec.setWidth (mw.bytes.toNat * 8) (r (.GPR src) s)) s).mem a = s.mem a)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + 1) ∧
        s' = w .PC (wordAddr base (wOff + 1))
          (write_mem_bytes mw.bytes.toNat (r (.GPR winReg) s + BitVec.ofNat 64 delta)
            (BitVec.setWidth (mw.bytes.toNat * 8) (r (.GPR src) s)) s)) := by
  have hcond : (delta % memWidthScale mw == 0 && decide (delta / memWidthScale mw < 4096)) = true := by
    simp [halign, hlt]
  unfold emitFastWinStoreRegToBuf at hpre
  simp only [hcond, ↓reduceIte] at hpre
  have hsc := scaled_imm12_eq_ofNat mw delta halign hlt
  exact (stepSpec_storeWidth zones zMod (wordAddr base wOff) mw src winReg
      (BitVec.ofNat 12 (delta / memWidthScale mw)) h_src h_win).conseq
    (fun s ⟨hl, hpc, hz⟩ => ⟨hpc, fetch_inst_of_emitArm64Word hl hpre hsz, by
      cases mw <;> exact (by simpa only [hsc] using hz)⟩)
    (fun s s' _ ⟨hl, _, _⟩ hf ⟨hpc', hst⟩ =>
      ⟨loadedArm64_of_program_eq hl hf.prog, by rw [hpc', wordAddr_succ], by
        rw [hst, wordAddr_succ]
        cases mw <;> simp only [hsc]⟩)

/-! ## 4. Direct `emitCmp64FlagsToBuf_spec` & `emitCuDeltaToBuf_spec` (`CSINC xCu`) -/

/-- **Single-Source Direct `Arm64StepSpec` on `emitCmp64FlagsToBuf`:** -/
theorem emitCmp64FlagsToBuf_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cond : JmpCond) (lhs : BitVec 5)
    (isImm : Bool) (rhs : BitVec 5) (cmpImm : Int32)
    (h_lhs : lhs ≠ 31#5) (h_lhs_t1 : lhs ≠ xTmp1) (h_rhs : rhs ≠ 31#5)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitCmp64FlagsToBuf b cond lhs isImm rhs cmpImm).1.bytes finalBuf) :
    let armCond := (emitCmp64FlagsToBuf b cond lhs isImm rhs cmpImm).2
    Arm64StepSpec stepi_arm64_ext zones (measureCmp64FlagsWords cond isImm cmpImm)
      (regBit xTmp1.toNat ||| flagsBit) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureCmp64FlagsWords cond isImm cmpImm) ∧
        ConditionHolds armCond s' =
          evalJcc64 cond (UInt64.ofBitVec (r (.GPR lhs) s))
            (if isImm then sext32To64 cmpImm else UInt64.ofBitVec (r (.GPR rhs) s))) := by
  have hsubF : ((flagsBit &&& (regBit xTmp1.toNat ||| flagsBit)) == flagsBit) = true := by decide
  have hlhsDisj : ((regBit xTmp1.toNat &&& regBit lhs.toNat) == 0) = true :=
    regBit_disj_of_ne h_lhs_t1.symm
  cases isImm with
  | false =>
    unfold emitCmp64FlagsToBuf at hpre ⊢
    unfold measureCmp64FlagsWords
    simp only [Bool.false_eq_true, ↓reduceIte] at hpre ⊢
    by_cases hset : cond = JmpCond.set
    · subst hset
      have hbset : (JmpCond.set == JmpCond.set) = true := rfl
      simp only [hbset, ↓reduceIte] at hpre ⊢
      exact weakenRegs
        ((liftLoaded1 (stepSpec_tstReg64 zones (wordAddr base wOff) lhs rhs h_lhs h_rhs) hsz hpre).conseq
          (fun _ h => h)
          (fun _ _ _ _ _ ⟨hl', hpc', hcd⟩ => ⟨hl', by rw [hpc', wordAddr_succ], hcd⟩))
        hsubF
    · have hbq : (cond == JmpCond.set) = false := by cases cond <;> first | rfl | exact absurd rfl hset
      simp only [hbq, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
      exact weakenRegs
        ((liftLoaded1 (stepSpec_cmpReg64 zones (wordAddr base wOff) lhs rhs h_lhs h_rhs) hsz hpre).conseq
          (fun _ h => h)
          (fun _ _ _ _ _ ⟨hl', hpc', hcd⟩ => ⟨hl', by rw [hpc', wordAddr_succ], hcd cond hset⟩))
        hsubF
  | true =>
    unfold emitCmp64FlagsToBuf at hpre ⊢
    unfold measureCmp64FlagsWords
    simp only [↓reduceIte] at hpre ⊢
    by_cases hset : cond = JmpCond.set
    · subst hset
      have hbset : (JmpCond.set == JmpCond.set) = true := rfl
      simp only [hbset, ↓reduceIte] at hpre ⊢
      let b1 := emitMovImm64ToBuf b xTmp1 (sext32To64 cmpImm)
      have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre
      have hsz1 : b1.bytes.size = 4 * (wOff + measureMovImm64Words (sext32To64 cmpImm)) := by
        simp [b1, hsz]; omega
      have sp1 := emitMovImm64ToBuf_spec zones base finalBuf b wOff xTmp1 (sext32To64 cmpImm)
        (by decide) hsz hpre1
      have sp2 := liftLoaded1 (stepSpec_tstReg64 zones (wordAddr base (wOff + measureMovImm64Words (sext32To64 cmpImm)))
          lhs xTmp1 h_lhs (by decide)) hsz1 hpre
      exact sp1.seq sp2
        (fun _ _ _ _ _ ⟨hl1, hpc1, _⟩ => ⟨hl1, hpc1⟩)
        (fun s s1 _ _ _ hf1 ⟨_, _, ht1⟩ _ ⟨hl2, hpc2, hcd2⟩ =>
          ⟨hl2, by rw [hpc2, wordAddr_succ, Nat.add_assoc],
           by rw [hcd2, ht1, hf1.gpr lhs hlhsDisj, UInt64.ofBitVec_toBitVec]⟩)
    · have hbq : (cond == JmpCond.set) = false := by cases cond <;> first | rfl | exact absurd rfl hset
      simp only [hbq, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
      by_cases h12 : (decide (0 ≤ cmpImm.toInt) && decide (cmpImm.toInt < 4096)) = true
      · simp only [h12, ↓reduceIte] at hpre ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h12
        have hsext := zeroExtend_imm12_eq_sext cmpImm h12.1 h12.2
        exact weakenRegs
          ((liftLoaded1 (stepSpec_cmpImm64 zones (wordAddr base wOff) lhs (BitVec.ofNat 12 cmpImm.toInt.toNat)) hsz hpre).conseq
            (fun _ h => h)
            (fun _ _ _ _ _ ⟨hl', hpc', hcd⟩ =>
              ⟨hl', by rw [hpc', wordAddr_succ], by rw [hcd cond hset, hsext, UInt64.ofBitVec_toBitVec]⟩))
          hsubF
      · simp only [h12, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
        let b1 := emitMovImm64ToBuf b xTmp1 (sext32To64 cmpImm)
        have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre
        have hsz1 : b1.bytes.size = 4 * (wOff + measureMovImm64Words (sext32To64 cmpImm)) := by
          simp [b1, hsz]; omega
        have sp1 := emitMovImm64ToBuf_spec zones base finalBuf b wOff xTmp1 (sext32To64 cmpImm)
          (by decide) hsz hpre1
        have sp2 := liftLoaded1 (stepSpec_cmpReg64 zones (wordAddr base (wOff + measureMovImm64Words (sext32To64 cmpImm)))
            lhs xTmp1 h_lhs (by decide)) hsz1 hpre
        exact sp1.seq sp2
          (fun _ _ _ _ _ ⟨hl1, hpc1, _⟩ => ⟨hl1, hpc1⟩)
          (fun s s1 _ _ _ hf1 ⟨_, _, ht1⟩ _ ⟨hl2, hpc2, hcd2⟩ =>
            ⟨hl2, by rw [hpc2, wordAddr_succ, Nat.add_assoc],
             by rw [hcd2 cond hset, ht1, hf1.gpr lhs hlhsDisj, UInt64.ofBitVec_toBitVec]⟩)

/-- Exact CU refund formula after pre-deducting `max(cuTaken, cuAlt)`. -/
@[inline] def expectedCuRefund (condHolds : Bool) (cuTaken cuAlt : UInt8) : BitVec 64 :=
  if cuTaken == cuAlt then 0#64
  else if cuTaken < cuAlt then
    if condHolds then BitVec.ofNat 64 (cuAlt - cuTaken).toNat else 0#64
  else
    if condHolds then 0#64 else BitVec.ofNat 64 (cuTaken - cuAlt).toNat

/-- **Single-Source Direct `Arm64StepSpec` on `emitCuDeltaToBuf` (`CSINC xCu` 1-word refund!):** -/
theorem emitCuDeltaToBuf_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (armCond : BitVec 4) (cuTaken cuAlt : UInt8)
    (h14 : armCond ≠ 14#4) (h15 : armCond ≠ 15#4)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitCuDeltaToBuf b armCond cuTaken cuAlt).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones (measureCuDeltaWords cuTaken cuAlt)
      (regBit xCu.toNat ||| regBit xTmp2.toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureCuDeltaWords cuTaken cuAlt) ∧
        r (.GPR xCu) s' = r (.GPR xCu) s + expectedCuRefund (ConditionHolds armCond s) cuTaken cuAlt) := by
  have hsubCu : ((regBit xCu.toNat &&& (regBit xCu.toNat ||| regBit xTmp2.toNat)) == regBit xCu.toNat) = true := by decide
  have hcomm : (regBit xTmp2.toNat ||| regBit xCu.toNat) = (regBit xCu.toNat ||| regBit xTmp2.toNat) := by decide
  unfold emitCuDeltaToBuf at hpre
  unfold measureCuDeltaWords expectedCuRefund
  dsimp only at hpre ⊢
  by_cases heq : (cuTaken == cuAlt) = true
  · simp only [heq, ↓reduceIte, Nat.add_zero] at hpre ⊢
    exact ⟨fun s herr ⟨hl, hpc⟩ =>
      ⟨(Arm64Frame.refl zones s herr).weaken (by simp) (by simp),
       hl, hpc, by simp only [runSteps, BitVec.add_zero]⟩⟩
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
    by_cases hlt : cuTaken < cuAlt
    · simp only [hlt, ↓reduceIte] at hpre ⊢
      by_cases hd1 : (cuAlt - cuTaken == 1) = true
      · simp only [hd1, ↓reduceIte] at hpre ⊢
        have h1 : (cuAlt - cuTaken).toNat = 1 := by
          have := beq_iff_eq.mp hd1; rw [this]; rfl
        exact weakenRegs
          ((liftLoaded1 (stepSpec_csinc64 zones (wordAddr base wOff) xCu xCu xCu (armCond ^^^ 1#4)
              (by decide) (by decide) (by decide)) hsz hpre).conseq
            (fun _ h => h)
            (fun s _ _ _ _ ⟨hl', hpc', hcu'⟩ =>
              ⟨hl', by rw [hpc', wordAddr_succ], by
                rw [hcu', conditionHolds_invert armCond h14 h15 s, h1]
                cases ConditionHolds armCond s <;> simp⟩))
          hsubCu
      · simp only [hd1, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
        let diff := (cuAlt - cuTaken).toNat
        have hlt4096 : diff < 4096 := Nat.lt_trans (cuAlt - cuTaken).toBitVec.isLt (by decide)
        have himm : BitVec.zeroExtend 64 (BitVec.ofNat 12 diff) = BitVec.ofNat 64 diff := by
          apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hlt4096]
        let b1 := b.emitArm64Word (encodeAddImm64 xTmp2 xCu (BitVec.ofNat 12 diff))
        have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre
        have hsz1 : b1.bytes.size = 4 * (wOff + 1) := by simp [b1, hsz]; omega
        have sp1 := liftLoaded1 (stepSpec_addImm64 zones (wordAddr base wOff) xTmp2 xCu (BitVec.ofNat 12 diff) (by decide)) hsz hpre1
        have sp2 := liftLoaded1 (stepSpec_csel64 zones (wordAddr base (wOff + 1)) xCu xTmp2 xCu armCond
            (by decide) (by decide) (by decide)) hsz1 hpre
        rw [← hcomm]
        exact sp1.seq sp2
          (fun _ _ _ _ _ ⟨hl1, hpc1, _⟩ => ⟨hl1, by rw [hpc1, wordAddr_succ]⟩)
          (fun s s1 _ _ _ hf1 ⟨_, _, ht2⟩ _ ⟨hl2, hpc2, hcu2⟩ => by
            have hflg := hf1.flags (by decide)
            have hcond1 : ConditionHolds armCond s1 = ConditionHolds armCond s := by
              unfold ConditionHolds; simp [hflg.1, hflg.2.1, hflg.2.2.1, hflg.2.2.2]
            have hcu1 : r (.GPR xCu) s1 = r (.GPR xCu) s := hf1.gpr xCu (by decide)
            refine ⟨hl2, by rw [hpc2, wordAddr_succ, Nat.add_assoc], ?_⟩
            rw [hcu2, hcond1, ht2, hcu1, himm]
            cases ConditionHolds armCond s <;> simp [diff])
    · simp only [hlt, ↓reduceIte] at hpre ⊢
      by_cases hd1 : (cuTaken - cuAlt == 1) = true
      · simp only [hd1, ↓reduceIte] at hpre ⊢
        have h1 : (cuTaken - cuAlt).toNat = 1 := by
          have := beq_iff_eq.mp hd1; rw [this]; rfl
        exact weakenRegs
          ((liftLoaded1 (stepSpec_csinc64 zones (wordAddr base wOff) xCu xCu xCu armCond
              (by decide) (by decide) (by decide)) hsz hpre).conseq
            (fun _ h => h)
            (fun s _ _ _ _ ⟨hl', hpc', hcu'⟩ =>
              ⟨hl', by rw [hpc', wordAddr_succ], by
                rw [hcu', h1]; cases ConditionHolds armCond s <;> simp⟩))
          hsubCu
      · simp only [hd1, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
        let diff := (cuTaken - cuAlt).toNat
        have hlt4096 : diff < 4096 := Nat.lt_trans (cuTaken - cuAlt).toBitVec.isLt (by decide)
        have himm : BitVec.zeroExtend 64 (BitVec.ofNat 12 diff) = BitVec.ofNat 64 diff := by
          apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hlt4096]
        let b1 := b.emitArm64Word (encodeAddImm64 xTmp2 xCu (BitVec.ofNat 12 diff))
        have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre
        have hsz1 : b1.bytes.size = 4 * (wOff + 1) := by simp [b1, hsz]; omega
        have sp1 := liftLoaded1 (stepSpec_addImm64 zones (wordAddr base wOff) xTmp2 xCu (BitVec.ofNat 12 diff) (by decide)) hsz hpre1
        have sp2 := liftLoaded1 (stepSpec_csel64 zones (wordAddr base (wOff + 1)) xCu xCu xTmp2 armCond
            (by decide) (by decide) (by decide)) hsz1 hpre
        rw [← hcomm]
        exact sp1.seq sp2
          (fun _ _ _ _ _ ⟨hl1, hpc1, _⟩ => ⟨hl1, by rw [hpc1, wordAddr_succ]⟩)
          (fun s s1 _ _ _ hf1 ⟨_, _, ht2⟩ _ ⟨hl2, hpc2, hcu2⟩ => by
            have hflg := hf1.flags (by decide)
            have hcond1 : ConditionHolds armCond s1 = ConditionHolds armCond s := by
              unfold ConditionHolds; simp [hflg.1, hflg.2.1, hflg.2.2.1, hflg.2.2.2]
            have hcu1 : r (.GPR xCu) s1 = r (.GPR xCu) s := hf1.gpr xCu (by decide)
            refine ⟨hl2, by rw [hpc2, wordAddr_succ, Nat.add_assoc], ?_⟩
            rw [hcu2, hcond1, ht2, hcu1, himm]
            cases ConditionHolds armCond s <;> simp [diff])

/-! ## 5. Patched `imm19`/`imm26` Branch Specs & Callee-Pop `emitCalleeRetHelperToBuf_spec` -/

private theorem wordAddr_add_signed_bytes (base : BitVec 64) (fromW tgtW : Nat) :
    wordAddr base fromW + BitVec.ofInt 64 (4 * ((tgtW : Int) - (fromW : Int))) = wordAddr base tgtW := by
  unfold wordAddr
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  apply Int.ofNat_inj.mp
  have h1 : (4 * ((tgtW : Int) - (fromW : Int)) % (2 ^ 64 : Nat)).toNat =
      4 * ((tgtW : Int) - (fromW : Int)) % (2 ^ 64 : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  simp only [Int.natCast_emod, Int.natCast_add, Int.natCast_mul]
  rw [h1]
  have hM : ((2 ^ 64 : Nat) : Int) = 2 ^ 64 := rfl
  rw [hM, Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  congr 1; omega

/-- Pure-kernel signed `imm26` branch offset arithmetic (±128 MiB `B`/`BL` range). -/
theorem wordAddr_add_imm26 (base : BitVec 64) (fromW tgtW : Nat)
    (hlo : -(2 ^ 25 : Int) ≤ (tgtW : Int) - (fromW : Int))
    (hhi : (tgtW : Int) - (fromW : Int) < 2 ^ 25) :
    wordAddr base fromW + BitVec.signExtend 64 (BitVec.ofInt 26 ((tgtW : Int) - (fromW : Int)) ++ 0b00#2) =
      wordAddr base tgtW := by
  have hsext : BitVec.signExtend 64 (BitVec.ofInt 26 ((tgtW : Int) - (fromW : Int)) ++ 0b00#2) =
      BitVec.ofInt 64 (4 * ((tgtW : Int) - (fromW : Int))) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt]
    have h28 : (BitVec.ofInt 26 ((tgtW : Int) - (fromW : Int)) ++ 0b00#2).toInt =
        4 * ((tgtW : Int) - (fromW : Int)) := by
      have hd : ((tgtW : Int) - (fromW : Int)).bmod (2 ^ 26) = (tgtW : Int) - (fromW : Int) := by
        rw [Int.bmod_def]
        by_cases hnn : 0 ≤ (tgtW : Int) - (fromW : Int)
        · rw [Int.emod_eq_of_lt hnn (by omega)]; split <;> omega
        · have hm : ((tgtW : Int) - (fromW : Int)) % (2 ^ 26 : Nat) = (tgtW : Int) - (fromW : Int) + 2 ^ 26 := by
            have h1 : (((tgtW : Int) - (fromW : Int)) + 2 ^ 26) % (2 ^ 26 : Int) = ((tgtW : Int) - (fromW : Int)) + 2 ^ 26 :=
              Int.emod_eq_of_lt (by omega) (by omega)
            rwa [Int.add_emod_right] at h1
          rw [hm]; split <;> omega
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_append]
      have h26t : (BitVec.ofInt 26 ((tgtW : Int) - (fromW : Int))).toInt = (tgtW : Int) - (fromW : Int) := by
        rw [BitVec.toInt_ofInt, hd]
      rw [BitVec.toInt_eq_toNat_cond] at h26t
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftLeft_eq, Nat.or_zero]
      split at h26t <;> split <;> omega
    have hb64 : (4 * ((tgtW : Int) - (fromW : Int))).bmod (2 ^ 64) = 4 * ((tgtW : Int) - (fromW : Int)) := by
      rw [Int.bmod_def]
      by_cases hnn : 0 ≤ 4 * ((tgtW : Int) - (fromW : Int))
      · rw [Int.emod_eq_of_lt hnn (by omega)]; split <;> omega
      · have hm : (4 * ((tgtW : Int) - (fromW : Int))) % (2 ^ 64 : Nat) =
            4 * ((tgtW : Int) - (fromW : Int)) + 2 ^ 64 := by
          have h1 : (4 * ((tgtW : Int) - (fromW : Int)) + (2 ^ 64 : Int)) % (2 ^ 64 : Int) =
              4 * ((tgtW : Int) - (fromW : Int)) + (2 ^ 64 : Int) := Int.emod_eq_of_lt (by omega) (by omega)
          rwa [Int.add_emod_right] at h1
        rw [hm]; split <;> omega
    rw [h28, hb64]
  rw [hsext]; exact wordAddr_add_signed_bytes base fromW tgtW

/-- Pure-kernel signed `imm19` branch offset arithmetic (`<= 640 KiB` islands stay strictly inside ±1 MiB). -/
theorem wordAddr_add_imm19 (base : BitVec 64) (fromW tgtW : Nat)
    (hlo : -(2 ^ 18 : Int) ≤ (tgtW : Int) - (fromW : Int))
    (hhi : (tgtW : Int) - (fromW : Int) < 2 ^ 18) :
    wordAddr base fromW + BitVec.signExtend 64 (BitVec.ofInt 19 ((tgtW : Int) - (fromW : Int)) ++ 0b00#2) =
      wordAddr base tgtW := by
  have hsext : BitVec.signExtend 64 (BitVec.ofInt 19 ((tgtW : Int) - (fromW : Int)) ++ 0b00#2) =
      BitVec.ofInt 64 (4 * ((tgtW : Int) - (fromW : Int))) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt]
    have h21 : (BitVec.ofInt 19 ((tgtW : Int) - (fromW : Int)) ++ 0b00#2).toInt =
        4 * ((tgtW : Int) - (fromW : Int)) := by
      have hd : ((tgtW : Int) - (fromW : Int)).bmod (2 ^ 19) = (tgtW : Int) - (fromW : Int) := by
        rw [Int.bmod_def]
        by_cases hnn : 0 ≤ (tgtW : Int) - (fromW : Int)
        · rw [Int.emod_eq_of_lt hnn (by omega)]; split <;> omega
        · have hm : ((tgtW : Int) - (fromW : Int)) % (2 ^ 19 : Nat) = (tgtW : Int) - (fromW : Int) + 2 ^ 19 := by
            have h1 : (((tgtW : Int) - (fromW : Int)) + 2 ^ 19) % (2 ^ 19 : Int) = ((tgtW : Int) - (fromW : Int)) + 2 ^ 19 :=
              Int.emod_eq_of_lt (by omega) (by omega)
            rwa [Int.add_emod_right] at h1
          rw [hm]; split <;> omega
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_append]
      have h19t : (BitVec.ofInt 19 ((tgtW : Int) - (fromW : Int))).toInt = (tgtW : Int) - (fromW : Int) := by
        rw [BitVec.toInt_ofInt, hd]
      rw [BitVec.toInt_eq_toNat_cond] at h19t
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftLeft_eq, Nat.or_zero]
      split at h19t <;> split <;> omega
    have hb64 : (4 * ((tgtW : Int) - (fromW : Int))).bmod (2 ^ 64) = 4 * ((tgtW : Int) - (fromW : Int)) := by
      rw [Int.bmod_def]
      by_cases hnn : 0 ≤ 4 * ((tgtW : Int) - (fromW : Int))
      · rw [Int.emod_eq_of_lt hnn (by omega)]; split <;> omega
      · have hm : (4 * ((tgtW : Int) - (fromW : Int))) % (2 ^ 64 : Nat) =
            4 * ((tgtW : Int) - (fromW : Int)) + 2 ^ 64 := by
          have h1 : (4 * ((tgtW : Int) - (fromW : Int)) + (2 ^ 64 : Int)) % (2 ^ 64 : Int) =
              4 * ((tgtW : Int) - (fromW : Int)) + (2 ^ 64 : Int) := Int.emod_eq_of_lt (by omega) (by omega)
          rwa [Int.add_emod_right] at h1
        rw [hm]; split <;> omega
    rw [h21, hb64]
  rw [hsext]; exact wordAddr_add_signed_bytes base fromW tgtW

/-- Direct `Arm64StepSpec` for a `patchArm64Word`-patched `B` landing on `wordAddr base tgtW`. -/
theorem stepSpec_b_patched (zones : ZoneMap) (base : BitVec 64) (orig : UInt32) (fromW tgtW : Nat)
    (hlo : -(2 ^ 25 : Int) ≤ (tgtW : Int) - (fromW : Int))
    (hhi : (tgtW : Int) - (fromW : Int) < 2 ^ 25) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 0
      (fun s => r .PC s = wordAddr base fromW ∧
        fetch_inst (wordAddr base fromW) s = some (patchArm64Word orig fixupB26 (4 * fromW) (4 * tgtW)).toBitVec)
      (fun _ s' => r .PC s' = wordAddr base tgtW) := by
  rw [patchArm64Word_B_eq]
  exact (stepSpec_b zones (wordAddr base fromW) (BitVec.ofInt 26 ((tgtW : Int) - (fromW : Int)))).conseq
    (fun _ h => h) (fun _ _ _ _ _ hpc => by rw [hpc, wordAddr_add_imm26 base fromW tgtW hlo hhi])

/-- Direct `Arm64StepSpec` for a `patchArm64Word`-patched `BL` setting `X30 := wordAddr base (fromW + 1)`
    and jumping to `wordAddr base tgtW` (zero dead `ADR x30, +4; BL`!). -/
theorem stepSpec_bl_patched (zones : ZoneMap) (base : BitVec 64) (orig : UInt32) (fromW tgtW : Nat)
    (hlo : -(2 ^ 25 : Int) ≤ (tgtW : Int) - (fromW : Int))
    (hhi : (tgtW : Int) - (fromW : Int) < 2 ^ 25) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit 30) 0
      (fun s => r .PC s = wordAddr base fromW ∧
        fetch_inst (wordAddr base fromW) s = some (patchArm64Word orig fixupBl26 (4 * fromW) (4 * tgtW)).toBitVec)
      (fun _ s' => r .PC s' = wordAddr base tgtW ∧ r (.GPR 30#5) s' = wordAddr base (fromW + 1)) := by
  rw [patchArm64Word_Bl_eq]
  exact (stepSpec_bl zones (wordAddr base fromW) (BitVec.ofInt 26 ((tgtW : Int) - (fromW : Int)))).conseq
    (fun _ h => h)
    (fun _ _ _ _ _ ⟨hpc, hlr⟩ =>
      ⟨by rw [hpc, wordAddr_add_imm26 base fromW tgtW hlo hhi], by rw [hlr, wordAddr_succ]⟩)

/-- Direct `Arm64StepSpec` for a `patchArm64Word`-patched `B.cond` within a `<= 640 KiB` island. -/
theorem stepSpec_bcond_patched (zones : ZoneMap) (base : BitVec 64) (cond : BitVec 4) (fromW tgtW : Nat)
    (hlo : -(2 ^ 18 : Int) ≤ (tgtW : Int) - (fromW : Int))
    (hhi : (tgtW : Int) - (fromW : Int) < 2 ^ 18) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 0
      (fun s => r .PC s = wordAddr base fromW ∧
        fetch_inst (wordAddr base fromW) s =
          some (patchArm64Word (UInt32.ofBitVec (encodeBcond cond 0#19)) fixupBcond19 (4 * fromW) (4 * tgtW)).toBitVec)
      (fun s s' => r .PC s' =
        if ConditionHolds cond s then wordAddr base tgtW else wordAddr base (fromW + 1)) := by
  rw [patchArm64Word_Bcond_eq]
  exact (stepSpec_bcond zones (wordAddr base fromW) cond (BitVec.ofInt 19 ((tgtW : Int) - (fromW : Int)))).conseq
    (fun _ h => h)
    (fun s _ _ _ _ hpc => by
      rw [hpc, wordAddr_add_imm19 base fromW tgtW hlo hhi, wordAddr_succ])

/-- Direct `Arm64StepSpec` for a `patchArm64Word`-patched `CBZ Xt, #imm19`. -/
theorem stepSpec_cbz64_patched (zones : ZoneMap) (base : BitVec 64) (rt : BitVec 5) (h_rt : rt ≠ 31#5)
    (fromW tgtW : Nat) (hlo : -(2 ^ 18 : Int) ≤ (tgtW : Int) - (fromW : Int))
    (hhi : (tgtW : Int) - (fromW : Int) < 2 ^ 18) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 0
      (fun s => r .PC s = wordAddr base fromW ∧
        fetch_inst (wordAddr base fromW) s =
          some (patchArm64Word (UInt32.ofBitVec (encodeCbz64 rt 0#19)) fixupCbz64 (4 * fromW) (4 * tgtW)).toBitVec)
      (fun s s' => r .PC s' =
        if r (.GPR rt) s = 0#64 then wordAddr base tgtW else wordAddr base (fromW + 1)) := by
  rw [patchArm64Word_Cbz64_eq]
  exact (stepSpec_cbz64 zones (wordAddr base fromW) rt (BitVec.ofInt 19 ((tgtW : Int) - (fromW : Int))) h_rt).conseq
    (fun _ h => h)
    (fun s _ _ _ _ hpc => by
      rw [hpc, wordAddr_add_imm19 base fromW tgtW hlo hhi, wordAddr_succ])

/-- Direct `Arm64StepSpec` for a `patchArm64Word`-patched `CBNZ Xt, #imm19`. -/
theorem stepSpec_cbnz64_patched (zones : ZoneMap) (base : BitVec 64) (rt : BitVec 5) (h_rt : rt ≠ 31#5)
    (fromW tgtW : Nat) (hlo : -(2 ^ 18 : Int) ≤ (tgtW : Int) - (fromW : Int))
    (hhi : (tgtW : Int) - (fromW : Int) < 2 ^ 18) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 0
      (fun s => r .PC s = wordAddr base fromW ∧
        fetch_inst (wordAddr base fromW) s =
          some (patchArm64Word (UInt32.ofBitVec (encodeCbnz64 rt 0#19)) fixupCbnz64 (4 * fromW) (4 * tgtW)).toBitVec)
      (fun s s' => r .PC s' =
        if r (.GPR rt) s ≠ 0#64 then wordAddr base tgtW else wordAddr base (fromW + 1)) := by
  rw [patchArm64Word_Cbnz64_eq]
  exact (stepSpec_cbnz64 zones (wordAddr base fromW) rt (BitVec.ofInt 19 ((tgtW : Int) - (fromW : Int))) h_rt).conseq
    (fun _ h => h)
    (fun s _ _ _ _ hpc => by
      rw [hpc, wordAddr_add_imm19 base fromW tgtW hlo hhi, wordAddr_succ])

/-- **Single-Source Direct 5-Step Execution Proof on `Arm64Emit.emitCalleeRetHelperToBuf`:**
    Proves that the EXACT production 5-word callee-pop return helper (`SUB xCallDepth, #1;
    LDP r10, xFrameTop, [SP, #32]; LDP r8, r9, [SP, #16]; LDP r6, r7, [SP], #48; RET X30`)
    restores all 6 callee-saved regs + `xFrameTop`, decrements `xCallDepth`, bumps `SP += 48`,
    and jumps to `X30`! -/
theorem emitCalleeRetHelperToBuf_spec (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (s : ArmState)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitCalleeRetHelperToBuf b).bytes finalBuf)
    (hload : CodeBuf.LoadedArm64 s base finalBuf)
    (herr : r .ERR s = .None) (hpc : r .PC s = wordAddr base wOff)
    (hsp : CheckSPAlignment s) :
    let sp0 := r (.GPR 31#5) s
    let p32 := read_mem_bytes 16 (sp0 + 32#64) s
    let p16 := read_mem_bytes 16 (sp0 + 16#64) s
    let p0  := read_mem_bytes 16 sp0 s
    let s' := runSteps stepi_arm64_ext 5 s
    r .ERR s' = .None ∧
    CodeBuf.LoadedArm64 s' base finalBuf ∧
    r .PC s' = r (.GPR 30#5) s ∧
    r (.GPR 31#5) s' = sp0 + 48#64 ∧
    r (.GPR xCallDepth) s' = r (.GPR xCallDepth) s - 1#64 ∧
    r (.GPR (gprOf 6)) s' = BitVec.extractLsb' 0 64 p0 ∧
    r (.GPR (gprOf 7)) s' = BitVec.extractLsb' 64 64 p0 ∧
    r (.GPR (gprOf 8)) s' = BitVec.extractLsb' 0 64 p16 ∧
    r (.GPR (gprOf 9)) s' = BitVec.extractLsb' 64 64 p16 ∧
    r (.GPR (gprOf 10)) s' = BitVec.extractLsb' 0 64 p32 ∧
    r (.GPR xFrameTop) s' = BitVec.extractLsb' 64 64 p32 ∧
    r (.GPR (gprOf 0)) s' = r (.GPR (gprOf 0)) s := by
  unfold emitCalleeRetHelperToBuf at hpre
  let b1 := b.emitArm64Word (encodeSubImm64 xCallDepth xCallDepth 1#12)
  let b2 := b1.emitArm64Word (encodeLdp64Signed (gprOf 10) xFrameTop 31#5 4#7)
  let b3 := b2.emitArm64Word (encodeLdp64Signed (gprOf 8) (gprOf 9) 31#5 2#7)
  let b4 := b3.emitArm64Word (encodeLdp64Post (gprOf 6) (gprOf 7) 31#5 6#7)
  have hpre4 : CodeBuf.IsPrefix b4.bytes finalBuf := (isPrefix_emitArm64Word b4 _).trans hpre
  have hpre3 : CodeBuf.IsPrefix b3.bytes finalBuf := (isPrefix_emitArm64Word b3 _).trans hpre4
  have hpre2 : CodeBuf.IsPrefix b2.bytes finalBuf := (isPrefix_emitArm64Word b2 _).trans hpre3
  have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre2
  have hsz1 : b1.bytes.size = 4 * (wOff + 1) := by simp [b1, hsz]; omega
  have hsz2 : b2.bytes.size = 4 * (wOff + 2) := by simp [b2, hsz1]; omega
  have hsz3 : b3.bytes.size = 4 * (wOff + 3) := by simp [b3, hsz2]; omega
  have hsz4 : b4.bytes.size = 4 * (wOff + 4) := by simp [b4, hsz3]; omega
  -- Step 1: `SUB xCallDepth, xCallDepth, #1`
  obtain ⟨hf1, hpc1, hcd1⟩ :=
    (stepSpec_subImm64 (fun _ => 0) (wordAddr base wOff) xCallDepth xCallDepth 1#12 (by decide)).sound
      s herr ⟨hpc, fetch_inst_of_emitArm64Word hload hpre1 hsz⟩
  let s1 := runSteps stepi_arm64_ext 1 s
  have hl1 : CodeBuf.LoadedArm64 s1 base finalBuf := loadedArm64_of_program_eq hload hf1.prog
  have hpc1' : r .PC s1 = wordAddr base (wOff + 1) := by rw [hpc1, wordAddr_succ]
  have hsp1 : CheckSPAlignment s1 := by
    unfold CheckSPAlignment read_gpr at hsp ⊢; dsimp only [s1]; rw [hf1.sp]; exact hsp
  -- Step 2: `LDP r10, xFrameTop, [SP, #32]`
  obtain ⟨hf2, hpc2, hr10_2, hft_2⟩ :=
    (stepSpec_ldp64Signed (fun _ => 0) (wordAddr base (wOff + 1)) (gprOf 10) xFrameTop 31#5 4#7
      (by decide) (by decide) (by decide)).sound s1 hf1.err ⟨hpc1', fetch_inst_of_emitArm64Word hl1 hpre2 hsz1, fun _ => hsp1⟩
  let s2 := runSteps stepi_arm64_ext 1 s1
  have hl2 : CodeBuf.LoadedArm64 s2 base finalBuf := loadedArm64_of_program_eq hl1 hf2.prog
  have hpc2' : r .PC s2 = wordAddr base (wOff + 2) := by rw [hpc2, wordAddr_succ]
  have hsp2 : CheckSPAlignment s2 := by
    unfold CheckSPAlignment read_gpr at hsp1 ⊢; dsimp only [s2]; rw [hf2.sp]; exact hsp1
  -- Step 3: `LDP r8, r9, [SP, #16]`
  obtain ⟨hf3, hpc3, hr8_3, hr9_3⟩ :=
    (stepSpec_ldp64Signed (fun _ => 0) (wordAddr base (wOff + 2)) (gprOf 8) (gprOf 9) 31#5 2#7
      (by decide) (by decide) (by decide)).sound s2 hf2.err ⟨hpc2', fetch_inst_of_emitArm64Word hl2 hpre3 hsz2, fun _ => hsp2⟩
  let s3 := runSteps stepi_arm64_ext 1 s2
  have hl3 : CodeBuf.LoadedArm64 s3 base finalBuf := loadedArm64_of_program_eq hl2 hf3.prog
  have hpc3' : r .PC s3 = wordAddr base (wOff + 3) := by rw [hpc3, wordAddr_succ]
  have hsp3 : CheckSPAlignment s3 := by
    unfold CheckSPAlignment read_gpr at hsp2 ⊢; dsimp only [s3]; rw [hf3.sp]; exact hsp2
  have hsp_eq3 : r (.GPR 31#5) s3 = r (.GPR 31#5) s := hf3.sp.trans (hf2.sp.trans hf1.sp)
  have hmem1 : s1.mem = s.mem := hf1.mem_eq_of_pure
  have hmem2 : s2.mem = s.mem := hf2.mem_eq_of_pure.trans hmem1
  have hmem3 : s3.mem = s.mem := hf3.mem_eq_of_pure.trans hmem2
  -- Step 4: `LDP r6, r7, [SP], #48`
  have hstep4 := stepi_ext_encodeLdp64Post_sp s3 (wordAddr base (wOff + 3))
    (gprOf 6) (gprOf 7) 6#7 (by decide) (by decide) (by decide) hsp3 hf3.err hpc3'
    (fetch_inst_of_emitArm64Word hl3 hpre4 hsz3)
  let s4 := stepi_arm64_ext s3
  have hl4 : CodeBuf.LoadedArm64 s4 base finalBuf :=
    loadedArm64_of_program_eq hl3 (by simp only [show s4 = _ from hstep4, w_program])
  have herr4 : r .ERR s4 = .None := by
    rw [show s4 = _ from hstep4, r_of_w_different (by decide), r_of_w_different (by decide),
        r_of_w_different (by decide), r_of_w_different (by decide)]; exact hf3.err
  have hpc4 : r .PC s4 = wordAddr base (wOff + 4) := by
    rw [show s4 = _ from hstep4, r_of_w_same, wordAddr_succ]
  -- Step 5: `RET X30`
  obtain ⟨hf5, hpc5⟩ :=
    (stepSpec_ret (fun _ => 0) (wordAddr base (wOff + 4)) 30#5).sound
      s4 herr4 ⟨hpc4, fetch_inst_of_emitArm64Word hl4 hpre hsz4⟩
  have hs5 : runSteps stepi_arm64_ext 5 s = runSteps stepi_arm64_ext 1 s4 := rfl
  have hgpr4 : ∀ reg : BitVec 5, reg ≠ gprOf 6 → reg ≠ gprOf 7 → reg ≠ 31#5 →
      r (.GPR reg) s4 = r (.GPR reg) s3 := fun reg h6 h7 h31 => by
    rw [show s4 = _ from hstep4, r_of_w_different (fun h => StateField.noConfusion h),
        r_of_w_different (fun h => by injection h with h; exact h31 h),
        r_of_w_different (fun h => by injection h with h; exact h7 h),
        r_of_w_different (fun h => by injection h with h; exact h6 h)]
  have h48 : ((BitVec.signExtend 64 6#7) <<< 3) = 48#64 := by decide
  have h32 : ((BitVec.signExtend 64 4#7) <<< 3) = 32#64 := by decide
  have h16 : ((BitVec.signExtend 64 2#7) <<< 3) = 16#64 := by decide
  have h1_64 : BitVec.zeroExtend 64 1#12 = 1#64 := by decide
  refine ⟨hf5.err, loadedArm64_of_program_eq hl4 hf5.prog, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs5, hpc5, hgpr4 30#5 (by decide) (by decide) (by decide),
        hf3.gpr 30#5 (by decide), hf2.gpr 30#5 (by decide), hf1.gpr 30#5 (by decide)]
  · rw [hs5, hf5.sp, show s4 = _ from hstep4, r_of_w_different (by decide), r_of_w_same, hsp_eq3, h48]
  · rw [hs5, hf5.gpr xCallDepth (by decide), hgpr4 xCallDepth (by decide) (by decide) (by decide),
        hf3.gpr xCallDepth (by decide), hf2.gpr xCallDepth (by decide), hcd1, h1_64]
  · rw [hs5, hf5.gpr (gprOf 6) (by decide), show s4 = _ from hstep4,
        r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same,
        hsp_eq3, read_mem_bytes_eq_of_mem_eq hmem3]
  · rw [hs5, hf5.gpr (gprOf 7) (by decide), show s4 = _ from hstep4,
        r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same,
        hsp_eq3, read_mem_bytes_eq_of_mem_eq hmem3]
  · rw [hs5, hf5.gpr (gprOf 8) (by decide), hgpr4 (gprOf 8) (by decide) (by decide) (by decide),
        hr8_3, hf2.sp, hf1.sp, h16, read_mem_bytes_eq_of_mem_eq hmem2]
  · rw [hs5, hf5.gpr (gprOf 9) (by decide), hgpr4 (gprOf 9) (by decide) (by decide) (by decide),
        hr9_3, hf2.sp, hf1.sp, h16, read_mem_bytes_eq_of_mem_eq hmem2]
  · rw [hs5, hf5.gpr (gprOf 10) (by decide), hgpr4 (gprOf 10) (by decide) (by decide) (by decide),
        hf3.gpr (gprOf 10) (by decide), hr10_2, hf1.sp, h32, read_mem_bytes_eq_of_mem_eq hmem1]
  · rw [hs5, hf5.gpr xFrameTop (by decide), hgpr4 xFrameTop (by decide) (by decide) (by decide),
        hf3.gpr xFrameTop (by decide), hft_2, hf1.sp, h32, read_mem_bytes_eq_of_mem_eq hmem1]
  · rw [hs5, hf5.gpr (gprOf 0) (by decide), hgpr4 (gprOf 0) (by decide) (by decide) (by decide),
        hf3.gpr (gprOf 0) (by decide), hf2.gpr (gprOf 0) (by decide), hf1.gpr (gprOf 0) (by decide)]

#trjitt_verify_axioms emitMovImm64ToBuf_spec
#trjitt_verify_axioms emitAddImm64DeltaToBuf_spec
#trjitt_verify_axioms emitAlu32ImmToBuf_add_imm12_spec
#trjitt_verify_axioms emitFastFrameLoadToBuf_spec
#trjitt_verify_axioms emitFastFrameStoreRegToBuf_stur_spec
#trjitt_verify_axioms emitFastWinLoadToBuf_spec
#trjitt_verify_axioms emitFastWinStoreRegToBuf_scaled_spec
#trjitt_verify_axioms emitCmp64FlagsToBuf_spec
#trjitt_verify_axioms emitCuDeltaToBuf_spec
#trjitt_verify_axioms wordAddr_add_imm26
#trjitt_verify_axioms wordAddr_add_imm19
#trjitt_verify_axioms stepSpec_b_patched
#trjitt_verify_axioms stepSpec_bl_patched
#trjitt_verify_axioms stepSpec_bcond_patched
#trjitt_verify_axioms stepSpec_cbz64_patched
#trjitt_verify_axioms stepSpec_cbnz64_patched
#trjitt_verify_axioms emitCalleeRetHelperToBuf_spec

end Trjitt.Backend.Arm64CoreSpecs
