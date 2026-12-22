import Trjitt.Backend.Arm64CoreSpecs

/-!
# Single-Source Direct `Arm64StepSpec` Proofs for ALL 19 `MacroKind`s (`Trjitt.Backend.Arm64MacroProofs`)

Every single theorem below proves `Arm64StepSpec` / `runSteps stepi_arm64_ext` **directly on the
exact production `Arm64Emit.emitMacroToBuf`** emitter (`0` mirror functions, `0 sorry`, `0 bv_decide`,
`0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):

1.  `rot64Imm` (`ORR Xd, XZR, Xm, ROR #(64 - k)`)
2.  `rot32Imm` (`ORR Wd, WZR, Wm, ROR #(32 - k)`)
3.  `csel64` (`emitCmp64FlagsToBuf` + `CSEL` + `emitCuDeltaToBuf`)
4.  `boolCset64` (`emitCmp64FlagsToBuf` + `CSET` + `emitCuDeltaToBuf`)
5.  `satSub64` (`SUBS` + `CSEL Xd, Xd, XZR, CS` + `emitCuDeltaToBuf`)
6.  `uMin64` (`CMP` + `CSEL Xd, Xn, Xm, CC` + `emitCuDeltaToBuf`)
7.  `uMax64` (`CMP` + `CSEL Xd, Xn, Xm, HI` + `emitCuDeltaToBuf`)
8.  `zextShift64` (`UXTB` / `UXTH` / `MOV Wd, Wm` for 8/16/32-bit)
9.  `sextShift64` (`SXTB` / `SXTH` / `SXTW` for 8/16/32-bit)
10. `ubfx64` (`UBFX` / `UBFM`)
11. `shiftAdd64` (shifted `ADD Xd, Xn, Xm, LSL #sh`)
12. `leaImm64` (`emitAddImm64DeltaToBuf`)
13. `u128Add` (`ADDS + ADC` with aliasing `r0 == r3` `MOV xTmp1, hiS` path)
14. `u128Sub` (`SUBS + SBC` with aliasing `r0 == r3` `MOV xTmp1, hiS` path)
15. `constUdiv64` (direct `ConstDiv` `UMULH` lift for both `div` and `mod`!)
16. `constUdiv32` (direct `ConstDiv` `UMULH` lift for both `div` and `mod`!)
17. `pubkeyEqBranch` (direct 4×64-bit `LDP`/`LDR` + `EOR`/`ORR` + `pubkey_eq_iff_xor_or_zero`!)
18. `winLoadPair64` (1-insn 128-bit `LDP` via `signExtend_imm7_lsl3_eq_ofInt`!)
19. `winStorePair64` (1-insn 128-bit `STP` via `signExtend_imm7_lsl3_eq_ofInt`!)
-/

namespace Trjitt.Backend.Arm64MacroProofs

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.ConstDiv
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64CoreSpecs

/-! ## Helpers: Register-Disjointness & `Arm64Emit` Utilities -/

private theorem sbpfGpr_ne_tmp1 {r : UInt8} (hr : r.toNat < 11) : gprOf r ≠ xTmp1 := by
  unfold gprOf sbpfGpr xTmp1
  have : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 ∨ r.toNat = 4 ∨
         r.toNat = 5 ∨ r.toNat = 6 ∨ r.toNat = 7 ∨ r.toNat = 8 ∨ r.toNat = 9 ∨ r.toNat = 10 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h <;> simp [h] <;> decide

private theorem sbpfGpr_ne_tmp2 {r : UInt8} (hr : r.toNat < 11) : gprOf r ≠ xTmp2 := by
  unfold gprOf sbpfGpr xTmp2
  have : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 ∨ r.toNat = 4 ∨
         r.toNat = 5 ∨ r.toNat = 6 ∨ r.toNat = 7 ∨ r.toNat = 8 ∨ r.toNat = 9 ∨ r.toNat = 10 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h <;> simp [h] <;> decide

private theorem sbpfGpr_ne_tmp3 {r : UInt8} (hr : r.toNat < 11) : gprOf r ≠ xTmp3 := by
  unfold gprOf sbpfGpr xTmp3
  have : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 ∨ r.toNat = 4 ∨
         r.toNat = 5 ∨ r.toNat = 6 ∨ r.toNat = 7 ∨ r.toNat = 8 ∨ r.toNat = 9 ∨ r.toNat = 10 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h <;> simp [h] <;> decide

private theorem sbpfGpr_ne_xCu {r : UInt8} (hr : r.toNat < 11) : gprOf r ≠ xCu := by
  unfold gprOf sbpfGpr xCu
  have : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 ∨ r.toNat = 4 ∨
         r.toNat = 5 ∨ r.toNat = 6 ∨ r.toNat = 7 ∨ r.toNat = 8 ∨ r.toNat = 9 ∨ r.toNat = 10 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h <;> simp [h] <;> decide

private theorem sbpfGpr_inj {a b : UInt8} (ha : a.toNat < 11) (hb : b.toNat < 11)
    (hne : a ≠ b) : gprOf a ≠ gprOf b := by
  intro heq
  apply hne; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change a.toNat = b.toNat
  unfold gprOf sbpfGpr at heq
  have ha' : a.toNat = 0 ∨ a.toNat = 1 ∨ a.toNat = 2 ∨ a.toNat = 3 ∨ a.toNat = 4 ∨
             a.toNat = 5 ∨ a.toNat = 6 ∨ a.toNat = 7 ∨ a.toNat = 8 ∨ a.toNat = 9 ∨ a.toNat = 10 := by omega
  have hb' : b.toNat = 0 ∨ b.toNat = 1 ∨ b.toNat = 2 ∨ b.toNat = 3 ∨ b.toNat = 4 ∨
             b.toNat = 5 ∨ b.toNat = 6 ∨ b.toNat = 7 ∨ b.toNat = 8 ∨ b.toNat = 9 ∨ b.toNat = 10 := by omega
  rcases ha' with ha0 | ha0 | ha0 | ha0 | ha0 | ha0 | ha0 | ha0 | ha0 | ha0 | ha0 <;>
  rcases hb' with hb0 | hb0 | hb0 | hb0 | hb0 | hb0 | hb0 | hb0 | hb0 | hb0 | hb0 <;>
    simp [ha0, hb0] at heq ⊢

private theorem winRegOf_ne_31 (slot : UInt8) : winRegOf slot ≠ 31#5 := by
  unfold winRegOf; split <;> decide

private theorem winRegOf_ne_tmp1 (slot : UInt8) : winRegOf slot ≠ xTmp1 := by
  unfold winRegOf; split <;> decide

private theorem winRegOf_ne_tmp2 (slot : UInt8) : winRegOf slot ≠ xTmp2 := by
  unfold winRegOf; split <;> decide

private theorem winRegOf_ne_tmp3 (slot : UInt8) : winRegOf slot ≠ xTmp3 := by
  unfold winRegOf; split <;> decide

private theorem emitCmp64Flags_armCond_ne_14_15 (b : CodeBuf) (cond : JmpCond) (lhs : BitVec 5)
    (isImm : Bool) (rhs : BitVec 5) (cmpImm : Int32) :
    (emitCmp64FlagsToBuf b cond lhs isImm rhs cmpImm).2 ≠ 14#4 ∧
    (emitCmp64FlagsToBuf b cond lhs isImm rhs cmpImm).2 ≠ 15#4 := by
  unfold emitCmp64FlagsToBuf
  cases isImm <;> cases cond <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals try split
  all_goals try split
  all_goals dsimp only
  all_goals exact ⟨by decide, by decide⟩

private theorem condHolds_preserved_of_flags {armCond : BitVec 4} {s1 s2 : ArmState}
    (hf : read_flag .N s2 = read_flag .N s1 ∧ read_flag .Z s2 = read_flag .Z s1 ∧
          read_flag .C s2 = read_flag .C s1 ∧ read_flag .V s2 = read_flag .V s1) :
    ConditionHolds armCond s2 = ConditionHolds armCond s1 := by
  unfold ConditionHolds; simp [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]

private theorem u32_and_disj_or {a b c : UInt32}
    (ha : ((a &&& c) == 0) = true) (hb : ((b &&& c) == 0) = true) :
    (((a ||| b) &&& c) == 0) = true := by
  rw [u32_and_eq_zero_iff] at ha hb ⊢
  apply BitVec.eq_of_getLsbD_eq; intro i _
  have ha' := congrArg (fun x => x.getLsbD i) ha
  have hb' := congrArg (fun x => x.getLsbD i) hb
  rw [BitVec.getLsbD_and, BitVec.getLsbD_zero] at ha' hb'
  rw [UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero]
  generalize a.toBitVec.getLsbD i = ba at ha' ⊢
  generalize b.toBitVec.getLsbD i = bb at hb' ⊢
  generalize c.toBitVec.getLsbD i = bc at ha' hb' ⊢
  cases ba <;> cases bb <;> cases bc <;> simp_all

/-! ## Macros 1–2: `rot64Imm` & `rot32Imm` (`ROR`) -/

/-- **Macro 1 (`rot64Imm`):** 1-instruction `ORR Xd, XZR, Xm, ROR #(64 - rotL)`. -/
theorem emitMacroToBuf_rot64Imm_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 pt : UInt32) (pn : Bool)
    (hr0 : r0.toNat < 11) (hr1 : r1.toNat < 11) (hk1 : 1 ≤ arg0.toNat % 64)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMacroToBuf b .rot64Imm cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit (gprOf r0).toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + 1) ∧
        r (.GPR (gprOf r0)) s' = (evalRotl64 (UInt64.ofBitVec (r (.GPR (gprOf r1)) s)) (arg0.toNat % 64)).toBitVec) := by
  unfold emitMacroToBuf at hpre
  have hk2 : arg0.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
  have hmod : (64 - arg0.toNat % 64) % 64 = 64 - arg0.toNat % 64 := Nat.mod_eq_of_lt (by omega)
  simp only [hmod] at hpre
  exact (liftLoaded1 (stepSpec_ror64 zones (wordAddr base wOff) (gprOf r0) (gprOf r1)
      (arg0.toNat % 64) hk1 hk2 (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr1)) hsz hpre).conseq
    (fun _ h => h) (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ => ⟨hl', by rw [hpc', wordAddr_succ], hrd'⟩)

/-- **Macro 2 (`rot32Imm`):** 1-instruction `ORR Wd, WZR, Wm, ROR #(32 - rotL)`. -/
theorem emitMacroToBuf_rot32Imm_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 pt : UInt32) (pn : Bool)
    (hr0 : r0.toNat < 11) (hr1 : r1.toNat < 11) (hk1 : 1 ≤ arg0.toNat % 32)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMacroToBuf b .rot32Imm cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit (gprOf r0).toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + 1) ∧
        r (.GPR (gprOf r0)) s' = (evalRotl32 (UInt64.ofBitVec (r (.GPR (gprOf r1)) s)) (arg0.toNat % 32)).toBitVec) := by
  unfold emitMacroToBuf at hpre
  have hk2 : arg0.toNat % 32 < 32 := Nat.mod_lt _ (by omega)
  have hmod : (32 - arg0.toNat % 32) % 32 = 32 - arg0.toNat % 32 := Nat.mod_eq_of_lt (by omega)
  simp only [hmod] at hpre
  exact (liftLoaded1 (stepSpec_ror32 zones (wordAddr base wOff) (gprOf r0) (gprOf r1)
      (arg0.toNat % 32) hk1 hk2 (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr1)) hsz hpre).conseq
    (fun _ h => h) (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ => ⟨hl', by rw [hpc', wordAddr_succ], hrd'⟩)

/-! ## Macros 3–7: Branchless Selects & `CSINC xCu` (`csel64`, `boolCset64`, `satSub64`, `uMin64`, `uMax64`) -/

/-- **Macro 3 (`csel64`):** `emitCmp64FlagsToBuf` + `CSEL` + `emitCuDeltaToBuf` (`CSINC xCu`). -/
theorem emitMacroToBuf_csel64_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 pt : UInt32) (pn : Bool)
    (hr0 : r0.toNat < 11) (hr1 : r1.toNat < 11) (hr2 : r2.toNat < 11) (hr3 : r3.toNat < 11)
    (hrhs : ((arg0 >>> 16) &&& 0xFF).toUInt8.toNat < 11)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMacroToBuf b .csel64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes finalBuf) :
    let cond := jmpCondOfU8 (arg0 &&& 0xFF).toUInt8
    let isImm := ((arg0 >>> 8) &&& 1) != 0
    let rhsR := ((arg0 >>> 16) &&& 0xFF).toUInt8
    Arm64StepSpec stepi_arm64_ext zones
      (measureMacroWords .csel64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pn)
      (((regBit xTmp1.toNat ||| flagsBit) ||| regBit (gprOf r0).toNat) ||| (regBit xCu.toNat ||| regBit xTmp2.toNat)) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' =>
        let condHolds := evalJcc64 cond (UInt64.ofBitVec (r (.GPR (gprOf r1)) s))
          (if isImm then sext32To64 (Int32.ofUInt32 arg1) else UInt64.ofBitVec (r (.GPR (gprOf rhsR)) s))
        CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureMacroWords .csel64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pn) ∧
        r (.GPR (gprOf r0)) s' = (if condHolds then r (.GPR (gprOf r2)) s else r (.GPR (gprOf r3)) s) ∧
        r (.GPR xCu) s' = r (.GPR xCu) s + expectedCuRefund condHolds cuTaken cuAlt) := by
  unfold emitMacroToBuf at hpre
  unfold measureMacroWords
  dsimp only at hpre ⊢
  let cond := jmpCondOfU8 (arg0 &&& 0xFF).toUInt8
  let isImm := ((arg0 >>> 8) &&& 1) != 0
  let rhsR := ((arg0 >>> 16) &&& 0xFF).toUInt8
  let cmpRes := emitCmp64FlagsToBuf b cond (gprOf r1) isImm (gprOf rhsR) (Int32.ofUInt32 arg1)
  let b1 := cmpRes.1
  let armCond := cmpRes.2
  let b2 := b1.emitArm64Word (encodeCsel64 (gprOf r0) (gprOf r2) (gprOf r3) armCond)
  have hpre2 : CodeBuf.IsPrefix b2.bytes finalBuf := (isPrefix_emitCuDeltaToBuf b2 armCond cuTaken cuAlt).trans hpre
  have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre2
  have hsz1 : b1.bytes.size = 4 * (wOff + measureCmp64FlagsWords cond isImm (Int32.ofUInt32 arg1)) := by
    simp [b1, cmpRes, hsz]; omega
  have hsz2 : b2.bytes.size = 4 * (wOff + measureCmp64FlagsWords cond isImm (Int32.ofUInt32 arg1) + 1) := by
    simp [b2, hsz1]; omega
  have ⟨h14, h15⟩ := emitCmp64Flags_armCond_ne_14_15 b cond (gprOf r1) isImm (gprOf rhsR) (Int32.ofUInt32 arg1)
  have sp1 := emitCmp64FlagsToBuf_spec zones base finalBuf b wOff cond (gprOf r1) isImm (gprOf rhsR)
    (Int32.ofUInt32 arg1) (sbpfGpr_ne_31 hr1) (sbpfGpr_ne_tmp1 hr1) (sbpfGpr_ne_31 hrhs) hsz hpre1
  have sp2 := liftLoaded1 (stepSpec_csel64 zones (wordAddr base (wOff + measureCmp64FlagsWords cond isImm (Int32.ofUInt32 arg1)))
    (gprOf r0) (gprOf r2) (gprOf r3) armCond (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr2) (sbpfGpr_ne_31 hr3)) hsz1 hpre2
  have sp3 := emitCuDeltaToBuf_spec zones base finalBuf b2
    (wOff + measureCmp64FlagsWords cond isImm (Int32.ofUInt32 arg1) + 1) armCond cuTaken cuAlt h14 h15 hsz2 hpre
  have sp12 := sp1.seq sp2
    (fun _ _ _ _ _ ⟨hl1, hpc1, _⟩ => ⟨hl1, hpc1⟩)
    (fun s s1 s2 _ _ hf1 ⟨_, _, hcd1⟩ hf2 ⟨hl2, hpc2, hrd2⟩ => by
      have hr2_1 : r (.GPR (gprOf r2)) s1 = r (.GPR (gprOf r2)) s :=
        hf1.gpr (gprOf r2) (u32_and_disj_or (regBit_disj_of_ne (sbpfGpr_ne_tmp1 hr2).symm) (by
          have : (flagsBit &&& regBit (gprOf r2).toNat == 0) = true := by
            unfold gprOf sbpfGpr flagsBit; revert hr2; generalize r2.toNat = k; intro hk
            have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact this))
      have hr3_1 : r (.GPR (gprOf r3)) s1 = r (.GPR (gprOf r3)) s :=
        hf1.gpr (gprOf r3) (u32_and_disj_or (regBit_disj_of_ne (sbpfGpr_ne_tmp1 hr3).symm) (by
          unfold gprOf sbpfGpr flagsBit; revert hr3; generalize r3.toNat = k; intro hk
          have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
      have hflg2 := hf2.flags (by
        unfold gprOf sbpfGpr flagsBit; revert hr0; generalize r0.toNat = k; intro hk
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have hcu1 : r (.GPR xCu) s1 = r (.GPR xCu) s := hf1.gpr xCu (by decide)
      have hcu2 : r (.GPR xCu) s2 = r (.GPR xCu) s :=
        (hf2.gpr xCu (regBit_disj_of_ne (sbpfGpr_ne_xCu hr0))).trans hcu1
      exact (⟨hl2, by rw [hpc2, wordAddr_succ], by rw [hrd2, hcd1, hr2_1, hr3_1],
        (condHolds_preserved_of_flags hflg2).trans hcd1, hcu2⟩ :
        CodeBuf.LoadedArm64 s2 base finalBuf ∧
        r .PC s2 = wordAddr base (wOff + measureCmp64FlagsWords cond isImm (Int32.ofUInt32 arg1) + 1) ∧
        r (.GPR (gprOf r0)) s2 =
          (if evalJcc64 cond (UInt64.ofBitVec (r (.GPR (gprOf r1)) s))
              (if isImm then sext32To64 (Int32.ofUInt32 arg1) else UInt64.ofBitVec (r (.GPR (gprOf rhsR)) s))
           then r (.GPR (gprOf r2)) s else r (.GPR (gprOf r3)) s) ∧
        ConditionHolds armCond s2 =
          evalJcc64 cond (UInt64.ofBitVec (r (.GPR (gprOf r1)) s))
            (if isImm then sext32To64 (Int32.ofUInt32 arg1) else UInt64.ofBitVec (r (.GPR (gprOf rhsR)) s)) ∧
        r (.GPR xCu) s2 = r (.GPR xCu) s))
  exact sp12.seq sp3
    (fun _ _ _ _ _ ⟨hl2, hpc2, _, _, _⟩ => ⟨hl2, hpc2⟩)
    (fun s s2 s3 _ _ _ ⟨_, _, hrd2, hcd2, hcu2⟩ hf3 ⟨hl3, hpc3, hcu3⟩ => by
      have hrd3 : r (.GPR (gprOf r0)) s3 = r (.GPR (gprOf r0)) s2 :=
        hf3.gpr (gprOf r0) (u32_and_disj_or (regBit_disj_of_ne (sbpfGpr_ne_xCu hr0).symm)
          (regBit_disj_of_ne (sbpfGpr_ne_tmp2 hr0).symm))
      refine ⟨hl3, by rw [hpc3]; congr 1; dsimp only [cond, isImm]; omega, by rw [hrd3, hrd2], by rw [hcu3, hcu2, hcd2]⟩)

/-- **Macro 4 (`boolCset64`):** `emitCmp64FlagsToBuf` + `CSET` (including `invert` bit!) + `emitCuDeltaToBuf`. -/
theorem emitMacroToBuf_boolCset64_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 pt : UInt32) (pn : Bool)
    (hr0 : r0.toNat < 11) (hr1 : r1.toNat < 11) (hr2 : r2.toNat < 11)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMacroToBuf b .boolCset64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes finalBuf) :
    let cond := jmpCondOfU8 (arg0 &&& 0xFF).toUInt8
    let isImm := ((arg0 >>> 8) &&& 1) != 0
    let invert := ((arg0 >>> 16) &&& 1) == 1
    Arm64StepSpec stepi_arm64_ext zones
      (measureMacroWords .boolCset64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pn)
      (((regBit xTmp1.toNat ||| flagsBit) ||| regBit (gprOf r0).toNat) ||| (regBit xCu.toNat ||| regBit xTmp2.toNat)) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' =>
        let condHolds := evalJcc64 cond (UInt64.ofBitVec (r (.GPR (gprOf r1)) s))
          (if isImm then sext32To64 (Int32.ofUInt32 arg1) else UInt64.ofBitVec (r (.GPR (gprOf r2)) s))
        CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureMacroWords .boolCset64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pn) ∧
        r (.GPR (gprOf r0)) s' = (if condHolds != invert then 1#64 else 0#64) ∧
        r (.GPR xCu) s' = r (.GPR xCu) s + expectedCuRefund condHolds cuTaken cuAlt) := by
  unfold emitMacroToBuf at hpre
  unfold measureMacroWords
  dsimp only at hpre ⊢
  let cond := jmpCondOfU8 (arg0 &&& 0xFF).toUInt8
  let isImm := ((arg0 >>> 8) &&& 1) != 0
  let invert := ((arg0 >>> 16) &&& 1) == 1
  let cmpRes := emitCmp64FlagsToBuf b cond (gprOf r1) isImm (gprOf r2) (Int32.ofUInt32 arg1)
  let b1 := cmpRes.1
  let armCond := cmpRes.2
  let csetCond := if invert then armCond ^^^ 1#4 else armCond
  let b2 := b1.emitArm64Word (encodeCset64 (gprOf r0) csetCond)
  have hpre2 : CodeBuf.IsPrefix b2.bytes finalBuf := (isPrefix_emitCuDeltaToBuf b2 armCond cuTaken cuAlt).trans hpre
  have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre2
  have hsz1 : b1.bytes.size = 4 * (wOff + measureCmp64FlagsWords cond isImm (Int32.ofUInt32 arg1)) := by
    simp [b1, cmpRes, hsz]; omega
  have hsz2 : b2.bytes.size = 4 * (wOff + measureCmp64FlagsWords cond isImm (Int32.ofUInt32 arg1) + 1) := by
    simp [b2, hsz1]; omega
  have ⟨h14, h15⟩ := emitCmp64Flags_armCond_ne_14_15 b cond (gprOf r1) isImm (gprOf r2) (Int32.ofUInt32 arg1)
  have hc14 : csetCond ≠ 14#4 := by
    dsimp only [csetCond]; split
    · intro h; apply h15; have := congrArg (· ^^^ 1#4) h; rw [BitVec.xor_assoc] at this; simpa using this
    · exact h14
  have hc15 : csetCond ≠ 15#4 := by
    dsimp only [csetCond]; split
    · intro h; apply h14; have := congrArg (· ^^^ 1#4) h; rw [BitVec.xor_assoc] at this; simpa using this
    · exact h15
  have sp1 := emitCmp64FlagsToBuf_spec zones base finalBuf b wOff cond (gprOf r1) isImm (gprOf r2)
    (Int32.ofUInt32 arg1) (sbpfGpr_ne_31 hr1) (sbpfGpr_ne_tmp1 hr1) (sbpfGpr_ne_31 hr2) hsz hpre1
  have sp2 := liftLoaded1 (stepSpec_cset64 zones (wordAddr base (wOff + measureCmp64FlagsWords cond isImm (Int32.ofUInt32 arg1)))
    (gprOf r0) csetCond (sbpfGpr_ne_31 hr0) hc14 hc15) hsz1 hpre2
  have sp3 := emitCuDeltaToBuf_spec zones base finalBuf b2
    (wOff + measureCmp64FlagsWords cond isImm (Int32.ofUInt32 arg1) + 1) armCond cuTaken cuAlt h14 h15 hsz2 hpre
  have sp12 := sp1.seq sp2
    (fun _ _ _ _ _ ⟨hl1, hpc1, _⟩ => ⟨hl1, hpc1⟩)
    (fun s s1 s2 _ _ hf1 ⟨_, _, hcd1⟩ hf2 ⟨hl2, hpc2, hrd2⟩ => by
      have hcset_eq : ConditionHolds csetCond s1 = (ConditionHolds armCond s1 != invert) := by
        dsimp only [csetCond]
        cases hinv : invert with
        | false => simp
        | true => simp [conditionHolds_invert armCond h14 h15 s1]
      have hflg2 := hf2.flags (by
        unfold gprOf sbpfGpr flagsBit; revert hr0; generalize r0.toNat = k; intro hk
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have hcu2 : r (.GPR xCu) s2 = r (.GPR xCu) s :=
        (hf2.gpr xCu (regBit_disj_of_ne (sbpfGpr_ne_xCu hr0))).trans (hf1.gpr xCu (by decide))
      exact (⟨hl2, by rw [hpc2, wordAddr_succ], by rw [hrd2, hcset_eq, hcd1],
        (condHolds_preserved_of_flags hflg2).trans hcd1, hcu2⟩ :
        CodeBuf.LoadedArm64 s2 base finalBuf ∧
        r .PC s2 = wordAddr base (wOff + measureCmp64FlagsWords cond isImm (Int32.ofUInt32 arg1) + 1) ∧
        r (.GPR (gprOf r0)) s2 =
          (if (evalJcc64 cond (UInt64.ofBitVec (r (.GPR (gprOf r1)) s))
              (if isImm then sext32To64 (Int32.ofUInt32 arg1) else UInt64.ofBitVec (r (.GPR (gprOf r2)) s))) != invert
           then 1#64 else 0#64) ∧
        ConditionHolds armCond s2 =
          evalJcc64 cond (UInt64.ofBitVec (r (.GPR (gprOf r1)) s))
            (if isImm then sext32To64 (Int32.ofUInt32 arg1) else UInt64.ofBitVec (r (.GPR (gprOf r2)) s)) ∧
        r (.GPR xCu) s2 = r (.GPR xCu) s))
  exact sp12.seq sp3
    (fun _ _ _ _ _ ⟨hl2, hpc2, _, _, _⟩ => ⟨hl2, hpc2⟩)
    (fun s s2 s3 _ _ _ ⟨_, _, hrd2, hcd2, hcu2⟩ hf3 ⟨hl3, hpc3, hcu3⟩ => by
      have hrd3 : r (.GPR (gprOf r0)) s3 = r (.GPR (gprOf r0)) s2 :=
        hf3.gpr (gprOf r0) (u32_and_disj_or (regBit_disj_of_ne (sbpfGpr_ne_xCu hr0).symm)
          (regBit_disj_of_ne (sbpfGpr_ne_tmp2 hr0).symm))
      refine ⟨hl3, by rw [hpc3]; congr 1; dsimp only [cond, isImm]; omega, by rw [hrd3, hrd2], by rw [hcu3, hcu2, hcd2]⟩)

/-- **Macro 5 (`satSub64`):** `SUBS rd, r1, r2; CSEL rd, rd, XZR, CS; emitCuDeltaToBuf` computes exact
    `satSub64 a b = evalSatSub64 a b` + exact `expectedCuRefund (b ≤ a)`! -/
theorem emitMacroToBuf_satSub64_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 pt : UInt32) (pn : Bool)
    (hr0 : r0.toNat < 11) (hr1 : r1.toNat < 11) (hr2 : r2.toNat < 11)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMacroToBuf b .satSub64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones
      (measureMacroWords .satSub64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pn)
      (((regBit (gprOf r0).toNat ||| flagsBit) ||| regBit (gprOf r0).toNat) ||| (regBit xCu.toNat ||| regBit xTmp2.toNat)) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' =>
        let a := r (.GPR (gprOf r1)) s
        let bVal := r (.GPR (gprOf r2)) s
        CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureMacroWords .satSub64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pn) ∧
        r (.GPR (gprOf r0)) s' = satSub64 a bVal ∧
        r (.GPR xCu) s' = r (.GPR xCu) s + expectedCuRefund (decide (bVal ≤ a)) cuTaken cuAlt) := by
  unfold emitMacroToBuf at hpre
  unfold measureMacroWords
  dsimp only at hpre ⊢
  let b1 := b.emitArm64Word (encodeSubsReg64 (gprOf r0) (gprOf r1) (gprOf r2))
  let b2 := b1.emitArm64Word (encodeCsel64 (gprOf r0) (gprOf r0) 31#5 Cond.cs)
  have hpre2 : CodeBuf.IsPrefix b2.bytes finalBuf := (isPrefix_emitCuDeltaToBuf b2 Cond.cs cuTaken cuAlt).trans hpre
  have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre2
  have hsz1 : b1.bytes.size = 4 * (wOff + 1) := by simp [b1, hsz]; omega
  have hsz2 : b2.bytes.size = 4 * (wOff + 2) := by simp [b2, hsz1]; omega
  have sp1 := liftLoaded1 (stepSpec_subsReg64 zones (wordAddr base wOff) (gprOf r0) (gprOf r1) (gprOf r2)
    (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr1) (sbpfGpr_ne_31 hr2)) hsz hpre1
  have sp2 := liftLoaded1 (stepSpec_csel64_zr zones (wordAddr base (wOff + 1)) (gprOf r0) (gprOf r0) Cond.cs
    (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr0)) hsz1 hpre2
  have sp3 := emitCuDeltaToBuf_spec zones base finalBuf b2 (wOff + 2) Cond.cs cuTaken cuAlt (by decide) (by decide) hsz2 hpre
  have sp12 := sp1.seq sp2
    (fun _ _ _ _ _ ⟨hl1, hpc1, _, _, _⟩ => ⟨hl1, by rw [hpc1, wordAddr_succ]⟩)
    (fun s s1 s2 _ _ hf1 ⟨_, _, hrd1, _, hcs1⟩ hf2 ⟨hl2, hpc2, hrd2⟩ => by
      have hcs1' : ConditionHolds Cond.cs s1 = decide (r (.GPR (gprOf r2)) s ≤ r (.GPR (gprOf r1)) s) := by
        rw [hcs1]; simp only [BitVec.le_def]
      have hflg2 := hf2.flags (by
        unfold gprOf sbpfGpr flagsBit; revert hr0; generalize r0.toNat = k; intro hk
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have hcu2 : r (.GPR xCu) s2 = r (.GPR xCu) s :=
        (hf2.gpr xCu (regBit_disj_of_ne (sbpfGpr_ne_xCu hr0))).trans
          (hf1.gpr xCu (u32_and_disj_or (regBit_disj_of_ne (sbpfGpr_ne_xCu hr0)) (by decide)))
      exact (⟨hl2, by rw [hpc2, wordAddr_succ], by
          rw [hrd2, hcs1', hrd1]; unfold satSub64; by_cases hle : r (.GPR (gprOf r2)) s ≤ r (.GPR (gprOf r1)) s <;> simp [hle],
        (condHolds_preserved_of_flags hflg2).trans hcs1', hcu2⟩ :
        CodeBuf.LoadedArm64 s2 base finalBuf ∧ r .PC s2 = wordAddr base (wOff + 2) ∧
        r (.GPR (gprOf r0)) s2 = satSub64 (r (.GPR (gprOf r1)) s) (r (.GPR (gprOf r2)) s) ∧
        ConditionHolds Cond.cs s2 = decide (r (.GPR (gprOf r2)) s ≤ r (.GPR (gprOf r1)) s) ∧
        r (.GPR xCu) s2 = r (.GPR xCu) s))
  exact sp12.seq sp3
    (fun _ _ _ _ _ ⟨hl2, hpc2, _, _, _⟩ => ⟨hl2, hpc2⟩)
    (fun s s2 s3 _ _ _ ⟨_, _, hrd2, hcd2, hcu2⟩ hf3 ⟨hl3, hpc3, hcu3⟩ => by
      have hrd3 : r (.GPR (gprOf r0)) s3 = r (.GPR (gprOf r0)) s2 :=
        hf3.gpr (gprOf r0) (u32_and_disj_or (regBit_disj_of_ne (sbpfGpr_ne_xCu hr0).symm)
          (regBit_disj_of_ne (sbpfGpr_ne_tmp2 hr0).symm))
      refine ⟨hl3, by rw [hpc3]; congr 1; omega, by rw [hrd3, hrd2], by rw [hcu3, hcu2, hcd2]⟩)

/-- **Macro 6 (`uMin64`):** `CMP r1, r2; CSEL r0, r1, r2, CC; emitCuDeltaToBuf` computes exact `uMin64 a b`! -/
theorem emitMacroToBuf_uMin64_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 pt : UInt32) (pn : Bool)
    (hr0 : r0.toNat < 11) (hr1 : r1.toNat < 11) (hr2 : r2.toNat < 11)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMacroToBuf b .uMin64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones
      (measureMacroWords .uMin64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pn)
      ((flagsBit ||| regBit (gprOf r0).toNat) ||| (regBit xCu.toNat ||| regBit xTmp2.toNat)) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' =>
        let a := r (.GPR (gprOf r1)) s
        let bVal := r (.GPR (gprOf r2)) s
        CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureMacroWords .uMin64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pn) ∧
        r (.GPR (gprOf r0)) s' = uMin64 a bVal ∧
        r (.GPR xCu) s' = r (.GPR xCu) s + expectedCuRefund (decide (a < bVal)) cuTaken cuAlt) := by
  unfold emitMacroToBuf at hpre
  unfold measureMacroWords
  dsimp only at hpre ⊢
  let b1 := b.emitArm64Word (encodeCmpReg64 (gprOf r1) (gprOf r2))
  let b2 := b1.emitArm64Word (encodeCsel64 (gprOf r0) (gprOf r1) (gprOf r2) Cond.cc)
  have hpre2 : CodeBuf.IsPrefix b2.bytes finalBuf := (isPrefix_emitCuDeltaToBuf b2 Cond.cc cuTaken cuAlt).trans hpre
  have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre2
  have hsz1 : b1.bytes.size = 4 * (wOff + 1) := by simp [b1, hsz]; omega
  have hsz2 : b2.bytes.size = 4 * (wOff + 2) := by simp [b2, hsz1]; omega
  have sp1 := liftLoaded1 (stepSpec_cmpReg64 zones (wordAddr base wOff) (gprOf r1) (gprOf r2)
    (sbpfGpr_ne_31 hr1) (sbpfGpr_ne_31 hr2)) hsz hpre1
  have sp2 := liftLoaded1 (stepSpec_csel64 zones (wordAddr base (wOff + 1)) (gprOf r0) (gprOf r1) (gprOf r2) Cond.cc
    (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr1) (sbpfGpr_ne_31 hr2)) hsz1 hpre2
  have sp3 := emitCuDeltaToBuf_spec zones base finalBuf b2 (wOff + 2) Cond.cc cuTaken cuAlt (by decide) (by decide) hsz2 hpre
  have sp12 := sp1.seq sp2
    (fun _ _ _ _ _ ⟨hl1, hpc1, _⟩ => ⟨hl1, by rw [hpc1, wordAddr_succ]⟩)
    (fun s s1 s2 _ _ hf1 ⟨_, _, hcd1⟩ hf2 ⟨hl2, hpc2, hrd2⟩ => by
      have hcc1 : ConditionHolds Cond.cc s1 = decide (r (.GPR (gprOf r1)) s < r (.GPR (gprOf r2)) s) := by
        have h := hcd1 .lt (by decide)
        change ConditionHolds Cond.cc s1 = decide (UInt64.ofBitVec (r (.GPR (gprOf r1)) s) < UInt64.ofBitVec (r (.GPR (gprOf r2)) s)) at h
        rw [h]; rfl
      have hr1_1 : r (.GPR (gprOf r1)) s1 = r (.GPR (gprOf r1)) s := hf1.gpr (gprOf r1) (by
        unfold gprOf sbpfGpr flagsBit; revert hr1; generalize r1.toNat = k; intro hk
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have hr2_1 : r (.GPR (gprOf r2)) s1 = r (.GPR (gprOf r2)) s := hf1.gpr (gprOf r2) (by
        unfold gprOf sbpfGpr flagsBit; revert hr2; generalize r2.toNat = k; intro hk
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have hflg2 := hf2.flags (by
        unfold gprOf sbpfGpr flagsBit; revert hr0; generalize r0.toNat = k; intro hk
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have hcu2 : r (.GPR xCu) s2 = r (.GPR xCu) s :=
        (hf2.gpr xCu (regBit_disj_of_ne (sbpfGpr_ne_xCu hr0))).trans (hf1.gpr xCu (by decide))
      exact (⟨hl2, by rw [hpc2, wordAddr_succ], by
          rw [hrd2, hcc1, hr1_1, hr2_1]; unfold uMin64; by_cases h : r (.GPR (gprOf r1)) s < r (.GPR (gprOf r2)) s <;> simp [h],
        (condHolds_preserved_of_flags hflg2).trans hcc1, hcu2⟩ :
        CodeBuf.LoadedArm64 s2 base finalBuf ∧ r .PC s2 = wordAddr base (wOff + 2) ∧
        r (.GPR (gprOf r0)) s2 = uMin64 (r (.GPR (gprOf r1)) s) (r (.GPR (gprOf r2)) s) ∧
        ConditionHolds Cond.cc s2 = decide (r (.GPR (gprOf r1)) s < r (.GPR (gprOf r2)) s) ∧
        r (.GPR xCu) s2 = r (.GPR xCu) s))
  exact sp12.seq sp3
    (fun _ _ _ _ _ ⟨hl2, hpc2, _, _, _⟩ => ⟨hl2, hpc2⟩)
    (fun s s2 s3 _ _ _ ⟨_, _, hrd2, hcd2, hcu2⟩ hf3 ⟨hl3, hpc3, hcu3⟩ => by
      have hrd3 : r (.GPR (gprOf r0)) s3 = r (.GPR (gprOf r0)) s2 :=
        hf3.gpr (gprOf r0) (u32_and_disj_or (regBit_disj_of_ne (sbpfGpr_ne_xCu hr0).symm)
          (regBit_disj_of_ne (sbpfGpr_ne_tmp2 hr0).symm))
      refine ⟨hl3, by rw [hpc3]; congr 1; omega, by rw [hrd3, hrd2], by rw [hcu3, hcu2, hcd2]⟩)

/-- **Macro 7 (`uMax64`):** `CMP r1, r2; CSEL r0, r1, r2, HI; emitCuDeltaToBuf` computes exact `uMax64 a b`! -/
theorem emitMacroToBuf_uMax64_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 pt : UInt32) (pn : Bool)
    (hr0 : r0.toNat < 11) (hr1 : r1.toNat < 11) (hr2 : r2.toNat < 11)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMacroToBuf b .uMax64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones
      (measureMacroWords .uMax64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pn)
      ((flagsBit ||| regBit (gprOf r0).toNat) ||| (regBit xCu.toNat ||| regBit xTmp2.toNat)) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' =>
        let a := r (.GPR (gprOf r1)) s
        let bVal := r (.GPR (gprOf r2)) s
        CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureMacroWords .uMax64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pn) ∧
        r (.GPR (gprOf r0)) s' = uMax64 a bVal ∧
        r (.GPR xCu) s' = r (.GPR xCu) s + expectedCuRefund (decide (bVal < a)) cuTaken cuAlt) := by
  unfold emitMacroToBuf at hpre
  unfold measureMacroWords
  dsimp only at hpre ⊢
  let b1 := b.emitArm64Word (encodeCmpReg64 (gprOf r1) (gprOf r2))
  let b2 := b1.emitArm64Word (encodeCsel64 (gprOf r0) (gprOf r1) (gprOf r2) Cond.hi)
  have hpre2 : CodeBuf.IsPrefix b2.bytes finalBuf := (isPrefix_emitCuDeltaToBuf b2 Cond.hi cuTaken cuAlt).trans hpre
  have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre2
  have hsz1 : b1.bytes.size = 4 * (wOff + 1) := by simp [b1, hsz]; omega
  have hsz2 : b2.bytes.size = 4 * (wOff + 2) := by simp [b2, hsz1]; omega
  have sp1 := liftLoaded1 (stepSpec_cmpReg64 zones (wordAddr base wOff) (gprOf r1) (gprOf r2)
    (sbpfGpr_ne_31 hr1) (sbpfGpr_ne_31 hr2)) hsz hpre1
  have sp2 := liftLoaded1 (stepSpec_csel64 zones (wordAddr base (wOff + 1)) (gprOf r0) (gprOf r1) (gprOf r2) Cond.hi
    (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr1) (sbpfGpr_ne_31 hr2)) hsz1 hpre2
  have sp3 := emitCuDeltaToBuf_spec zones base finalBuf b2 (wOff + 2) Cond.hi cuTaken cuAlt (by decide) (by decide) hsz2 hpre
  have sp12 := sp1.seq sp2
    (fun _ _ _ _ _ ⟨hl1, hpc1, _⟩ => ⟨hl1, by rw [hpc1, wordAddr_succ]⟩)
    (fun s s1 s2 _ _ hf1 ⟨_, _, hcd1⟩ hf2 ⟨hl2, hpc2, hrd2⟩ => by
      have hhi1 : ConditionHolds Cond.hi s1 = decide (r (.GPR (gprOf r2)) s < r (.GPR (gprOf r1)) s) := by
        have h := hcd1 .gt (by decide)
        change ConditionHolds Cond.hi s1 = decide (UInt64.ofBitVec (r (.GPR (gprOf r1)) s) > UInt64.ofBitVec (r (.GPR (gprOf r2)) s)) at h
        rw [h]; rfl
      have hr1_1 : r (.GPR (gprOf r1)) s1 = r (.GPR (gprOf r1)) s := hf1.gpr (gprOf r1) (by
        unfold gprOf sbpfGpr flagsBit; revert hr1; generalize r1.toNat = k; intro hk
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have hr2_1 : r (.GPR (gprOf r2)) s1 = r (.GPR (gprOf r2)) s := hf1.gpr (gprOf r2) (by
        unfold gprOf sbpfGpr flagsBit; revert hr2; generalize r2.toNat = k; intro hk
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have hflg2 := hf2.flags (by
        unfold gprOf sbpfGpr flagsBit; revert hr0; generalize r0.toNat = k; intro hk
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have hcu2 : r (.GPR xCu) s2 = r (.GPR xCu) s :=
        (hf2.gpr xCu (regBit_disj_of_ne (sbpfGpr_ne_xCu hr0))).trans (hf1.gpr xCu (by decide))
      exact (⟨hl2, by rw [hpc2, wordAddr_succ], by
          rw [hrd2, hhi1, hr1_1, hr2_1]; unfold uMax64; by_cases h : r (.GPR (gprOf r2)) s < r (.GPR (gprOf r1)) s <;> simp [h],
        (condHolds_preserved_of_flags hflg2).trans hhi1, hcu2⟩ :
        CodeBuf.LoadedArm64 s2 base finalBuf ∧ r .PC s2 = wordAddr base (wOff + 2) ∧
        r (.GPR (gprOf r0)) s2 = uMax64 (r (.GPR (gprOf r1)) s) (r (.GPR (gprOf r2)) s) ∧
        ConditionHolds Cond.hi s2 = decide (r (.GPR (gprOf r2)) s < r (.GPR (gprOf r1)) s) ∧
        r (.GPR xCu) s2 = r (.GPR xCu) s))
  exact sp12.seq sp3
    (fun _ _ _ _ _ ⟨hl2, hpc2, _, _, _⟩ => ⟨hl2, hpc2⟩)
    (fun s s2 s3 _ _ _ ⟨_, _, hrd2, hcd2, hcu2⟩ hf3 ⟨hl3, hpc3, hcu3⟩ => by
      have hrd3 : r (.GPR (gprOf r0)) s3 = r (.GPR (gprOf r0)) s2 :=
        hf3.gpr (gprOf r0) (u32_and_disj_or (regBit_disj_of_ne (sbpfGpr_ne_xCu hr0).symm)
          (regBit_disj_of_ne (sbpfGpr_ne_tmp2 hr0).symm))
      refine ⟨hl3, by rw [hpc3]; congr 1; omega, by rw [hrd3, hrd2], by rw [hcu3, hcu2, hcd2]⟩)

/-! ## Macros 8–12: `zextShift64`, `sextShift64`, `ubfx64`, `shiftAdd64`, `leaImm64` -/

/-- **Macro 8 (`zextShift64`):** 1-instruction `UXTB`/`UXTH`/`MOV Wd, Wm` for `arg0 ∈ {8, 16, 32}`. -/
theorem emitMacroToBuf_zextShift64_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 pt : UInt32) (pn : Bool)
    (hr0 : r0.toNat < 11) (hr1 : r1.toNat < 11) (hw : arg0 = 8 ∨ arg0 = 16 ∨ arg0 = 32)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMacroToBuf b .zextShift64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit (gprOf r0).toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + 1) ∧
        r (.GPR (gprOf r0)) s' = BitVec.setWidth 64 (BitVec.setWidth arg0.toNat (r (.GPR (gprOf r1)) s))) := by
  rcases hw with rfl | rfl | rfl
  · unfold emitMacroToBuf at hpre; dsimp only at hpre
    exact (liftLoaded1 (stepSpec_uxtb64 zones (wordAddr base wOff) (gprOf r0) (gprOf r1)
        (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr1)) hsz hpre).conseq
      (fun _ h => h) (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ => ⟨hl', by rw [hpc', wordAddr_succ], hrd'⟩)
  · unfold emitMacroToBuf at hpre; dsimp only at hpre
    exact (liftLoaded1 (stepSpec_uxth64 zones (wordAddr base wOff) (gprOf r0) (gprOf r1)
        (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr1)) hsz hpre).conseq
      (fun _ h => h) (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ => ⟨hl', by rw [hpc', wordAddr_succ], hrd'⟩)
  · unfold emitMacroToBuf at hpre; dsimp only at hpre
    exact (liftLoaded1 (stepSpec_movReg32 zones (wordAddr base wOff) (gprOf r0) (gprOf r1)
        (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr1)) hsz hpre).conseq
      (fun _ h => h) (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ => ⟨hl', by rw [hpc', wordAddr_succ], by simpa [BitVec.zeroExtend_eq_setWidth] using hrd'⟩)

/-- **Macro 9 (`sextShift64`):** 1-instruction `SXTB`/`SXTH`/`SXTW` for `arg0 ∈ {8, 16, 32}`. -/
theorem emitMacroToBuf_sextShift64_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 pt : UInt32) (pn : Bool)
    (hr0 : r0.toNat < 11) (hr1 : r1.toNat < 11) (hw : arg0 = 8 ∨ arg0 = 16 ∨ arg0 = 32)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMacroToBuf b .sextShift64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit (gprOf r0).toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + 1) ∧
        r (.GPR (gprOf r0)) s' = BitVec.signExtend 64 (BitVec.setWidth arg0.toNat (r (.GPR (gprOf r1)) s))) := by
  rcases hw with rfl | rfl | rfl
  · unfold emitMacroToBuf at hpre; dsimp only at hpre
    exact (liftLoaded1 (stepSpec_sxtb64 zones (wordAddr base wOff) (gprOf r0) (gprOf r1)
        (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr1)) hsz hpre).conseq
      (fun _ h => h) (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ => ⟨hl', by rw [hpc', wordAddr_succ], hrd'⟩)
  · unfold emitMacroToBuf at hpre; dsimp only at hpre
    exact (liftLoaded1 (stepSpec_sxth64 zones (wordAddr base wOff) (gprOf r0) (gprOf r1)
        (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr1)) hsz hpre).conseq
      (fun _ h => h) (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ => ⟨hl', by rw [hpc', wordAddr_succ], hrd'⟩)
  · unfold emitMacroToBuf at hpre; dsimp only at hpre
    exact (liftLoaded1 (stepSpec_sxtw zones (wordAddr base wOff) (gprOf r0) (gprOf r1)
        (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr1)) hsz hpre).conseq
      (fun _ h => h) (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ => ⟨hl', by rw [hpc', wordAddr_succ], hrd'⟩)

/-- **Macro 10 (`ubfx64`):** 1-instruction `UBFX Xd, Xn, #lsb, #width` (`UBFM`). -/
theorem emitMacroToBuf_ubfx64_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 pt : UInt32) (pn : Bool)
    (hr0 : r0.toNat < 11) (hr1 : r1.toNat < 11)
    (hw1 : 1 ≤ arg1.toNat) (hw2 : arg1.toNat < 64) (hbound : arg0.toNat + arg1.toNat ≤ 64)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMacroToBuf b .ubfx64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit (gprOf r0).toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + 1) ∧
        r (.GPR (gprOf r0)) s' = (evalUbfx64 (UInt64.ofBitVec (r (.GPR (gprOf r1)) s)) arg0.toNat arg1.toNat).toBitVec) := by
  have hc : (decide (1 ≤ arg1.toNat) && decide (arg1.toNat < 64) && decide (arg0.toNat + arg1.toNat ≤ 64)) = true := by
    simp [hw1, hw2, hbound]
  unfold emitMacroToBuf at hpre
  simp only [hc, ↓reduceIte] at hpre
  exact (liftLoaded1 (stepSpec_ubfx64 zones (wordAddr base wOff) (gprOf r0) (gprOf r1)
      arg0.toNat arg1.toNat hw1 hw2 hbound (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr1)) hsz hpre).conseq
    (fun _ h => h) (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ => ⟨hl', by rw [hpc', wordAddr_succ], hrd'⟩)

/-- **Macro 11 (`shiftAdd64`):** 1-instruction shifted `ADD Xd, Xn, Xm, LSL #sh`. -/
theorem emitMacroToBuf_shiftAdd64_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 pt : UInt32) (pn : Bool)
    (hr0 : r0.toNat < 11) (hr1 : r1.toNat < 11) (hr2 : r2.toNat < 11)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMacroToBuf b .shiftAdd64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit (gprOf r0).toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + 1) ∧
        r (.GPR (gprOf r0)) s' =
          (evalShiftAdd64 (UInt64.ofBitVec (r (.GPR (gprOf r1)) s))
            (UInt64.ofBitVec (r (.GPR (gprOf r2)) s)) (arg0.toNat % 64)).toBitVec) := by
  unfold emitMacroToBuf at hpre
  exact (liftLoaded1 (stepSpec_shiftAdd64 zones (wordAddr base wOff) (gprOf r0) (gprOf r1) (gprOf r2)
      (arg0.toNat % 64) (Nat.mod_lt _ (by omega))
      (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr1) (sbpfGpr_ne_31 hr2)) hsz hpre).conseq
    (fun _ h => h) (fun _ _ _ _ _ ⟨hl', hpc', hrd'⟩ => ⟨hl', by rw [hpc', wordAddr_succ], hrd'⟩)

/-- **Macro 12 (`leaImm64`):** Direct `emitAddImm64DeltaToBuf` (`ADD`/`SUB #imm12` or `MOV`). -/
theorem emitMacroToBuf_leaImm64_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 pt : UInt32) (pn : Bool)
    (hr0 : r0.toNat < 11) (hr1 : r1.toNat < 11)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMacroToBuf b .leaImm64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones
      (measureMacroWords .leaImm64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pn)
      (regBit (gprOf r0).toNat ||| regBit xTmp1.toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureMacroWords .leaImm64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pn) ∧
        r (.GPR (gprOf r0)) s' = r (.GPR (gprOf r1)) s + (sext32To64 (Int32.ofUInt32 arg0)).toBitVec) := by
  unfold emitMacroToBuf at hpre
  unfold measureMacroWords
  exact emitAddImm64DeltaToBuf_spec zones base finalBuf b wOff (gprOf r0) (gprOf r1)
    (Int32.ofUInt32 arg0) (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr1) (sbpfGpr_ne_tmp1 hr1) hsz hpre

/-! ## Macros 13–14: 128-Bit Carry-Chain `u128Add` (`ADDS+ADC`) & `u128Sub` (`SUBS+SBC`) -/

/-- **Macro 13 (`u128Add`):** Exact 128-bit addition `(hiD, loD) += (hiS, loS)` + branchless `Cond.cc` CU refund,
    across BOTH the non-aliasing `ADDS; ADC` path AND the `r0 == r3` aliasing `MOV xTmp1, hiS; ADDS; ADC` path! -/
theorem emitMacroToBuf_u128Add_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 pt : UInt32) (pn : Bool)
    (hr0 : r0.toNat < 11) (hr1 : r1.toNat < 11) (hr2 : r2.toNat < 11) (hr3 : r3.toNat < 11)
    (hne01 : r0 ≠ r1)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMacroToBuf b .u128Add cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones
      (measureMacroWords .u128Add cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pn)
      ((regBit xTmp1.toNat ||| regBit (gprOf r0).toNat ||| flagsBit ||| regBit (gprOf r1).toNat) |||
       (regBit xCu.toNat ||| regBit xTmp2.toNat)) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' =>
        let lo0 := r (.GPR (gprOf r0)) s
        let hi0 := r (.GPR (gprOf r1)) s
        let loS := r (.GPR (gprOf r2)) s
        let hiS := r (.GPR (gprOf r3)) s
        CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureMacroWords .u128Add cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pn) ∧
        r (.GPR (gprOf r0)) s' = lo0 + loS ∧
        r (.GPR (gprOf r1)) s' = hi0 + hiS + (if 2 ^ 64 ≤ lo0.toNat + loS.toNat then 1#64 else 0#64) ∧
        r (.GPR xCu) s' = r (.GPR xCu) s + expectedCuRefund (decide (¬(2 ^ 64 ≤ lo0.toNat + loS.toNat))) cuTaken cuAlt) := by
  have hneG : gprOf r0 ≠ gprOf r1 := sbpfGpr_inj hr0 hr1 hne01
  have hfl1 : ((flagsBit &&& regBit (gprOf r1).toNat) == 0) = true := by
    unfold gprOf sbpfGpr flagsBit; revert hr1; generalize r1.toNat = k; intro hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hfl3 : ((flagsBit &&& regBit (gprOf r3).toNat) == 0) = true := by
    unfold gprOf sbpfGpr flagsBit; revert hr3; generalize r3.toNat = k; intro hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hcc_eq : ∀ s' (a b : Nat), read_flag .C s' = (if 2 ^ 64 ≤ a + b then 1#1 else 0#1) →
      ConditionHolds Cond.cc s' = decide (¬(2 ^ 64 ≤ a + b)) := fun s' a b hc => by
    have h1 : extractLsb' 1 3 Cond.cc = 0b001#3 := by decide
    have h2 : lsb Cond.cc 0 = 1#1 := by decide
    have h3 : Cond.cc ≠ 0b1111#4 := by decide
    simp only [ConditionHolds, h1, h2, hc]
    by_cases h : 2 ^ 64 ≤ a + b <;> simp [h, h3]
  unfold emitMacroToBuf at hpre
  unfold measureMacroWords
  dsimp only at hpre ⊢
  let bCore :=
    if r0 == r3 then
      ((b.emitArm64Word (encodeMovReg64 xTmp1 (gprOf r3))).emitArm64Word
        (encodeAddsReg64 (gprOf r0) (gprOf r0) (gprOf r2))).emitArm64Word
        (encodeAdc64 (gprOf r1) (gprOf r1) xTmp1)
    else
      (b.emitArm64Word (encodeAddsReg64 (gprOf r0) (gprOf r0) (gprOf r2))).emitArm64Word
        (encodeAdc64 (gprOf r1) (gprOf r1) (gprOf r3))
  let nCore := if r0 == r3 then 3 else 2
  have hpreCore : CodeBuf.IsPrefix bCore.bytes finalBuf := (isPrefix_emitCuDeltaToBuf bCore Cond.cc cuTaken cuAlt).trans hpre
  have hszCore : bCore.bytes.size = 4 * (wOff + nCore) := by
    dsimp only [bCore, nCore]; split <;> simp [hsz] <;> omega
  have spCore : Arm64StepSpec stepi_arm64_ext zones nCore
      (regBit xTmp1.toNat ||| regBit (gprOf r0).toNat ||| flagsBit ||| regBit (gprOf r1).toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' =>
        CodeBuf.LoadedArm64 s' base finalBuf ∧ r .PC s' = wordAddr base (wOff + nCore) ∧
        r (.GPR (gprOf r0)) s' = r (.GPR (gprOf r0)) s + r (.GPR (gprOf r2)) s ∧
        r (.GPR (gprOf r1)) s' = r (.GPR (gprOf r1)) s + r (.GPR (gprOf r3)) s +
          (if 2 ^ 64 ≤ (r (.GPR (gprOf r0)) s).toNat + (r (.GPR (gprOf r2)) s).toNat then 1#64 else 0#64) ∧
        ConditionHolds Cond.cc s' = decide (¬(2 ^ 64 ≤ (r (.GPR (gprOf r0)) s).toNat + (r (.GPR (gprOf r2)) s).toNat))) := by
    dsimp only [bCore, nCore] at hpreCore ⊢
    by_cases hal : (r0 == r3) = true
    · simp only [hal, ↓reduceIte] at hpreCore ⊢
      let b1 := b.emitArm64Word (encodeMovReg64 xTmp1 (gprOf r3))
      let b2 := b1.emitArm64Word (encodeAddsReg64 (gprOf r0) (gprOf r0) (gprOf r2))
      have hpre2 : CodeBuf.IsPrefix b2.bytes finalBuf := (isPrefix_emitArm64Word b2 _).trans hpreCore
      have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre2
      have hsz1 : b1.bytes.size = 4 * (wOff + 1) := by simp [b1, hsz]; omega
      have hsz2 : b2.bytes.size = 4 * (wOff + 2) := by simp [b2, hsz1]; omega
      have sp1 := liftLoaded1 (stepSpec_movReg64 zones (wordAddr base wOff) xTmp1 (gprOf r3) (by decide) (sbpfGpr_ne_31 hr3)) hsz hpre1
      have sp2 := liftLoaded1 (stepSpec_addsReg64 zones (wordAddr base (wOff + 1)) (gprOf r0) (gprOf r0) (gprOf r2)
        (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr2)) hsz1 hpre2
      have sp3 := liftLoaded1 (stepSpec_adc64 zones (wordAddr base (wOff + 2)) (gprOf r1) (gprOf r1) xTmp1
        (sbpfGpr_ne_31 hr1) (sbpfGpr_ne_31 hr1) (by decide)) hsz2 hpreCore
      have sp12 := sp1.seq sp2
        (fun _ _ _ _ _ ⟨hl1, hpc1, _⟩ => ⟨hl1, by rw [hpc1, wordAddr_succ]⟩)
        (fun s s1 s2 _ _ hf1 ⟨_, _, ht1⟩ hf2 ⟨hl2, hpc2, hlo2, hc2⟩ => by
          have hr0_1 : r (.GPR (gprOf r0)) s1 = r (.GPR (gprOf r0)) s := hf1.gpr (gprOf r0) (regBit_disj_of_ne (sbpfGpr_ne_tmp1 hr0).symm)
          have hr2_1 : r (.GPR (gprOf r2)) s1 = r (.GPR (gprOf r2)) s := hf1.gpr (gprOf r2) (regBit_disj_of_ne (sbpfGpr_ne_tmp1 hr2).symm)
          have hr1_2 : r (.GPR (gprOf r1)) s2 = r (.GPR (gprOf r1)) s :=
            (hf2.gpr (gprOf r1) (u32_and_disj_or (regBit_disj_of_ne hneG) hfl1)).trans
              (hf1.gpr (gprOf r1) (regBit_disj_of_ne (sbpfGpr_ne_tmp1 hr1).symm))
          have ht1_2 : r (.GPR xTmp1) s2 = r (.GPR (gprOf r3)) s :=
            (hf2.gpr xTmp1 (u32_and_disj_or (regBit_disj_of_ne (sbpfGpr_ne_tmp1 hr0)) (by decide))).trans ht1
          exact (⟨hl2, by rw [hpc2, wordAddr_succ], by rw [hlo2, hr0_1, hr2_1],
            by rw [hc2, hr0_1, hr2_1], hr1_2, ht1_2⟩ :
            CodeBuf.LoadedArm64 s2 base finalBuf ∧ r .PC s2 = wordAddr base (wOff + 2) ∧
            r (.GPR (gprOf r0)) s2 = r (.GPR (gprOf r0)) s + r (.GPR (gprOf r2)) s ∧
            read_flag .C s2 = (if 2 ^ 64 ≤ (r (.GPR (gprOf r0)) s).toNat + (r (.GPR (gprOf r2)) s).toNat then 1#1 else 0#1) ∧
            r (.GPR (gprOf r1)) s2 = r (.GPR (gprOf r1)) s ∧ r (.GPR xTmp1) s2 = r (.GPR (gprOf r3)) s))
      have hassoc : ((regBit xTmp1.toNat ||| (regBit (gprOf r0).toNat ||| flagsBit)) ||| regBit (gprOf r1).toNat) =
          (regBit xTmp1.toNat ||| regBit (gprOf r0).toNat ||| flagsBit ||| regBit (gprOf r1).toNat) := by
        apply UInt32.toBitVec_inj.mp; simp [UInt32.toBitVec_or, BitVec.or_assoc]
      rw [← hassoc]
      exact sp12.seq sp3
        (fun _ _ _ _ _ ⟨hl2, hpc2, _, _, _, _⟩ => ⟨hl2, hpc2⟩)
        (fun s s2 s3 _ _ _ ⟨_, _, hlo2, hc2, hr1_2, ht1_2⟩ hf3 ⟨hl3, hpc3, hhi3⟩ => by
          have hlo3 : r (.GPR (gprOf r0)) s3 = r (.GPR (gprOf r0)) s2 := hf3.gpr (gprOf r0) (regBit_disj_of_ne hneG.symm)
          have hflg3 := hf3.flags (by rw [u32_and_eq_zero_iff] at hfl1 ⊢; simpa [BitVec.and_comm] using hfl1)
          refine ⟨hl3, by rw [hpc3, wordAddr_succ], by rw [hlo3, hlo2], ?_, ?_⟩
          · rw [hhi3, hr1_2, ht1_2, hc2]; split <;> simp
          · exact hcc_eq s3 _ _ (hflg3.2.2.1.trans hc2))
    · simp only [hal, Bool.false_eq_true, ↓reduceIte] at hpreCore ⊢
      have hne03 : gprOf r0 ≠ gprOf r3 := sbpfGpr_inj hr0 hr3 (fun hc => hal (beq_iff_eq.mpr hc))
      let b1 := b.emitArm64Word (encodeAddsReg64 (gprOf r0) (gprOf r0) (gprOf r2))
      have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpreCore
      have hsz1 : b1.bytes.size = 4 * (wOff + 1) := by simp [b1, hsz]; omega
      have sp1 := liftLoaded1 (stepSpec_addsReg64 zones (wordAddr base wOff) (gprOf r0) (gprOf r0) (gprOf r2)
        (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr2)) hsz hpre1
      have sp2 := liftLoaded1 (stepSpec_adc64 zones (wordAddr base (wOff + 1)) (gprOf r1) (gprOf r1) (gprOf r3)
        (sbpfGpr_ne_31 hr1) (sbpfGpr_ne_31 hr1) (sbpfGpr_ne_31 hr3)) hsz1 hpreCore
      have hsub : (((regBit (gprOf r0).toNat ||| flagsBit) ||| regBit (gprOf r1).toNat) &&&
          (regBit xTmp1.toNat ||| regBit (gprOf r0).toNat ||| flagsBit ||| regBit (gprOf r1).toNat) ==
          ((regBit (gprOf r0).toNat ||| flagsBit) ||| regBit (gprOf r1).toNat)) = true := by
        rw [beq_iff_eq]; apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
        simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
        cases (regBit (gprOf r0).toNat).toBitVec.getLsbD i <;>
        cases flagsBit.toBitVec.getLsbD i <;>
        cases (regBit (gprOf r1).toNat).toBitVec.getLsbD i <;> simp
      exact weakenRegs (sp1.seq sp2
        (fun _ _ _ _ _ ⟨hl1, hpc1, _, _⟩ => ⟨hl1, by rw [hpc1, wordAddr_succ]⟩)
        (fun s s1 s2 _ _ hf1 ⟨_, _, hlo1, hc1⟩ hf2 ⟨hl2, hpc2, hhi2⟩ => by
          have hr1_1 : r (.GPR (gprOf r1)) s1 = r (.GPR (gprOf r1)) s :=
            hf1.gpr (gprOf r1) (u32_and_disj_or (regBit_disj_of_ne hneG) hfl1)
          have hr3_1 : r (.GPR (gprOf r3)) s1 = r (.GPR (gprOf r3)) s :=
            hf1.gpr (gprOf r3) (u32_and_disj_or (regBit_disj_of_ne hne03) hfl3)
          have hlo2 : r (.GPR (gprOf r0)) s2 = r (.GPR (gprOf r0)) s1 := hf2.gpr (gprOf r0) (regBit_disj_of_ne hneG.symm)
          have hflg2 := hf2.flags (by rw [u32_and_eq_zero_iff] at hfl1 ⊢; simpa [BitVec.and_comm] using hfl1)
          refine ⟨hl2, by rw [hpc2, wordAddr_succ, Nat.add_assoc], by rw [hlo2, hlo1], ?_, ?_⟩
          · rw [hhi2, hr1_1, hr3_1, hc1]; split <;> simp
          · exact hcc_eq s2 _ _ (hflg2.2.2.1.trans hc1))) hsub
  have spCu := emitCuDeltaToBuf_spec zones base finalBuf bCore (wOff + nCore) Cond.cc cuTaken cuAlt
    (by decide) (by decide) hszCore hpre
  exact spCore.seq spCu
    (fun _ _ _ _ _ ⟨hl1, hpc1, _, _, _⟩ => ⟨hl1, hpc1⟩)
    (fun s s1 s2 _ _ hf1 ⟨_, _, hlo1, hhi1, hcc1⟩ hf2 ⟨hl2, hpc2, hcu2⟩ => by
      have hcu1 : r (.GPR xCu) s1 = r (.GPR xCu) s :=
        hf1.gpr xCu (u32_and_disj_or (u32_and_disj_or (u32_and_disj_or (by decide)
          (regBit_disj_of_ne (sbpfGpr_ne_xCu hr0))) (by decide)) (regBit_disj_of_ne (sbpfGpr_ne_xCu hr1)))
      have hlo2 : r (.GPR (gprOf r0)) s2 = r (.GPR (gprOf r0)) s1 :=
        hf2.gpr (gprOf r0) (u32_and_disj_or (regBit_disj_of_ne (sbpfGpr_ne_xCu hr0).symm)
          (regBit_disj_of_ne (sbpfGpr_ne_tmp2 hr0).symm))
      have hhi2 : r (.GPR (gprOf r1)) s2 = r (.GPR (gprOf r1)) s1 :=
        hf2.gpr (gprOf r1) (u32_and_disj_or (regBit_disj_of_ne (sbpfGpr_ne_xCu hr1).symm)
          (regBit_disj_of_ne (sbpfGpr_ne_tmp2 hr1).symm))
      exact ⟨hl2, by rw [hpc2]; congr 1; omega, by rw [hlo2, hlo1], by rw [hhi2, hhi1], by rw [hcu2, hcu1, hcc1]⟩)

/-- **Macro 14 (`u128Sub`):** Exact 128-bit subtraction `(hiD, loD) -= (hiS, loS)` + branchless `Cond.cs` CU refund,
    across BOTH the non-aliasing `SUBS; SBC` path AND the `r0 == r3` aliasing `MOV xTmp1, hiS; SUBS; SBC` path! -/
theorem emitMacroToBuf_u128Sub_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 pt : UInt32) (pn : Bool)
    (hr0 : r0.toNat < 11) (hr1 : r1.toNat < 11) (hr2 : r2.toNat < 11) (hr3 : r3.toNat < 11)
    (hne01 : r0 ≠ r1)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMacroToBuf b .u128Sub cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones
      (measureMacroWords .u128Sub cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pn)
      ((regBit xTmp1.toNat ||| regBit (gprOf r0).toNat ||| flagsBit ||| regBit (gprOf r1).toNat) |||
       (regBit xCu.toNat ||| regBit xTmp2.toNat)) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' =>
        let lo0 := r (.GPR (gprOf r0)) s
        let hi0 := r (.GPR (gprOf r1)) s
        let loS := r (.GPR (gprOf r2)) s
        let hiS := r (.GPR (gprOf r3)) s
        CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureMacroWords .u128Sub cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pn) ∧
        r (.GPR (gprOf r0)) s' = lo0 - loS ∧
        r (.GPR (gprOf r1)) s' = hi0 - hiS - (if loS.toNat ≤ lo0.toNat then 0#64 else 1#64) ∧
        r (.GPR xCu) s' = r (.GPR xCu) s + expectedCuRefund (decide (loS.toNat ≤ lo0.toNat)) cuTaken cuAlt) := by
  have hneG : gprOf r0 ≠ gprOf r1 := sbpfGpr_inj hr0 hr1 hne01
  have hfl1 : ((flagsBit &&& regBit (gprOf r1).toNat) == 0) = true := by
    unfold gprOf sbpfGpr flagsBit; revert hr1; generalize r1.toNat = k; intro hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hfl3 : ((flagsBit &&& regBit (gprOf r3).toNat) == 0) = true := by
    unfold gprOf sbpfGpr flagsBit; revert hr3; generalize r3.toNat = k; intro hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hcs_eq : ∀ s' (a b : Nat), read_flag .C s' = (if b ≤ a then 1#1 else 0#1) →
      ConditionHolds Cond.cs s' = decide (b ≤ a) := fun s' a b hc => by
    have h1 : extractLsb' 1 3 Cond.cs = 0b001#3 := by decide
    have h2 : ¬ (lsb Cond.cs 0 = 1#1) := by decide
    simp only [ConditionHolds, h1, h2, false_and, ↓reduceIte, hc]
    by_cases h : b ≤ a <;> simp [h]
  unfold emitMacroToBuf at hpre
  unfold measureMacroWords
  dsimp only at hpre ⊢
  let bCore :=
    if r0 == r3 then
      ((b.emitArm64Word (encodeMovReg64 xTmp1 (gprOf r3))).emitArm64Word
        (encodeSubsReg64 (gprOf r0) (gprOf r0) (gprOf r2))).emitArm64Word
        (encodeSbc64 (gprOf r1) (gprOf r1) xTmp1)
    else
      (b.emitArm64Word (encodeSubsReg64 (gprOf r0) (gprOf r0) (gprOf r2))).emitArm64Word
        (encodeSbc64 (gprOf r1) (gprOf r1) (gprOf r3))
  let nCore := if r0 == r3 then 3 else 2
  have hpreCore : CodeBuf.IsPrefix bCore.bytes finalBuf := (isPrefix_emitCuDeltaToBuf bCore Cond.cs cuTaken cuAlt).trans hpre
  have hszCore : bCore.bytes.size = 4 * (wOff + nCore) := by
    dsimp only [bCore, nCore]; split <;> simp [hsz] <;> omega
  have spCore : Arm64StepSpec stepi_arm64_ext zones nCore
      (regBit xTmp1.toNat ||| regBit (gprOf r0).toNat ||| flagsBit ||| regBit (gprOf r1).toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' =>
        CodeBuf.LoadedArm64 s' base finalBuf ∧ r .PC s' = wordAddr base (wOff + nCore) ∧
        r (.GPR (gprOf r0)) s' = r (.GPR (gprOf r0)) s - r (.GPR (gprOf r2)) s ∧
        r (.GPR (gprOf r1)) s' = r (.GPR (gprOf r1)) s - r (.GPR (gprOf r3)) s -
          (if (r (.GPR (gprOf r2)) s).toNat ≤ (r (.GPR (gprOf r0)) s).toNat then 0#64 else 1#64) ∧
        ConditionHolds Cond.cs s' = decide ((r (.GPR (gprOf r2)) s).toNat ≤ (r (.GPR (gprOf r0)) s).toNat)) := by
    dsimp only [bCore, nCore] at hpreCore ⊢
    by_cases hal : (r0 == r3) = true
    · simp only [hal, ↓reduceIte] at hpreCore ⊢
      let b1 := b.emitArm64Word (encodeMovReg64 xTmp1 (gprOf r3))
      let b2 := b1.emitArm64Word (encodeSubsReg64 (gprOf r0) (gprOf r0) (gprOf r2))
      have hpre2 : CodeBuf.IsPrefix b2.bytes finalBuf := (isPrefix_emitArm64Word b2 _).trans hpreCore
      have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpre2
      have hsz1 : b1.bytes.size = 4 * (wOff + 1) := by simp [b1, hsz]; omega
      have hsz2 : b2.bytes.size = 4 * (wOff + 2) := by simp [b2, hsz1]; omega
      have sp1 := liftLoaded1 (stepSpec_movReg64 zones (wordAddr base wOff) xTmp1 (gprOf r3) (by decide) (sbpfGpr_ne_31 hr3)) hsz hpre1
      have sp2 := liftLoaded1 (stepSpec_subsReg64 zones (wordAddr base (wOff + 1)) (gprOf r0) (gprOf r0) (gprOf r2)
        (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr2)) hsz1 hpre2
      have sp3 := liftLoaded1 (stepSpec_sbc64 zones (wordAddr base (wOff + 2)) (gprOf r1) (gprOf r1) xTmp1
        (sbpfGpr_ne_31 hr1) (sbpfGpr_ne_31 hr1) (by decide)) hsz2 hpreCore
      have sp12 := sp1.seq sp2
        (fun _ _ _ _ _ ⟨hl1, hpc1, _⟩ => ⟨hl1, by rw [hpc1, wordAddr_succ]⟩)
        (fun s s1 s2 _ _ hf1 ⟨_, _, ht1⟩ hf2 ⟨hl2, hpc2, hlo2, hc2, _⟩ => by
          have hr0_1 : r (.GPR (gprOf r0)) s1 = r (.GPR (gprOf r0)) s := hf1.gpr (gprOf r0) (regBit_disj_of_ne (sbpfGpr_ne_tmp1 hr0).symm)
          have hr2_1 : r (.GPR (gprOf r2)) s1 = r (.GPR (gprOf r2)) s := hf1.gpr (gprOf r2) (regBit_disj_of_ne (sbpfGpr_ne_tmp1 hr2).symm)
          have hr1_2 : r (.GPR (gprOf r1)) s2 = r (.GPR (gprOf r1)) s :=
            (hf2.gpr (gprOf r1) (u32_and_disj_or (regBit_disj_of_ne hneG) hfl1)).trans
              (hf1.gpr (gprOf r1) (regBit_disj_of_ne (sbpfGpr_ne_tmp1 hr1).symm))
          have ht1_2 : r (.GPR xTmp1) s2 = r (.GPR (gprOf r3)) s :=
            (hf2.gpr xTmp1 (u32_and_disj_or (regBit_disj_of_ne (sbpfGpr_ne_tmp1 hr0)) (by decide))).trans ht1
          exact (⟨hl2, by rw [hpc2, wordAddr_succ], by rw [hlo2, hr0_1, hr2_1],
            by rw [hc2, hr0_1, hr2_1], hr1_2, ht1_2⟩ :
            CodeBuf.LoadedArm64 s2 base finalBuf ∧ r .PC s2 = wordAddr base (wOff + 2) ∧
            r (.GPR (gprOf r0)) s2 = r (.GPR (gprOf r0)) s - r (.GPR (gprOf r2)) s ∧
            read_flag .C s2 = (if (r (.GPR (gprOf r2)) s).toNat ≤ (r (.GPR (gprOf r0)) s).toNat then 1#1 else 0#1) ∧
            r (.GPR (gprOf r1)) s2 = r (.GPR (gprOf r1)) s ∧ r (.GPR xTmp1) s2 = r (.GPR (gprOf r3)) s))
      have hassoc : ((regBit xTmp1.toNat ||| (regBit (gprOf r0).toNat ||| flagsBit)) ||| regBit (gprOf r1).toNat) =
          (regBit xTmp1.toNat ||| regBit (gprOf r0).toNat ||| flagsBit ||| regBit (gprOf r1).toNat) := by
        apply UInt32.toBitVec_inj.mp; simp [UInt32.toBitVec_or, BitVec.or_assoc]
      rw [← hassoc]
      exact sp12.seq sp3
        (fun _ _ _ _ _ ⟨hl2, hpc2, _, _, _, _⟩ => ⟨hl2, hpc2⟩)
        (fun s s2 s3 _ _ _ ⟨_, _, hlo2, hc2, hr1_2, ht1_2⟩ hf3 ⟨hl3, hpc3, hhi3⟩ => by
          have hlo3 : r (.GPR (gprOf r0)) s3 = r (.GPR (gprOf r0)) s2 := hf3.gpr (gprOf r0) (regBit_disj_of_ne hneG.symm)
          have hflg3 := hf3.flags (by rw [u32_and_eq_zero_iff] at hfl1 ⊢; simpa [BitVec.and_comm] using hfl1)
          refine ⟨hl3, by rw [hpc3, wordAddr_succ], by rw [hlo3, hlo2], ?_, ?_⟩
          · rw [hhi3, hr1_2, ht1_2, hc2]; split <;> simp
          · exact hcs_eq s3 _ _ (hflg3.2.2.1.trans hc2))
    · simp only [hal, Bool.false_eq_true, ↓reduceIte] at hpreCore ⊢
      have hne03 : gprOf r0 ≠ gprOf r3 := sbpfGpr_inj hr0 hr3 (fun hc => hal (beq_iff_eq.mpr hc))
      let b1 := b.emitArm64Word (encodeSubsReg64 (gprOf r0) (gprOf r0) (gprOf r2))
      have hpre1 : CodeBuf.IsPrefix b1.bytes finalBuf := (isPrefix_emitArm64Word b1 _).trans hpreCore
      have hsz1 : b1.bytes.size = 4 * (wOff + 1) := by simp [b1, hsz]; omega
      have sp1 := liftLoaded1 (stepSpec_subsReg64 zones (wordAddr base wOff) (gprOf r0) (gprOf r0) (gprOf r2)
        (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr0) (sbpfGpr_ne_31 hr2)) hsz hpre1
      have sp2 := liftLoaded1 (stepSpec_sbc64 zones (wordAddr base (wOff + 1)) (gprOf r1) (gprOf r1) (gprOf r3)
        (sbpfGpr_ne_31 hr1) (sbpfGpr_ne_31 hr1) (sbpfGpr_ne_31 hr3)) hsz1 hpreCore
      have hsub : (((regBit (gprOf r0).toNat ||| flagsBit) ||| regBit (gprOf r1).toNat) &&&
          (regBit xTmp1.toNat ||| regBit (gprOf r0).toNat ||| flagsBit ||| regBit (gprOf r1).toNat) ==
          ((regBit (gprOf r0).toNat ||| flagsBit) ||| regBit (gprOf r1).toNat)) = true := by
        rw [beq_iff_eq]; apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
        simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
        cases (regBit (gprOf r0).toNat).toBitVec.getLsbD i <;>
        cases flagsBit.toBitVec.getLsbD i <;>
        cases (regBit (gprOf r1).toNat).toBitVec.getLsbD i <;> simp
      exact weakenRegs (sp1.seq sp2
        (fun _ _ _ _ _ ⟨hl1, hpc1, _, _, _⟩ => ⟨hl1, by rw [hpc1, wordAddr_succ]⟩)
        (fun s s1 s2 _ _ hf1 ⟨_, _, hlo1, hc1, _⟩ hf2 ⟨hl2, hpc2, hhi2⟩ => by
          have hr1_1 : r (.GPR (gprOf r1)) s1 = r (.GPR (gprOf r1)) s :=
            hf1.gpr (gprOf r1) (u32_and_disj_or (regBit_disj_of_ne hneG) hfl1)
          have hr3_1 : r (.GPR (gprOf r3)) s1 = r (.GPR (gprOf r3)) s :=
            hf1.gpr (gprOf r3) (u32_and_disj_or (regBit_disj_of_ne hne03) hfl3)
          have hlo2 : r (.GPR (gprOf r0)) s2 = r (.GPR (gprOf r0)) s1 := hf2.gpr (gprOf r0) (regBit_disj_of_ne hneG.symm)
          have hflg2 := hf2.flags (by rw [u32_and_eq_zero_iff] at hfl1 ⊢; simpa [BitVec.and_comm] using hfl1)
          refine ⟨hl2, by rw [hpc2, wordAddr_succ, Nat.add_assoc], by rw [hlo2, hlo1], ?_, ?_⟩
          · rw [hhi2, hr1_1, hr3_1, hc1]; split <;> simp
          · exact hcs_eq s2 _ _ (hflg2.2.2.1.trans hc1))) hsub
  have spCu := emitCuDeltaToBuf_spec zones base finalBuf bCore (wOff + nCore) Cond.cs cuTaken cuAlt
    (by decide) (by decide) hszCore hpre
  exact spCore.seq spCu
    (fun _ _ _ _ _ ⟨hl1, hpc1, _, _, _⟩ => ⟨hl1, hpc1⟩)
    (fun s s1 s2 _ _ hf1 ⟨_, _, hlo1, hhi1, hcs1⟩ hf2 ⟨hl2, hpc2, hcu2⟩ => by
      have hcu1 : r (.GPR xCu) s1 = r (.GPR xCu) s :=
        hf1.gpr xCu (u32_and_disj_or (u32_and_disj_or (u32_and_disj_or (by decide)
          (regBit_disj_of_ne (sbpfGpr_ne_xCu hr0))) (by decide)) (regBit_disj_of_ne (sbpfGpr_ne_xCu hr1)))
      have hlo2 : r (.GPR (gprOf r0)) s2 = r (.GPR (gprOf r0)) s1 :=
        hf2.gpr (gprOf r0) (u32_and_disj_or (regBit_disj_of_ne (sbpfGpr_ne_xCu hr0).symm)
          (regBit_disj_of_ne (sbpfGpr_ne_tmp2 hr0).symm))
      have hhi2 : r (.GPR (gprOf r1)) s2 = r (.GPR (gprOf r1)) s1 :=
        hf2.gpr (gprOf r1) (u32_and_disj_or (regBit_disj_of_ne (sbpfGpr_ne_xCu hr1).symm)
          (regBit_disj_of_ne (sbpfGpr_ne_tmp2 hr1).symm))
      exact ⟨hl2, by rw [hpc2]; congr 1; omega, by rw [hlo2, hlo1], by rw [hhi2, hhi1], by rw [hcu2, hcu1, hcs1]⟩)

/-! ## Macros 15–16: `constUdiv64` & `constUdiv32` (Direct `ConstDiv` `UMULH` Soundness Lift!) -/

/-- Predicate characterizing any ARMv8-A word where `stepi_arm64_ext` agrees identically with `stepi_arm64`,
    and which steps straight-line (`ERR = .None`, `PC' = PC + 4`, `program' = program`). -/
private def IsArm64BaseLinear (w : BitVec 32) : Prop :=
  ∀ (s : ArmState) (addr : BitVec 64),
    r .ERR s = .None → r .PC s = addr → fetch_inst addr s = some w →
    stepi_arm64_ext s = stepi_arm64 s ∧
    r .ERR (stepi_arm64 s) = .None ∧
    r .PC (stepi_arm64 s) = addr + 4#64 ∧
    (stepi_arm64 s).program = s.program

private theorem runSteps_succ_right (f : ArmState → ArmState) (k : Nat) (s : ArmState) :
    runSteps f (k + 1) s = f (runSteps f k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ m ih => exact ih (f s)

private theorem run_arm64_succ_right (k : Nat) (s : ArmState) :
    run_arm64 (k + 1) s = stepi_arm64 (run_arm64 k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ m ih => exact ih (stepi_arm64 s)

private theorem runSteps_ext_eq_run_arm64_linear (base : BitVec 64) (words : List (BitVec 32))
    (hlin : ∀ w ∈ words, IsArm64BaseLinear w) :
    ∀ (k : Nat) (_hk : k ≤ words.length) (s : ArmState),
      r .ERR s = .None → r .PC s = base → ProgramLoadedAt s base words →
      runSteps stepi_arm64_ext k s = run_arm64 k s ∧
      r .ERR (run_arm64 k s) = .None ∧
      r .PC (run_arm64 k s) = base + BitVec.ofNat 64 (4 * k) ∧
      (run_arm64 k s).program = s.program := by
  intro k
  induction k with
  | zero =>
    intro _ s herr hpc _
    exact ⟨rfl, herr, by simp [run_arm64, hpc], rfl⟩
  | succ k ih =>
    intro hk s herr hpc hprog
    obtain ⟨heq, herrk, hpck, hprogk⟩ := ih (by omega) s herr hpc hprog
    have hlt : k < words.length := by omega
    have hfetch : fetch_inst (base + BitVec.ofNat 64 (4 * k)) (run_arm64 k s) = some words[k] := by
      have h0 := hprog k hlt
      unfold fetch_inst at h0 ⊢
      rw [hprogk]; exact h0
    obtain ⟨hstep, herr1, hpc1, hprog1⟩ :=
      hlin words[k] (List.getElem_mem hlt) (run_arm64 k s) (base + BitVec.ofNat 64 (4 * k)) herrk hpck hfetch
    have hrun_ext : runSteps stepi_arm64_ext (k + 1) s = stepi_arm64_ext (runSteps stepi_arm64_ext k s) :=
      runSteps_succ_right stepi_arm64_ext k s
    have hrun_a64 : run_arm64 (k + 1) s = stepi_arm64 (run_arm64 k s) :=
      run_arm64_succ_right k s
    have hadd4 : base + BitVec.ofNat 64 (4 * k) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]
    exact ⟨by rw [hrun_ext, heq, hstep, hrun_a64],
           by rw [hrun_a64]; exact herr1,
           by rw [hrun_a64, hpc1, hadd4],
           by rw [hrun_a64, hprog1, hprogk]⟩

private theorem step_props_pc_gpr {s : ArmState} {addr val : BitVec 64} {rd : BitVec 5}
    (herr : r .ERR s = .None) (hstep : stepi_arm64 s = w .PC (addr + 4#64) (w (.GPR rd) val s)) :
    r .ERR (stepi_arm64 s) = .None ∧ r .PC (stepi_arm64 s) = addr + 4#64 ∧ (stepi_arm64 s).program = s.program := by
  rw [hstep]
  exact ⟨by rw [r_of_w_different (by decide), r_of_w_different (fun h => StateField.noConfusion h), herr],
         r_of_w_same, by simp [w_program]⟩

private theorem step_props_gpr_pc {s : ArmState} {addr val : BitVec 64} {rd : BitVec 5}
    (herr : r .ERR s = .None) (hstep : stepi_arm64 s = w (.GPR rd) val (w .PC (addr + 4#64) s)) :
    r .ERR (stepi_arm64 s) = .None ∧ r .PC (stepi_arm64 s) = addr + 4#64 ∧ (stepi_arm64 s).program = s.program := by
  rw [hstep]
  exact ⟨by rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_different (by decide), herr],
         by rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same], by simp [w_program]⟩

private theorem isArm64BaseLinear_of_step {w : BitVec 32} {ai : ArmInst}
    (hdec : decode_raw_inst w = some ai)
    (h1 : ∀ i, ai = .LDST (.Reg_unsigned_imm i) → ¬ (i.size = 0b01#2 ∧ i.V = 0#1 ∧ (i.opc = 0b00#2 ∨ i.opc = 0b01#2)))
    (h2 : ∀ i, ai = .DPR (.Conditional_select i) → ¬ (i.op = 0#1 ∧ i.S = 0#1 ∧ i.op2 = 0b01#2))
    (h3 : ∀ i, ai = .LDST (.Reg_unscaled_imm i) → ¬ (i.VR = 0#1 ∧ (i.opc = 0b00#2 ∨ i.opc = 0b01#2)))
    (h4 : ∀ i, ai = .DPR (.Data_processing_three_source i) → ¬ (i.sf = 1#1 ∧ i.op54 = 0b00#2 ∧ i.op31 = 0b010#3 ∧ i.o0 = 0#1))
    (hstep : ∀ s addr, r .ERR s = .None → r .PC s = addr → fetch_inst addr s = some w →
      r .ERR (stepi_arm64 s) = .None ∧ r .PC (stepi_arm64 s) = addr + 4#64 ∧ (stepi_arm64 s).program = s.program) :
    IsArm64BaseLinear w := fun s addr herr hpc hfetch =>
  ⟨stepi_arm64_ext_eq_arm64 s addr w ai herr hpc hfetch hdec h1 h2 h3 h4,
   hstep s addr herr hpc hfetch⟩

private theorem isArm64BaseLinear_emitImm64 (rd : BitVec 5) (h_rd : rd ≠ 31#5) (imm : UInt64) :
    ∀ w ∈ emitImm64 rd imm, IsArm64BaseLinear w := by
  intro w hw
  unfold emitImm64 at hw
  simp only [List.mem_append, List.mem_singleton] at hw
  rcases hw with ((rfl | h1) | h2) | h3
  · exact isArm64BaseLinear_of_step (decode_encodeMovz64 rd _ 0#2)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      fun s addr herr hpc hf => step_props_pc_gpr herr (by
        rw [stepi_arm64_eq_lnsym s addr _ _ herr hpc hf (decode_encodeMovz64 rd _ 0#2) trivial]
        exact stepi_encodeMovz64 s addr rd _ 0#2 h_rd herr hpc hf)
  · split at h1; · cases h1
    simp only [List.mem_singleton] at h1; subst h1
    exact isArm64BaseLinear_of_step (decode_encodeMovk64 rd _ 1#2)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      fun s addr herr hpc hf => step_props_pc_gpr herr (by
        rw [stepi_arm64_eq_lnsym s addr _ _ herr hpc hf (decode_encodeMovk64 rd _ 1#2) trivial]
        exact stepi_encodeMovk64 s addr rd _ 1#2 h_rd herr hpc hf)
  · split at h2; · cases h2
    simp only [List.mem_singleton] at h2; subst h2
    exact isArm64BaseLinear_of_step (decode_encodeMovk64 rd _ 2#2)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      fun s addr herr hpc hf => step_props_pc_gpr herr (by
        rw [stepi_arm64_eq_lnsym s addr _ _ herr hpc hf (decode_encodeMovk64 rd _ 2#2) trivial]
        exact stepi_encodeMovk64 s addr rd _ 2#2 h_rd herr hpc hf)
  · split at h3; · cases h3
    simp only [List.mem_singleton] at h3; subst h3
    exact isArm64BaseLinear_of_step (decode_encodeMovk64 rd _ 3#2)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      fun s addr herr hpc hf => step_props_pc_gpr herr (by
        rw [stepi_arm64_eq_lnsym s addr _ _ herr hpc hf (decode_encodeMovk64 rd _ 3#2) trivial]
        exact stepi_encodeMovk64 s addr rd _ 3#2 h_rd herr hpc hf)

private theorem isArm64BaseLinear_umulh64 (rd rn rm : BitVec 5) (h1 : rd ≠ 31#5) (h2 : rn ≠ 31#5) (h3 : rm ≠ 31#5) :
    IsArm64BaseLinear (encodeUmulh64 rd rn rm) :=
  isArm64BaseLinear_of_step (decode_encodeUmulh64 rd rn rm)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by injection h with h; injection h with h; subst h; intro ⟨_, _, h31, _⟩; exact absurd h31 (by dsimp only; decide))
    fun s addr herr hpc hf => step_props_pc_gpr herr (stepi_arm64_encodeUmulh64 s addr rd rn rm h1 h2 h3 herr hpc hf)

private theorem isArm64BaseLinear_lsr64 (rd rn : BitVec 5) (sh : BitVec 6) (h1 : rd ≠ 31#5) (h2 : rn ≠ 31#5) :
    IsArm64BaseLinear (encodeLsrImm64 rd rn sh) :=
  isArm64BaseLinear_of_step (decode_encodeUbfm64 rd rn sh 63#6)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    fun s addr herr hpc hf => step_props_pc_gpr herr (by
      rw [stepi_arm64_eq_lnsym s addr _ _ herr hpc hf (decode_encodeUbfm64 rd rn sh 63#6) trivial]
      exact stepi_encodeLsrImm64 s addr rd rn sh h1 h2 herr hpc hf)

private theorem isArm64BaseLinear_lsr32 (rd rn : BitVec 5) (sh : BitVec 5) (h1 : rd ≠ 31#5) (h2 : rn ≠ 31#5) :
    IsArm64BaseLinear (encodeLsrImm32 rd rn sh) :=
  isArm64BaseLinear_of_step (decode_encodeUbfm32 rd rn sh 31#5)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    fun s addr herr hpc hf => step_props_pc_gpr herr (by
      rw [stepi_arm64_eq_lnsym s addr _ _ herr hpc hf (decode_encodeUbfm32 rd rn sh 31#5) trivial]
      exact stepi_encodeLsrImm32 s addr rd rn sh h1 h2 herr hpc hf)

private theorem isArm64BaseLinear_sub64 (rd rn rm : BitVec 5) (h1 : rd ≠ 31#5) (h2 : rn ≠ 31#5) (h3 : rm ≠ 31#5) :
    IsArm64BaseLinear (encodeSubReg64 rd rn rm) :=
  isArm64BaseLinear_of_step (decode_encodeSubReg64 rd rn rm 0#2 0#6)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    fun s addr herr hpc hf => step_props_gpr_pc herr (by
      rw [stepi_arm64_eq_lnsym s addr _ _ herr hpc hf (decode_encodeSubReg64 rd rn rm 0#2 0#6) trivial]
      exact stepi_encodeSubReg64 s addr rd rn rm h1 h2 h3 herr hpc hf)

private theorem isArm64BaseLinear_add64Lsr1 (rd rn rm : BitVec 5) (h1 : rd ≠ 31#5) (h2 : rn ≠ 31#5) (h3 : rm ≠ 31#5) :
    IsArm64BaseLinear (encodeAddReg64 rd rn rm 1#2 1#6) :=
  isArm64BaseLinear_of_step (decode_encodeAddReg64 rd rn rm 1#2 1#6)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    fun s addr herr hpc hf => step_props_gpr_pc herr (by
      rw [stepi_arm64_eq_lnsym s addr _ _ herr hpc hf (decode_encodeAddReg64 rd rn rm 1#2 1#6) trivial]
      exact stepi_encodeAddReg64Lsr s addr rd rn rm 1#6 h1 h2 h3 herr hpc hf)

private theorem isArm64BaseLinear_andLowBits64 (rd rn : BitVec 5) (k : Nat) (hk1 : 1 ≤ k) (hk64 : k < 64)
    (h1 : rd ≠ 31#5) (h2 : rn ≠ 31#5) :
    IsArm64BaseLinear (encodeAndLowBits64 rd rn k) :=
  isArm64BaseLinear_of_step (decode_encodeAndImm64 rd rn 0#6 (BitVec.ofNat 6 (k - 1)))
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    fun s addr herr hpc hf => step_props_gpr_pc herr (by
      rw [stepi_arm64_eq_lnsym s addr _ _ herr hpc hf (decode_encodeAndImm64 rd rn 0#6 (BitVec.ofNat 6 (k - 1))) trivial]
      exact stepi_encodeAndLowBits64 s addr rd rn k hk1 (by omega) h1 h2 herr hpc hf)

private theorem isArm64BaseLinear_movReg32 (rd rn : BitVec 5) (h1 : rd ≠ 31#5) (h2 : rn ≠ 31#5) :
    IsArm64BaseLinear (encodeMovReg32 rd rn) :=
  isArm64BaseLinear_of_step (decode_encodeOrrReg32 rd 31#5 rn 0#2 0#6)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    fun s addr herr hpc hf => step_props_gpr_pc herr (by
      rw [stepi_arm64_eq_lnsym s addr _ _ herr hpc hf (decode_encodeOrrReg32 rd 31#5 rn 0#2 0#6) trivial]
      exact stepi_encodeMovReg32 s addr rd rn h1 h2 herr hpc hf)

private theorem isArm64BaseLinear_msub64 (rd rn rm ra : BitVec 5)
    (h1 : rd ≠ 31#5) (h2 : rn ≠ 31#5) (h3 : rm ≠ 31#5) (h4 : ra ≠ 31#5) :
    IsArm64BaseLinear (encodeMsub64 rd rn rm ra) :=
  isArm64BaseLinear_of_step (decode_encodeMsub64 rd rn rm ra)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by injection h with h; injection h with h; subst h; intro ⟨_, _, h31, _⟩; exact absurd h31 (by dsimp only; decide))
    fun s addr herr hpc hf => step_props_pc_gpr herr (stepi_arm64_encodeMsub64 s addr rd rn rm ra h1 h2 h3 h4 herr hpc hf)

private theorem isArm64BaseLinear_msub32 (rd rn rm ra : BitVec 5)
    (h1 : rd ≠ 31#5) (h2 : rn ≠ 31#5) (h3 : rm ≠ 31#5) (h4 : ra ≠ 31#5) :
    IsArm64BaseLinear (encodeMsub32 rd rn rm ra) :=
  isArm64BaseLinear_of_step (decode_encodeMsub32 rd rn rm ra)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by injection h with h; injection h with h; subst h; intro ⟨_, _, h31, _⟩; exact absurd h31 (by dsimp only; decide))
    fun s addr herr hpc hf => step_props_pc_gpr herr (by
      rw [stepi_arm64_eq_of_fetch_decode s addr _ _ herr hpc hf (decode_encodeMsub32 rd rn rm ra)]
      dsimp only [exec_inst_arm64]
      change w .PC (r .PC (write_gpr_zr 32 rd
          (read_gpr_zr 32 ra s - read_gpr_zr 32 rn s * read_gpr_zr 32 rm s) s) + 4#64)
        (write_gpr_zr 32 rd (read_gpr_zr 32 ra s - read_gpr_zr 32 rn s * read_gpr_zr 32 rm s) s) = _
      simp only [
        show read_gpr_zr 32 rn s = BitVec.setWidth 32 (r (.GPR rn) s) by simp [read_gpr_zr, read_gpr, h2],
        show read_gpr_zr 32 rm s = BitVec.setWidth 32 (r (.GPR rm) s) by simp [read_gpr_zr, read_gpr, h3],
        show read_gpr_zr 32 ra s = BitVec.setWidth 32 (r (.GPR ra) s) by simp [read_gpr_zr, read_gpr, h4],
        show ∀ v, write_gpr_zr 32 rd v s = w (.GPR rd) (BitVec.setWidth 64 v) s from
          fun v => by simp [write_gpr_zr, write_gpr, h1],
        r_pc_w_gpr, hpc]; rfl)

/-- **Macro 15 (`constUdiv64`):** Single-source direct lift of `ConstDiv.emitConstUdiv64_arm64_sound`
    and `emitConstUmod64_arm64_sound` onto `emitMacroToBuf .constUdiv64` (including `zextImm`!) & `stepi_arm64_ext`! -/
theorem emitMacroToBuf_constUdiv64_spec (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 pt : UInt32) (pn : Bool)
    (plan : Udiv64Magic)
    (hplan : chooseUdiv64Magic (if ((arg0 >>> 1) &&& 1) == 1 then arg1.toUInt64 else sext32To64 (Int32.ofUInt32 arg1)) = some plan)
    (hr0 : r0.toNat < 11) (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMacroToBuf b .constUdiv64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes finalBuf)
    (s : ArmState) (hload : CodeBuf.LoadedArm64 s base finalBuf)
    (herr : r .ERR s = .None) (hpc : r .PC s = wordAddr base wOff) :
    let a := UInt64.ofBitVec (r (.GPR (gprOf r0)) s)
    let d : UInt64 := if ((arg0 >>> 1) &&& 1) == 1 then arg1.toUInt64 else sext32To64 (Int32.ofUInt32 arg1)
    let n := measureMacroWords .constUdiv64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pn
    let s' := runSteps stepi_arm64_ext n s
    r .ERR s' = .None ∧
    CodeBuf.LoadedArm64 s' base finalBuf ∧
    r .PC s' = wordAddr base (wOff + n) ∧
    r (.GPR (gprOf r0)) s' = (if (arg0 &&& 1) == 1 then (a % d).toBitVec else (a / d).toBitVec) ∧
    (∀ reg, reg ≠ gprOf r0 → reg ≠ xTmp1 → reg ≠ xTmp2 → reg ≠ xTmp3 → r (.GPR reg) s' = r (.GPR reg) s) ∧
    s'.mem = s.mem ∧ s'.program = s.program := by
  let d : UInt64 := if ((arg0 >>> 1) &&& 1) == 1 then arg1.toUInt64 else sext32To64 (Int32.ofUInt32 arg1)
  have hval := chooseUdiv64Magic_valid d plan hplan
  have hrd31 := sbpfGpr_ne_31 hr0
  have hrd1 := sbpfGpr_ne_tmp1 hr0
  have hrd2 := sbpfGpr_ne_tmp2 hr0
  have hrd3 := sbpfGpr_ne_tmp3 hr0
  have ha_eq : r (.GPR (gprOf r0)) s = BitVec.ofNat 64 (UInt64.ofBitVec (r (.GPR (gprOf r0)) s)).toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  have hlen := emitConstUdiv64_length_eq (gprOf r0) xTmp1 xTmp2 xTmp3 ((arg0 &&& 1) == 1) d plan hplan
  unfold emitMacroToBuf at hpre
  unfold measureMacroWords
  dsimp only at hpre ⊢
  rw [hplan] at hpre
  cases hmod : ((arg0 &&& 1) == 1) with
  | false =>
    simp only [hmod, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hpre hlen ⊢
    rw [show measureConstUdiv64Words false d = (emitConstUdiv64 (gprOf r0) xTmp1 xTmp2 plan).length from hlen.symm]
    have hprog := programLoadedAt_of_emitArm64Words hload hpre hsz
    have hlin : ∀ w ∈ emitConstUdiv64 (gprOf r0) xTmp1 xTmp2 plan, IsArm64BaseLinear w := by
      cases plan with
      | one => intro w hw; cases hw
      | pow2 k =>
        intro w hw; simp only [emitConstUdiv64, List.mem_singleton] at hw; subst hw
        exact isArm64BaseLinear_lsr64 _ _ _ hrd31 hrd31
      | mulShift m sh =>
        intro w hw; simp only [emitConstUdiv64, List.mem_append, List.mem_singleton] at hw
        rcases hw with (h1 | rfl) | h3
        · exact isArm64BaseLinear_emitImm64 xTmp1 (by decide) m w h1
        · exact isArm64BaseLinear_umulh64 _ _ _ hrd31 hrd31 (by decide)
        · split at h3; · cases h3
          simp only [List.mem_singleton] at h3; subst h3
          exact isArm64BaseLinear_lsr64 _ _ _ hrd31 hrd31
      | mulAddShift mLow sh =>
        intro w hw; simp only [emitConstUdiv64, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with (h1 | rfl | rfl | rfl) | h3
        · exact isArm64BaseLinear_emitImm64 xTmp1 (by decide) mLow w h1
        · exact isArm64BaseLinear_umulh64 _ _ _ (by decide) hrd31 (by decide)
        · exact isArm64BaseLinear_sub64 _ _ _ hrd31 hrd31 (by decide)
        · exact isArm64BaseLinear_add64Lsr1 _ _ _ hrd31 (by decide) hrd31
        · split at h3; · cases h3
          simp only [List.mem_singleton] at h3; subst h3
          exact isArm64BaseLinear_lsr64 _ _ _ hrd31 hrd31
    have hrun := (runSteps_ext_eq_run_arm64_linear (wordAddr base wOff) _ hlin _ (Nat.le_refl _) s herr hpc hprog).1
    have hsnd := emitConstUdiv64_arm64_sound (gprOf r0) xTmp1 xTmp2
      (UInt64.ofBitVec (r (.GPR (gprOf r0)) s)) d plan hval
      hrd31 (by decide) (by decide) hrd1 hrd2 s (wordAddr base wOff) herr hpc ha_eq hprog
    rw [hrun]
    refine ⟨hsnd.1, loadedArm64_of_program_eq hload hsnd.2.2.2.2.1, ?_, ?_,
            fun reg h0 h1 h2 _ => hsnd.2.2.2.1 reg h0 h1 h2, hsnd.2.2.2.2.2, hsnd.2.2.2.2.1⟩
    · rw [hsnd.2.1]; unfold wordAddr; rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]
    · rw [hsnd.2.2.1]; apply BitVec.eq_of_toNat_eq
      exact Nat.mod_eq_of_lt (UInt64.ofBitVec (r (.GPR (gprOf r0)) s) / d).toBitVec.isLt
  | true =>
    simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpre hlen ⊢
    rw [show measureConstUdiv64Words true d = (emitConstUmod64 (gprOf r0) xTmp1 xTmp2 xTmp3 d plan).length from hlen.symm]
    have hprog := programLoadedAt_of_emitArm64Words hload hpre hsz
    have hlin : ∀ w ∈ emitConstUmod64 (gprOf r0) xTmp1 xTmp2 xTmp3 d plan, IsArm64BaseLinear w := by
      cases plan with
      | one =>
        intro w hw; simp only [emitConstUmod64, List.mem_singleton] at hw; subst hw
        exact isArm64BaseLinear_of_step (decode_encodeMovz64 (gprOf r0) 0#16 0#2)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
          fun s addr herr hpc hf => step_props_pc_gpr herr (by
            rw [stepi_arm64_eq_lnsym s addr _ _ herr hpc hf (decode_encodeMovz64 (gprOf r0) 0#16 0#2) trivial]
            exact stepi_encodeMovz64 s addr _ 0#16 0#2 hrd31 herr hpc hf)
      | pow2 k =>
        obtain ⟨hk1, hk64, _⟩ := hval
        intro w hw; simp only [emitConstUmod64, List.mem_singleton] at hw; subst hw
        exact isArm64BaseLinear_andLowBits64 _ _ k hk1 hk64 hrd31 hrd31
      | mulShift m sh =>
        intro w hw; simp only [emitConstUmod64, List.mem_append, List.mem_singleton] at hw
        rcases hw with (((h1 | rfl) | h3) | h4) | rfl
        · exact isArm64BaseLinear_emitImm64 xTmp1 (by decide) m w h1
        · exact isArm64BaseLinear_umulh64 _ _ _ (by decide) hrd31 (by decide)
        · split at h3; · cases h3
          simp only [List.mem_singleton] at h3; subst h3
          exact isArm64BaseLinear_lsr64 _ _ _ (by decide) (by decide)
        · exact isArm64BaseLinear_emitImm64 xTmp1 (by decide) d w h4
        · exact isArm64BaseLinear_msub64 _ _ _ _ hrd31 (by decide) (by decide) hrd31
      | mulAddShift mLow sh =>
        intro w hw; simp only [emitConstUmod64, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with (((h1 | rfl | rfl | rfl) | h3) | h4) | rfl
        · exact isArm64BaseLinear_emitImm64 xTmp1 (by decide) mLow w h1
        · exact isArm64BaseLinear_umulh64 _ _ _ (by decide) hrd31 (by decide)
        · exact isArm64BaseLinear_sub64 _ _ _ (by decide) hrd31 (by decide)
        · exact isArm64BaseLinear_add64Lsr1 _ _ _ (by decide) (by decide) (by decide)
        · split at h3; · cases h3
          simp only [List.mem_singleton] at h3; subst h3
          exact isArm64BaseLinear_lsr64 _ _ _ (by decide) (by decide)
        · exact isArm64BaseLinear_emitImm64 xTmp1 (by decide) d w h4
        · exact isArm64BaseLinear_msub64 _ _ _ _ hrd31 (by decide) (by decide) hrd31
    have hrun := (runSteps_ext_eq_run_arm64_linear (wordAddr base wOff) _ hlin _ (Nat.le_refl _) s herr hpc hprog).1
    have hsnd := emitConstUmod64_arm64_sound (gprOf r0) xTmp1 xTmp2 xTmp3
      (UInt64.ofBitVec (r (.GPR (gprOf r0)) s)) d plan hval
      hrd31 (by decide) (by decide) (by decide) hrd1 hrd2 hrd3 (by decide) (by decide)
      s (wordAddr base wOff) herr hpc ha_eq hprog
    rw [hrun]
    refine ⟨hsnd.1, loadedArm64_of_program_eq hload hsnd.2.2.2.2.1, ?_, ?_, hsnd.2.2.2.1, hsnd.2.2.2.2.2, hsnd.2.2.2.2.1⟩
    · rw [hsnd.2.1]; unfold wordAddr; rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]
    · rw [hsnd.2.2.1]; apply BitVec.eq_of_toNat_eq
      exact Nat.mod_eq_of_lt (UInt64.ofBitVec (r (.GPR (gprOf r0)) s) % d).toBitVec.isLt

/-- **Macro 16 (`constUdiv32`):** Single-source direct lift of `ConstDiv.emitConstUdiv32_arm64_sound`
    and `emitConstUmod32_arm64_sound` onto `emitMacroToBuf .constUdiv32` & `stepi_arm64_ext`! -/
theorem emitMacroToBuf_constUdiv32_spec (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 pt : UInt32) (pn : Bool)
    (plan : Udiv32Magic) (hplan : chooseUdiv32Magic arg1 = some plan)
    (hr0 : r0.toNat < 11) (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMacroToBuf b .constUdiv32 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes finalBuf)
    (s : ArmState) (hload : CodeBuf.LoadedArm64 s base finalBuf)
    (herr : r .ERR s = .None) (hpc : r .PC s = wordAddr base wOff) :
    let a := UInt64.ofBitVec (r (.GPR (gprOf r0)) s)
    let n := measureMacroWords .constUdiv32 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pn
    let s' := runSteps stepi_arm64_ext n s
    r .ERR s' = .None ∧
    CodeBuf.LoadedArm64 s' base finalBuf ∧
    r .PC s' = wordAddr base (wOff + n) ∧
    r (.GPR (gprOf r0)) s' =
      (if (arg0 &&& 1) == 1 then (a.toUInt32 % arg1).toUInt64.toBitVec else (a.toUInt32 / arg1).toUInt64.toBitVec) ∧
    (∀ reg, reg ≠ gprOf r0 → reg ≠ xTmp1 → reg ≠ xTmp2 → reg ≠ xTmp3 → r (.GPR reg) s' = r (.GPR reg) s) ∧
    s'.mem = s.mem ∧ s'.program = s.program := by
  have hval := chooseUdiv32Magic_valid arg1 plan hplan
  have hrd31 := sbpfGpr_ne_31 hr0
  have hrd1 := sbpfGpr_ne_tmp1 hr0
  have hrd2 := sbpfGpr_ne_tmp2 hr0
  have hrd3 := sbpfGpr_ne_tmp3 hr0
  have ha_eq : r (.GPR (gprOf r0)) s = BitVec.ofNat 64 (UInt64.ofBitVec (r (.GPR (gprOf r0)) s)).toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  have hlen := emitConstUdiv32_length_eq (gprOf r0) xTmp1 xTmp2 xTmp3 ((arg0 &&& 1) == 1) arg1 plan hplan
  unfold emitMacroToBuf at hpre
  unfold measureMacroWords
  simp only [hplan] at hpre ⊢
  cases hmod : ((arg0 &&& 1) == 1) with
  | false =>
    simp only [hmod, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hpre hlen ⊢
    rw [show measureConstUdiv32Words false arg1 = (emitConstUdiv32 (gprOf r0) xTmp1 xTmp2 plan).length from hlen.symm]
    have hprog := programLoadedAt_of_emitArm64Words hload hpre hsz
    have hlin : ∀ w ∈ emitConstUdiv32 (gprOf r0) xTmp1 xTmp2 plan, IsArm64BaseLinear w := by
      cases plan with
      | one =>
        intro w hw; simp only [emitConstUdiv32, List.mem_singleton] at hw; subst hw
        exact isArm64BaseLinear_movReg32 _ _ hrd31 hrd31
      | pow2 k =>
        intro w hw; simp only [emitConstUdiv32, List.mem_singleton] at hw; subst hw
        exact isArm64BaseLinear_lsr32 _ _ _ hrd31 hrd31
      | umulh m =>
        intro w hw; simp only [emitConstUdiv32, List.mem_append, List.mem_singleton] at hw
        rcases hw with (rfl | h2) | rfl
        · exact isArm64BaseLinear_movReg32 _ _ (by decide) hrd31
        · exact isArm64BaseLinear_emitImm64 xTmp1 (by decide) m w h2
        · exact isArm64BaseLinear_umulh64 _ _ _ hrd31 (by decide) (by decide)
    have hrun := (runSteps_ext_eq_run_arm64_linear (wordAddr base wOff) _ hlin _ (Nat.le_refl _) s herr hpc hprog).1
    have hsnd := emitConstUdiv32_arm64_sound (gprOf r0) xTmp1 xTmp2
      (UInt64.ofBitVec (r (.GPR (gprOf r0)) s)) arg1 plan hval
      hrd31 (by decide) (by decide) (by decide) s (wordAddr base wOff) herr hpc ha_eq hprog
    rw [hrun]
    refine ⟨hsnd.1, loadedArm64_of_program_eq hload hsnd.2.2.2.2.1, ?_, ?_,
            fun reg h0 h1 h2 _ => hsnd.2.2.2.1 reg h0 h1 h2, hsnd.2.2.2.2.2, hsnd.2.2.2.2.1⟩
    · rw [hsnd.2.1]; unfold wordAddr; rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]
    · rw [hsnd.2.2.1]; apply BitVec.eq_of_toNat_eq
      exact Nat.mod_eq_of_lt ((UInt64.ofBitVec (r (.GPR (gprOf r0)) s)).toUInt32 / arg1).toUInt64.toBitVec.isLt
  | true =>
    simp only [hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpre hlen ⊢
    rw [show measureConstUdiv32Words true arg1 = (emitConstUmod32 (gprOf r0) xTmp1 xTmp2 xTmp3 arg1 plan).length from hlen.symm]
    have hprog := programLoadedAt_of_emitArm64Words hload hpre hsz
    have hlin : ∀ w ∈ emitConstUmod32 (gprOf r0) xTmp1 xTmp2 xTmp3 arg1 plan, IsArm64BaseLinear w := by
      cases plan with
      | one =>
        intro w hw; simp only [emitConstUmod32, List.mem_singleton] at hw; subst hw
        exact isArm64BaseLinear_of_step (decode_encodeMovz64 (gprOf r0) 0#16 0#2)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
          fun s addr herr hpc hf => step_props_pc_gpr herr (by
            rw [stepi_arm64_eq_lnsym s addr _ _ herr hpc hf (decode_encodeMovz64 (gprOf r0) 0#16 0#2) trivial]
            exact stepi_encodeMovz64 s addr _ 0#16 0#2 hrd31 herr hpc hf)
      | pow2 k =>
        obtain ⟨hk1, hk32, _⟩ := hval
        intro w hw; simp only [emitConstUmod32, List.mem_singleton] at hw; subst hw
        exact isArm64BaseLinear_andLowBits64 _ _ k hk1 (by omega) hrd31 hrd31
      | umulh m =>
        intro w hw; simp only [emitConstUmod32, List.mem_append, List.mem_singleton] at hw
        rcases hw with (((rfl | h2) | rfl) | h4) | rfl
        · exact isArm64BaseLinear_movReg32 _ _ (by decide) hrd31
        · exact isArm64BaseLinear_emitImm64 xTmp1 (by decide) m w h2
        · exact isArm64BaseLinear_umulh64 _ _ _ (by decide) (by decide) (by decide)
        · exact isArm64BaseLinear_emitImm64 xTmp1 (by decide) arg1.toUInt64 w h4
        · exact isArm64BaseLinear_msub32 _ _ _ _ hrd31 (by decide) (by decide) hrd31
    have hrun := (runSteps_ext_eq_run_arm64_linear (wordAddr base wOff) _ hlin _ (Nat.le_refl _) s herr hpc hprog).1
    have hsnd := emitConstUmod32_arm64_sound (gprOf r0) xTmp1 xTmp2 xTmp3
      (UInt64.ofBitVec (r (.GPR (gprOf r0)) s)) arg1 plan hval
      hrd31 (by decide) (by decide) (by decide) hrd1 hrd2 hrd3 (by decide) (by decide)
      s (wordAddr base wOff) herr hpc ha_eq hprog
    rw [hrun]
    refine ⟨hsnd.1, loadedArm64_of_program_eq hload hsnd.2.2.2.2.1, ?_, ?_, hsnd.2.2.2.1, hsnd.2.2.2.2.2, hsnd.2.2.2.2.1⟩
    · rw [hsnd.2.1]; unfold wordAddr; rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]
    · rw [hsnd.2.2.1]; apply BitVec.eq_of_toNat_eq
      exact Nat.mod_eq_of_lt ((UInt64.ofBitVec (r (.GPR (gprOf r0)) s)).toUInt32 % arg1).toUInt64.toBitVec.isLt

/-! ## Macros 17–19: `pubkeyEqBranch`, 128-Bit `winLoadPair64` (`LDP`), & `winStorePair64` (`STP`) -/

private theorem read_mem_bytes_16_split (a : BitVec 64) (s : ArmState) :
    BitVec.extractLsb' 0 64 (read_mem_bytes 16 a s) = read_mem_bytes 8 a s ∧
    BitVec.extractLsb' 64 64 (read_mem_bytes 16 a s) = read_mem_bytes 8 (a + 8#64) s := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', Memory.State.read_mem_bytes_eq_mem_read_bytes,
        Memory.State.read_mem_bytes_eq_mem_read_bytes,
        Memory.getLsbD_read_bytes (by decide), Memory.getLsbD_read_bytes (by decide)]
    simp [hi, show i < 128 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', Memory.State.read_mem_bytes_eq_mem_read_bytes,
        Memory.State.read_mem_bytes_eq_mem_read_bytes,
        Memory.getLsbD_read_bytes (by decide), Memory.getLsbD_read_bytes (by decide)]
    have hdiv : (64 + i) / 8 = 8 + i / 8 := by omega
    have hmod : (64 + i) % 8 = i % 8 := by omega
    have haddr : a + BitVec.ofNat 64 (8 + i / 8) = a + 8#64 + BitVec.ofNat 64 (i / 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    simp [hi, show 64 + i < 128 by omega, hdiv, hmod, haddr]

private theorem signExtend_imm7_lsl3_ofNat (d : Nat) (hal : d % 8 = 0) (hle : d ≤ 504) :
    ((BitVec.signExtend 64 (BitVec.ofInt 7 (Int.ofNat (d / 8)))) <<< 3) = BitVec.ofNat 64 d := by
  have h := signExtend_imm7_lsl3_eq_ofInt (d : Int) (by omega) (by omega) (by omega)
  have hdiv : (d : Int) / 8 = ((d / 8 : Nat) : Int) := by omega
  rw [hdiv] at h
  change ((BitVec.signExtend 64 (BitVec.ofInt 7 ((d / 8 : Nat) : Int))) <<< 3) = BitVec.ofNat 64 d
  rw [h]; apply BitVec.eq_of_toNat_eq; simp

/-- The words that load the first 16 bytes of a key: one `LDP`, or two loads where its offset does not fit. -/
def measureKeyHead (d : Nat) : Nat :=
  if d % 8 == 0 && d ≤ 504 then 1 else measureFastWinAccessWords .b8 d + measureFastWinAccessWords .b8 (d + 8)

def emitKeyHead (b : CodeBuf) (win : BitVec 5) (d : Nat) : CodeBuf :=
  if d % 8 == 0 && d ≤ 504 then b.emitArm64Word (encodeLdp64Signed xTmp1 xTmp2 win (BitVec.ofInt 7 (Int.ofNat (d / 8))))
  else emitFastWinLoadToBuf (emitFastWinLoadToBuf b win .b8 xTmp1 d) win .b8 xTmp2 (d + 8)

theorem emitKeyHead_size (b : CodeBuf) (win : BitVec 5) (d : Nat) : (emitKeyHead b win d).bytes.size = b.bytes.size + 4 * measureKeyHead d := by
  unfold emitKeyHead measureKeyHead
  split <;> simp <;> omega

/-- **The first 16 bytes of a key**, in `xTmp1` and `xTmp2`, at every offset. -/
theorem emitKeyHead_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray) (b : CodeBuf) (wOff : Nat) (w : UInt8) (d : Nat)
    (hsz : b.bytes.size = 4 * wOff) (hpre : CodeBuf.IsPrefix (emitKeyHead b (winRegOf w) d).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones (measureKeyHead d) (regBit xTmp1.toNat ||| regBit xTmp2.toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧ r .PC s' = wordAddr base (wOff + measureKeyHead d) ∧
        r (.GPR xTmp1) s' = read_mem_bytes 8 (r (.GPR (winRegOf w)) s + BitVec.ofNat 64 d) s ∧
        r (.GPR xTmp2) s' = read_mem_bytes 8 (r (.GPR (winRegOf w)) s + BitVec.ofNat 64 (d + 8)) s) := by
  unfold emitKeyHead at hpre
  unfold measureKeyHead
  cases hc : (d % 8 == 0 && decide (d ≤ 504)) with
  | true =>
    simp only [hc, ↓reduceIte] at hpre ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    refine ⟨fun s herr ⟨hl, hpc⟩ => ?_⟩
    obtain ⟨hf, hpc1, h1, h2⟩ := (stepSpec_ldp64Signed zones (wordAddr base wOff) xTmp1 xTmp2 (winRegOf w)
      (BitVec.ofInt 7 (Int.ofNat (d / 8))) (by decide) (by decide) (by decide)).sound
      s herr ⟨hpc, fetch_inst_of_emitArm64Word hl hpre hsz, fun hc => absurd hc (winRegOf_ne_31 w)⟩
    have himm := signExtend_imm7_lsl3_ofNat d hc.1 hc.2
    have hsplit := read_mem_bytes_16_split (r (.GPR (winRegOf w)) s + BitVec.ofNat 64 d) s
    have ha : r (.GPR (winRegOf w)) s + BitVec.ofNat 64 d + 8#64 = r (.GPR (winRegOf w)) s + BitVec.ofNat 64 (d + 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    exact ⟨hf, loadedArm64_of_program_eq hl hf.prog, by rw [hpc1, wordAddr_succ], by rw [h1, himm, hsplit.1], by rw [h2, himm, hsplit.2, ha]⟩
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
    refine ⟨fun s herr ⟨hl, hpc⟩ => ?_⟩
    have hw : (((regBit xTmp1.toNat) &&& regBit (winRegOf w).toNat) == 0) = true := by unfold winRegOf; split <;> decide
    have hs1 : (emitFastWinLoadToBuf b (winRegOf w) .b8 xTmp1 d).bytes.size = 4 * (wOff + measureFastWinAccessWords .b8 d) := by simp [hsz]; omega
    obtain ⟨hf1, hl1, hpc1, h1⟩ := (emitFastWinLoadToBuf_spec zones base finalBuf b wOff (winRegOf w) .b8 xTmp1 d
      (by decide) (winRegOf_ne_31 w) (winRegOf_ne_tmp1 w).symm hsz ((isPrefix_emitFastWinLoadToBuf _ _ _ _ _).trans hpre)).sound s herr ⟨hl, hpc⟩
    obtain ⟨hf2, hl2, hpc2, h2⟩ := (emitFastWinLoadToBuf_spec zones base finalBuf _ _ (winRegOf w) .b8 xTmp2 (d + 8)
      (by decide) (winRegOf_ne_31 w) (winRegOf_ne_tmp2 w).symm hs1 hpre).sound _ hf1.err ⟨hl1, hpc1⟩
    rw [runSteps_add]
    have hf1' : Arm64Frame zones (regBit xTmp1.toNat ||| regBit xTmp2.toNat) 0 s _ := hf1.weaken (by decide) (by decide)
    have hf2' : Arm64Frame zones (regBit xTmp1.toNat ||| regBit xTmp2.toNat) 0 _ _ := hf2.weaken (by decide) (by decide)
    refine ⟨(hf1'.trans hf2').weaken (by decide) (by decide), hl2, by rw [hpc2, Nat.add_assoc], (hf2.gpr xTmp1 (by decide)).trans (by rw [h1]; simp), ?_⟩
    rw [h2, hf1.gpr _ hw, read_mem_bytes_eq_of_mem_eq hf1.mem_eq_of_pure]; simp

/-- **Macro 17 (`pubkeyEqBranch`):** the 4×64-bit `LDP`/`LDR` + `EOR`/`ORR` core of
    `emitMacroToBuf .pubkeyEqBranch`, at every pair of offsets:
    reduces all 32 bytes (`[winA+dA..+31]` vs `[winB+dB..+31]`) into `xTmp1 = 0 ↔ a0=b0 ∧ a1=b1 ∧ a2=b2 ∧ a3=b3`
    via `BitVecBridges.pubkey_eq_iff_xor_or_zero` (leaving `PC` directly at the `CBZ`/`CBNZ` branch)! -/
theorem emitMacroToBuf_pubkeyEqBranch_body_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 pt : UInt32) (pn : Bool)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMacroToBuf b .pubkeyEqBranch cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes finalBuf) :
    let dA := (arg0 &&& 0xFFFF).toNat
    let dB := ((arg0 >>> 16) &&& 0xFFFF).toNat
    let bodyW :=
      measureKeyHead dA + measureFastWinAccessWords .b8 dB + 1 + measureFastWinAccessWords .b8 (dB + 8) + 2 +
      measureFastWinAccessWords .b8 (dA + 16) + measureFastWinAccessWords .b8 (dB + 16) + 2 +
      measureFastWinAccessWords .b8 (dA + 24) + measureFastWinAccessWords .b8 (dB + 24) + 2
    Arm64StepSpec stepi_arm64_ext zones bodyW
      (regBit xTmp1.toNat ||| regBit xTmp2.toNat ||| regBit xTmp3.toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' =>
        let pA := r (.GPR (winRegOf r0)) s
        let pB := r (.GPR (winRegOf r1)) s
        let a0 := read_mem_bytes 8 (pA + BitVec.ofNat 64 dA) s
        let a1 := read_mem_bytes 8 (pA + BitVec.ofNat 64 (dA + 8)) s
        let a2 := read_mem_bytes 8 (pA + BitVec.ofNat 64 (dA + 16)) s
        let a3 := read_mem_bytes 8 (pA + BitVec.ofNat 64 (dA + 24)) s
        let b0 := read_mem_bytes 8 (pB + BitVec.ofNat 64 dB) s
        let b1 := read_mem_bytes 8 (pB + BitVec.ofNat 64 (dB + 8)) s
        let b2 := read_mem_bytes 8 (pB + BitVec.ofNat 64 (dB + 16)) s
        let b3 := read_mem_bytes 8 (pB + BitVec.ofNat 64 (dB + 24)) s
        CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + bodyW) ∧
        (r (.GPR xTmp1) s' = 0#64 ↔ (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3))) := by
  let winA := winRegOf r0
  let winB := winRegOf r1
  let dA := (arg0 &&& 0xFFFF).toNat
  let dB := ((arg0 >>> 16) &&& 0xFFFF).toNat
  unfold emitMacroToBuf at hpre
  dsimp only at hpre
  let b1 := emitKeyHead b winA dA
  let b2 := emitFastWinLoadToBuf b1 winB .b8 xTmp3 dB
  let b3 := b2.emitArm64Word (encodeEorReg64 xTmp1 xTmp1 xTmp3)
  let b4 := emitFastWinLoadToBuf b3 winB .b8 xTmp3 (dB + 8)
  let b5 := b4.emitArm64Word (encodeEorReg64 xTmp2 xTmp2 xTmp3)
  let b6 := b5.emitArm64Word (encodeOrrReg64 xTmp1 xTmp1 xTmp2)
  let b7 := emitFastWinLoadToBuf b6 winA .b8 xTmp2 (dA + 16)
  let b8 := emitFastWinLoadToBuf b7 winB .b8 xTmp3 (dB + 16)
  let b9 := b8.emitArm64Word (encodeEorReg64 xTmp2 xTmp2 xTmp3)
  let b10 := b9.emitArm64Word (encodeOrrReg64 xTmp1 xTmp1 xTmp2)
  let b11 := emitFastWinLoadToBuf b10 winA .b8 xTmp2 (dA + 24)
  let b12 := emitFastWinLoadToBuf b11 winB .b8 xTmp3 (dB + 24)
  let b13 := b12.emitArm64Word (encodeEorReg64 xTmp2 xTmp2 xTmp3)
  let b14 := b13.emitArm64Word (encodeOrrReg64 xTmp1 xTmp1 xTmp2)
  have hpre14 : CodeBuf.IsPrefix b14.bytes finalBuf := by
    by_cases hne : (r2 != 0) = true
    · simp only [hne, ↓reduceIte] at hpre; exact (isPrefix_emitCbnzToTarget b14 xTmp1 pt pn).trans hpre
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hpre; exact (isPrefix_emitCbzToTarget b14 xTmp1 pt pn).trans hpre
  have hpre13 : CodeBuf.IsPrefix b13.bytes finalBuf := (isPrefix_emitArm64Word b13 _).trans hpre14
  have hpre12 : CodeBuf.IsPrefix b12.bytes finalBuf := (isPrefix_emitArm64Word b12 _).trans hpre13
  have hpre11 : CodeBuf.IsPrefix b11.bytes finalBuf := (isPrefix_emitFastWinLoadToBuf b11 _ _ _ _).trans hpre12
  have hpre10 : CodeBuf.IsPrefix b10.bytes finalBuf := (isPrefix_emitFastWinLoadToBuf b10 _ _ _ _).trans hpre11
  have hpre9  : CodeBuf.IsPrefix b9.bytes finalBuf  := (isPrefix_emitArm64Word b9 _).trans hpre10
  have hpre8  : CodeBuf.IsPrefix b8.bytes finalBuf  := (isPrefix_emitArm64Word b8 _).trans hpre9
  have hpre7  : CodeBuf.IsPrefix b7.bytes finalBuf  := (isPrefix_emitFastWinLoadToBuf b7 _ _ _ _).trans hpre8
  have hpre6  : CodeBuf.IsPrefix b6.bytes finalBuf  := (isPrefix_emitFastWinLoadToBuf b6 _ _ _ _).trans hpre7
  have hpre5  : CodeBuf.IsPrefix b5.bytes finalBuf  := (isPrefix_emitArm64Word b5 _).trans hpre6
  have hpre4  : CodeBuf.IsPrefix b4.bytes finalBuf  := (isPrefix_emitArm64Word b4 _).trans hpre5
  have hpre3  : CodeBuf.IsPrefix b3.bytes finalBuf  := (isPrefix_emitFastWinLoadToBuf b3 _ _ _ _).trans hpre4
  have hpre2  : CodeBuf.IsPrefix b2.bytes finalBuf  := (isPrefix_emitArm64Word b2 _).trans hpre3
  have hpre1  : CodeBuf.IsPrefix b1.bytes finalBuf  := (isPrefix_emitFastWinLoadToBuf b1 _ _ _ _).trans hpre2
  -- Word offsets along the 14-stage straight-line pipeline
  let w1 := wOff + measureKeyHead dA
  let w2 := w1 + measureFastWinAccessWords .b8 dB
  let w3 := w2 + 1
  let w4 := w3 + measureFastWinAccessWords .b8 (dB + 8)
  let w5 := w4 + 1
  let w6 := w5 + 1
  let w7 := w6 + measureFastWinAccessWords .b8 (dA + 16)
  let w8 := w7 + measureFastWinAccessWords .b8 (dB + 16)
  let w9 := w8 + 1
  let w10 := w9 + 1
  let w11 := w10 + measureFastWinAccessWords .b8 (dA + 24)
  let w12 := w11 + measureFastWinAccessWords .b8 (dB + 24)
  let w13 := w12 + 1
  let w14 := w13 + 1
  have hsz1 : b1.bytes.size = 4 * w1 := by rw [emitKeyHead_size, hsz]; dsimp only [w1]; omega
  have hsz2 : b2.bytes.size = 4 * w2 := by simp [b2, w2, hsz1]; omega
  have hsz3 : b3.bytes.size = 4 * w3 := by simp [b3, w3, hsz2]; omega
  have hsz4 : b4.bytes.size = 4 * w4 := by simp [b4, w4, hsz3]; omega
  have hsz5 : b5.bytes.size = 4 * w5 := by simp [b5, w5, hsz4]; omega
  have hsz6 : b6.bytes.size = 4 * w6 := by simp [b6, w6, hsz5]; omega
  have hsz7 : b7.bytes.size = 4 * w7 := by simp [b7, w7, hsz6]; omega
  have hsz8 : b8.bytes.size = 4 * w8 := by simp [b8, w8, hsz7]; omega
  have hsz9 : b9.bytes.size = 4 * w9 := by simp [b9, w9, hsz8]; omega
  have hsz10 : b10.bytes.size = 4 * w10 := by simp [b10, w10, hsz9]; omega
  have hsz11 : b11.bytes.size = 4 * w11 := by simp [b11, w11, hsz10]; omega
  have hsz12 : b12.bytes.size = 4 * w12 := by simp [b12, w12, hsz11]; omega
  have hsz13 : b13.bytes.size = 4 * w13 := by simp [b13, w13, hsz12]; omega
  have hmask : ∀ (m : UInt32),
      m = regBit xTmp1.toNat ∨ m = regBit xTmp2.toNat ∨ m = regBit xTmp3.toNat ∨
      m = (regBit xTmp1.toNat ||| regBit xTmp2.toNat) ∨
      m = (regBit xTmp2.toNat ||| regBit xTmp1.toNat) ∨
      m = (regBit xTmp3.toNat ||| regBit xTmp1.toNat) →
      ((m &&& (regBit xTmp1.toNat ||| regBit xTmp2.toNat ||| regBit xTmp3.toNat)) == m) = true := by
    intro m hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hA_disj : (((regBit xTmp1.toNat ||| regBit xTmp2.toNat ||| regBit xTmp3.toNat) &&& regBit winA.toNat) == 0) = true := by
    unfold winA winRegOf; split <;> decide
  have hB_disj : (((regBit xTmp1.toNat ||| regBit xTmp2.toNat ||| regBit xTmp3.toNat) &&& regBit winB.toNat) == 0) = true := by
    unfold winB winRegOf; split <;> decide
  -- Direct composition across the 14 steps using exact `Arm64StepSpec.sound` on each stage
  -- Wait: use `runSteps` directly to compose all 14 pure stages without 14 nested `.seq` bitmasks!
  refine ⟨fun s herr ⟨hl0, hpc0⟩ => ?_⟩
  let M : UInt32 := regBit xTmp1.toNat ||| regBit xTmp2.toNat ||| regBit xTmp3.toNat
  have joinF : ∀ {m : UInt32} {sA sB sC : ArmState},
      Arm64Frame zones M 0 sA sB → Arm64Frame zones m 0 sB sC → ((m &&& M) == m) = true →
      Arm64Frame zones M 0 sA sC := fun h1 h2 hm =>
    (h1.trans ((h2.weaken hm (by decide)) : Arm64Frame zones M 0 _ _)).weaken (by decide) (by decide)
  -- Stage 1: the first 16 bytes of key A
  obtain ⟨hf1, hl1, hpc1', ht1_1', ht2_1'⟩ := (emitKeyHead_spec zones base finalBuf b wOff r0 dA hsz hpre1).sound s herr ⟨hl0, hpc0⟩
  let s1 := runSteps stepi_arm64_ext (measureKeyHead dA) s
  have hf1' : Arm64Frame zones M 0 s s1 := hf1.weaken (hmask _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by simp)
  -- Stage 2..14: cleanly chain via `emitFastWinLoadToBuf_spec` (which NEVER clobbers `xTmp1`!)
  obtain ⟨hf2, hl2, hpc2, ht3_2⟩ :=
    (emitFastWinLoadToBuf_spec zones base finalBuf b1 w1 winB .b8 xTmp3 dB
      (by decide) (winRegOf_ne_31 r1) (winRegOf_ne_tmp3 r1).symm hsz1 hpre2).sound s1 hf1'.err ⟨hl1, hpc1'⟩
  let s2 := runSteps stepi_arm64_ext (measureFastWinAccessWords .b8 dB) s1
  have hacc2 : Arm64Frame zones M 0 s s2 := joinF hf1' hf2 (by decide)
  have ht1_2 : r (.GPR xTmp1) s2 = read_mem_bytes 8 (r (.GPR winA) s + BitVec.ofNat 64 dA) s :=
    (hf2.gpr xTmp1 (by decide)).trans ht1_1'
  have ht2_2 : r (.GPR xTmp2) s2 = read_mem_bytes 8 (r (.GPR winA) s + BitVec.ofNat 64 (dA + 8)) s :=
    (hf2.gpr xTmp2 (by decide)).trans ht2_1'
  have ht3_2' : r (.GPR xTmp3) s2 = read_mem_bytes 8 (r (.GPR winB) s + BitVec.ofNat 64 dB) s := by
    rw [ht3_2, hf1'.gpr winB hB_disj, read_mem_bytes_eq_of_mem_eq hf1'.mem_eq_of_pure]; simp
  -- Stage 3: EOR xTmp1, xTmp1, xTmp3
  obtain ⟨hf3, hpc3, ht1_3⟩ :=
    (stepSpec_eorReg64 zones (wordAddr base w2) xTmp1 xTmp1 xTmp3 (by decide) (by decide) (by decide)).sound
      s2 hacc2.err ⟨hpc2, fetch_inst_of_emitArm64Word hl2 hpre3 hsz2⟩
  let s3 := runSteps stepi_arm64_ext 1 s2
  have hl3 : CodeBuf.LoadedArm64 s3 base finalBuf := loadedArm64_of_program_eq hl2 hf3.prog
  have hpc3' : r .PC s3 = wordAddr base w3 := by rw [hpc3, wordAddr_succ]
  have hacc3 : Arm64Frame zones M 0 s s3 := joinF hacc2 hf3 (by decide)
  have ht1_3' : r (.GPR xTmp1) s3 =
      read_mem_bytes 8 (r (.GPR winA) s + BitVec.ofNat 64 dA) s ^^^
      read_mem_bytes 8 (r (.GPR winB) s + BitVec.ofNat 64 dB) s := by rw [ht1_3, ht1_2, ht3_2']
  have ht2_3 : r (.GPR xTmp2) s3 = read_mem_bytes 8 (r (.GPR winA) s + BitVec.ofNat 64 (dA + 8)) s :=
    (hf3.gpr xTmp2 (by decide)).trans ht2_2
  -- Stage 4: winLoad xTmp3, [winB + dB + 8]
  obtain ⟨hf4, hl4, hpc4, ht3_4⟩ :=
    (emitFastWinLoadToBuf_spec zones base finalBuf b3 w3 winB .b8 xTmp3 (dB + 8)
      (by decide) (winRegOf_ne_31 r1) (winRegOf_ne_tmp3 r1).symm hsz3 hpre4).sound s3 hacc3.err ⟨hl3, hpc3'⟩
  let s4 := runSteps stepi_arm64_ext (measureFastWinAccessWords .b8 (dB + 8)) s3
  have hacc4 : Arm64Frame zones M 0 s s4 := joinF hacc3 hf4 (by decide)
  have ht1_4 : r (.GPR xTmp1) s4 = r (.GPR xTmp1) s3 := hf4.gpr xTmp1 (by decide)
  have ht2_4 : r (.GPR xTmp2) s4 = r (.GPR xTmp2) s3 := hf4.gpr xTmp2 (by decide)
  have ht3_4' : r (.GPR xTmp3) s4 = read_mem_bytes 8 (r (.GPR winB) s + BitVec.ofNat 64 (dB + 8)) s := by
    rw [ht3_4, hacc3.gpr winB hB_disj, read_mem_bytes_eq_of_mem_eq hacc3.mem_eq_of_pure]; simp
  -- Stage 5: EOR xTmp2, xTmp2, xTmp3
  obtain ⟨hf5, hpc5, ht2_5⟩ :=
    (stepSpec_eorReg64 zones (wordAddr base w4) xTmp2 xTmp2 xTmp3 (by decide) (by decide) (by decide)).sound
      s4 hacc4.err ⟨hpc4, fetch_inst_of_emitArm64Word hl4 hpre5 hsz4⟩
  let s5 := runSteps stepi_arm64_ext 1 s4
  have hl5 : CodeBuf.LoadedArm64 s5 base finalBuf := loadedArm64_of_program_eq hl4 hf5.prog
  have hpc5' : r .PC s5 = wordAddr base w5 := by rw [hpc5, wordAddr_succ]
  have hacc5 : Arm64Frame zones M 0 s s5 := joinF hacc4 hf5 (by decide)
  -- Stage 6: ORR xTmp1, xTmp1, xTmp2
  obtain ⟨hf6, hpc6, ht1_6⟩ :=
    (stepSpec_orrReg64 zones (wordAddr base w5) xTmp1 xTmp1 xTmp2 (by decide) (by decide) (by decide)).sound
      s5 hacc5.err ⟨hpc5', fetch_inst_of_emitArm64Word hl5 hpre6 hsz5⟩
  let s6 := runSteps stepi_arm64_ext 1 s5
  have hl6 : CodeBuf.LoadedArm64 s6 base finalBuf := loadedArm64_of_program_eq hl5 hf6.prog
  have hpc6' : r .PC s6 = wordAddr base w6 := by rw [hpc6, wordAddr_succ]
  have hacc6 : Arm64Frame zones M 0 s s6 := joinF hacc5 hf6 (by decide)
  have ht1_6' : r (.GPR xTmp1) s6 =
      (read_mem_bytes 8 (r (.GPR winA) s + BitVec.ofNat 64 dA) s ^^^
       read_mem_bytes 8 (r (.GPR winB) s + BitVec.ofNat 64 dB) s) |||
      (read_mem_bytes 8 (r (.GPR winA) s + BitVec.ofNat 64 (dA + 8)) s ^^^
       read_mem_bytes 8 (r (.GPR winB) s + BitVec.ofNat 64 (dB + 8)) s) := by
    rw [ht1_6, hf5.gpr xTmp1 (by decide), ht1_4, ht1_3', ht2_5, ht2_4, ht2_3, ht3_4']
  -- Stage 7: winLoad xTmp2, [winA + dA + 16]
  obtain ⟨hf7, hl7, hpc7, ht2_7⟩ :=
    (emitFastWinLoadToBuf_spec zones base finalBuf b6 w6 winA .b8 xTmp2 (dA + 16)
      (by decide) (winRegOf_ne_31 r0) (winRegOf_ne_tmp2 r0).symm hsz6 hpre7).sound s6 hacc6.err ⟨hl6, hpc6'⟩
  let s7 := runSteps stepi_arm64_ext (measureFastWinAccessWords .b8 (dA + 16)) s6
  have hacc7 : Arm64Frame zones M 0 s s7 := joinF hacc6 hf7 (by decide)
  -- Stage 8: winLoad xTmp3, [winB + dB + 16]
  obtain ⟨hf8, hl8, hpc8, ht3_8⟩ :=
    (emitFastWinLoadToBuf_spec zones base finalBuf b7 w7 winB .b8 xTmp3 (dB + 16)
      (by decide) (winRegOf_ne_31 r1) (winRegOf_ne_tmp3 r1).symm hsz7 hpre8).sound s7 hacc7.err ⟨hl7, hpc7⟩
  let s8 := runSteps stepi_arm64_ext (measureFastWinAccessWords .b8 (dB + 16)) s7
  have hacc8 : Arm64Frame zones M 0 s s8 := joinF hacc7 hf8 (by decide)
  -- Stage 9: EOR xTmp2, xTmp2, xTmp3
  obtain ⟨hf9, hpc9, ht2_9⟩ :=
    (stepSpec_eorReg64 zones (wordAddr base w8) xTmp2 xTmp2 xTmp3 (by decide) (by decide) (by decide)).sound
      s8 hacc8.err ⟨hpc8, fetch_inst_of_emitArm64Word hl8 hpre9 hsz8⟩
  let s9 := runSteps stepi_arm64_ext 1 s8
  have hl9 : CodeBuf.LoadedArm64 s9 base finalBuf := loadedArm64_of_program_eq hl8 hf9.prog
  have hpc9' : r .PC s9 = wordAddr base w9 := by rw [hpc9, wordAddr_succ]
  have hacc9 : Arm64Frame zones M 0 s s9 := joinF hacc8 hf9 (by decide)
  -- Stage 10: ORR xTmp1, xTmp1, xTmp2
  obtain ⟨hf10, hpc10, ht1_10⟩ :=
    (stepSpec_orrReg64 zones (wordAddr base w9) xTmp1 xTmp1 xTmp2 (by decide) (by decide) (by decide)).sound
      s9 hacc9.err ⟨hpc9', fetch_inst_of_emitArm64Word hl9 hpre10 hsz9⟩
  let s10 := runSteps stepi_arm64_ext 1 s9
  have hl10 : CodeBuf.LoadedArm64 s10 base finalBuf := loadedArm64_of_program_eq hl9 hf10.prog
  have hpc10' : r .PC s10 = wordAddr base w10 := by rw [hpc10, wordAddr_succ]
  have hacc10 : Arm64Frame zones M 0 s s10 := joinF hacc9 hf10 (by decide)
  have ht1_10' : r (.GPR xTmp1) s10 =
      r (.GPR xTmp1) s6 |||
      (read_mem_bytes 8 (r (.GPR winA) s + BitVec.ofNat 64 (dA + 16)) s ^^^
       read_mem_bytes 8 (r (.GPR winB) s + BitVec.ofNat 64 (dB + 16)) s) := by
    rw [ht1_10, hf9.gpr xTmp1 (by decide), hf8.gpr xTmp1 (by decide), hf7.gpr xTmp1 (by decide),
        ht2_9, hf8.gpr xTmp2 (by decide), ht2_7, ht3_8,
        hacc6.gpr winA hA_disj, hacc7.gpr winB hB_disj,
        read_mem_bytes_eq_of_mem_eq hacc6.mem_eq_of_pure,
        read_mem_bytes_eq_of_mem_eq hacc7.mem_eq_of_pure]; simp
  -- Stage 11: winLoad xTmp2, [winA + dA + 24]
  obtain ⟨hf11, hl11, hpc11, ht2_11⟩ :=
    (emitFastWinLoadToBuf_spec zones base finalBuf b10 w10 winA .b8 xTmp2 (dA + 24)
      (by decide) (winRegOf_ne_31 r0) (winRegOf_ne_tmp2 r0).symm hsz10 hpre11).sound s10 hacc10.err ⟨hl10, hpc10'⟩
  let s11 := runSteps stepi_arm64_ext (measureFastWinAccessWords .b8 (dA + 24)) s10
  have hacc11 : Arm64Frame zones M 0 s s11 := joinF hacc10 hf11 (by decide)
  -- Stage 12: winLoad xTmp3, [winB + dB + 24]
  obtain ⟨hf12, hl12, hpc12, ht3_12⟩ :=
    (emitFastWinLoadToBuf_spec zones base finalBuf b11 w11 winB .b8 xTmp3 (dB + 24)
      (by decide) (winRegOf_ne_31 r1) (winRegOf_ne_tmp3 r1).symm hsz11 hpre12).sound s11 hacc11.err ⟨hl11, hpc11⟩
  let s12 := runSteps stepi_arm64_ext (measureFastWinAccessWords .b8 (dB + 24)) s11
  have hacc12 : Arm64Frame zones M 0 s s12 := joinF hacc11 hf12 (by decide)
  -- Stage 13: EOR xTmp2, xTmp2, xTmp3
  obtain ⟨hf13, hpc13, ht2_13⟩ :=
    (stepSpec_eorReg64 zones (wordAddr base w12) xTmp2 xTmp2 xTmp3 (by decide) (by decide) (by decide)).sound
      s12 hacc12.err ⟨hpc12, fetch_inst_of_emitArm64Word hl12 hpre13 hsz12⟩
  let s13 := runSteps stepi_arm64_ext 1 s12
  have hl13 : CodeBuf.LoadedArm64 s13 base finalBuf := loadedArm64_of_program_eq hl12 hf13.prog
  have hpc13' : r .PC s13 = wordAddr base w13 := by rw [hpc13, wordAddr_succ]
  have hacc13 : Arm64Frame zones M 0 s s13 := joinF hacc12 hf13 (by decide)
  -- Stage 14: ORR xTmp1, xTmp1, xTmp2
  obtain ⟨hf14, hpc14, ht1_14⟩ :=
    (stepSpec_orrReg64 zones (wordAddr base w13) xTmp1 xTmp1 xTmp2 (by decide) (by decide) (by decide)).sound
      s13 hacc13.err ⟨hpc13', fetch_inst_of_emitArm64Word hl13 hpre14 hsz13⟩
  let s14 := runSteps stepi_arm64_ext 1 s13
  have hl14 : CodeBuf.LoadedArm64 s14 base finalBuf := loadedArm64_of_program_eq hl13 hf14.prog
  have hpc14' : r .PC s14 = wordAddr base w14 := by rw [hpc14, wordAddr_succ]
  have hacc14 : Arm64Frame zones M 0 s s14 := joinF hacc13 hf14 (by decide)
  have ht1_14' : r (.GPR xTmp1) s14 =
      ((read_mem_bytes 8 (r (.GPR winA) s + BitVec.ofNat 64 dA) s ^^^
        read_mem_bytes 8 (r (.GPR winB) s + BitVec.ofNat 64 dB) s) |||
       (read_mem_bytes 8 (r (.GPR winA) s + BitVec.ofNat 64 (dA + 8)) s ^^^
        read_mem_bytes 8 (r (.GPR winB) s + BitVec.ofNat 64 (dB + 8)) s) |||
       (read_mem_bytes 8 (r (.GPR winA) s + BitVec.ofNat 64 (dA + 16)) s ^^^
        read_mem_bytes 8 (r (.GPR winB) s + BitVec.ofNat 64 (dB + 16)) s) |||
       (read_mem_bytes 8 (r (.GPR winA) s + BitVec.ofNat 64 (dA + 24)) s ^^^
        read_mem_bytes 8 (r (.GPR winB) s + BitVec.ofNat 64 (dB + 24)) s)) := by
    rw [ht1_14, hf13.gpr xTmp1 (by decide), hf12.gpr xTmp1 (by decide), hf11.gpr xTmp1 (by decide),
        ht1_10', ht1_6', ht2_13, hf12.gpr xTmp2 (by decide), ht2_11, ht3_12,
        hacc10.gpr winA hA_disj, hacc11.gpr winB hB_disj,
        read_mem_bytes_eq_of_mem_eq hacc10.mem_eq_of_pure,
        read_mem_bytes_eq_of_mem_eq hacc11.mem_eq_of_pure]; simp
  -- Collapse all 14 `runSteps` stages into a single `runSteps stepi_arm64_ext bodyW s = s14`
  have hs14_eq : runSteps stepi_arm64_ext
      (measureKeyHead dA + measureFastWinAccessWords .b8 dB + 1 + measureFastWinAccessWords .b8 (dB + 8) + 2 +
       measureFastWinAccessWords .b8 (dA + 16) + measureFastWinAccessWords .b8 (dB + 16) + 2 +
       measureFastWinAccessWords .b8 (dA + 24) + measureFastWinAccessWords .b8 (dB + 24) + 2) s = s14 := by
    dsimp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
    simp only [← runSteps_add]
  have hw14_eq : w14 = wOff +
      (measureKeyHead dA + measureFastWinAccessWords .b8 dB + 1 + measureFastWinAccessWords .b8 (dB + 8) + 2 +
       measureFastWinAccessWords .b8 (dA + 16) + measureFastWinAccessWords .b8 (dB + 16) + 2 +
       measureFastWinAccessWords .b8 (dA + 24) + measureFastWinAccessWords .b8 (dB + 24) + 2) := by
    dsimp only [w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1]; omega
  rw [hs14_eq]
  refine ⟨hacc14, hl14, by rw [hpc14', hw14_eq], ?_⟩
  rw [ht1_14']
  exact pubkey_eq_iff_xor_or_zero _ _ _ _ _ _ _ _

/-- One signed-offset pair on either a frame or a guarded window. -/
theorem pair64Load_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (rn : BitVec 5) (r1 r2 : Reg) (d : Nat)
    (hn : rn ≠ 31#5)
    (hr1 : r1.toNat < 11) (hr2 : r2.toNat < 11) (hne12 : r1 ≠ r2)
    (hal : d % 8 = 0) (hle : d ≤ 504)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (b.emitArm64Word (Pair64.word ⟨true, rn, r1, r2, d⟩)).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit (gprOf r1).toNat ||| regBit (gprOf r2).toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' =>
        let p := r (.GPR rn) s
        CodeBuf.LoadedArm64 s' base finalBuf ∧ r .PC s' = wordAddr base (wOff + 1) ∧
        r (.GPR (gprOf r1)) s' = read_mem_bytes 8 (p + BitVec.ofNat 64 d) s ∧
        r (.GPR (gprOf r2)) s' = read_mem_bytes 8 (p + BitVec.ofNat 64 (d + 8)) s) := by
  have himm : ((BitVec.signExtend 64 (BitVec.ofInt 7 (Int.ofNat (d / 8)))) <<< 3) = BitVec.ofNat 64 d :=
    signExtend_imm7_lsl3_ofNat d hal hle
  exact (stepSpec_ldp64Signed zones (wordAddr base wOff) (gprOf r1) (gprOf r2) rn
      (BitVec.ofInt 7 (Int.ofNat (d / 8))) (sbpfGpr_ne_31 hr1) (sbpfGpr_ne_31 hr2) (sbpfGpr_inj hr1 hr2 hne12)).conseq
    (fun s ⟨hl, hpc⟩ => ⟨hpc, fetch_inst_of_emitArm64Word hl hpre hsz, fun hc => absurd hc hn⟩)
    (fun s s' _ ⟨hl, _⟩ hf ⟨hpc', h1, h2⟩ => by
      have hsp := read_mem_bytes_16_split (r (.GPR rn) s + BitVec.ofNat 64 d) s
      have ha8 : r (.GPR rn) s + BitVec.ofNat 64 d + 8#64 =
          r (.GPR rn) s + BitVec.ofNat 64 (d + 8) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
      exact ⟨loadedArm64_of_program_eq hl hf.prog, by rw [hpc', wordAddr_succ],
             by rw [h1, himm, hsp.1], by rw [h2, himm, hsp.2, ha8]⟩)

/-- **Macro 18 (`winLoadPair64`):** 1-instruction 128-bit `LDP Xt1, Xt2, [xWin, #d]` directly on
    `emitMacroToBuf .winLoadPair64` (`d % 8 = 0 ∧ d ≤ 504 ∧ r1 ≠ r2`) via `signExtend_imm7_lsl3_eq_ofInt`! -/
theorem emitMacroToBuf_winLoadPair64_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 pt : UInt32) (pn : Bool)
    (hr1 : r1.toNat < 11) (hr2 : r2.toNat < 11) (hne12 : r1 ≠ r2)
    (hal : (arg0 &&& 0xFFFF).toNat % 8 = 0) (hle : (arg0 &&& 0xFFFF).toNat ≤ 504)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMacroToBuf b .winLoadPair64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes finalBuf) :
    let d := (arg0 &&& 0xFFFF).toNat
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit (gprOf r1).toNat ||| regBit (gprOf r2).toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' =>
        let p := r (.GPR (winRegOf r0)) s
        CodeBuf.LoadedArm64 s' base finalBuf ∧ r .PC s' = wordAddr base (wOff + 1) ∧
        r (.GPR (gprOf r1)) s' = read_mem_bytes 8 (p + BitVec.ofNat 64 d) s ∧
        r (.GPR (gprOf r2)) s' = read_mem_bytes 8 (p + BitVec.ofNat 64 (d + 8)) s) := by
  let d := (arg0 &&& 0xFFFF).toNat
  have hcond : ((arg0 &&& 0xFFFF).toNat % 8 == 0 && decide ((arg0 &&& 0xFFFF).toNat ≤ 504) && (r1 != r2)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]; exact ⟨⟨hal, hle⟩, hne12⟩
  unfold emitMacroToBuf at hpre
  dsimp only at hpre
  simp only [hcond, ↓reduceIte] at hpre
  exact pair64Load_spec zones base finalBuf b wOff (winRegOf r0) r1 r2 d (winRegOf_ne_31 r0)
    hr1 hr2 hne12 hal hle hsz hpre

/-- One signed-offset pair on either a frame or a guarded window. -/
theorem pair64Store_spec (zones : ZoneMap) (zMod : UInt8)
    (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (rn : BitVec 5) (r1 r2 : Reg) (d : Nat)
    (hn : rn ≠ 31#5)
    (hr1 : r1.toNat < 11) (hr2 : r2.toNat < 11)
    (hal : d % 8 = 0) (hle : d ≤ 504)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (b.emitArm64Word (Pair64.word ⟨false, rn, r1, r2, d⟩)).bytes finalBuf) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 zMod
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff ∧
        ∀ a : BitVec 64, (zMod &&& zones a == 0) = true →
          (write_mem_bytes 16 (r (.GPR rn) s + BitVec.ofNat 64 d)
            ((r (.GPR (gprOf r2)) s ++ r (.GPR (gprOf r1)) s).cast (by decide)) s).mem a = s.mem a)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧ r .PC s' = wordAddr base (wOff + 1) ∧
        s' = w .PC (wordAddr base (wOff + 1))
          (write_mem_bytes 16 (r (.GPR rn) s + BitVec.ofNat 64 d)
            ((r (.GPR (gprOf r2)) s ++ r (.GPR (gprOf r1)) s).cast (by decide)) s)) := by
  have himm : ((BitVec.signExtend 64 (BitVec.ofInt 7 (Int.ofNat (d / 8)))) <<< 3) = BitVec.ofNat 64 d :=
    signExtend_imm7_lsl3_ofNat d hal hle
  exact (stepSpec_stp64Signed zones zMod (wordAddr base wOff) (gprOf r1) (gprOf r2) rn
      (BitVec.ofInt 7 (Int.ofNat (d / 8))) (sbpfGpr_ne_31 hr1) (sbpfGpr_ne_31 hr2)).conseq
    (fun s ⟨hl, hpc, hz⟩ => ⟨hpc, fetch_inst_of_emitArm64Word hl hpre hsz,
      fun hc => absurd hc hn, by rwa [himm]⟩)
    (fun s s' _ ⟨hl, _, _⟩ hf ⟨hpc', hst⟩ =>
      ⟨loadedArm64_of_program_eq hl hf.prog, by rw [hpc', wordAddr_succ], by rw [hst, himm, wordAddr_succ]⟩)

/-- **Macro 19 (`winStorePair64`):** 1-instruction 128-bit `STP Xt1, Xt2, [xWin, #d]` directly on
    `emitMacroToBuf .winStorePair64` (`d % 8 = 0 ∧ d ≤ 504`) via `signExtend_imm7_lsl3_eq_ofInt`! -/
theorem emitMacroToBuf_winStorePair64_spec (zones : ZoneMap) (zMod : UInt8)
    (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (cuTaken cuAlt r0 r1 r2 r3 : UInt8) (arg0 arg1 pt : UInt32) (pn : Bool)
    (hr1 : r1.toNat < 11) (hr2 : r2.toNat < 11)
    (hal : (arg0 &&& 0xFFFF).toNat % 8 = 0) (hle : (arg0 &&& 0xFFFF).toNat ≤ 504)
    (hsz : b.bytes.size = 4 * wOff)
    (hpre : CodeBuf.IsPrefix (emitMacroToBuf b .winStorePair64 cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes finalBuf) :
    let d := (arg0 &&& 0xFFFF).toNat
    Arm64StepSpec stepi_arm64_ext zones 1 0 zMod
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff ∧
        ∀ a : BitVec 64, (zMod &&& zones a == 0) = true →
          (write_mem_bytes 16 (r (.GPR (winRegOf r0)) s + BitVec.ofNat 64 d)
            ((r (.GPR (gprOf r2)) s ++ r (.GPR (gprOf r1)) s).cast (by decide)) s).mem a = s.mem a)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧ r .PC s' = wordAddr base (wOff + 1) ∧
        s' = w .PC (wordAddr base (wOff + 1))
          (write_mem_bytes 16 (r (.GPR (winRegOf r0)) s + BitVec.ofNat 64 d)
            ((r (.GPR (gprOf r2)) s ++ r (.GPR (gprOf r1)) s).cast (by decide)) s)) := by
  let d := (arg0 &&& 0xFFFF).toNat
  have hcond : ((arg0 &&& 0xFFFF).toNat % 8 == 0 && decide ((arg0 &&& 0xFFFF).toNat ≤ 504)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact ⟨hal, hle⟩
  unfold emitMacroToBuf at hpre
  dsimp only at hpre
  simp only [hcond, ↓reduceIte] at hpre
  exact pair64Store_spec zones zMod base finalBuf b wOff (winRegOf r0) r1 r2 d (winRegOf_ne_31 r0)
    hr1 hr2 hal hle hsz hpre

/-- Selection preserves the mapping between scalar registers and byte
    addresses, even for descending accesses. -/
theorem adjacent64_layout (load : Bool) (rn : BitVec 5) (r s : Reg) (a b : Int) (p : Pair64)
    (h : adjacent64 load rn r s a b = some p) :
    p.rn = rn ∧ p.load = load ∧ p.d % 8 = 0 ∧ p.d ≤ 504 ∧ (load → p.lo ≠ p.hi) ∧
    ((p.lo = r ∧ p.hi = s ∧ a = p.d ∧ b = a + 8) ∨
     (p.lo = s ∧ p.hi = r ∧ b = p.d ∧ a = b + 8)) := by
  unfold adjacent64 at h
  dsimp only at h
  split at h
  · contradiction
  rename_i ok
  have distinct : load → r ≠ s := by
    intro hl he
    simp [hl, he] at ok
  have lower : 0 ≤ min a b := by
    apply Classical.byContradiction
    intro hneg
    simp [show min a b < 0 by omega] at ok
  have upper : min a b ≤ 504 := by
    apply Classical.byContradiction
    intro hneg
    simp [show 504 < min a b by omega] at ok
  have align : min a b % 8 = 0 := by
    apply Classical.byContradiction
    intro hneg
    simp [hneg] at ok
  split at h
  · rename_i ha
    simp at ha h
    subst p
    exact ⟨rfl, rfl, by dsimp; omega, by dsimp; omega, distinct,
      Or.inl ⟨rfl, rfl, by dsimp; omega, ha.symm⟩⟩
  split at h
  · rename_i hb
    simp at hb h
    subst p
    exact ⟨rfl, rfl, by dsimp; omega, by dsimp; omega, fun hl => Ne.symm (distinct hl),
      Or.inr ⟨rfl, rfl, by dsimp; omega, hb.symm⟩⟩
  contradiction

#trjitt_verify_axioms adjacent64_layout
#trjitt_verify_axioms pair64Load_spec
#trjitt_verify_axioms pair64Store_spec

-- AxiomGate verification across ALL 19 `MacroKind`s!
#trjitt_verify_axioms emitMacroToBuf_rot64Imm_spec
#trjitt_verify_axioms emitMacroToBuf_rot32Imm_spec
#trjitt_verify_axioms emitMacroToBuf_csel64_spec
#trjitt_verify_axioms emitMacroToBuf_boolCset64_spec
#trjitt_verify_axioms emitMacroToBuf_satSub64_spec
#trjitt_verify_axioms emitMacroToBuf_uMin64_spec
#trjitt_verify_axioms emitMacroToBuf_uMax64_spec
#trjitt_verify_axioms emitMacroToBuf_zextShift64_spec
#trjitt_verify_axioms emitMacroToBuf_sextShift64_spec
#trjitt_verify_axioms emitMacroToBuf_ubfx64_spec
#trjitt_verify_axioms emitMacroToBuf_shiftAdd64_spec
#trjitt_verify_axioms emitMacroToBuf_leaImm64_spec
#trjitt_verify_axioms emitMacroToBuf_u128Add_spec
#trjitt_verify_axioms emitMacroToBuf_u128Sub_spec
#trjitt_verify_axioms emitMacroToBuf_constUdiv64_spec
#trjitt_verify_axioms emitMacroToBuf_constUdiv32_spec
#trjitt_verify_axioms emitKeyHead_spec
#trjitt_verify_axioms emitMacroToBuf_pubkeyEqBranch_body_spec
#trjitt_verify_axioms emitMacroToBuf_winLoadPair64_spec
#trjitt_verify_axioms emitMacroToBuf_winStorePair64_spec

end Trjitt.Backend.Arm64MacroProofs
