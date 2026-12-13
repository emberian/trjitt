import Trjitt.Backend.X64MacroProofs

/-!
# Single-Source Conditional-CU & 128-Bit Zen 5 `MacroKind` Proofs (`Trjitt.Backend.X64CondMacroProofs`)

Pure-kernel (`0 sorry`, `0 bv_decide`, `0 native_decide`, `0` mirror emitters, strictly standard
Lean axioms `[propext, Classical.choice, Quot.sound]` gated by `#trjitt_verify_axioms`)
`ZellicX86` `X64StepSpec` proofs directly on `X64EmitOps.emitX64MacroStraightLine` for all 7
conditional-CU and 128-bit `MacroKind`s (10–16 of 19):
- `.csel64` (10/19)
- `.boolCset64` (11/19)
- `.satSub64` (12/19)
- `.uMin64` (13/19)
- `.uMax64` (14/19)
- `.u128Add` (15/19)
- `.u128Sub` (16/19)

Every proof simultaneously certifies exact guest register updates (`X64SimRel`) AND exact
branchless `LEA + CMOVcc` `x64Cu` (`r15`) CU refunds via `x64Spec_emitX64MacroCuRefund`.
-/

namespace Trjitt.Backend.X64Proofs

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit

section CondMacroHelpers

/-- Shared pure footprint for conditional-CU macros touching `dst`, `rax`, `x64Cu`, and `RFLAGS`. -/
@[inline] def condMacroMask (dst : Fin 10) : UInt32 :=
  regBit (hostReg dst).val ||| regBit rax.val ||| regBit x64Cu.val ||| flagsBit

/-- Shared pure footprint for 128-bit macros touching `loDst`, `hiDst`, `rax`, `rcx`, `x64Cu`, and `RFLAGS`. -/
@[inline] def u128MacroMask (loDst hiDst : Fin 10) : UInt32 :=
  regBit (hostReg loDst).val ||| regBit (hostReg hiDst).val ||| regBit rax.val |||
  regBit rcx.val ||| regBit x64Cu.val ||| flagsBit

private theorem condMacroMask_disj_other (dst i : Fin 10) (hne : i ≠ dst) :
    ((condMacroMask dst &&& regBit (hostReg i).val) == 0) = true := by
  unfold condMacroMask
  have h := hostReg_mask_disj_other dst (regBit rax.val ||| regBit x64Cu.val ||| flagsBit) (by decide) i hne
  simpa [UInt32.or_assoc] using h

private theorem condMacroMask_sub_dstf (dst : Fin 10) :
    (((regBit (hostReg dst).val ||| flagsBit) &&& condMacroMask dst) ==
     (regBit (hostReg dst).val ||| flagsBit)) = true := by
  revert dst; decide

private theorem condMacroMask_sub_0f (dst : Fin 10) :
    (((regBit rax.val ||| flagsBit) &&& condMacroMask dst) ==
     (regBit rax.val ||| flagsBit)) = true := by
  revert dst; decide

private theorem condMacroMask_sub_f (dst : Fin 10) :
    ((flagsBit &&& condMacroMask dst) == flagsBit) = true := by
  revert dst; decide

private theorem condMacroMask_sub_cu (dst : Fin 10) :
    (((regBit rax.val ||| regBit x64Cu.val ||| flagsBit) &&& condMacroMask dst) ==
     (regBit rax.val ||| regBit x64Cu.val ||| flagsBit)) = true := by
  revert dst; decide

private theorem condMacroMask_disj_cu_of_dstf (dst : Fin 10) :
    (((regBit (hostReg dst).val ||| flagsBit) &&& regBit x64Cu.val) == 0) = true := by
  revert dst; decide

private theorem condMacroMask_disj_cu_of_0f :
    (((regBit rax.val ||| flagsBit) &&& regBit x64Cu.val) == 0) = true := by decide

private theorem condMacroMask_disj_cu_of_f :
    ((flagsBit &&& regBit x64Cu.val) == 0) = true := by decide

private theorem mask_cu_disj_guest (tmp : X64Reg) (htmp : tmp = rax ∨ tmp = rcx) (i : Fin 10) :
    (((regBit tmp.val ||| regBit x64Cu.val ||| flagsBit) &&& regBit (hostReg i).val) == 0) = true := by
  rcases htmp with rfl | rfl <;> revert i <;> decide

private theorem u128Mask_disj_other (lo hi i : Fin 10) (h1 : i ≠ lo) (h2 : i ≠ hi) :
    ((u128MacroMask lo hi &&& regBit (hostReg i).val) == 0) = true := by
  revert lo hi i h1 h2; decide

private theorem u128Mask_sub_lo (lo hi : Fin 10) :
    (((regBit (hostReg lo).val ||| flagsBit) &&& u128MacroMask lo hi) ==
     (regBit (hostReg lo).val ||| flagsBit)) = true := by
  revert lo hi; decide

private theorem u128Mask_sub_hi (lo hi : Fin 10) :
    (((regBit (hostReg hi).val ||| flagsBit) &&& u128MacroMask lo hi) ==
     (regBit (hostReg hi).val ||| flagsBit)) = true := by
  revert lo hi; decide

private theorem u128Mask_sub_0f (lo hi : Fin 10) :
    (((regBit rax.val ||| flagsBit) &&& u128MacroMask lo hi) ==
     (regBit rax.val ||| flagsBit)) = true := by
  revert lo hi; decide

private theorem u128Mask_sub_cu0 (lo hi : Fin 10) :
    (((regBit rax.val ||| regBit x64Cu.val ||| flagsBit) &&& u128MacroMask lo hi) ==
     (regBit rax.val ||| regBit x64Cu.val ||| flagsBit)) = true := by
  revert lo hi; decide

private theorem u128Mask_sub_cu1 (lo hi : Fin 10) :
    (((regBit rcx.val ||| regBit x64Cu.val ||| flagsBit) &&& u128MacroMask lo hi) ==
     (regBit rcx.val ||| regBit x64Cu.val ||| flagsBit)) = true := by
  revert lo hi; decide

private theorem u128Mask_disj_rax_of_hi (hi : Fin 10) :
    (((regBit (hostReg hi).val ||| flagsBit) &&& regBit rax.val) == 0) = true := by
  revert hi; decide

private theorem u128Mask_disj_cu_of_hi (hi : Fin 10) :
    (((regBit (hostReg hi).val ||| flagsBit) &&& regBit x64Cu.val) == 0) = true := by
  revert hi; decide

private theorem x64SimRel_of_cuRefund {feat : Features} {zones : ZoneMap} {tmp : X64Reg}
    {vm : VmState} {s1 s2 : State}
    (htmp : tmp = rax ∨ tmp = rcx)
    (hrel1 : X64SimRel vm s1)
    (hf : X64Frame feat zones (regBit tmp.val ||| regBit x64Cu.val ||| flagsBit) 0 s1 s2) :
    X64SimRel vm s2 :=
  ⟨hf.tf, hrel1.2.1, fun i => by rw [hf.gpr (hostReg i) (mask_cu_disj_guest tmp htmp i), hrel1.2.2 i]⟩

/-- Append `emitX64MacroCuRefund` to any pure conditional-value `X64StepSpec` whose post-state has
    exact `X64SimRel vm'`, unchanged `x64Cu`, and `RFLAGS.cond ccTaken.code = taken`. -/
private theorem seq_condMacro_cuRefund {prof : Profile} {zones : ZoneMap}
    {b bBody : CodeBuf} {buf : ByteArray} {base : Addr} {off : Nat}
    {kBody : Nat} {dst : Fin 10} {vm vm' : VmState}
    {ccTaken : X64Cond} {cuT cuA : UInt8} {taken : Bool}
    (hpBody : CodeBuf.IsPrefix b.bytes bBody.bytes)
    (hem : EmittedAt b (emitX64MacroCuRefund bBody rax ccTaken cuT cuA) buf off)
    (hBody : X64StepSpec prof zones kBody (condMacroMask dst) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun s s1 =>
        s1.cpu.rip = base.add (off + (bBody.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s1 base buf ∧
        X64SimRel vm' s1 ∧
        s1.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu ∧
        s1.cpu.rflags.cond ccTaken.code = taken)) :
    X64StepSpec prof zones (kBody + macroCuRefundSteps cuT cuA) (condMacroMask dst) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun s s' =>
        s'.cpu.rip = base.add (off + ((emitX64MacroCuRefund bBody rax ccTaken cuT cuA).bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel vm' s' ∧
        s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + BitVec.ofNat 64 (macroCuRefundVal cuT cuA taken)) := by
  have hpRef := isPrefix_emitX64MacroCuRefund bBody rax ccTaken cuT cuA
  obtain ⟨_, hemRef⟩ := emittedAt_split hpBody.1 hpRef hem
  have hRef := x64Spec_emitX64MacroCuRefund prof zones bBody buf base
    (off + (bBody.bytes.size - b.bytes.size)) rax (by decide) ccTaken cuT cuA hemRef
  have hszTot : (emitX64MacroCuRefund bBody rax ccTaken cuT cuA).bytes.size - b.bytes.size =
      (bBody.bytes.size - b.bytes.size) +
      ((emitX64MacroCuRefund bBody rax ccTaken cuT cuA).bytes.size - bBody.bytes.size) := by
    have h1 : b.bytes.size ≤ bBody.bytes.size := hpBody.1
    have h2 : bBody.bytes.size ≤ (emitX64MacroCuRefund bBody rax ccTaken cuT cuA).bytes.size := hpRef.1
    omega
  refine ⟨fun s htf hpre =>
    ExecSteps.trans (n1 := kBody) (n2 := macroCuRefundSteps cuT cuA) (hBody.sound s htf hpre)
      fun s1 ⟨hf1, hrip1, hload1, hrel1, hcu1, hfl1⟩ =>
        (hRef.sound s1 hf1.tf ⟨hrip1, hload1⟩).mono fun s2 ⟨hf2, hrip2, hload2, _, _, hcu2⟩ => ?_⟩
  have hfAll := (hf1.trans (hf2.weaken (z₂ := 0) (condMacroMask_sub_cu dst) (by decide))).weaken
    (z₂ := 0) (u32_self_subset _) (by decide)
  refine ⟨hfAll, ?_, hload2, x64SimRel_of_cuRefund (Or.inl rfl) hrel1 hf2, ?_⟩
  · rw [hrip2, hszTot, Nat.add_assoc]
  · rw [hcu2, hcu1, hfl1]

/-- Single-step `CMOVcc` helper wrapped directly into `X64StepSpec` preserving `RFLAGS` and `x64Cu`. -/
private theorem x64Spec_cmovcc_step {prof : Profile} {zones : ZoneMap}
    {b : CodeBuf} {buf : ByteArray} {base : Addr} {off : Nat}
    {cc : X64Cond} {dst src : X64Reg}
    (hem : EmittedAt b (emitCmovcc64rr b cc dst src) buf off) :
    X64StepSpec prof zones 1 (regBit dst.val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf)
      (fun s s' =>
        s'.cpu.rip = base.add (off + ((emitCmovcc64rr b cc dst src).bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        s'.cpu.gpr.get dst = (if s.cpu.rflags.cond cc.code then s.cpu.gpr.get src else s.cpu.gpr.get dst) ∧
        ∀ c : X64Cond, s'.cpu.rflags.cond c.code = s.cpu.rflags.cond c.code) := by
  obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitCmovcc64rr_bytes b cc dst src)
  have hself : (((regBit dst.val ||| flagsBit) &&& regBit dst.val) == 0) = false :=
    (show ∀ d : X64Reg, (((regBit d.val ||| flagsBit) &&& regBit d.val) == 0) = false by decide) dst
  have hflm : (((regBit dst.val ||| flagsBit) &&& flagsBit) == 0) = false :=
    (show ∀ d : X64Reg, (((regBit d.val ||| flagsBit) &&& flagsBit) == 0) = false by decide) dst
  refine ⟨fun s htf ⟨hrip, hload⟩ =>
    (step_cmovcc64rr_flags prof s cc dst src htf (by rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl)).mono
      fun s' ⟨hst, hfl⟩ => ?_⟩
  have hfr : X64Frame prof.feat zones (regBit dst.val ||| flagsBit) 0 s s' :=
    x64Frame_of_stateAt_mask hst
      (fun r hr => by
        have hne : dst ≠ r := fun h => by subst h; rw [hself] at hr; cases hr
        by_cases hc : s.cpu.rflags.cond cc.code = true
        · simp only [hc, ↓reduceIte, gprs_get_set_ne _ hne]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte])
      hflm
  refine ⟨hfr, ?_, x64Frame_preserve_loadedX64_pure hfr hload, ?_, fun c => by rw [hfl, rflags_cond_rf_false]⟩
  · have h4 : (cmovcc64rr cc dst src).length = 4 := rfl
    rw [hst.rip_eq, hrip, addr_add_add, hsz, h4]
  · rw [hst.gprs_eq]
    by_cases hc : s.cpu.rflags.cond cc.code = true
    · simp only [hc, ↓reduceIte, gprs_get_set_self]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]

private theorem borrowSub_eq_decide_lt (a b : UInt64) :
    borrowSub a.toBitVec b.toBitVec false = decide (a < b) := by
  simp only [borrowSub, Bool.toNat_false, Nat.add_zero]
  change decide (a.toNat < b.toNat) = decide (a < b)
  by_cases h : a < b
  · rw [decide_eq_true h, decide_eq_true (UInt64.lt_iff_toNat_lt.mp h)]
  · have hnot : ¬ (a.toNat < b.toNat) := fun hn => h (UInt64.lt_iff_toNat_lt.mpr hn)
    rw [decide_eq_false h, decide_eq_false hnot]

private theorem carryAdd_eq_decide_not_ge (a b : UInt64) :
    decide (2 ^ 64 ≤ a.toBitVec.toNat + b.toBitVec.toNat) = !(decide ((a + b) ≥ b)) := by
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  have hadd : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := UInt64.toNat_add a b
  by_cases hov : 2 ^ 64 ≤ a.toNat + b.toNat
  · have hlt : (a + b).toNat < b.toNat := by
      rw [hadd]
      have : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by omega
      omega
    have hnot : ¬ (a + b ≥ b) := fun hge => by have := UInt64.le_iff_toNat_le.mp hge; omega
    change decide (2 ^ 64 ≤ a.toNat + b.toNat) = !decide (a + b ≥ b)
    rw [decide_eq_true hov, decide_eq_false hnot]; rfl
  · have hge : b.toNat ≤ (a + b).toNat := by rw [hadd, Nat.mod_eq_of_lt (by omega)]; omega
    have hge' : a + b ≥ b := UInt64.le_iff_toNat_le.mpr hge
    change decide (2 ^ 64 ≤ a.toNat + b.toNat) = !decide (a + b ≥ b)
    rw [decide_eq_false hov, decide_eq_true hge']; rfl

end CondMacroHelpers

/-! ## 1. `.csel64` (Macro 10/19) & `.boolCset64` (Macro 11/19) -/

section CselAndBoolCset

/-- **Macro 10/19 (`.csel64`) Soundness:** Directly certifies `emitX64MacroStraightLine ... .csel64`
    across BOTH immediate and register compares and ALL 3 aliasing patterns (`dst == rTrue`,
    `dst == rFalse`, disjoint), proving BOTH exact selected value AND exact branchless `x64Cu` refund! -/
theorem x64Spec_macro_csel64 (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (cuT cuA : UInt8) (dst rLhs rTrue rFalse : Fin 10) (arg0 arg1 : UInt32)
    (hrhs : ((arg0 >>> 8) &&& 1) = 1 ∨ (arg0 >>> 16).toUInt8.toNat < 10)
    (hem : EmittedAt b (emitX64MacroStraightLine b .csel64 cuT cuA dst.val.toUInt8 rLhs.val.toUInt8 rTrue.val.toUInt8 rFalse.val.toUInt8 arg0 arg1).1 buf off) :
    let cond := jmpCondOfU8 arg0.toUInt8
    let isImm := ((arg0 >>> 8) &&& 1) == 1
    let rhsVal := if isImm then sext32To64 (Int32.ofUInt32 arg1) else vm.getReg (arg0 >>> 16).toUInt8
    let taken := evalJcc64 cond (vm.getReg rLhs.val.toUInt8) rhsVal
    let selVal := if taken then vm.getReg rTrue.val.toUInt8 else vm.getReg rFalse.val.toUInt8
    ∃ k, X64StepSpec prof zones k (condMacroMask dst) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun s s' =>
        s'.cpu.rip = base.add (off + ((emitX64MacroStraightLine b .csel64 cuT cuA dst.val.toUInt8 rLhs.val.toUInt8 rTrue.val.toUInt8 rFalse.val.toUInt8 arg0 arg1).1.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8 selVal) s' ∧
        s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + BitVec.ofNat 64 (macroCuRefundVal cuT cuA taken)) := by
  dsimp only [emitX64MacroStraightLine] at hem ⊢
  simp only [fin10_not_ge10 dst, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  let cond := jmpCondOfU8 arg0.toUInt8
  let isImm := ((arg0 >>> 8) &&& 1) == 1
  let cmpRhsReg := (arg0 >>> 16).toUInt8
  let cmpImm := Int32.ofUInt32 arg1
  let cc := jmpCondToX64 cond
  let rhsVal := if isImm then sext32To64 cmpImm else vm.getReg cmpRhsReg
  let taken := evalJcc64 cond (vm.getReg rLhs.val.toUInt8) rhsVal
  let selVal := if taken then vm.getReg rTrue.val.toUInt8 else vm.getReg rFalse.val.toUInt8
  let b1 := if isImm then emitX64Cmp64Imm b cond rLhs.val.toUInt8 cmpImm
            else emitX64Cmp64Reg b cond rLhs.val.toUInt8 cmpRhsReg
  have hp01 : CodeBuf.IsPrefix b.bytes b1.bytes := by
    by_cases hi : isImm = true
    · simp only [b1, hi, ↓reduceIte]; exact isPrefix_emitX64Cmp64Imm_fin10 b cond rLhs cmpImm
    · have hrLt : cmpRhsReg.toNat < 10 := by
        rcases hrhs with h1 | hlt
        · exact absurd (by simp [isImm, h1]) hi
        · exact hlt
      let rRhs : Fin 10 := ⟨cmpRhsReg.toNat, hrLt⟩
      have hcast : rRhs.val.toUInt8 = cmpRhsReg := by
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change rRhs.val.toUInt8.toNat = cmpRhsReg.toNat; exact fin10_toUInt8_toNat rRhs
      simp only [b1, hi, Bool.false_eq_true, ↓reduceIte, ← hcast]
      exact isPrefix_emitX64Cmp64Reg_fin10 b cond rLhs rRhs
  let bBody :=
    if (dst.val.toUInt8 == rTrue.val.toUInt8) = true then
      let (b', hF) := resolveGuestSrc b1 rFalse.val.toUInt8 rax
      emitCmovcc64rr b' (invertCond cc) (hostReg dst) hF
    else if (dst.val.toUInt8 == rFalse.val.toUInt8) = true then
      let (b', hT) := resolveGuestSrc b1 rTrue.val.toUInt8 rax
      emitCmovcc64rr b' cc (hostReg dst) hT
    else
      let b' := emitLoadGuestReg b1 (hostReg dst) rFalse.val.toUInt8
      let (b'', hT) := resolveGuestSrc b' rTrue.val.toUInt8 rax
      emitCmovcc64rr b'' cc (hostReg dst) hT
  have hp1Body : CodeBuf.IsPrefix b1.bytes bBody.bytes := by
    dsimp only [bBody, resolveGuestSrc]
    simp only [fin10_lt10 rFalse, fin10_lt10 rTrue, ↓reduceIte, hostRegOf_fin10]
    by_cases h1 : (dst.val.toUInt8 == rTrue.val.toUInt8) = true
    · simp only [h1, ↓reduceIte]; exact isPrefix_emitCmovcc64rr _ _ _ _
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (dst.val.toUInt8 == rFalse.val.toUInt8) = true
      · simp only [h2, ↓reduceIte]; exact isPrefix_emitCmovcc64rr _ _ _ _
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact (isPrefix_emitLoadGuestReg_fin10 _ _ _).trans (isPrefix_emitCmovcc64rr _ _ _ _)
  have hp0Body : CodeBuf.IsPrefix b.bytes bBody.bytes := hp01.trans hp1Body
  have hpRef := isPrefix_emitX64MacroCuRefund bBody rax cc cuT cuA
  obtain ⟨hem1, hemRest⟩ := emittedAt_split hp01.1 (hp1Body.trans hpRef) hem
  obtain ⟨hemBody, _⟩ := emittedAt_split hp1Body.1 hpRef hemRest
  have hCmp : X64StepSpec prof zones 1 flagsBit 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s1 => s1.cpu.rip = base.add (off + (b1.bytes.size - b.bytes.size)) ∧
                   CodeBuf.LoadedX64 prof.feat s1 base buf ∧ X64SimRel vm s1 ∧
                   s1.cpu.rflags.cond cc.code = taken) := by
    by_cases hi : isImm = true
    · have hb1eq : b1 = emitX64Cmp64Imm b cond rLhs.val.toUInt8 cmpImm := by simp only [b1, hi, ↓reduceIte]
      have hrhsEq : rhsVal = sext32To64 cmpImm := by simp only [rhsVal, hi, ↓reduceIte]
      rw [hb1eq] at hem1 ⊢
      simpa [taken, hrhsEq, cc] using x64Spec_emitX64Cmp64Imm_fin10 prof zones b buf base off vm cond rLhs cmpImm hem1
    · have hrLt : cmpRhsReg.toNat < 10 := by
        rcases hrhs with h1 | hlt
        · exact absurd (by simp [isImm, h1]) hi
        · exact hlt
      let rRhs : Fin 10 := ⟨cmpRhsReg.toNat, hrLt⟩
      have hcast : rRhs.val.toUInt8 = cmpRhsReg := by
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change rRhs.val.toUInt8.toNat = cmpRhsReg.toNat; exact fin10_toUInt8_toNat rRhs
      have hb1eq : b1 = emitX64Cmp64Reg b cond rLhs.val.toUInt8 rRhs.val.toUInt8 := by
        simp only [b1, hi, Bool.false_eq_true, ↓reduceIte, hcast]
      have hrhsEq : rhsVal = vm.getReg rRhs.val.toUInt8 := by
        simp only [rhsVal, hi, Bool.false_eq_true, ↓reduceIte, hcast]
      rw [hb1eq] at hem1 ⊢
      simpa [taken, hrhsEq, cc] using x64Spec_emitX64Cmp64Reg_fin10 prof zones b buf base off vm cond rLhs rRhs hem1
  have hszBody : bBody.bytes.size - b.bytes.size = (b1.bytes.size - b.bytes.size) + (bBody.bytes.size - b1.bytes.size) := by
    have h1 : b.bytes.size ≤ b1.bytes.size := hp01.1
    have h2 : b1.bytes.size ≤ bBody.bytes.size := hp1Body.1
    omega
  have hBodySpec : ∃ kB, X64StepSpec prof zones kB (condMacroMask dst) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun s s' =>
        s'.cpu.rip = base.add (off + (bBody.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8 selVal) s' ∧
        s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu ∧
        s'.cpu.rflags.cond cc.code = taken) := by
    by_cases heqT : (dst.val.toUInt8 == rTrue.val.toUInt8) = true
    · have hdt : dst = rTrue := by rw [fin10_u8_beq_iff] at heqT; exact beq_iff_eq.mp heqT
      have hbb : bBody = emitCmovcc64rr b1 (invertCond cc) (hostReg dst) (hostReg rFalse) := by
        simp only [bBody, heqT, ↓reduceIte, resolveGuestSrc, fin10_lt10 rFalse, hostRegOf_fin10]
      have hCmov := x64Spec_cmovcc_step (prof := prof) (zones := zones)
        (b := b1) (buf := buf) (base := base) (off := off + (b1.bytes.size - b.bytes.size))
        (cc := invertCond cc) (dst := hostReg dst) (src := hostReg rFalse) (by rw [← hbb]; exact hemBody)
      refine ⟨1 + 1, ⟨fun s htf hpre =>
        ExecSteps.trans (n1 := 1) (n2 := 1) (hCmp.sound s htf hpre) fun s1 ⟨hf1, hrip1, hload1, hrel1, hfl1⟩ =>
          (hCmov.sound s1 hf1.tf ⟨hrip1, hload1⟩).mono fun s2 ⟨hf2, hrip2, hload2, hd2, hfl2⟩ => ?_⟩⟩
      have hfAll := ((hf1.weaken (z₂ := 0) (condMacroMask_sub_f dst) (by decide)).trans
        (hf2.weaken (z₂ := 0) (condMacroMask_sub_dstf dst) (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide)
      refine ⟨hfAll, by rw [hrip2, ← hbb, hszBody, Nat.add_assoc], hload2,
        x64SimRel_update_of_frame hrel1 (hf2.weaken (z₂ := 0) (condMacroMask_sub_dstf dst) (by decide))
          (condMacroMask_disj_other dst) ?_,
        by rw [hf2.gpr x64Cu (condMacroMask_disj_cu_of_dstf dst), hf1.gpr x64Cu condMacroMask_disj_cu_of_f],
        by rw [hfl2 cc, hfl1]⟩
      rw [hd2, rflags_cond_invertCond, hfl1, hrel1.2.2 rFalse, hrel1.2.2 dst, hdt]
      dsimp only [selVal]; cases taken <;> rfl
    · by_cases heqF : (dst.val.toUInt8 == rFalse.val.toUInt8) = true
      · have hdf : dst = rFalse := by rw [fin10_u8_beq_iff] at heqF; exact beq_iff_eq.mp heqF
        have hbb : bBody = emitCmovcc64rr b1 cc (hostReg dst) (hostReg rTrue) := by
          simp only [bBody, heqT, heqF, Bool.false_eq_true, ↓reduceIte, resolveGuestSrc, fin10_lt10 rTrue, hostRegOf_fin10]
        have hCmov := x64Spec_cmovcc_step (prof := prof) (zones := zones)
          (b := b1) (buf := buf) (base := base) (off := off + (b1.bytes.size - b.bytes.size))
          (cc := cc) (dst := hostReg dst) (src := hostReg rTrue) (by rw [← hbb]; exact hemBody)
        refine ⟨1 + 1, ⟨fun s htf hpre =>
          ExecSteps.trans (n1 := 1) (n2 := 1) (hCmp.sound s htf hpre) fun s1 ⟨hf1, hrip1, hload1, hrel1, hfl1⟩ =>
            (hCmov.sound s1 hf1.tf ⟨hrip1, hload1⟩).mono fun s2 ⟨hf2, hrip2, hload2, hd2, hfl2⟩ => ?_⟩⟩
        have hfAll := ((hf1.weaken (z₂ := 0) (condMacroMask_sub_f dst) (by decide)).trans
          (hf2.weaken (z₂ := 0) (condMacroMask_sub_dstf dst) (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide)
        refine ⟨hfAll, by rw [hrip2, ← hbb, hszBody, Nat.add_assoc], hload2,
          x64SimRel_update_of_frame hrel1 (hf2.weaken (z₂ := 0) (condMacroMask_sub_dstf dst) (by decide))
            (condMacroMask_disj_other dst) ?_,
          by rw [hf2.gpr x64Cu (condMacroMask_disj_cu_of_dstf dst), hf1.gpr x64Cu condMacroMask_disj_cu_of_f],
          by rw [hfl2 cc, hfl1]⟩
        rw [hd2, hfl1, hrel1.2.2 rTrue, hrel1.2.2 dst, hdf]
        dsimp only [selVal]; cases taken <;> rfl
      · have hneT : rTrue ≠ dst := fun h => heqT (by subst h; simp)
        let b2 := emitLoadGuestReg b1 (hostReg dst) rFalse.val.toUInt8
        have hbb : bBody = emitCmovcc64rr b2 cc (hostReg dst) (hostReg rTrue) := by
          simp only [bBody, b2, heqT, heqF, Bool.false_eq_true, ↓reduceIte, resolveGuestSrc, fin10_lt10 rTrue, hostRegOf_fin10]
        have hp12 := isPrefix_emitLoadGuestReg_fin10 b1 (hostReg dst) rFalse
        have hp23 := isPrefix_emitCmovcc64rr b2 cc (hostReg dst) (hostReg rTrue)
        obtain ⟨hemLoad, hemCmov⟩ := emittedAt_split hp12.1 hp23 (by rw [← hbb]; exact hemBody)
        have hLoad := x64Spec_emitLoadGuestReg_fin10 prof zones b1 buf base (off + (b1.bytes.size - b.bytes.size)) (hostReg dst) rFalse hemLoad
        have hCmov := x64Spec_cmovcc_step (prof := prof) (zones := zones)
          (b := b2) (buf := buf) (base := base)
          (off := off + (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size))
          (cc := cc) (dst := hostReg dst) (src := hostReg rTrue) hemCmov
        have hsz123 : bBody.bytes.size - b1.bytes.size = (b2.bytes.size - b1.bytes.size) + (bBody.bytes.size - b2.bytes.size) := by
          have h1 : b1.bytes.size ≤ b2.bytes.size := hp12.1
          have h2 : b2.bytes.size ≤ bBody.bytes.size := by rw [hbb]; exact hp23.1
          omega
        refine ⟨1 + (loadGuestRegSteps (hostReg dst) rFalse + 1), ⟨fun s htf hpre =>
          ExecSteps.trans (n1 := 1) (n2 := loadGuestRegSteps (hostReg dst) rFalse + 1) (hCmp.sound s htf hpre)
            fun s1 ⟨hf1, hrip1, hload1, hrel1, hfl1⟩ =>
              ExecSteps.trans (n1 := loadGuestRegSteps (hostReg dst) rFalse) (n2 := 1) (hLoad.sound s1 hf1.tf ⟨hrip1, hload1⟩)
                fun s2 ⟨hf2, hrip2, hload2, hd2, _, hfl2⟩ =>
                  (hCmov.sound s2 hf2.tf ⟨hrip2, hload2⟩).mono fun s3 ⟨hf3, hrip3, hload3, hd3, hfl3⟩ => ?_⟩⟩
        have hf23 := (hf2.trans hf3).weaken (z₂ := 0) (u32_self_subset _) (by decide)
        have hfAll := ((hf1.weaken (z₂ := 0) (condMacroMask_sub_f dst) (by decide)).trans
          (hf23.weaken (z₂ := 0) (condMacroMask_sub_dstf dst) (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide)
        have ht2 : s2.cpu.gpr.get (hostReg rTrue) = (vm.getReg rTrue.val.toUInt8).toBitVec := by
          rw [hf2.gpr (hostReg rTrue) (hostReg_mask_disj_other dst flagsBit (by decide) rTrue hneT), hrel1.2.2 rTrue]
        refine ⟨hfAll, by rw [hrip3, ← hbb, hszBody, hsz123]; congr 1; omega, hload3,
          x64SimRel_update_of_frame hrel1 (hf23.weaken (z₂ := 0) (condMacroMask_sub_dstf dst) (by decide))
            (condMacroMask_disj_other dst) ?_,
          by rw [hf23.gpr x64Cu (condMacroMask_disj_cu_of_dstf dst), hf1.gpr x64Cu condMacroMask_disj_cu_of_f],
          by rw [hfl3 cc, hfl2 cc, hfl1]⟩
        rw [hd3, hfl2 cc, hfl1, ht2, hd2, hrel1.2.2 rFalse]
        dsimp only [selVal]; cases taken <;> rfl
  obtain ⟨kB, hB⟩ := hBodySpec
  exact ⟨kB + macroCuRefundSteps cuT cuA, seq_condMacro_cuRefund hp0Body hem hB⟩

/-- **Macro 11/19 (`.boolCset64`) Soundness:** Directly certifies `emitX64MacroStraightLine ... .boolCset64`
    across BOTH `imm`/`reg` compares and BOTH `invert = false`/`true` (`SETcc` + `MOVZX8_64` +
    branchless `LEA + CMOVcc` `x64Cu` refund)! -/
theorem x64Spec_macro_boolCset64 (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (cuT cuA : UInt8) (dst rLhs rRhs : Fin 10) (r3 : UInt8) (arg0 arg1 : UInt32)
    (hem : EmittedAt b (emitX64MacroStraightLine b .boolCset64 cuT cuA dst.val.toUInt8 rLhs.val.toUInt8 rRhs.val.toUInt8 r3 arg0 arg1).1 buf off) :
    let cond := jmpCondOfU8 arg0.toUInt8
    let isImm := ((arg0 >>> 8) &&& 1) == 1
    let invert := ((arg0 >>> 16) &&& 1) == 1
    let rhsVal := if isImm then sext32To64 (Int32.ofUInt32 arg1) else vm.getReg rRhs.val.toUInt8
    let taken := evalJcc64 cond (vm.getReg rLhs.val.toUInt8) rhsVal
    let boolVal : UInt64 := if taken != invert then 1 else 0
    X64StepSpec prof zones (3 + macroCuRefundSteps cuT cuA) (condMacroMask dst) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun s s' =>
        s'.cpu.rip = base.add (off + ((emitX64MacroStraightLine b .boolCset64 cuT cuA dst.val.toUInt8 rLhs.val.toUInt8 rRhs.val.toUInt8 r3 arg0 arg1).1.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8 boolVal) s' ∧
        s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + BitVec.ofNat 64 (macroCuRefundVal cuT cuA taken)) := by
  dsimp only [emitX64MacroStraightLine] at hem ⊢
  simp only [fin10_not_ge10 dst, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  let cond := jmpCondOfU8 arg0.toUInt8
  let isImm := ((arg0 >>> 8) &&& 1) == 1
  let invert := ((arg0 >>> 16) &&& 1) == 1
  let cmpImm := Int32.ofUInt32 arg1
  let cc := jmpCondToX64 cond
  let setCc := if invert then invertCond cc else cc
  let rhsVal := if isImm then sext32To64 cmpImm else vm.getReg rRhs.val.toUInt8
  let taken := evalJcc64 cond (vm.getReg rLhs.val.toUInt8) rhsVal
  let boolVal : UInt64 := if taken != invert then 1 else 0
  let b1 := if isImm then emitX64Cmp64Imm b cond rLhs.val.toUInt8 cmpImm
            else emitX64Cmp64Reg b cond rLhs.val.toUInt8 rRhs.val.toUInt8
  let b2 := emitSetcc8r b1 setCc (hostReg dst)
  let b3 := emitMovzx8_64 b2 (hostReg dst) (hostReg dst)
  have hp01 : CodeBuf.IsPrefix b.bytes b1.bytes := by
    by_cases hi : isImm = true
    · simp only [b1, hi, ↓reduceIte]; exact isPrefix_emitX64Cmp64Imm_fin10 b cond rLhs cmpImm
    · simp only [b1, hi, Bool.false_eq_true, ↓reduceIte]; exact isPrefix_emitX64Cmp64Reg_fin10 b cond rLhs rRhs
  have hp12 := isPrefix_emitSetcc8r b1 setCc (hostReg dst)
  have hp23 := isPrefix_emitMovzx8_64 b2 (hostReg dst) (hostReg dst)
  have hpRef := isPrefix_emitX64MacroCuRefund b3 rax cc cuT cuA
  obtain ⟨hem1, hemR1⟩ := emittedAt_split hp01.1 (hp12.trans (hp23.trans hpRef)) hem
  obtain ⟨hem2, hemR2⟩ := emittedAt_split hp12.1 (hp23.trans hpRef) hemR1
  obtain ⟨hem3, _⟩ := emittedAt_split hp23.1 hpRef hemR2
  have hCmp : X64StepSpec prof zones 1 flagsBit 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s1 => s1.cpu.rip = base.add (off + (b1.bytes.size - b.bytes.size)) ∧
                   CodeBuf.LoadedX64 prof.feat s1 base buf ∧ X64SimRel vm s1 ∧
                   s1.cpu.rflags.cond cc.code = taken) := by
    by_cases hi : isImm = true
    · have hb1eq : b1 = emitX64Cmp64Imm b cond rLhs.val.toUInt8 cmpImm := by simp only [b1, hi, ↓reduceIte]
      have hrhsEq : rhsVal = sext32To64 cmpImm := by simp only [rhsVal, hi, ↓reduceIte]
      rw [hb1eq] at hem1 ⊢
      simpa [taken, hrhsEq, cc] using x64Spec_emitX64Cmp64Imm_fin10 prof zones b buf base off vm cond rLhs cmpImm hem1
    · have hb1eq : b1 = emitX64Cmp64Reg b cond rLhs.val.toUInt8 rRhs.val.toUInt8 := by
        simp only [b1, hi, Bool.false_eq_true, ↓reduceIte]
      have hrhsEq : rhsVal = vm.getReg rRhs.val.toUInt8 := by simp only [rhsVal, hi, Bool.false_eq_true, ↓reduceIte]
      rw [hb1eq] at hem1 ⊢
      simpa [taken, hrhsEq, cc] using x64Spec_emitX64Cmp64Reg_fin10 prof zones b buf base off vm cond rLhs rRhs hem1
  have hsz123 : b3.bytes.size - b.bytes.size =
      (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size) + (b3.bytes.size - b2.bytes.size) := by
    have h1 : b.bytes.size ≤ b1.bytes.size := hp01.1
    have h2 : b1.bytes.size ≤ b2.bytes.size := hp12.1
    have h3 : b2.bytes.size ≤ b3.bytes.size := hp23.1
    omega
  have hBody : X64StepSpec prof zones 3 (condMacroMask dst) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun s s3 =>
        s3.cpu.rip = base.add (off + (b3.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s3 base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8 boolVal) s3 ∧
        s3.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu ∧
        s3.cpu.rflags.cond cc.code = taken) := by
    refine ⟨fun s htf hpre =>
      ExecSteps.trans (n1 := 1) (n2 := 2) (hCmp.sound s htf hpre) fun s1 ⟨hf1, hrip1, hload1, hrel1, hfl1⟩ => ?_⟩
    obtain ⟨hb2, hd2⟩ := hem2.to_bytesAt hload1 (emitSetcc8r_bytes b1 setCc (hostReg dst))
    refine ExecSteps.trans (n1 := 1) (n2 := 1)
      (step_setcc8r prof s1 setCc (hostReg dst) hf1.tf (by rw [hrip1]; exact hb2)) fun s2 ⟨hst2, hfl2⟩ => ?_
    have hload2 := loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq
    have hrip2 : s2.cpu.rip = base.add (off + (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size)) := by
      rw [hst2.rip_eq, hrip1, addr_add_add, hd2]
    obtain ⟨hb3, hd3⟩ := hem3.to_bytesAt hload2 (emitMovzx8_64_bytes b2 (hostReg dst) (hostReg dst))
    refine (step_movzx8_64 prof s2 (hostReg dst) (hostReg dst) hst2.tf_false (by rw [hrip2]; exact hb3)).mono
      fun s3 ⟨hst3, hfl3⟩ => ?_
    have hst23 := hst2.trans hst3
    have hself : (((regBit (hostReg dst).val ||| flagsBit) &&& regBit (hostReg dst).val) == 0) = false :=
      (show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& regBit (hostReg d).val) == 0) = false by decide) dst
    have hflm : (((regBit (hostReg dst).val ||| flagsBit) &&& flagsBit) == 0) = false :=
      (show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& flagsBit) == 0) = false by decide) dst
    have hf23 : X64Frame prof.feat zones (regBit (hostReg dst).val ||| flagsBit) 0 s1 s3 :=
      x64Frame_of_stateAt_mask hst23
        (fun r hr => by
          have hne : hostReg dst ≠ r := fun h => by subst h; rw [hself] at hr; cases hr
          rw [gprs_get_set_ne _ hne, hst2.gprs_eq, gprs_get_set_ne _ hne])
        hflm
    have hfAll := ((hf1.weaken (z₂ := 0) (condMacroMask_sub_f dst) (by decide)).trans
      (hf23.weaken (z₂ := 0) (condMacroMask_sub_dstf dst) (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide)
    have hhd3_len : (movzx8_64 (hostReg dst) (hostReg dst)).length = 4 := rfl
    refine ⟨hfAll, ?_, x64Frame_preserve_loadedX64_pure hfAll hpre.2.1,
      x64SimRel_update_of_frame hrel1 (hf23.weaken (z₂ := 0) (condMacroMask_sub_dstf dst) (by decide))
        (condMacroMask_disj_other dst) ?_,
      by rw [hf23.gpr x64Cu (condMacroMask_disj_cu_of_dstf dst), hf1.gpr x64Cu condMacroMask_disj_cu_of_f],
      by rw [hfl3, hfl2, rflags_cond_rf_false, rflags_cond_rf_false, hfl1]⟩
    · rw [hst3.rip_eq, hrip2, addr_add_add, hsz123, hd3, hhd3_len]; congr 1; omega
    · rw [hst3.gprs_eq, gprs_get_set_self, hst2.gprs_eq, gprs_get_set_self]
      have hcondSet : s1.cpu.rflags.cond setCc.code = (taken != invert) := by
        dsimp only [setCc]
        cases invert
        · simp only [Bool.false_eq_true, ↓reduceIte, hfl1]; cases taken <;> rfl
        · simp only [↓reduceIte, rflags_cond_invertCond, hfl1]; cases taken <;> rfl
      rw [hcondSet]
      have hmaskLo : ∀ (old : BitVec 64) (b : Bool),
          (((old &&& BitVec.ofNat 64 0xFFFFFFFFFFFFFF00) ||| (if b then 1#64 else 0#64)).setWidth 8).setWidth 64 =
            if b then 1#64 else 0#64 := by
        intro old b
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hm0 : ∀ k : Fin 8, (BitVec.ofNat 64 0xFFFFFFFFFFFFFF00).getLsbD k.val = false := by decide
        by_cases h8 : i < 8
        · simp only [BitVec.getLsbD_setWidth, hi, h8, decide_true, Bool.true_and,
                     BitVec.getLsbD_or, BitVec.getLsbD_and, hm0 ⟨i, h8⟩, Bool.and_false, Bool.false_or]
        · simp only [BitVec.getLsbD_setWidth, hi, h8, decide_true, decide_false, Bool.true_and, Bool.false_and]
          cases b
          · simp
          · have h1 : ∀ k : Fin 64, ¬ (k.val < 8) → (1#64).getLsbD k.val = false := by decide
            exact (h1 ⟨i, hi⟩ h8).symm
      rw [hmaskLo]; dsimp only [boolVal]; cases (taken != invert) <;> rfl
  exact seq_condMacro_cuRefund (hp01.trans (hp12.trans hp23)) hem hBody

end CselAndBoolCset

/-! ## 2. `.satSub64` (12/19), `.uMin64` (13/19), & `.uMax64` (14/19) -/

section SatSubMinMax

/-- **Macro 12/19 (`.satSub64`) Soundness:** Directly certifies `emitX64MacroStraightLine ... .satSub64`
    across ALL aliasing cases (`dst == rRhs ∧ rLhs == rRhs`, `dst == rRhs ∧ rLhs ≠ rRhs`, `dst ≠ rRhs`),
    proving exact `evalSatSub64 a b` AND exact branchless `x64Cu` refund! -/
theorem x64Spec_macro_satSub64 (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (cuT cuA : UInt8) (dst rLhs rRhs : Fin 10) (r3 : UInt8) (arg0 arg1 : UInt32)
    (hem : EmittedAt b (emitX64MacroStraightLine b .satSub64 cuT cuA dst.val.toUInt8 rLhs.val.toUInt8 rRhs.val.toUInt8 r3 arg0 arg1).1 buf off) :
    let a := vm.getReg rLhs.val.toUInt8
    let bv := vm.getReg rRhs.val.toUInt8
    let ge := decide (a ≥ bv)
    ∃ k, X64StepSpec prof zones k (condMacroMask dst) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun s s' =>
        s'.cpu.rip = base.add (off + ((emitX64MacroStraightLine b .satSub64 cuT cuA dst.val.toUInt8 rLhs.val.toUInt8 rRhs.val.toUInt8 r3 arg0 arg1).1.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8 (evalSatSub64 a bv)) s' ∧
        s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + BitVec.ofNat 64 (macroCuRefundVal cuT cuA ge)) := by
  dsimp only [emitX64MacroStraightLine] at hem ⊢
  simp only [fin10_not_ge10 dst, fin10_lt10 rRhs, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  let a := vm.getReg rLhs.val.toUInt8
  let bv := vm.getReg rRhs.val.toUInt8
  let ge := decide (a ≥ bv)
  have hge_eq_not_lt : ge = !(decide (a < bv)) := by
    by_cases h : a < bv
    · have hnot : ¬ (a ≥ bv) := fun hge => by
        have := UInt64.lt_iff_toNat_lt.mp h; have := UInt64.le_iff_toNat_le.mp hge; omega
      simp [ge, h, hnot]
    · have hge : a ≥ bv := UInt64.le_iff_toNat_le.mpr (by
        have : ¬ (a.toNat < bv.toNat) := fun hn => h (UInt64.lt_iff_toNat_lt.mpr hn); omega)
      simp [ge, h, hge]
  by_cases h02 : (dst.val.toUInt8 == rRhs.val.toUInt8) = true
  · have hEq02 : dst = rRhs := by rw [fin10_u8_beq_iff] at h02; exact beq_iff_eq.mp h02
    simp only [h02, ↓reduceIte] at hem ⊢
    by_cases h12 : (rLhs.val.toUInt8 == rRhs.val.toUInt8) = true
    · have hEq12 : rLhs = rRhs := by rw [fin10_u8_beq_iff] at h12; exact beq_iff_eq.mp h12
      simp only [h12, ↓reduceIte] at hem ⊢
      have hab : a = bv := by subst hEq12; rfl
      have hgeTrue : ge = true := by simp [ge, hab]
      have hsat0 : evalSatSub64 a bv = 0 := by simp [evalSatSub64, hab]
      let b1 := emitAlu32rr b .xor (hostReg dst) (hostReg dst)
      let ct := decodeMacroCuX64 cuT
      let ca := decodeMacroCuX64 cuA
      have hp01 := isPrefix_emitAlu32rr b .xor (hostReg dst) (hostReg dst)
      by_cases hlt : ct < ca
      · have hca_lt : ca < 256 := by
          unfold ca decodeMacroCuX64
          by_cases h0 : (cuA == 0) = true
          · simp only [h0, ↓reduceIte]; omega
          · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact cuA.toBitVec.isLt
        have hint : ((ca : Int) - (ct : Int)) = ((ca - ct : Nat) : Int) := by omega
        have hlt' : decodeMacroCuX64 cuT < decodeMacroCuX64 cuA := hlt
        simp only [hlt', ↓reduceIte] at hem ⊢
        let b2 := emitLea64Disp b1 x64Cu x64Cu (Int32.ofInt ((ca : Int) - (ct : Int)))
        have hp12 := isPrefix_emitLea64Disp b1 x64Cu x64Cu (Int32.ofInt ((ca : Int) - (ct : Int)))
        obtain ⟨hem1, hem2⟩ := emittedAt_split hp01.1 hp12 hem
        obtain ⟨hsl1, hsz1⟩ := hem1.to_sliceAt (emitAlu32rr_bytes b .xor (hostReg dst) (hostReg dst))
        obtain ⟨hsl2, hsz2⟩ := hem2.to_sliceAt (emitLea64Disp_bytes b1 x64Cu x64Cu (Int32.ofInt ((ca : Int) - (ct : Int))))
        have hs1 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
          (base := base) (buf := buf) (off := off) (bs := alu32rr .xor (hostReg dst) (hostReg dst))
          (valFn := fun _ => (0 : UInt64).toBitVec)
          (fun s htf hb => (step_alu32rr prof s .xor (by decide) (hostReg dst) (hostReg dst) htf hb).mono fun _ h => by
            simpa [evalX64Alu, BitVec.xor_self] using h) hsl1
        have hs2 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := x64Cu)
          (base := base) (buf := buf) (off := off + (b1.bytes.size - b.bytes.size))
          (bs := lea64Disp x64Cu x64Cu (Int32.ofInt ((ca : Int) - (ct : Int))))
          (valFn := fun s => s.cpu.gpr.get x64Cu + (Int32.ofInt ((ca : Int) - (ct : Int))).toBitVec.signExtend 64)
          (fun s htf hb => (step_lea64Disp prof s x64Cu x64Cu (Int32.ofInt ((ca : Int) - (ct : Int))) htf hb).mono fun _ h => h.1) hsl2
        have hsubCu : (((regBit x64Cu.val ||| flagsBit) &&& condMacroMask dst) == (regBit x64Cu.val ||| flagsBit)) = true :=
          (show ∀ d : Fin 10, (((regBit x64Cu.val ||| flagsBit) &&& condMacroMask d) == (regBit x64Cu.val ||| flagsBit)) = true by decide) dst
        have hszTot : b2.bytes.size - b.bytes.size = (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size) := by
          have h1 : b.bytes.size ≤ b1.bytes.size := hp01.1; have h2 : b1.bytes.size ≤ b2.bytes.size := hp12.1; omega
        refine ⟨2, ⟨fun s htf ⟨hrip, hload, hrel⟩ =>
          ExecSteps.trans (n1 := 1) (n2 := 1) (hs1.sound s htf ⟨hrip, hload⟩) fun s1 ⟨hf1, hrip1, hload1, hd1⟩ =>
            (hs2.sound s1 hf1.tf ⟨by rw [hrip1, hsz1], hload1⟩).mono fun s2 ⟨hf2, hrip2, hload2, hcu2⟩ => ?_⟩⟩
        have hfAll := ((hf1.weaken (z₂ := 0) (condMacroMask_sub_dstf dst) (by decide)).trans
          (hf2.weaken (z₂ := 0) hsubCu (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide)
        have hd2 : s2.cpu.gpr.get (hostReg dst) = (0 : UInt64).toBitVec := by
          rw [hf2.gpr (hostReg dst) ((show ∀ d : Fin 10, (((regBit x64Cu.val ||| flagsBit) &&& regBit (hostReg d).val) == 0) = true by decide) dst), hd1]
        have hsextDiff : (Int32.ofInt ((ca - ct : Nat) : Int)).toBitVec.signExtend 64 = BitVec.ofNat 64 (ca - ct) := by
          apply BitVec.eq_of_toNat_eq
          have htoNat : (Int32.ofInt ((ca - ct : Nat) : Int)).toBitVec.toNat = ca - ct := by
            change (BitVec.ofInt 32 ((ca - ct : Nat) : Int)).toNat = ca - ct
            rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]; exact Int.toNat_natCast _
          have hmsb : (Int32.ofInt ((ca - ct : Nat) : Int)).toBitVec.msb = false := by
            rw [BitVec.msb_eq_toInt, BitVec.toInt, htoNat]
            have hlt2 : 2 * (ca - ct) < 2 ^ 32 := by omega
            simp only [hlt2, ↓reduceIte]; exact decide_eq_false (by omega)
          rw [BitVec.toNat_signExtend, hmsb]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, BitVec.toNat_setWidth, htoNat,
                     BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show ca - ct < 2 ^ 64 by omega)]
        refine ⟨hfAll, by rw [hrip2, hszTot, ← hsz2, Nat.add_assoc], hload2,
          x64SimRel_update_of_frame hrel hfAll (condMacroMask_disj_other dst) (by rw [hd2, hsat0]), ?_⟩
        rw [hcu2, hf1.gpr x64Cu (condMacroMask_disj_cu_of_dstf dst), hint, hsextDiff]
        simp [macroCuRefundVal, hEq12, Nat.max_eq_right (show ct ≤ ca by omega), ct, ca]
      · have hlt' : ¬ (decodeMacroCuX64 cuT < decodeMacroCuX64 cuA) := hlt
        simp only [hlt', ↓reduceIte] at hem ⊢
        obtain ⟨hsl1, hsz1⟩ := hem.to_sliceAt (emitAlu32rr_bytes b .xor (hostReg dst) (hostReg dst))
        have hs1 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
          (base := base) (buf := buf) (off := off) (bs := alu32rr .xor (hostReg dst) (hostReg dst))
          (valFn := fun _ => (0 : UInt64).toBitVec)
          (fun s htf hb => (step_alu32rr prof s .xor (by decide) (hostReg dst) (hostReg dst) htf hb).mono fun _ h => by
            simpa [evalX64Alu, BitVec.xor_self] using h) hsl1
        refine ⟨1, ⟨fun s htf ⟨hrip, hload, hrel⟩ => (hs1.sound s htf ⟨hrip, hload⟩).mono fun s1 ⟨hf1, hrip1, hload1, hd1⟩ => ?_⟩⟩
        have hfw := hf1.weaken (z₂ := 0) (condMacroMask_sub_dstf dst) (by decide)
        refine ⟨hfw, by rw [hrip1, hsz1], hload1,
          x64SimRel_update_of_frame hrel hfw (condMacroMask_disj_other dst) (by rw [hd1, hsat0]), ?_⟩
        rw [hf1.gpr x64Cu (condMacroMask_disj_cu_of_dstf dst)]
        have hzero : macroCuRefundVal cuT cuA ge = 0 := by
          unfold macroCuRefundVal
          rw [hgeTrue]; dsimp only
          have hgeC : ca ≤ ct := by omega
          have hmax : max ct ca = ct := Nat.max_eq_left hgeC
          simpa [ct, ca] using show max ct ca - ct = 0 by rw [hmax, Nat.sub_self]
        rw [hzero]; exact (BitVec.add_zero _).symm
    · -- `dst == rRhs ∧ rLhs ≠ rRhs`
      simp only [h12, Bool.false_eq_true, ↓reduceIte] at hem ⊢
      let b1 := emitLoadGuestReg b rax rLhs.val.toUInt8
      let b2 := emitAlu64rr b1 .sub rax (hostReg rRhs)
      let b3 := emitMov32ri b2 (hostReg dst) 0
      let b4 := emitCmovcc64rr b3 .ae (hostReg dst) rax
      have hp01 := isPrefix_emitLoadGuestReg_fin10 b rax rLhs
      have hp12 := isPrefix_emitAlu64rr b1 .sub rax (hostReg rRhs)
      have hp23 := isPrefix_emitMov32ri b2 (hostReg dst) 0
      have hp34 := isPrefix_emitCmovcc64rr b3 .ae (hostReg dst) rax
      have hpRef := isPrefix_emitX64MacroCuRefund b4 rax .ae cuT cuA
      obtain ⟨hem1, hemR1⟩ := emittedAt_split hp01.1 (hp12.trans (hp23.trans (hp34.trans hpRef))) hem
      obtain ⟨hem2, hemR2⟩ := emittedAt_split hp12.1 (hp23.trans (hp34.trans hpRef)) hemR1
      obtain ⟨hem3, hemR3⟩ := emittedAt_split hp23.1 (hp34.trans hpRef) hemR2
      obtain ⟨hem4, _⟩ := emittedAt_split hp34.1 hpRef hemR3
      have hsz14 : b4.bytes.size - b.bytes.size =
          (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size) +
          (b3.bytes.size - b2.bytes.size) + (b4.bytes.size - b3.bytes.size) := by
        have h1 : b.bytes.size ≤ b1.bytes.size := hp01.1
        have h2 : b1.bytes.size ≤ b2.bytes.size := hp12.1
        have h3 : b2.bytes.size ≤ b3.bytes.size := hp23.1
        have h4 : b3.bytes.size ≤ b4.bytes.size := hp34.1
        omega
      have hLoad := x64Spec_emitLoadGuestReg_fin10 prof zones b buf base off rax rLhs hem1
      have hBody : X64StepSpec prof zones (loadGuestRegSteps rax rLhs + 3) (condMacroMask dst) 0
          (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
          (fun s s4 =>
            s4.cpu.rip = base.add (off + (b4.bytes.size - b.bytes.size)) ∧
            CodeBuf.LoadedX64 prof.feat s4 base buf ∧
            X64SimRel (vm.setReg dst.val.toUInt8 (evalSatSub64 a bv)) s4 ∧
            s4.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu ∧
            s4.cpu.rflags.cond X64Cond.ae.code = ge) := by
        refine ⟨fun s htf ⟨hrip, hload, hrel⟩ =>
          ExecSteps.trans (n1 := loadGuestRegSteps rax rLhs) (n2 := 3) (hLoad.sound s htf ⟨hrip, hload⟩)
            fun s1 ⟨hf1, hrip1, hload1, hrax1, _, _⟩ => ?_⟩
        obtain ⟨hb2, hd2⟩ := hem2.to_bytesAt hload1 (emitAlu64rr_bytes b1 .sub rax (hostReg rRhs))
        refine ExecSteps.trans (n1 := 1) (n2 := 2)
          (step_sub64rr_flags prof s1 rax (hostReg rRhs) hf1.tf (by rw [hrip1]; exact hb2))
          fun s2 ⟨hst2, hfl2⟩ => ?_
        have hload2 := loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq
        have hrip2 : s2.cpu.rip = base.add (off + (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size)) := by
          have hd2_3 : b2.bytes.size - b1.bytes.size = 3 := hd2
          rw [hst2.rip_eq, hrip1, addr_add_add, hd2_3]
        obtain ⟨hb3, hd3⟩ := hem3.to_bytesAt hload2 (emitMov32ri_bytes b2 (hostReg dst) 0)
        refine ExecSteps.trans (n1 := 1) (n2 := 1)
          (step_mov32ri_flags prof s2 (hostReg dst) 0 hst2.tf_false (by rw [hrip2]; exact hb3))
          fun s3 ⟨hst3, hfl3⟩ => ?_
        have hload3 := loadedX64_of_same_mem_pkru hload2 (by rw [hst3.proc_eq]) hst3.pkru_eq
        have hrip3 : s3.cpu.rip = base.add (off + (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size) + (b3.bytes.size - b2.bytes.size)) := by
          rw [hst3.rip_eq, hrip2, addr_add_add, hd3]
        obtain ⟨hb4, hd4⟩ := hem4.to_bytesAt hload3 (emitCmovcc64rr_bytes b3 .ae (hostReg dst) rax)
        refine (step_cmovcc64rr_flags prof s3 .ae (hostReg dst) rax hst3.tf_false (by rw [hrip3]; exact hb4)).mono
          fun s4 ⟨hst4, hfl4⟩ => ?_
        have hst24 := (hst2.trans hst3).trans hst4
        have hselfD : ((condMacroMask dst &&& regBit (hostReg dst).val) == 0) = false :=
          (show ∀ d : Fin 10, ((condMacroMask d &&& regBit (hostReg d).val) == 0) = false by decide) dst
        have hself0 : ((condMacroMask dst &&& regBit rax.val) == 0) = false :=
          (show ∀ d : Fin 10, ((condMacroMask d &&& regBit rax.val) == 0) = false by decide) dst
        have hselfF : ((condMacroMask dst &&& flagsBit) == 0) = false :=
          (show ∀ d : Fin 10, ((condMacroMask d &&& flagsBit) == 0) = false by decide) dst
        have hf24 : X64Frame prof.feat zones (condMacroMask dst) 0 s1 s4 :=
          x64Frame_of_stateAt_mask hst24
            (fun r hr => by
              have hneD : hostReg dst ≠ r := fun h => by subst h; rw [hselfD] at hr; cases hr
              have hne0 : rax ≠ r := fun h => by subst h; rw [hself0] at hr; cases hr
              by_cases hc : s3.cpu.rflags.cond X64Cond.ae.code = true
              · simp only [hc, ↓reduceIte, gprs_get_set_ne _ hneD, hst3.gprs_eq, hst2.gprs_eq, gprs_get_set_ne _ hne0]
              · simp only [hc, Bool.false_eq_true, ↓reduceIte, hst3.gprs_eq, gprs_get_set_ne _ hneD, hst2.gprs_eq, gprs_get_set_ne _ hne0])
            hselfF
        have hfAll := ((hf1.weaken (z₂ := 0) (condMacroMask_sub_0f dst) (by decide)).trans hf24).weaken
          (z₂ := 0) (u32_self_subset _) (by decide)
        have hrb1 : s1.cpu.gpr.get (hostReg rRhs) = bv.toBitVec := by
          rw [hf1.gpr (hostReg rRhs) (mask_0f_disj_dst rRhs), hrel.2.2 rRhs]
        have hcf2 : s2.cpu.rflags.cond X64Cond.ae.code = ge := by
          rw [hfl2, hrax1, hrel.2.2 rLhs, hrb1]
          simp only [X64Cond.code, Rflags.cond, Rflags.arith]
          exact by rw [borrowSub_eq_decide_lt a bv, hge_eq_not_lt]
        have hcf3 : s3.cpu.rflags.cond X64Cond.ae.code = ge := by rw [hfl3, rflags_cond_rf_false, hcf2]
        have hcu4 : s4.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu := by
          rw [hst4.gprs_eq]
          have hneDC : hostReg dst ≠ x64Cu := hostReg_ne_x64Cu dst
          have hne0C : rax ≠ x64Cu := by decide
          cases s3.cpu.rflags.cond X64Cond.ae.code
          · simp only [Bool.false_eq_true, ↓reduceIte, hst3.gprs_eq, gprs_get_set_ne _ hneDC,
                       hst2.gprs_eq, gprs_get_set_ne _ hne0C, hf1.gpr x64Cu condMacroMask_disj_cu_of_0f]
          · simp only [↓reduceIte, gprs_get_set_ne _ hneDC, hst3.gprs_eq,
                       hst2.gprs_eq, gprs_get_set_ne _ hne0C, hf1.gpr x64Cu condMacroMask_disj_cu_of_0f]
        refine ⟨hfAll, ?_, x64Frame_preserve_loadedX64_pure hfAll hload,
          x64SimRel_update_of_frame hrel hfAll (condMacroMask_disj_other dst) ?_, hcu4,
          by rw [hfl4, rflags_cond_rf_false, hcf3]⟩
        · have hd4_4 : b4.bytes.size - b3.bytes.size = 4 := hd4
          rw [hst4.rip_eq, hrip3, addr_add_add, hsz14, hd4_4]; congr 1; omega
        · rw [hst4.gprs_eq, hcf3]
          by_cases hge : ge = true
          · simp only [hge, ↓reduceIte, gprs_get_set_self, hst3.gprs_eq,
                       gprs_get_set_ne _ (hostReg_ne_rax dst), hst2.gprs_eq, hrax1, hrel.2.2 rLhs, hrb1]
            have hage : a ≥ bv := of_decide_eq_true hge
            simp only [evalSatSub64, hage, ↓reduceIte]; rfl
          · simp only [hge, Bool.false_eq_true, ↓reduceIte, hst3.gprs_eq, gprs_get_set_self]
            have hnot : ¬ (a ≥ bv) := fun hg => hge (decide_eq_true hg)
            simp only [evalSatSub64, hnot, ↓reduceIte]; rfl
      exact ⟨(loadGuestRegSteps rax rLhs + 3) + macroCuRefundSteps cuT cuA,
        seq_condMacro_cuRefund (hp01.trans (hp12.trans (hp23.trans hp34))) hem hBody⟩
  · -- `dst ≠ rRhs` (standard 4-insn `XOR eax, eax; MOV dst, lhs; SUB dst, rhs; CMOVB dst, rax` + CU refund)
    have hneDR : rRhs ≠ dst := fun h => h02 (by subst h; simp)
    simp only [h02, Bool.false_eq_true, ↓reduceIte] at hem ⊢
    let b1 := emitAlu32rr b .xor rax rax
    let b2 := emitLoadGuestReg b1 (hostReg dst) rLhs.val.toUInt8
    let b3 := emitAlu64rr b2 .sub (hostReg dst) (hostReg rRhs)
    let b4 := emitCmovcc64rr b3 .b (hostReg dst) rax
    have hp01 := isPrefix_emitAlu32rr b .xor rax rax
    have hp12 := isPrefix_emitLoadGuestReg_fin10 b1 (hostReg dst) rLhs
    have hp23 := isPrefix_emitAlu64rr b2 .sub (hostReg dst) (hostReg rRhs)
    have hp34 := isPrefix_emitCmovcc64rr b3 .b (hostReg dst) rax
    have hpRef := isPrefix_emitX64MacroCuRefund b4 rax .ae cuT cuA
    obtain ⟨hem1, hemR1⟩ := emittedAt_split hp01.1 (hp12.trans (hp23.trans (hp34.trans hpRef))) hem
    obtain ⟨hem2, hemR2⟩ := emittedAt_split hp12.1 (hp23.trans (hp34.trans hpRef)) hemR1
    obtain ⟨hem3, hemR3⟩ := emittedAt_split hp23.1 (hp34.trans hpRef) hemR2
    obtain ⟨hem4, _⟩ := emittedAt_split hp34.1 hpRef hemR3
    have hsz14 : b4.bytes.size - b.bytes.size =
        (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size) +
        (b3.bytes.size - b2.bytes.size) + (b4.bytes.size - b3.bytes.size) := by
      have h1 : b.bytes.size ≤ b1.bytes.size := hp01.1
      have h2 : b1.bytes.size ≤ b2.bytes.size := hp12.1
      have h3 : b2.bytes.size ≤ b3.bytes.size := hp23.1
      have h4 : b3.bytes.size ≤ b4.bytes.size := hp34.1
      omega
    obtain ⟨hsl1, hsz1⟩ := hem1.to_sliceAt (emitAlu32rr_bytes b .xor rax rax)
    have hs1 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := rax)
      (base := base) (buf := buf) (off := off) (bs := alu32rr .xor rax rax)
      (valFn := fun _ => (0 : UInt64).toBitVec)
      (fun s htf hb => (step_alu32rr prof s .xor (by decide) rax rax htf hb).mono fun _ h => by
        simpa [evalX64Alu, BitVec.xor_self] using h) hsl1
    have hs2 := x64Spec_emitLoadGuestReg_fin10 prof zones b1 buf base (off + (b1.bytes.size - b.bytes.size)) (hostReg dst) rLhs hem2
    have hBody : X64StepSpec prof zones (1 + (loadGuestRegSteps (hostReg dst) rLhs + 2)) (condMacroMask dst) 0
        (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
        (fun s s4 =>
          s4.cpu.rip = base.add (off + (b4.bytes.size - b.bytes.size)) ∧
          CodeBuf.LoadedX64 prof.feat s4 base buf ∧
          X64SimRel (vm.setReg dst.val.toUInt8 (evalSatSub64 a bv)) s4 ∧
          s4.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu ∧
          s4.cpu.rflags.cond X64Cond.ae.code = ge) := by
      refine ⟨fun s htf ⟨hrip, hload, hrel⟩ =>
        ExecSteps.trans (n1 := 1) (n2 := loadGuestRegSteps (hostReg dst) rLhs + 2) (hs1.sound s htf ⟨hrip, hload⟩)
          fun s1 ⟨hf1, hrip1, hload1, hrax1⟩ =>
            ExecSteps.trans (n1 := loadGuestRegSteps (hostReg dst) rLhs) (n2 := 2)
              (hs2.sound s1 hf1.tf ⟨by rw [hrip1, hsz1], hload1⟩) fun s2 ⟨hf2, hrip2, hload2, hd2, _, _⟩ => ?_⟩
      obtain ⟨hb3, hd3⟩ := hem3.to_bytesAt hload2 (emitAlu64rr_bytes b2 .sub (hostReg dst) (hostReg rRhs))
      refine ExecSteps.trans (n1 := 1) (n2 := 1)
        (step_sub64rr_flags prof s2 (hostReg dst) (hostReg rRhs) hf2.tf (by rw [hrip2]; exact hb3))
        fun s3 ⟨hst3, hfl3⟩ => ?_
      have hload3 := loadedX64_of_same_mem_pkru hload2 (by rw [hst3.proc_eq]) hst3.pkru_eq
      have hrip3 : s3.cpu.rip = base.add (off + (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size) + (b3.bytes.size - b2.bytes.size)) := by
        have hd3_3 : b3.bytes.size - b2.bytes.size = 3 := hd3
        rw [hst3.rip_eq, hrip2, addr_add_add, hd3_3]
      obtain ⟨hb4, hd4⟩ := hem4.to_bytesAt hload3 (emitCmovcc64rr_bytes b3 .b (hostReg dst) rax)
      refine (step_cmovcc64rr_flags prof s3 .b (hostReg dst) rax hst3.tf_false (by rw [hrip3]; exact hb4)).mono
        fun s4 ⟨hst4, hfl4⟩ => ?_
      have hst34 := hst3.trans hst4
      have hselfD : (((regBit (hostReg dst).val ||| flagsBit) &&& regBit (hostReg dst).val) == 0) = false :=
        (show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& regBit (hostReg d).val) == 0) = false by decide) dst
      have hselfF : (((regBit (hostReg dst).val ||| flagsBit) &&& flagsBit) == 0) = false :=
        (show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& flagsBit) == 0) = false by decide) dst
      have hf34 : X64Frame prof.feat zones (regBit (hostReg dst).val ||| flagsBit) 0 s2 s4 :=
        x64Frame_of_stateAt_mask hst34
          (fun r hr => by
            have hneD : hostReg dst ≠ r := fun h => by subst h; rw [hselfD] at hr; cases hr
            by_cases hc : s3.cpu.rflags.cond X64Cond.b.code = true
            · simp only [hc, ↓reduceIte, gprs_get_set_ne _ hneD, hst3.gprs_eq]
            · simp only [hc, Bool.false_eq_true, ↓reduceIte, hst3.gprs_eq, gprs_get_set_ne _ hneD])
          hselfF
      have hf24 := (hf2.trans hf34).weaken (z₂ := 0) (u32_self_subset _) (by decide)
      have hfAll := ((hf1.weaken (z₂ := 0) (condMacroMask_sub_0f dst) (by decide)).trans
        (hf24.weaken (z₂ := 0) (condMacroMask_sub_dstf dst) (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide)
      have hlhs1 : s1.cpu.gpr.get (hostReg rLhs) = a.toBitVec := by
        rw [hf1.gpr (hostReg rLhs) (mask_0f_disj_dst rLhs), hrel.2.2 rLhs]
      have hrhs2 : s2.cpu.gpr.get (hostReg rRhs) = bv.toBitVec := by
        rw [hf2.gpr (hostReg rRhs) (hostReg_mask_disj_other dst flagsBit (by decide) rRhs hneDR),
            hf1.gpr (hostReg rRhs) (mask_0f_disj_dst rRhs), hrel.2.2 rRhs]
      have hrax3 : s3.cpu.gpr.get rax = (0 : UInt64).toBitVec := by
        rw [hst3.gprs_eq, gprs_get_set_ne _ (hostReg_ne_rax dst),
            hf2.gpr rax ((show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& regBit rax.val) == 0) = true by decide) dst), hrax1]
      have hlt3 : s3.cpu.rflags.cond X64Cond.b.code = decide (a < bv) := by
        rw [hfl3, hd2, hlhs1, hrhs2]
        simp only [X64Cond.code, Rflags.cond, Rflags.arith, borrowSub_eq_decide_lt]
      have hge3 : s3.cpu.rflags.cond X64Cond.ae.code = ge := by
        rw [hfl3, hd2, hlhs1, hrhs2]
        simp only [X64Cond.code, Rflags.cond, Rflags.arith, borrowSub_eq_decide_lt, hge_eq_not_lt]
      refine ⟨hfAll, ?_, x64Frame_preserve_loadedX64_pure hfAll hload,
        x64SimRel_update_of_frame hrel hfAll (condMacroMask_disj_other dst) ?_,
        by rw [hf24.gpr x64Cu (condMacroMask_disj_cu_of_dstf dst), hf1.gpr x64Cu condMacroMask_disj_cu_of_0f],
        by rw [hfl4, rflags_cond_rf_false, hge3]⟩
      · have hd4_4 : b4.bytes.size - b3.bytes.size = 4 := hd4
        rw [hst4.rip_eq, hrip3, addr_add_add, hsz14, hd4_4]; congr 1; omega
      · rw [hst4.gprs_eq, hlt3]
        by_cases hlt : a < bv
        · simp only [hlt, decide_true, ↓reduceIte, gprs_get_set_self, hrax3]
          have hnot : ¬ (a ≥ bv) := fun hge => by
            have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hge; omega
          simp [evalSatSub64, hnot]
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hst3.gprs_eq, gprs_get_set_self, hd2, hlhs1, hrhs2]
          have hage : a ≥ bv := UInt64.le_iff_toNat_le.mpr (by
            have : ¬ (a.toNat < bv.toNat) := fun hn => hlt (UInt64.lt_iff_toNat_lt.mpr hn); omega)
          simp [evalSatSub64, hage]
    exact ⟨(1 + (loadGuestRegSteps (hostReg dst) rLhs + 2)) + macroCuRefundSteps cuT cuA,
      seq_condMacro_cuRefund (hp01.trans (hp12.trans (hp23.trans hp34))) hem hBody⟩

/-- Shared proof engine for `.uMin64` (`isMin = true`) and `.uMax64` (`isMin = false`) across all
    3 aliasing cases (`dst == rLhs`, `dst == rRhs`, disjoint) + exact branchless `x64Cu` refund. -/
private theorem x64Spec_macro_uMinMax (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (isMin : Bool) (cuT cuA : UInt8) (dst rLhs rRhs : Fin 10) (r3 : UInt8) (arg0 arg1 : UInt32)
    (hem : EmittedAt b (emitX64MacroStraightLine b (if isMin then .uMin64 else .uMax64) cuT cuA
      dst.val.toUInt8 rLhs.val.toUInt8 rRhs.val.toUInt8 r3 arg0 arg1).1 buf off) :
    let a := vm.getReg rLhs.val.toUInt8
    let bv := vm.getReg rRhs.val.toUInt8
    let taken := if isMin then decide (a < bv) else decide (a > bv)
    let resVal := if taken then a else bv
    ∃ k, X64StepSpec prof zones k (condMacroMask dst) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun s s' =>
        s'.cpu.rip = base.add (off + ((emitX64MacroStraightLine b (if isMin then .uMin64 else .uMax64) cuT cuA
          dst.val.toUInt8 rLhs.val.toUInt8 rRhs.val.toUInt8 r3 arg0 arg1).1.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8 resVal) s' ∧
        s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + BitVec.ofNat 64 (macroCuRefundVal cuT cuA taken)) := by
  let a := vm.getReg rLhs.val.toUInt8
  let bv := vm.getReg rRhs.val.toUInt8
  let taken := if isMin then decide (a < bv) else decide (a > bv)
  let resVal := if taken then a else bv
  let ccTaken : X64Cond := if isMin then .b else .a
  let ccOther : X64Cond := if isMin then .a else .b
  have hcondA : ∀ f : Rflags,
      (f.arith (a.toBitVec - bv.toBitVec) (borrowSub a.toBitVec bv.toBitVec false)
        (overflowSub a.toBitVec bv.toBitVec (a.toBitVec - bv.toBitVec))
        (auxSub a.toBitVec bv.toBitVec false)).cond ccTaken.code = taken := by
    intro f; cases isMin
    · exact rflags_cond_eq_evalJcc64 .gt (by decide) a bv f
    · exact rflags_cond_eq_evalJcc64 .lt (by decide) a bv f
  have hcondB : ∀ f : Rflags,
      (f.arith (a.toBitVec - bv.toBitVec) (borrowSub a.toBitVec bv.toBitVec false)
        (overflowSub a.toBitVec bv.toBitVec (a.toBitVec - bv.toBitVec))
        (auxSub a.toBitVec bv.toBitVec false)).cond ccOther.code =
      (if isMin then decide (a > bv) else decide (a < bv)) := by
    intro f; cases isMin
    · exact rflags_cond_eq_evalJcc64 .lt (by decide) a bv f
    · exact rflags_cond_eq_evalJcc64 .gt (by decide) a bv f
  have hvalCmovOther : (if (if isMin then decide (a > bv) else decide (a < bv)) = true then bv.toBitVec else a.toBitVec) = resVal.toBitVec := by
    cases isMin <;> dsimp only [resVal, taken]
    · by_cases hgt : a > bv
      · have hnot : ¬ (a < bv) := fun h => by
          have h1 := UInt64.lt_iff_toNat_lt.mp h
          have h2 : bv.toNat < a.toNat := UInt64.lt_iff_toNat_lt.mp hgt
          omega
        simp [hgt, hnot]
      · by_cases hlt : a < bv
        · simp [hgt, hlt]
        · have heq : a = bv := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
            have h1 : ¬ (a.toNat < bv.toNat) := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
            have h2 : ¬ (bv.toNat < a.toNat) := fun h => hgt (UInt64.lt_iff_toNat_lt.mpr h)
            change a.toNat = bv.toNat; omega))
          simp [heq]
    · by_cases hlt : a < bv
      · have hnot : ¬ (a > bv) := fun h => by
          have h1 := UInt64.lt_iff_toNat_lt.mp hlt
          have h2 : bv.toNat < a.toNat := UInt64.lt_iff_toNat_lt.mp h
          omega
        simp [hlt, hnot]
      · by_cases hgt : a > bv
        · simp [hlt, hgt]
        · have heq : a = bv := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
            have h1 : ¬ (a.toNat < bv.toNat) := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
            have h2 : ¬ (bv.toNat < a.toNat) := fun h => hgt (UInt64.lt_iff_toNat_lt.mpr h)
            change a.toNat = bv.toNat; omega))
          simp [heq]
  have hEmitEq : (emitX64MacroStraightLine b (if isMin then .uMin64 else .uMax64) cuT cuA
      dst.val.toUInt8 rLhs.val.toUInt8 rRhs.val.toUInt8 r3 arg0 arg1).1 =
      emitX64MacroCuRefund
        (if (dst.val.toUInt8 == rLhs.val.toUInt8) = true then
          emitCmovcc64rr (emitAlu64rr b .cmp (hostReg dst) (hostReg rRhs)) ccOther (hostReg dst) (hostReg rRhs)
         else if (dst.val.toUInt8 == rRhs.val.toUInt8) = true then
          emitCmovcc64rr (emitAlu64rr b .cmp (hostReg rLhs) (hostReg dst)) ccTaken (hostReg dst) (hostReg rLhs)
         else
          let b1 := emitLoadGuestReg b (hostReg dst) rLhs.val.toUInt8
          emitCmovcc64rr (emitAlu64rr b1 .cmp (hostReg dst) (hostReg rRhs)) ccOther (hostReg dst) (hostReg rRhs))
        rax ccTaken cuT cuA := by
    cases isMin <;>
      simp only [Bool.false_eq_true, ↓reduceIte, emitX64MacroStraightLine, resolveGuestSrc,
                 fin10_not_ge10 dst, fin10_lt10 rLhs, fin10_lt10 rRhs, hostRegOf_fin10, ccTaken, ccOther]
  rw [hEmitEq] at hem ⊢
  by_cases h01 : (dst.val.toUInt8 == rLhs.val.toUInt8) = true
  · have hEq01 : dst = rLhs := by rw [fin10_u8_beq_iff] at h01; exact beq_iff_eq.mp h01
    simp only [h01, ↓reduceIte] at hem ⊢
    let b1 := emitAlu64rr b .cmp (hostReg dst) (hostReg rRhs)
    let b2 := emitCmovcc64rr b1 ccOther (hostReg dst) (hostReg rRhs)
    have hp01 := isPrefix_emitAlu64rr b .cmp (hostReg dst) (hostReg rRhs)
    have hp12 := isPrefix_emitCmovcc64rr b1 ccOther (hostReg dst) (hostReg rRhs)
    have hpRef := isPrefix_emitX64MacroCuRefund b2 rax ccTaken cuT cuA
    obtain ⟨hem1, hemR1⟩ := emittedAt_split hp01.1 (hp12.trans hpRef) hem
    obtain ⟨hem2, _⟩ := emittedAt_split hp12.1 hpRef hemR1
    have hCmov := x64Spec_cmovcc_step (prof := prof) (zones := zones)
      (b := b1) (buf := buf) (base := base) (off := off + (b1.bytes.size - b.bytes.size))
      (cc := ccOther) (dst := hostReg dst) (src := hostReg rRhs) hem2
    have hsz12 : b2.bytes.size - b.bytes.size = (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size) := by
      have h1 : b.bytes.size ≤ b1.bytes.size := hp01.1; have h2 : b1.bytes.size ≤ b2.bytes.size := hp12.1; omega
    have hBody : X64StepSpec prof zones 2 (condMacroMask dst) 0
        (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
        (fun s s2 =>
          s2.cpu.rip = base.add (off + (b2.bytes.size - b.bytes.size)) ∧
          CodeBuf.LoadedX64 prof.feat s2 base buf ∧
          X64SimRel (vm.setReg dst.val.toUInt8 resVal) s2 ∧
          s2.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu ∧
          s2.cpu.rflags.cond ccTaken.code = taken) := by
      refine ⟨fun s htf ⟨hrip, hload, hrel⟩ => ?_⟩
      obtain ⟨hb1, hd1⟩ := hem1.to_bytesAt hload (emitAlu64rr_bytes b .cmp (hostReg dst) (hostReg rRhs))
      refine ExecSteps.trans (n1 := 1) (n2 := 1)
        (step_cmp64rr prof s (hostReg dst) (hostReg rRhs) htf (by rw [hrip]; exact hb1)) fun s1 ⟨hst1, hfl1⟩ => ?_
      have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
      have hrip1 : s1.cpu.rip = base.add (off + (b1.bytes.size - b.bytes.size)) := by
        have hd1_3 : b1.bytes.size - b.bytes.size = 3 := hd1; rw [hst1.rip_eq, hrip, addr_add_add, hd1_3]
      refine (hCmov.sound s1 hst1.tf_false ⟨hrip1, hload1⟩).mono fun s2 ⟨hf2, hrip2, hload2, hd2, hfl2⟩ => ?_
      have hf1 : X64Frame prof.feat zones flagsBit 0 s s1 := x64Frame_of_stateAt_mask hst1 (fun _ _ => rfl) (by decide)
      have hfAll := ((hf1.weaken (z₂ := 0) (condMacroMask_sub_f dst) (by decide)).trans
        (hf2.weaken (z₂ := 0) (condMacroMask_sub_dstf dst) (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide)
      have hrel1 : X64SimRel vm s1 := ⟨hst1.tf_false, hrel.2.1, fun i => by rw [hst1.gprs_eq]; exact hrel.2.2 i⟩
      refine ⟨hfAll, by rw [hrip2, hsz12, Nat.add_assoc], hload2,
        x64SimRel_update_of_frame hrel1 (hf2.weaken (z₂ := 0) (condMacroMask_sub_dstf dst) (by decide))
          (condMacroMask_disj_other dst) ?_,
        by rw [hf2.gpr x64Cu (condMacroMask_disj_cu_of_dstf dst), hst1.gprs_eq],
        by rw [hfl2 ccTaken, hfl1, hrel.2.2 dst, hrel.2.2 rRhs, hEq01]; exact hcondA _⟩
      rw [hd2, hfl1, hrel.2.2 dst, hrel.2.2 rRhs, hrel1.2.2 dst, hrel1.2.2 rRhs, hEq01]
      rw [hcondB _]; exact hvalCmovOther
    exact ⟨2 + macroCuRefundSteps cuT cuA, seq_condMacro_cuRefund (hp01.trans hp12) hem hBody⟩
  · by_cases h02 : (dst.val.toUInt8 == rRhs.val.toUInt8) = true
    · have hEq02 : dst = rRhs := by rw [fin10_u8_beq_iff] at h02; exact beq_iff_eq.mp h02
      simp only [h01, h02, Bool.false_eq_true, ↓reduceIte] at hem ⊢
      let b1 := emitAlu64rr b .cmp (hostReg rLhs) (hostReg dst)
      let b2 := emitCmovcc64rr b1 ccTaken (hostReg dst) (hostReg rLhs)
      have hp01 := isPrefix_emitAlu64rr b .cmp (hostReg rLhs) (hostReg dst)
      have hp12 := isPrefix_emitCmovcc64rr b1 ccTaken (hostReg dst) (hostReg rLhs)
      have hpRef := isPrefix_emitX64MacroCuRefund b2 rax ccTaken cuT cuA
      obtain ⟨hem1, hemR1⟩ := emittedAt_split hp01.1 (hp12.trans hpRef) hem
      obtain ⟨hem2, _⟩ := emittedAt_split hp12.1 hpRef hemR1
      have hCmov := x64Spec_cmovcc_step (prof := prof) (zones := zones)
        (b := b1) (buf := buf) (base := base) (off := off + (b1.bytes.size - b.bytes.size))
        (cc := ccTaken) (dst := hostReg dst) (src := hostReg rLhs) hem2
      have hsz12 : b2.bytes.size - b.bytes.size = (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size) := by
        have h1 : b.bytes.size ≤ b1.bytes.size := hp01.1; have h2 : b1.bytes.size ≤ b2.bytes.size := hp12.1; omega
      have hBody : X64StepSpec prof zones 2 (condMacroMask dst) 0
          (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
          (fun s s2 =>
            s2.cpu.rip = base.add (off + (b2.bytes.size - b.bytes.size)) ∧
            CodeBuf.LoadedX64 prof.feat s2 base buf ∧
            X64SimRel (vm.setReg dst.val.toUInt8 resVal) s2 ∧
            s2.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu ∧
            s2.cpu.rflags.cond ccTaken.code = taken) := by
        refine ⟨fun s htf ⟨hrip, hload, hrel⟩ => ?_⟩
        obtain ⟨hb1, hd1⟩ := hem1.to_bytesAt hload (emitAlu64rr_bytes b .cmp (hostReg rLhs) (hostReg dst))
        refine ExecSteps.trans (n1 := 1) (n2 := 1)
          (step_cmp64rr prof s (hostReg rLhs) (hostReg dst) htf (by rw [hrip]; exact hb1)) fun s1 ⟨hst1, hfl1⟩ => ?_
        have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
        have hrip1 : s1.cpu.rip = base.add (off + (b1.bytes.size - b.bytes.size)) := by
          have hd1_3 : b1.bytes.size - b.bytes.size = 3 := hd1; rw [hst1.rip_eq, hrip, addr_add_add, hd1_3]
        refine (hCmov.sound s1 hst1.tf_false ⟨hrip1, hload1⟩).mono fun s2 ⟨hf2, hrip2, hload2, hd2, hfl2⟩ => ?_
        have hf1 : X64Frame prof.feat zones flagsBit 0 s s1 := x64Frame_of_stateAt_mask hst1 (fun _ _ => rfl) (by decide)
        have hfAll := ((hf1.weaken (z₂ := 0) (condMacroMask_sub_f dst) (by decide)).trans
          (hf2.weaken (z₂ := 0) (condMacroMask_sub_dstf dst) (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide)
        have hrel1 : X64SimRel vm s1 := ⟨hst1.tf_false, hrel.2.1, fun i => by rw [hst1.gprs_eq]; exact hrel.2.2 i⟩
        refine ⟨hfAll, by rw [hrip2, hsz12, Nat.add_assoc], hload2,
          x64SimRel_update_of_frame hrel1 (hf2.weaken (z₂ := 0) (condMacroMask_sub_dstf dst) (by decide))
            (condMacroMask_disj_other dst) ?_,
          by rw [hf2.gpr x64Cu (condMacroMask_disj_cu_of_dstf dst), hst1.gprs_eq],
          by rw [hfl2 ccTaken, hfl1, hrel.2.2 rLhs, hrel.2.2 dst, hEq02]; exact hcondA _⟩
        rw [hd2, hfl1, hrel.2.2 rLhs, hrel.2.2 dst, hrel1.2.2 rLhs, hrel1.2.2 dst, hEq02, hcondA _]
        dsimp only [resVal]; cases taken <;> rfl
      exact ⟨2 + macroCuRefundSteps cuT cuA, seq_condMacro_cuRefund (hp01.trans hp12) hem hBody⟩
    · have hne02 : rRhs ≠ dst := fun h => h02 (by subst h; simp)
      simp only [h01, h02, Bool.false_eq_true, ↓reduceIte] at hem ⊢
      let b1 := emitLoadGuestReg b (hostReg dst) rLhs.val.toUInt8
      let b2 := emitAlu64rr b1 .cmp (hostReg dst) (hostReg rRhs)
      let b3 := emitCmovcc64rr b2 ccOther (hostReg dst) (hostReg rRhs)
      have hp01 := isPrefix_emitLoadGuestReg_fin10 b (hostReg dst) rLhs
      have hp12 := isPrefix_emitAlu64rr b1 .cmp (hostReg dst) (hostReg rRhs)
      have hp23 := isPrefix_emitCmovcc64rr b2 ccOther (hostReg dst) (hostReg rRhs)
      have hpRef := isPrefix_emitX64MacroCuRefund b3 rax ccTaken cuT cuA
      obtain ⟨hem1, hemR1⟩ := emittedAt_split hp01.1 (hp12.trans (hp23.trans hpRef)) hem
      obtain ⟨hem2, hemR2⟩ := emittedAt_split hp12.1 (hp23.trans hpRef) hemR1
      obtain ⟨hem3, _⟩ := emittedAt_split hp23.1 hpRef hemR2
      have hLoad := x64Spec_emitLoadGuestReg_fin10 prof zones b buf base off (hostReg dst) rLhs hem1
      have hCmov := x64Spec_cmovcc_step (prof := prof) (zones := zones)
        (b := b2) (buf := buf) (base := base)
        (off := off + (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size))
        (cc := ccOther) (dst := hostReg dst) (src := hostReg rRhs) hem3
      have hsz123 : b3.bytes.size - b.bytes.size =
          (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size) + (b3.bytes.size - b2.bytes.size) := by
        have h1 : b.bytes.size ≤ b1.bytes.size := hp01.1
        have h2 : b1.bytes.size ≤ b2.bytes.size := hp12.1
        have h3 : b2.bytes.size ≤ b3.bytes.size := hp23.1
        omega
      have hBody : X64StepSpec prof zones (loadGuestRegSteps (hostReg dst) rLhs + 2) (condMacroMask dst) 0
          (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
          (fun s s3 =>
            s3.cpu.rip = base.add (off + (b3.bytes.size - b.bytes.size)) ∧
            CodeBuf.LoadedX64 prof.feat s3 base buf ∧
            X64SimRel (vm.setReg dst.val.toUInt8 resVal) s3 ∧
            s3.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu ∧
            s3.cpu.rflags.cond ccTaken.code = taken) := by
        refine ⟨fun s htf ⟨hrip, hload, hrel⟩ =>
          ExecSteps.trans (n1 := loadGuestRegSteps (hostReg dst) rLhs) (n2 := 2) (hLoad.sound s htf ⟨hrip, hload⟩)
            fun s1 ⟨hf1, hrip1, hload1, hd1, _, _⟩ => ?_⟩
        obtain ⟨hb2, hd2⟩ := hem2.to_bytesAt hload1 (emitAlu64rr_bytes b1 .cmp (hostReg dst) (hostReg rRhs))
        refine ExecSteps.trans (n1 := 1) (n2 := 1)
          (step_cmp64rr prof s1 (hostReg dst) (hostReg rRhs) hf1.tf (by rw [hrip1]; exact hb2)) fun s2 ⟨hst2, hfl2⟩ => ?_
        have hload2 := loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq
        have hrip2 : s2.cpu.rip = base.add (off + (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size)) := by
          have hd2_3 : b2.bytes.size - b1.bytes.size = 3 := hd2; rw [hst2.rip_eq, hrip1, addr_add_add, hd2_3]
        refine (hCmov.sound s2 hst2.tf_false ⟨hrip2, hload2⟩).mono fun s3 ⟨hf3, hrip3, hload3, hd3, hfl3⟩ => ?_
        have hf2 : X64Frame prof.feat zones flagsBit 0 s1 s2 := x64Frame_of_stateAt_mask hst2 (fun _ _ => rfl) (by decide)
        have hfAll := (((hf1.weaken (z₂ := 0) (condMacroMask_sub_dstf dst) (by decide)).trans
          (hf2.weaken (z₂ := 0) (condMacroMask_sub_f dst) (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide) |>.trans
          (hf3.weaken (z₂ := 0) (condMacroMask_sub_dstf dst) (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide)
        have hrb1 : s1.cpu.gpr.get (hostReg rRhs) = bv.toBitVec := by
          rw [hf1.gpr (hostReg rRhs) (hostReg_mask_disj_other dst flagsBit (by decide) rRhs hne02), hrel.2.2 rRhs]
        refine ⟨hfAll, by rw [hrip3, hsz123]; dsimp only [b3, b2, b1]; congr 1; omega, hload3,
          x64SimRel_update_of_frame hrel hfAll (condMacroMask_disj_other dst) ?_,
          by rw [hf3.gpr x64Cu (condMacroMask_disj_cu_of_dstf dst), hst2.gprs_eq, hf1.gpr x64Cu (condMacroMask_disj_cu_of_dstf dst)],
          by rw [hfl3 ccTaken, hfl2, hd1, hrel.2.2 rLhs, hrb1]; exact hcondA _⟩
        rw [hd3, hfl2, hst2.gprs_eq, hd1, hrel.2.2 rLhs, hrb1, hcondB _]
        exact hvalCmovOther
      exact ⟨(loadGuestRegSteps (hostReg dst) rLhs + 2) + macroCuRefundSteps cuT cuA,
        seq_condMacro_cuRefund (hp01.trans (hp12.trans hp23)) hem hBody⟩

/-- **Macro 13/19 (`.uMin64`) Soundness:** Directly certifies `emitX64MacroStraightLine ... .uMin64`! -/
theorem x64Spec_macro_uMin64 (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (cuT cuA : UInt8) (dst rLhs rRhs : Fin 10) (r3 : UInt8) (arg0 arg1 : UInt32)
    (hem : EmittedAt b (emitX64MacroStraightLine b .uMin64 cuT cuA dst.val.toUInt8 rLhs.val.toUInt8 rRhs.val.toUInt8 r3 arg0 arg1).1 buf off) :
    let a := vm.getReg rLhs.val.toUInt8
    let bv := vm.getReg rRhs.val.toUInt8
    ∃ k, X64StepSpec prof zones k (condMacroMask dst) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun s s' =>
        s'.cpu.rip = base.add (off + ((emitX64MacroStraightLine b .uMin64 cuT cuA dst.val.toUInt8 rLhs.val.toUInt8 rRhs.val.toUInt8 r3 arg0 arg1).1.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8 (if a < bv then a else bv)) s' ∧
        s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + BitVec.ofNat 64 (macroCuRefundVal cuT cuA (decide (a < bv)))) := by
  simpa using x64Spec_macro_uMinMax prof zones b buf base off vm true cuT cuA dst rLhs rRhs r3 arg0 arg1 hem

/-- **Macro 14/19 (`.uMax64`) Soundness:** Directly certifies `emitX64MacroStraightLine ... .uMax64`! -/
theorem x64Spec_macro_uMax64 (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (cuT cuA : UInt8) (dst rLhs rRhs : Fin 10) (r3 : UInt8) (arg0 arg1 : UInt32)
    (hem : EmittedAt b (emitX64MacroStraightLine b .uMax64 cuT cuA dst.val.toUInt8 rLhs.val.toUInt8 rRhs.val.toUInt8 r3 arg0 arg1).1 buf off) :
    let a := vm.getReg rLhs.val.toUInt8
    let bv := vm.getReg rRhs.val.toUInt8
    ∃ k, X64StepSpec prof zones k (condMacroMask dst) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun s s' =>
        s'.cpu.rip = base.add (off + ((emitX64MacroStraightLine b .uMax64 cuT cuA dst.val.toUInt8 rLhs.val.toUInt8 rRhs.val.toUInt8 r3 arg0 arg1).1.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8 (if a > bv then a else bv)) s' ∧
        s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + BitVec.ofNat 64 (macroCuRefundVal cuT cuA (decide (a > bv)))) := by
  simpa using x64Spec_macro_uMinMax prof zones b buf base off vm false cuT cuA dst rLhs rRhs r3 arg0 arg1 hem

end SatSubMinMax

/-! ## 3. `.u128Add` (Macro 15/19) & `.u128Sub` (Macro 16/19) (`ADD+LEA+CMOV+ADC` / `SUB+LEA+CMOV+SBB`) -/

section U128Macros

/-- Helper updating 2 distinct guest registers `(loDst, hiDst)` inside `X64SimRel` via `u128MacroMask`. -/
private theorem x64SimRel_update2_u128 {feat : Features} {zones : ZoneMap}
    {vm : VmState} {s s' : State} {loDst hiDst : Fin 10} (hne : loDst ≠ hiDst) {vLo vHi : UInt64}
    (hrel : X64SimRel vm s)
    (hf : X64Frame feat zones (u128MacroMask loDst hiDst) 0 s s')
    (hlo : s'.cpu.gpr.get (hostReg loDst) = vLo.toBitVec)
    (hhi : s'.cpu.gpr.get (hostReg hiDst) = vHi.toBitVec) :
    X64SimRel ((vm.setReg loDst.val.toUInt8 vLo).setReg hiDst.val.toUInt8 vHi) s' := by
  let sMid : State := { s' with cpu := { s'.cpu with gpr := s'.cpu.gpr.set (hostReg hiDst) (s.cpu.gpr.get (hostReg hiDst)) } }
  have hMid : X64SimRel (vm.setReg loDst.val.toUInt8 vLo) sMid := by
    refine x64SimRel_setReg hrel (hdst := by rw [fin10_toUInt8_toNat]; exact loDst.isLt) vLo hf.tf ?_ ?_
    · have hfin : (⟨loDst.val.toUInt8.toNat, by rw [fin10_toUInt8_toNat]; exact loDst.isLt⟩ : Fin 10) = loDst :=
        Fin.ext (fin10_toUInt8_toNat loDst)
      rw [hfin]; dsimp only [sMid]
      rw [gprs_get_set_ne _ (fun h => hne (hostReg_injective h.symm)), hlo]
    · intro i hneI
      dsimp only [sMid]
      by_cases hi : i = hiDst
      · subst hi; rw [gprs_get_set_self]
      · have hneLo : i ≠ loDst := fun h => hneI (by rw [h, fin10_toUInt8_toNat])
        rw [gprs_get_set_ne _ (fun h => hi (hostReg_injective h.symm)),
            hf.gpr (hostReg i) (u128Mask_disj_other loDst hiDst i hneLo hi)]
  refine x64SimRel_setReg hMid (hdst := by rw [fin10_toUInt8_toNat]; exact hiDst.isLt) vHi hf.tf ?_ ?_
  · have hfin : (⟨hiDst.val.toUInt8.toNat, by rw [fin10_toUInt8_toNat]; exact hiDst.isLt⟩ : Fin 10) = hiDst :=
      Fin.ext (fin10_toUInt8_toNat hiDst)
    rw [hfin]; exact hhi
  · intro i hneI
    have hneHi : i ≠ hiDst := fun h => hneI (by rw [h, fin10_toUInt8_toNat])
    dsimp only [sMid]
    rw [gprs_get_set_ne _ (fun h => hneHi (hostReg_injective h.symm))]

/-- **Macro 15/19 (`.u128Add`) Soundness:** Directly certifies `emitX64MacroStraightLine ... .u128Add`
    across BOTH non-alias (`loDst ≠ hiSrc`) and alias (`loDst == hiSrc`) paths, proving exact 128-bit
    `(aLo + bLo, aHi + bHi + carry)` AND exact branchless `x64Cu` refund preserving `CF` into `ADC`! -/
theorem x64Spec_macro_u128Add (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (cuT cuA : UInt8) (loDst hiDst loSrc hiSrc : Fin 10) (arg0 arg1 : UInt32)
    (hne : loDst ≠ hiDst)
    (hem : EmittedAt b (emitX64MacroStraightLine b .u128Add cuT cuA
      loDst.val.toUInt8 hiDst.val.toUInt8 loSrc.val.toUInt8 hiSrc.val.toUInt8 arg0 arg1).1 buf off) :
    let aLo := vm.getReg loDst.val.toUInt8
    let bLo := vm.getReg loSrc.val.toUInt8
    let newLo := aLo + bLo
    let noCarry := decide (newLo ≥ bLo)
    let newHi := vm.getReg hiDst.val.toUInt8 + vm.getReg hiSrc.val.toUInt8 + (if noCarry then 0 else 1)
    ∃ k, X64StepSpec prof zones k (u128MacroMask loDst hiDst) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun s s' =>
        s'.cpu.rip = base.add (off + ((emitX64MacroStraightLine b .u128Add cuT cuA
          loDst.val.toUInt8 hiDst.val.toUInt8 loSrc.val.toUInt8 hiSrc.val.toUInt8 arg0 arg1).1.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel ((vm.setReg loDst.val.toUInt8 newLo).setReg hiDst.val.toUInt8 newHi) s' ∧
        s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + BitVec.ofNat 64 (macroCuRefundVal cuT cuA noCarry)) := by
  dsimp only [emitX64MacroStraightLine] at hem ⊢
  simp only [fin10_not_ge10 loDst, fin10_not_ge10 hiDst, fin10_not_ge10 hiSrc, fin10_lt10 loSrc,
             decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hostRegOf_fin10, resolveGuestSrc] at hem ⊢
  let aLo := vm.getReg loDst.val.toUInt8
  let bLo := vm.getReg loSrc.val.toUInt8
  let newLo := aLo + bLo
  let noCarry := decide (newLo ≥ bLo)
  let newHi := vm.getReg hiDst.val.toUInt8 + vm.getReg hiSrc.val.toUInt8 + (if noCarry then 0 else 1)
  have hcfNot : decide (2 ^ 64 ≤ aLo.toBitVec.toNat + bLo.toBitVec.toNat) = !noCarry :=
    carryAdd_eq_decide_not_ge aLo bLo
  by_cases halias : (loDst.val.toUInt8 == hiSrc.val.toUInt8) = true
  · simp only [halias, ↓reduceIte] at hem ⊢
    let b1 := emitLoadGuestReg b rax hiSrc.val.toUInt8
    let b2 := emitAlu64rr b1 .add (hostReg loDst) (hostReg loSrc)
    let b3 := emitX64MacroCuRefund b2 rcx .ae cuT cuA
    let b4 := emitAdc64rr b3 (hostReg hiDst) rax
    have hp01 := isPrefix_emitLoadGuestReg_fin10 b rax hiSrc
    have hp12 := isPrefix_emitAlu64rr b1 .add (hostReg loDst) (hostReg loSrc)
    have hp23 := isPrefix_emitX64MacroCuRefund b2 rcx .ae cuT cuA
    have hp34 := isPrefix_emitAdc64rr b3 (hostReg hiDst) rax
    obtain ⟨hem1, hemR1⟩ := emittedAt_split hp01.1 (hp12.trans (hp23.trans hp34)) hem
    obtain ⟨hem2, hemR2⟩ := emittedAt_split hp12.1 (hp23.trans hp34) hemR1
    obtain ⟨hem3, hem4⟩ := emittedAt_split hp23.1 hp34 hemR2
    have hszAll : b4.bytes.size - b.bytes.size =
        (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size) +
        (b3.bytes.size - b2.bytes.size) + (b4.bytes.size - b3.bytes.size) := by
      have h1 : b.bytes.size ≤ b1.bytes.size := hp01.1; have h2 : b1.bytes.size ≤ b2.bytes.size := hp12.1
      have h3 : b2.bytes.size ≤ b3.bytes.size := hp23.1; have h4 : b3.bytes.size ≤ b4.bytes.size := hp34.1; omega
    have hs1 := x64Spec_emitLoadGuestReg_fin10 prof zones b buf base off rax hiSrc hem1
    have hs3 := x64Spec_emitX64MacroCuRefund prof zones b2 buf base
      (off + (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size)) rcx (by decide) .ae cuT cuA hem3
    refine ⟨loadGuestRegSteps rax hiSrc + (1 + (macroCuRefundSteps cuT cuA + 1)), ⟨fun s htf ⟨hrip, hload, hrel⟩ =>
      ExecSteps.trans (n1 := loadGuestRegSteps rax hiSrc) (n2 := 1 + (macroCuRefundSteps cuT cuA + 1))
        (hs1.sound s htf ⟨hrip, hload⟩) fun s1 ⟨hf1, hrip1, hload1, hrax1, _, _⟩ => ?_⟩⟩
    obtain ⟨hb2, hd2⟩ := hem2.to_bytesAt hload1 (emitAlu64rr_bytes b1 .add (hostReg loDst) (hostReg loSrc))
    refine ExecSteps.trans (n1 := 1) (n2 := macroCuRefundSteps cuT cuA + 1)
      (step_add64rr_cf prof s1 (hostReg loDst) (hostReg loSrc) hf1.tf (by rw [hrip1]; exact hb2))
      fun s2 ⟨hst2, hcf2⟩ => ?_
    have hload2 := loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq
    have hrip2 : s2.cpu.rip = base.add (off + (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size)) := by
      have hd2_3 : b2.bytes.size - b1.bytes.size = 3 := hd2; rw [hst2.rip_eq, hrip1, addr_add_add, hd2_3]
    refine ExecSteps.trans (n1 := macroCuRefundSteps cuT cuA) (n2 := 1)
      (hs3.sound s2 hst2.tf_false ⟨hrip2, hload2⟩) fun s3 ⟨hf3, hrip3, hload3, hcf3, _, hcu3⟩ => ?_
    obtain ⟨hb4, hd4⟩ := hem4.to_bytesAt hload3 (emitAdc64rr_bytes b3 (hostReg hiDst) rax)
    refine (step_adc64rr prof s3 (hostReg hiDst) rax hf3.tf (by rw [hrip3]; exact hb4)).mono fun s4 hst4 => ?_
    have hf2 : X64Frame prof.feat zones (regBit (hostReg loDst).val ||| flagsBit) 0 s1 s2 :=
      x64Frame_of_stateAt_mask hst2 (fun r hr => gprs_get_set_ne _ (fun h => by
        subst h; have : (((regBit (hostReg loDst).val ||| flagsBit) &&& regBit (hostReg loDst).val) == 0) = false :=
          (show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& regBit (hostReg d).val) == 0) = false by decide) loDst
        rw [this] at hr; cases hr) _)
        ((show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& flagsBit) == 0) = false by decide) loDst)
    have hf4 : X64Frame prof.feat zones (regBit (hostReg hiDst).val ||| flagsBit) 0 s3 s4 :=
      x64Frame_of_stateAt_mask hst4 (fun r hr => gprs_get_set_ne _ (fun h => by
        subst h; have : (((regBit (hostReg hiDst).val ||| flagsBit) &&& regBit (hostReg hiDst).val) == 0) = false :=
          (show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& regBit (hostReg d).val) == 0) = false by decide) hiDst
        rw [this] at hr; cases hr) _)
        ((show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& flagsBit) == 0) = false by decide) hiDst)
    have hfAll := ((((hf1.weaken (z₂ := 0) (u128Mask_sub_0f loDst hiDst) (by decide)).trans
      (hf2.weaken (z₂ := 0) (u128Mask_sub_lo loDst hiDst) (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide) |>.trans
      (hf3.weaken (z₂ := 0) (u128Mask_sub_cu1 loDst hiDst) (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide) |>.trans
      (hf4.weaken (z₂ := 0) (u128Mask_sub_hi loDst hiDst) (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide)
    have hlo1 : s1.cpu.gpr.get (hostReg loDst) = aLo.toBitVec := by rw [hf1.gpr _ (mask_0f_disj_dst loDst), hrel.2.2 loDst]
    have hls1 : s1.cpu.gpr.get (hostReg loSrc) = bLo.toBitVec := by rw [hf1.gpr _ (mask_0f_disj_dst loSrc), hrel.2.2 loSrc]
    have hcf2Eq : s2.cpu.rflags.cf = !noCarry := by rw [hcf2, hlo1, hls1, hcfNot]
    have hae2 : s2.cpu.rflags.cond X64Cond.ae.code = noCarry := by
      simp only [X64Cond.code, Rflags.cond, hcf2Eq, Bool.not_not]
    have hlo4 : s4.cpu.gpr.get (hostReg loDst) = newLo.toBitVec := by
      rw [hst4.gprs_eq, gprs_get_set_ne _ (fun h => hne (hostReg_injective h.symm)),
          hf3.gpr (hostReg loDst) (mask_cu_disj_guest rcx (Or.inr rfl) loDst),
          hst2.gprs_eq, gprs_get_set_self, hlo1, hls1]; rfl
    have hhi3 : s3.cpu.gpr.get (hostReg hiDst) = (vm.getReg hiDst.val.toUInt8).toBitVec := by
      rw [hf3.gpr _ (mask_cu_disj_guest rcx (Or.inr rfl) hiDst),
          hst2.gprs_eq, gprs_get_set_ne _ (fun h => hne (hostReg_injective h)),
          hf1.gpr _ (mask_0f_disj_dst hiDst), hrel.2.2 hiDst]
    have hrax3 : s3.cpu.gpr.get rax = (vm.getReg hiSrc.val.toUInt8).toBitVec := by
      rw [hf3.gpr rax (by decide), hst2.gprs_eq, gprs_get_set_ne _ (hostReg_ne_rax loDst), hrax1, hrel.2.2 hiSrc]
    have hhi4 : s4.cpu.gpr.get (hostReg hiDst) = newHi.toBitVec := by
      rw [hst4.gprs_eq, gprs_get_set_self, hhi3, hrax3, hcf3, hcf2Eq]
      dsimp only [newHi]; cases noCarry <;> rfl
    have hcu4 : s4.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + BitVec.ofNat 64 (macroCuRefundVal cuT cuA noCarry) := by
      rw [hf4.gpr x64Cu (u128Mask_disj_cu_of_hi hiDst), hcu3, hae2,
          hst2.gprs_eq, gprs_get_set_ne _ (hostReg_ne_x64Cu loDst), hf1.gpr x64Cu condMacroMask_disj_cu_of_0f]
    refine ⟨hfAll, ?_, x64Frame_preserve_loadedX64_pure hfAll hload,
      x64SimRel_update2_u128 hne hrel hfAll hlo4 hhi4, hcu4⟩
    · have hd4_3 : b4.bytes.size - b3.bytes.size = 3 := hd4
      rw [hst4.rip_eq, hrip3, addr_add_add, hszAll, hd4_3]; dsimp only [b4, b3, b2, b1]; congr 1; omega
  · have hneLS : hiSrc ≠ loDst := fun h => halias (by subst h; simp)
    simp only [halias, Bool.false_eq_true, ↓reduceIte] at hem ⊢
    let b1 := emitAlu64rr b .add (hostReg loDst) (hostReg loSrc)
    let b2 := emitX64MacroCuRefund b1 rax .ae cuT cuA
    let b3 := emitAdc64rr b2 (hostReg hiDst) (hostReg hiSrc)
    have hp01 := isPrefix_emitAlu64rr b .add (hostReg loDst) (hostReg loSrc)
    have hp12 := isPrefix_emitX64MacroCuRefund b1 rax .ae cuT cuA
    have hp23 := isPrefix_emitAdc64rr b2 (hostReg hiDst) (hostReg hiSrc)
    obtain ⟨hem1, hemR1⟩ := emittedAt_split hp01.1 (hp12.trans hp23) hem
    obtain ⟨hem2, hem3⟩ := emittedAt_split hp12.1 hp23 hemR1
    have hszAll : b3.bytes.size - b.bytes.size =
        (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size) + (b3.bytes.size - b2.bytes.size) := by
      have h1 : b.bytes.size ≤ b1.bytes.size := hp01.1; have h2 : b1.bytes.size ≤ b2.bytes.size := hp12.1
      have h3 : b2.bytes.size ≤ b3.bytes.size := hp23.1; omega
    have hs2 := x64Spec_emitX64MacroCuRefund prof zones b1 buf base
      (off + (b1.bytes.size - b.bytes.size)) rax (by decide) .ae cuT cuA hem2
    refine ⟨1 + (macroCuRefundSteps cuT cuA + 1), ⟨fun s htf ⟨hrip, hload, hrel⟩ => ?_⟩⟩
    obtain ⟨hb1, hd1⟩ := hem1.to_bytesAt hload (emitAlu64rr_bytes b .add (hostReg loDst) (hostReg loSrc))
    refine ExecSteps.trans (n1 := 1) (n2 := macroCuRefundSteps cuT cuA + 1)
      (step_add64rr_cf prof s (hostReg loDst) (hostReg loSrc) htf (by rw [hrip]; exact hb1)) fun s1 ⟨hst1, hcf1⟩ => ?_
    have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
    have hrip1 : s1.cpu.rip = base.add (off + (b1.bytes.size - b.bytes.size)) := by
      have hd1_3 : b1.bytes.size - b.bytes.size = 3 := hd1; rw [hst1.rip_eq, hrip, addr_add_add, hd1_3]
    refine ExecSteps.trans (n1 := macroCuRefundSteps cuT cuA) (n2 := 1)
      (hs2.sound s1 hst1.tf_false ⟨hrip1, hload1⟩) fun s2 ⟨hf2, hrip2, hload2, hcf2, _, hcu2⟩ => ?_
    obtain ⟨hb3, hd3⟩ := hem3.to_bytesAt hload2 (emitAdc64rr_bytes b2 (hostReg hiDst) (hostReg hiSrc))
    refine (step_adc64rr prof s2 (hostReg hiDst) (hostReg hiSrc) hf2.tf (by rw [hrip2]; exact hb3)).mono fun s3 hst3 => ?_
    have hf1 : X64Frame prof.feat zones (regBit (hostReg loDst).val ||| flagsBit) 0 s s1 :=
      x64Frame_of_stateAt_mask hst1 (fun r hr => gprs_get_set_ne _ (fun h => by
        subst h; have : (((regBit (hostReg loDst).val ||| flagsBit) &&& regBit (hostReg loDst).val) == 0) = false :=
          (show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& regBit (hostReg d).val) == 0) = false by decide) loDst
        rw [this] at hr; cases hr) _)
        ((show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& flagsBit) == 0) = false by decide) loDst)
    have hf3 : X64Frame prof.feat zones (regBit (hostReg hiDst).val ||| flagsBit) 0 s2 s3 :=
      x64Frame_of_stateAt_mask hst3 (fun r hr => gprs_get_set_ne _ (fun h => by
        subst h; have : (((regBit (hostReg hiDst).val ||| flagsBit) &&& regBit (hostReg hiDst).val) == 0) = false :=
          (show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& regBit (hostReg d).val) == 0) = false by decide) hiDst
        rw [this] at hr; cases hr) _)
        ((show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& flagsBit) == 0) = false by decide) hiDst)
    have hfAll := (((hf1.weaken (z₂ := 0) (u128Mask_sub_lo loDst hiDst) (by decide)).trans
      (hf2.weaken (z₂ := 0) (u128Mask_sub_cu0 loDst hiDst) (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide) |>.trans
      (hf3.weaken (z₂ := 0) (u128Mask_sub_hi loDst hiDst) (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide)
    have hcf1Eq : s1.cpu.rflags.cf = !noCarry := by rw [hcf1, hrel.2.2 loDst, hrel.2.2 loSrc, hcfNot]
    have hae1 : s1.cpu.rflags.cond X64Cond.ae.code = noCarry := by
      simp only [X64Cond.code, Rflags.cond, hcf1Eq, Bool.not_not]
    have hlo3 : s3.cpu.gpr.get (hostReg loDst) = newLo.toBitVec := by
      rw [hst3.gprs_eq, gprs_get_set_ne _ (fun h => hne (hostReg_injective h.symm)),
          hf2.gpr _ (mask_cu_disj_guest rax (Or.inl rfl) loDst),
          hst1.gprs_eq, gprs_get_set_self, hrel.2.2 loDst, hrel.2.2 loSrc]; rfl
    have hhi2 : s2.cpu.gpr.get (hostReg hiDst) = (vm.getReg hiDst.val.toUInt8).toBitVec := by
      rw [hf2.gpr _ (mask_cu_disj_guest rax (Or.inl rfl) hiDst),
          hst1.gprs_eq, gprs_get_set_ne _ (fun h => hne (hostReg_injective h)), hrel.2.2 hiDst]
    have hhs2 : s2.cpu.gpr.get (hostReg hiSrc) = (vm.getReg hiSrc.val.toUInt8).toBitVec := by
      rw [hf2.gpr _ (mask_cu_disj_guest rax (Or.inl rfl) hiSrc),
          hst1.gprs_eq, gprs_get_set_ne _ (fun h => hneLS (hostReg_injective h.symm)), hrel.2.2 hiSrc]
    have hhi3 : s3.cpu.gpr.get (hostReg hiDst) = newHi.toBitVec := by
      rw [hst3.gprs_eq, gprs_get_set_self, hhi2, hhs2, hcf2, hcf1Eq]
      dsimp only [newHi]; cases noCarry <;> rfl
    have hcu3 : s3.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + BitVec.ofNat 64 (macroCuRefundVal cuT cuA noCarry) := by
      rw [hf3.gpr x64Cu (u128Mask_disj_cu_of_hi hiDst), hcu2, hae1,
          hst1.gprs_eq, gprs_get_set_ne _ (hostReg_ne_x64Cu loDst)]
    refine ⟨hfAll, ?_, x64Frame_preserve_loadedX64_pure hfAll hload,
      x64SimRel_update2_u128 hne hrel hfAll hlo3 hhi3, hcu3⟩
    · have hd3_3 : b3.bytes.size - b2.bytes.size = 3 := hd3
      rw [hst3.rip_eq, hrip2, addr_add_add, hszAll, hd3_3]; dsimp only [b3, b2, b1]; congr 1; omega

/-- **Macro 16/19 (`.u128Sub`) Soundness:** Directly certifies `emitX64MacroStraightLine ... .u128Sub`
    across BOTH non-alias (`loDst ≠ hiSrc`) and alias (`loDst == hiSrc`) paths, proving exact 128-bit
    `(aLo - bLo, aHi - bHi - borrow)` AND exact branchless `x64Cu` refund preserving `CF` into `SBB`! -/
theorem x64Spec_macro_u128Sub (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (cuT cuA : UInt8) (loDst hiDst loSrc hiSrc : Fin 10) (arg0 arg1 : UInt32)
    (hne : loDst ≠ hiDst)
    (hem : EmittedAt b (emitX64MacroStraightLine b .u128Sub cuT cuA
      loDst.val.toUInt8 hiDst.val.toUInt8 loSrc.val.toUInt8 hiSrc.val.toUInt8 arg0 arg1).1 buf off) :
    let aLo := vm.getReg loDst.val.toUInt8
    let bLo := vm.getReg loSrc.val.toUInt8
    let noBorrow := decide (aLo ≥ bLo)
    let newLo := aLo - bLo
    let newHi := vm.getReg hiDst.val.toUInt8 - vm.getReg hiSrc.val.toUInt8 - (if noBorrow then 0 else 1)
    ∃ k, X64StepSpec prof zones k (u128MacroMask loDst hiDst) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun s s' =>
        s'.cpu.rip = base.add (off + ((emitX64MacroStraightLine b .u128Sub cuT cuA
          loDst.val.toUInt8 hiDst.val.toUInt8 loSrc.val.toUInt8 hiSrc.val.toUInt8 arg0 arg1).1.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel ((vm.setReg loDst.val.toUInt8 newLo).setReg hiDst.val.toUInt8 newHi) s' ∧
        s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + BitVec.ofNat 64 (macroCuRefundVal cuT cuA noBorrow)) := by
  dsimp only [emitX64MacroStraightLine] at hem ⊢
  simp only [fin10_not_ge10 loDst, fin10_not_ge10 hiDst, fin10_not_ge10 hiSrc, fin10_lt10 loSrc,
             decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hostRegOf_fin10, resolveGuestSrc] at hem ⊢
  let aLo := vm.getReg loDst.val.toUInt8
  let bLo := vm.getReg loSrc.val.toUInt8
  let noBorrow := decide (aLo ≥ bLo)
  let newLo := aLo - bLo
  let newHi := vm.getReg hiDst.val.toUInt8 - vm.getReg hiSrc.val.toUInt8 - (if noBorrow then 0 else 1)
  have hcfNot : decide (aLo.toBitVec.toNat < bLo.toBitVec.toNat) = !noBorrow := by
    by_cases h : aLo ≥ bLo
    · have hnot : ¬ (aLo.toNat < bLo.toNat) := by have := UInt64.le_iff_toNat_le.mp h; omega
      simp [noBorrow, h, hnot]
    · have hlt : aLo.toNat < bLo.toNat := by
        have : ¬ (bLo.toNat ≤ aLo.toNat) := fun hn => h (UInt64.le_iff_toNat_le.mpr hn); omega
      simp [noBorrow, h, hlt]
  by_cases halias : (loDst.val.toUInt8 == hiSrc.val.toUInt8) = true
  · simp only [halias, ↓reduceIte] at hem ⊢
    let b1 := emitLoadGuestReg b rax hiSrc.val.toUInt8
    let b2 := emitAlu64rr b1 .sub (hostReg loDst) (hostReg loSrc)
    let b3 := emitX64MacroCuRefund b2 rcx .ae cuT cuA
    let b4 := emitSbb64rr b3 (hostReg hiDst) rax
    have hp01 := isPrefix_emitLoadGuestReg_fin10 b rax hiSrc
    have hp12 := isPrefix_emitAlu64rr b1 .sub (hostReg loDst) (hostReg loSrc)
    have hp23 := isPrefix_emitX64MacroCuRefund b2 rcx .ae cuT cuA
    have hp34 := isPrefix_emitSbb64rr b3 (hostReg hiDst) rax
    obtain ⟨hem1, hemR1⟩ := emittedAt_split hp01.1 (hp12.trans (hp23.trans hp34)) hem
    obtain ⟨hem2, hemR2⟩ := emittedAt_split hp12.1 (hp23.trans hp34) hemR1
    obtain ⟨hem3, hem4⟩ := emittedAt_split hp23.1 hp34 hemR2
    have hszAll : b4.bytes.size - b.bytes.size =
        (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size) +
        (b3.bytes.size - b2.bytes.size) + (b4.bytes.size - b3.bytes.size) := by
      have h1 : b.bytes.size ≤ b1.bytes.size := hp01.1; have h2 : b1.bytes.size ≤ b2.bytes.size := hp12.1
      have h3 : b2.bytes.size ≤ b3.bytes.size := hp23.1; have h4 : b3.bytes.size ≤ b4.bytes.size := hp34.1; omega
    have hs1 := x64Spec_emitLoadGuestReg_fin10 prof zones b buf base off rax hiSrc hem1
    have hs3 := x64Spec_emitX64MacroCuRefund prof zones b2 buf base
      (off + (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size)) rcx (by decide) .ae cuT cuA hem3
    refine ⟨loadGuestRegSteps rax hiSrc + (1 + (macroCuRefundSteps cuT cuA + 1)), ⟨fun s htf ⟨hrip, hload, hrel⟩ =>
      ExecSteps.trans (n1 := loadGuestRegSteps rax hiSrc) (n2 := 1 + (macroCuRefundSteps cuT cuA + 1))
        (hs1.sound s htf ⟨hrip, hload⟩) fun s1 ⟨hf1, hrip1, hload1, hrax1, _, _⟩ => ?_⟩⟩
    obtain ⟨hb2, hd2⟩ := hem2.to_bytesAt hload1 (emitAlu64rr_bytes b1 .sub (hostReg loDst) (hostReg loSrc))
    refine ExecSteps.trans (n1 := 1) (n2 := macroCuRefundSteps cuT cuA + 1)
      (step_sub64rr_cf prof s1 (hostReg loDst) (hostReg loSrc) hf1.tf (by rw [hrip1]; exact hb2))
      fun s2 ⟨hst2, hcf2⟩ => ?_
    have hload2 := loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq
    have hrip2 : s2.cpu.rip = base.add (off + (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size)) := by
      have hd2_3 : b2.bytes.size - b1.bytes.size = 3 := hd2; rw [hst2.rip_eq, hrip1, addr_add_add, hd2_3]
    refine ExecSteps.trans (n1 := macroCuRefundSteps cuT cuA) (n2 := 1)
      (hs3.sound s2 hst2.tf_false ⟨hrip2, hload2⟩) fun s3 ⟨hf3, hrip3, hload3, hcf3, _, hcu3⟩ => ?_
    obtain ⟨hb4, hd4⟩ := hem4.to_bytesAt hload3 (emitSbb64rr_bytes b3 (hostReg hiDst) rax)
    refine (step_sbb64rr prof s3 (hostReg hiDst) rax hf3.tf (by rw [hrip3]; exact hb4)).mono fun s4 hst4 => ?_
    have hf2 : X64Frame prof.feat zones (regBit (hostReg loDst).val ||| flagsBit) 0 s1 s2 :=
      x64Frame_of_stateAt_mask hst2 (fun r hr => gprs_get_set_ne _ (fun h => by
        subst h; have : (((regBit (hostReg loDst).val ||| flagsBit) &&& regBit (hostReg loDst).val) == 0) = false :=
          (show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& regBit (hostReg d).val) == 0) = false by decide) loDst
        rw [this] at hr; cases hr) _)
        ((show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& flagsBit) == 0) = false by decide) loDst)
    have hf4 : X64Frame prof.feat zones (regBit (hostReg hiDst).val ||| flagsBit) 0 s3 s4 :=
      x64Frame_of_stateAt_mask hst4 (fun r hr => gprs_get_set_ne _ (fun h => by
        subst h; have : (((regBit (hostReg hiDst).val ||| flagsBit) &&& regBit (hostReg hiDst).val) == 0) = false :=
          (show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& regBit (hostReg d).val) == 0) = false by decide) hiDst
        rw [this] at hr; cases hr) _)
        ((show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& flagsBit) == 0) = false by decide) hiDst)
    have hfAll := ((((hf1.weaken (z₂ := 0) (u128Mask_sub_0f loDst hiDst) (by decide)).trans
      (hf2.weaken (z₂ := 0) (u128Mask_sub_lo loDst hiDst) (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide) |>.trans
      (hf3.weaken (z₂ := 0) (u128Mask_sub_cu1 loDst hiDst) (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide) |>.trans
      (hf4.weaken (z₂ := 0) (u128Mask_sub_hi loDst hiDst) (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide)
    have hlo1 : s1.cpu.gpr.get (hostReg loDst) = aLo.toBitVec := by rw [hf1.gpr _ (mask_0f_disj_dst loDst), hrel.2.2 loDst]
    have hls1 : s1.cpu.gpr.get (hostReg loSrc) = bLo.toBitVec := by rw [hf1.gpr _ (mask_0f_disj_dst loSrc), hrel.2.2 loSrc]
    have hcf2Eq : s2.cpu.rflags.cf = !noBorrow := by rw [hcf2, hlo1, hls1, hcfNot]
    have hae2 : s2.cpu.rflags.cond X64Cond.ae.code = noBorrow := by
      simp only [X64Cond.code, Rflags.cond, hcf2Eq, Bool.not_not]
    have hlo4 : s4.cpu.gpr.get (hostReg loDst) = newLo.toBitVec := by
      rw [hst4.gprs_eq, gprs_get_set_ne _ (fun h => hne (hostReg_injective h.symm)),
          hf3.gpr (hostReg loDst) (mask_cu_disj_guest rcx (Or.inr rfl) loDst),
          hst2.gprs_eq, gprs_get_set_self, hlo1, hls1]; rfl
    have hhi3 : s3.cpu.gpr.get (hostReg hiDst) = (vm.getReg hiDst.val.toUInt8).toBitVec := by
      rw [hf3.gpr _ (mask_cu_disj_guest rcx (Or.inr rfl) hiDst),
          hst2.gprs_eq, gprs_get_set_ne _ (fun h => hne (hostReg_injective h)),
          hf1.gpr _ (mask_0f_disj_dst hiDst), hrel.2.2 hiDst]
    have hrax3 : s3.cpu.gpr.get rax = (vm.getReg hiSrc.val.toUInt8).toBitVec := by
      rw [hf3.gpr rax (by decide), hst2.gprs_eq, gprs_get_set_ne _ (hostReg_ne_rax loDst), hrax1, hrel.2.2 hiSrc]
    have hhi4 : s4.cpu.gpr.get (hostReg hiDst) = newHi.toBitVec := by
      rw [hst4.gprs_eq, gprs_get_set_self, hhi3, hrax3, hcf3, hcf2Eq]
      dsimp only [newHi]; cases noBorrow <;> rfl
    have hcu4 : s4.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + BitVec.ofNat 64 (macroCuRefundVal cuT cuA noBorrow) := by
      rw [hf4.gpr x64Cu (u128Mask_disj_cu_of_hi hiDst), hcu3, hae2,
          hst2.gprs_eq, gprs_get_set_ne _ (hostReg_ne_x64Cu loDst), hf1.gpr x64Cu condMacroMask_disj_cu_of_0f]
    refine ⟨hfAll, ?_, x64Frame_preserve_loadedX64_pure hfAll hload,
      x64SimRel_update2_u128 hne hrel hfAll hlo4 hhi4, hcu4⟩
    · have hd4_3 : b4.bytes.size - b3.bytes.size = 3 := hd4
      rw [hst4.rip_eq, hrip3, addr_add_add, hszAll, hd4_3]; dsimp only [b4, b3, b2, b1]; congr 1; omega
  · have hneLS : hiSrc ≠ loDst := fun h => halias (by subst h; simp)
    simp only [halias, Bool.false_eq_true, ↓reduceIte] at hem ⊢
    let b1 := emitAlu64rr b .sub (hostReg loDst) (hostReg loSrc)
    let b2 := emitX64MacroCuRefund b1 rax .ae cuT cuA
    let b3 := emitSbb64rr b2 (hostReg hiDst) (hostReg hiSrc)
    have hp01 := isPrefix_emitAlu64rr b .sub (hostReg loDst) (hostReg loSrc)
    have hp12 := isPrefix_emitX64MacroCuRefund b1 rax .ae cuT cuA
    have hp23 := isPrefix_emitSbb64rr b2 (hostReg hiDst) (hostReg hiSrc)
    obtain ⟨hem1, hemR1⟩ := emittedAt_split hp01.1 (hp12.trans hp23) hem
    obtain ⟨hem2, hem3⟩ := emittedAt_split hp12.1 hp23 hemR1
    have hszAll : b3.bytes.size - b.bytes.size =
        (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size) + (b3.bytes.size - b2.bytes.size) := by
      have h1 : b.bytes.size ≤ b1.bytes.size := hp01.1; have h2 : b1.bytes.size ≤ b2.bytes.size := hp12.1
      have h3 : b2.bytes.size ≤ b3.bytes.size := hp23.1; omega
    have hs2 := x64Spec_emitX64MacroCuRefund prof zones b1 buf base
      (off + (b1.bytes.size - b.bytes.size)) rax (by decide) .ae cuT cuA hem2
    refine ⟨1 + (macroCuRefundSteps cuT cuA + 1), ⟨fun s htf ⟨hrip, hload, hrel⟩ => ?_⟩⟩
    obtain ⟨hb1, hd1⟩ := hem1.to_bytesAt hload (emitAlu64rr_bytes b .sub (hostReg loDst) (hostReg loSrc))
    refine ExecSteps.trans (n1 := 1) (n2 := macroCuRefundSteps cuT cuA + 1)
      (step_sub64rr_cf prof s (hostReg loDst) (hostReg loSrc) htf (by rw [hrip]; exact hb1)) fun s1 ⟨hst1, hcf1⟩ => ?_
    have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
    have hrip1 : s1.cpu.rip = base.add (off + (b1.bytes.size - b.bytes.size)) := by
      have hd1_3 : b1.bytes.size - b.bytes.size = 3 := hd1; rw [hst1.rip_eq, hrip, addr_add_add, hd1_3]
    refine ExecSteps.trans (n1 := macroCuRefundSteps cuT cuA) (n2 := 1)
      (hs2.sound s1 hst1.tf_false ⟨hrip1, hload1⟩) fun s2 ⟨hf2, hrip2, hload2, hcf2, _, hcu2⟩ => ?_
    obtain ⟨hb3, hd3⟩ := hem3.to_bytesAt hload2 (emitSbb64rr_bytes b2 (hostReg hiDst) (hostReg hiSrc))
    refine (step_sbb64rr prof s2 (hostReg hiDst) (hostReg hiSrc) hf2.tf (by rw [hrip2]; exact hb3)).mono fun s3 hst3 => ?_
    have hf1 : X64Frame prof.feat zones (regBit (hostReg loDst).val ||| flagsBit) 0 s s1 :=
      x64Frame_of_stateAt_mask hst1 (fun r hr => gprs_get_set_ne _ (fun h => by
        subst h; have : (((regBit (hostReg loDst).val ||| flagsBit) &&& regBit (hostReg loDst).val) == 0) = false :=
          (show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& regBit (hostReg d).val) == 0) = false by decide) loDst
        rw [this] at hr; cases hr) _)
        ((show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& flagsBit) == 0) = false by decide) loDst)
    have hf3 : X64Frame prof.feat zones (regBit (hostReg hiDst).val ||| flagsBit) 0 s2 s3 :=
      x64Frame_of_stateAt_mask hst3 (fun r hr => gprs_get_set_ne _ (fun h => by
        subst h; have : (((regBit (hostReg hiDst).val ||| flagsBit) &&& regBit (hostReg hiDst).val) == 0) = false :=
          (show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& regBit (hostReg d).val) == 0) = false by decide) hiDst
        rw [this] at hr; cases hr) _)
        ((show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&& flagsBit) == 0) = false by decide) hiDst)
    have hfAll := (((hf1.weaken (z₂ := 0) (u128Mask_sub_lo loDst hiDst) (by decide)).trans
      (hf2.weaken (z₂ := 0) (u128Mask_sub_cu0 loDst hiDst) (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide) |>.trans
      (hf3.weaken (z₂ := 0) (u128Mask_sub_hi loDst hiDst) (by decide))).weaken (z₂ := 0) (u32_self_subset _) (by decide)
    have hcf1Eq : s1.cpu.rflags.cf = !noBorrow := by rw [hcf1, hrel.2.2 loDst, hrel.2.2 loSrc, hcfNot]
    have hae1 : s1.cpu.rflags.cond X64Cond.ae.code = noBorrow := by
      simp only [X64Cond.code, Rflags.cond, hcf1Eq, Bool.not_not]
    have hlo3 : s3.cpu.gpr.get (hostReg loDst) = newLo.toBitVec := by
      rw [hst3.gprs_eq, gprs_get_set_ne _ (fun h => hne (hostReg_injective h.symm)),
          hf2.gpr _ (mask_cu_disj_guest rax (Or.inl rfl) loDst),
          hst1.gprs_eq, gprs_get_set_self, hrel.2.2 loDst, hrel.2.2 loSrc]; rfl
    have hhi2 : s2.cpu.gpr.get (hostReg hiDst) = (vm.getReg hiDst.val.toUInt8).toBitVec := by
      rw [hf2.gpr _ (mask_cu_disj_guest rax (Or.inl rfl) hiDst),
          hst1.gprs_eq, gprs_get_set_ne _ (fun h => hne (hostReg_injective h)), hrel.2.2 hiDst]
    have hhs2 : s2.cpu.gpr.get (hostReg hiSrc) = (vm.getReg hiSrc.val.toUInt8).toBitVec := by
      rw [hf2.gpr _ (mask_cu_disj_guest rax (Or.inl rfl) hiSrc),
          hst1.gprs_eq, gprs_get_set_ne _ (fun h => hneLS (hostReg_injective h.symm)), hrel.2.2 hiSrc]
    have hhi3 : s3.cpu.gpr.get (hostReg hiDst) = newHi.toBitVec := by
      rw [hst3.gprs_eq, gprs_get_set_self, hhi2, hhs2, hcf2, hcf1Eq]
      dsimp only [newHi]; cases noBorrow <;> rfl
    have hcu3 : s3.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu + BitVec.ofNat 64 (macroCuRefundVal cuT cuA noBorrow) := by
      rw [hf3.gpr x64Cu (u128Mask_disj_cu_of_hi hiDst), hcu2, hae1,
          hst1.gprs_eq, gprs_get_set_ne _ (hostReg_ne_x64Cu loDst)]
    refine ⟨hfAll, ?_, x64Frame_preserve_loadedX64_pure hfAll hload,
      x64SimRel_update2_u128 hne hrel hfAll hlo3 hhi3, hcu3⟩
    · have hd3_3 : b3.bytes.size - b2.bytes.size = 3 := hd3
      rw [hst3.rip_eq, hrip2, addr_add_add, hszAll, hd3_3]; dsimp only [b3, b2, b1]; congr 1; omega

end U128Macros

#trjitt_verify_axioms x64Spec_macro_csel64
#trjitt_verify_axioms x64Spec_macro_boolCset64
#trjitt_verify_axioms x64Spec_macro_satSub64
#trjitt_verify_axioms x64Spec_macro_uMin64
#trjitt_verify_axioms x64Spec_macro_uMax64
#trjitt_verify_axioms x64Spec_macro_u128Add
#trjitt_verify_axioms x64Spec_macro_u128Sub

end Trjitt.Backend.X64Proofs
