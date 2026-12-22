import Trjitt.Backend.X64ProofBase

/-!
# Single-Source Granlund-Montgomery `ConstDiv` x86-64 Proofs (`Trjitt.Backend.X64ConstDivProofs`)

Proves `X64StepSpec` directly on `X64EmitOps.emitX64ConstUdiv64Plan` (all 4 plans: `.one`,
`.pow2`, `.mulShift`, `.mulAddShift`) and `X64EmitOps.emitX64ConstUdiv32Plan` (all 3 plans:
`.one`, `.pow2`, `.umulh`) over `ZellicX86.step` with zero mirror emitters.
-/

namespace Trjitt.Backend.X64Proofs

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.ConstDiv
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit

section ConstDivProofs

/-- Exact host step count of `X64EmitOps.emitX64ConstUdiv64Plan`. -/
def constUdiv64Steps : Udiv64Magic → Nat
  | .one              => 0
  | .pow2 _           => 1
  | .mulShift _ sh    => if sh == 0 then 3 else 4
  | .mulAddShift _ sh => if sh ≤ 1 then 5 else 6

/-- Exact host step count of `X64EmitOps.emitX64ConstUdiv32Plan`. -/
def constUdiv32Steps : Udiv32Magic → Nat
  | .one     => 1
  | .pow2 _  => 1
  | .umulh _ => 4


/-- **Single-Source `emitX64ConstUdiv64Plan` Soundness (All 4 Granlund-Montgomery Plans):**
    Proves directly on `X64EmitOps.emitX64ConstUdiv64Plan` that `.one`, `.pow2`, `.mulShift`,
    and `.mulAddShift` compute exact `x / d` across ALL `x : UInt64`, updating `X64SimRel` and
    preserving `rcx`, `rbp`, `r15`, and every other guest register! -/
theorem x64Spec_emitX64ConstUdiv64Plan (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (dst : Fin 10) (d : UInt64) (plan : Udiv64Magic)
    (hvalid : Udiv64MagicValid d plan)
    (hem : EmittedAt b (emitX64ConstUdiv64Plan b (hostReg dst) plan) buf off) :
    X64StepSpec prof zones (constUdiv64Steps plan)
      (regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off + ((emitX64ConstUdiv64Plan b (hostReg dst) plan).bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8 (UInt64.ofNat ((vm.getReg dst.val.toUInt8).toNat / d.toNat))) s') := by
  have hdisjOther : ∀ i : Fin 10, i ≠ dst →
      (((regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) &&& regBit (hostReg i).val) == 0) = true := by
    have h := hostReg_mask_disj_other dst (regBit 0 ||| regBit 2 ||| flagsBit) (by decide)
    simpa [UInt32.or_assoc] using h
  cases plan with
  | one =>
    have hd1 : d.toNat = 1 := by simp [Udiv64MagicValid] at hvalid; subst hvalid; rfl
    have hdiv1 : UInt64.ofNat ((vm.getReg dst.val.toUInt8).toNat / d.toNat) = vm.getReg dst.val.toUInt8 := by
      rw [hd1, Nat.div_one]; exact UInt64.ofNat_toNat
    dsimp only [emitX64ConstUdiv64Plan, constUdiv64Steps] at hem ⊢
    refine ⟨fun s htf ⟨hrip, hload, hrel⟩ =>
      ExecSteps.zero ⟨(X64Frame.refl prof.feat zones s htf).weaken (z₂ := 0) (u32_zero_subset _) (by decide), ?_, hload, ?_⟩⟩
    · simpa [Nat.sub_self, addr_add_zero] using hrip
    · rw [hdiv1]
      exact x64SimRel_update_of_frame hrel
        ((X64Frame.refl prof.feat zones s htf).weaken (m₂ := regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) (z₂ := 0) (u32_zero_subset _) (by decide))
        hdisjOther (hrel.2.2 dst)
  | pow2 k =>
    obtain ⟨_, hk64, hdk⟩ := hvalid
    dsimp only [emitX64ConstUdiv64Plan, constUdiv64Steps] at hem ⊢
    obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitShift64imm_bytes b .shr (hostReg dst) k.toUInt8)
    have hlen4 : (shift64imm .shr (hostReg dst) k.toUInt8).length = 4 := rfl
    have h1 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off) (bs := shift64imm .shr (hostReg dst) k.toUInt8)
      (valFn := fun s => (s.cpu.gpr.get (hostReg dst)) >>> (k.toUInt8.toNat % 64))
      (fun s htf hb => (step_shift64imm prof s .shr (hostReg dst) k.toUInt8 htf hb).mono fun s' hst => by
        rw [hlen4]; simpa [evalX64Shift] using hst) hsl
    have hw := x64StepSpec_weaken (z₂ := 0) h1 (mask_sub_dstf_dst02f dst) (by decide)
    refine hw.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
    intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
    rw [hsz]
    refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf hdisjOther ?_⟩
    rw [hdst, hrel.2.2 dst]
    have hkMod : k.toUInt8.toNat % 64 = k := by
      simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show k < 256 by omega),
                 Nat.mod_eq_of_lt hk64]
    rw [hkMod]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hdk]
    have hlt64 : (vm.getReg dst.val.toUInt8).toNat / d.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (vm.getReg dst.val.toUInt8).toBitVec.isLt
    change (vm.getReg dst.val.toUInt8).toNat / d.toNat =
      ((vm.getReg dst.val.toUInt8).toNat / d.toNat) % 2 ^ 64
    exact (Nat.mod_eq_of_lt hlt64).symm
  | mulShift m sh =>
    have hchk : checkUdiv64Magic d.toNat m.toNat sh = true := hvalid
    have hshLt : sh < 64 := by
      unfold checkUdiv64Magic at hchk; simp only [decide_eq_true_eq] at hchk; exact hchk.2.2.1
    dsimp only [emitX64ConstUdiv64Plan, constUdiv64Steps] at hem ⊢
    let b1 := emitImm64Compact b rax m
    let b2 := emitMul64 b1 (hostReg dst)
    let b3 := emitMov64rr b2 (hostReg dst) rdx
    let b4 := if sh == 0 then b3 else emitShift64imm b3 .shr (hostReg dst) sh.toUInt8
    have hpre12 : CodeBuf.IsPrefix b1.bytes b2.bytes := isPrefix_emitMul64 b1 (hostReg dst)
    have hpre23 : CodeBuf.IsPrefix b2.bytes b3.bytes := isPrefix_emitMov64rr b2 (hostReg dst) rdx
    have hpre34 : CodeBuf.IsPrefix b3.bytes b4.bytes := by
      by_cases h : (sh == 0) = true
      · simp only [b4, h, ↓reduceIte]; exact CodeBuf.IsPrefix.refl _
      · simp only [b4, h, Bool.false_eq_true, ↓reduceIte]; exact isPrefix_emitShift64imm _ _ _ _
    have hle1 : b.bytes.size ≤ b1.bytes.size := (isPrefix_emitImm64Compact b rax m).1
    obtain ⟨hem1, hem234⟩ := emittedAt_split hle1 (hpre12.trans (hpre23.trans hpre34)) hem
    obtain ⟨hem2, hem34⟩ := emittedAt_split hpre12.1 (hpre23.trans hpre34) hem234
    obtain ⟨hem3, hem4⟩ := emittedAt_split hpre23.1 hpre34 hem34
    let d1 := b1.bytes.size - b.bytes.size
    let d2 := b2.bytes.size - b1.bytes.size
    let d3 := b3.bytes.size - b2.bytes.size
    let d4 := b4.bytes.size - b3.bytes.size
    have hszTot : b4.bytes.size - b.bytes.size = d1 + d2 + d3 + d4 := by
      have h12 := hpre12.1; have h23 := hpre23.1; have h34 := hpre34.1; dsimp only [d1, d2, d3, d4]; omega
    have hspec1 := x64Spec_emitImm64Compact prof zones b buf base off rax m hem1
    have hstep123 : ∀ s, s.cpu.rflags.tf = false →
        s.cpu.rip = base.add off → CodeBuf.LoadedX64 prof.feat s base buf → X64SimRel vm s →
        ExecSteps prof 3 s (fun s3 =>
          X64Frame prof.feat zones (regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) 0 s s3 ∧
          s3.cpu.rip = base.add (off + d1 + d2 + d3) ∧
          CodeBuf.LoadedX64 prof.feat s3 base buf ∧
          (s3.cpu.gpr.get (hostReg dst)).toNat = ((vm.getReg dst.val.toUInt8).toNat * m.toNat) / 2 ^ 64) := by
      intro s htf hrip hload hrel
      refine ExecSteps.trans (n1 := 1) (n2 := 2) (hspec1.sound s htf ⟨hrip, hload⟩) fun s1 ⟨hf1, hrip1, hload1, hrax1⟩ => ?_
      obtain ⟨hb2, hd2⟩ := hem2.to_bytesAt hload1 (emitMul64_bytes b1 (hostReg dst))
      have hd2_eq : d2 = 3 := hd2
      refine ExecSteps.trans (n1 := 1) (n2 := 1) (step_mul64 prof s1 (hostReg dst) hf1.tf (by rw [hrip1]; exact hb2)) fun s2 hst2 => ?_
      have hload2 := loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq
      obtain ⟨hb3, hd3⟩ := hem3.to_bytesAt hload2 (emitMov64rr_bytes b2 (hostReg dst) rdx)
      have hd3_eq : d3 = 3 := hd3
      have hrip2 : s2.cpu.rip = base.add (off + d1 + d2) := by
        rw [hst2.rip_eq, hrip1, addr_add_add, hd2_eq]
      refine (step_mov64rr prof s2 (hostReg dst) rdx hst2.tf_false (by rw [hrip2]; exact hb3)).mono fun s3 hst3 => ?_
      have hst23 := hst2.trans hst3
      have hf23 : X64Frame prof.feat zones (regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) 0 s1 s3 := by
        refine X64Frame.of_proc_eq hst3.tf_false hst23.pkru_eq hst23.proc_eq hst23.vec_eq hst23.thread_eq hst23.acdf_eq ?_
          (fun h0 => absurd (u32_and_or_eq_zero_right h0) (by decide))
        intro r hclear
        have hneD : hostReg dst ≠ r := fun h => by subst h; rw [mask_dst02f_self dst] at hclear; cases hclear
        have hne0 : rax ≠ r := fun h => by subst h; rw [mask_dst02f_rax dst] at hclear; cases hclear
        have hne2 : rdx ≠ r := fun h => by subst h; rw [mask_dst02f_rdx dst] at hclear; cases hclear
        rw [hst3.gprs_eq, gprs_get_set_ne _ hneD, hst2.gprs_eq, gprs_get_set_ne _ hne2,
            gprs_get_set_ne _ hne0]
      have hf1w := hf1.weaken (z₂ := 0) (mask_sub_0f_dst02f dst) (by decide)
      have hfAll := (hf1w.trans hf23).weaken (z₂ := 0) (u32_self_subset _) (by decide)
      have hdst1 : s1.cpu.gpr.get (hostReg dst) = (vm.getReg dst.val.toUInt8).toBitVec := by
        rw [hf1.gpr (hostReg dst) (mask_0f_disj_dst dst), hrel.2.2 dst]
      refine ⟨hfAll, ?_, x64Frame_preserve_loadedX64_pure hfAll hload, ?_⟩
      · rw [hst3.rip_eq, hrip2, addr_add_add, hd3_eq]
      · rw [hst3.gprs_eq, gprs_get_set_self, hst2.gprs_eq, gprs_get_set_self, hrax1, hdst1,
            bv_mul64_hi_toNat, Nat.mul_comm]
        rfl
    by_cases hsh0 : (sh == 0) = true
    · have hsh0' : sh = 0 := beq_iff_eq.mp hsh0
      subst hsh0'
      have hd4z : d4 = 0 := by simp [d4, b4]
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨fun s htf ⟨hrip, hload, hrel⟩ => (hstep123 s htf hrip hload hrel).mono fun s3 ⟨hf, hrip3, hload3, hval⟩ => ?_⟩
      have hsound := checkUdiv64Magic_sound d.toNat m.toNat 0 (vm.getReg dst.val.toUInt8) hchk
      simp only [Nat.pow_zero, Nat.div_one] at hsound
      refine ⟨hf, ?_, hload3, x64SimRel_update_of_frame hrel hf hdisjOther ?_⟩
      · change s3.cpu.rip = base.add (off + (b4.bytes.size - b.bytes.size))
        rw [hrip3, hszTot, hd4z]; simp only [Nat.add_zero, Nat.add_assoc]
      · apply BitVec.eq_of_toNat_eq
        rw [hval, hsound]
        have hlt64 : (vm.getReg dst.val.toUInt8).toNat / d.toNat < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (vm.getReg dst.val.toUInt8).toBitVec.isLt
        exact (Nat.mod_eq_of_lt hlt64).symm
    · simp only [hsh0, Bool.false_eq_true, ↓reduceIte]
      have hb4_def : b4 = emitShift64imm b3 .shr (hostReg dst) sh.toUInt8 := by
        simp only [b4, hsh0, Bool.false_eq_true, ↓reduceIte]
      have hb4_eq : b4.bytes = CodeBuf.pushBytes b3.bytes ((shift64imm .shr (hostReg dst) sh.toUInt8).map byteToU8) := by
        rw [hb4_def, emitShift64imm_bytes]
      refine ⟨fun s htf ⟨hrip, hload, hrel⟩ =>
        ExecSteps.trans (n1 := 3) (n2 := 1) (hstep123 s htf hrip hload hrel) fun s3 ⟨hf3, hrip3, hload3, hval3⟩ => ?_⟩
      obtain ⟨hb4, hd4⟩ := hem4.to_bytesAt hload3 hb4_eq
      have hd4_eq : d4 = 4 := hd4
      refine (step_shift64imm prof s3 .shr (hostReg dst) sh.toUInt8 hf3.tf (by rw [hrip3]; exact hb4)).mono fun s4 hst4 => ?_
      have hf4 : X64Frame prof.feat zones (regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) 0 s3 s4 := by
        refine X64Frame.of_proc_eq hst4.tf_false hst4.pkru_eq hst4.proc_eq hst4.vec_eq hst4.thread_eq hst4.acdf_eq ?_
          (fun h0 => absurd (u32_and_or_eq_zero_right h0) (by decide))
        intro r hclear
        have hneD : hostReg dst ≠ r := fun h => by subst h; rw [mask_dst02f_self dst] at hclear; cases hclear
        rw [hst4.gprs_eq, gprs_get_set_ne _ hneD]
      have hfAll := (hf3.trans hf4).weaken (z₂ := 0) (u32_self_subset _) (by decide)
      have hshMod : sh.toUInt8.toNat % 64 = sh := by
        simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show sh < 256 by omega),
                   Nat.mod_eq_of_lt hshLt]
      have hsound := checkUdiv64Magic_sound d.toNat m.toNat sh (vm.getReg dst.val.toUInt8) hchk
      refine ⟨hfAll, ?_, x64Frame_preserve_loadedX64_pure hfAll hload, x64SimRel_update_of_frame hrel hfAll hdisjOther ?_⟩
      · rw [← hb4_def, hst4.rip_eq, hrip3, addr_add_add, hszTot, hd4_eq]; simp only [Nat.add_assoc]
      · rw [hst4.gprs_eq, gprs_get_set_self]
        apply BitVec.eq_of_toNat_eq
        dsimp only [evalX64Shift]
        rw [hshMod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hval3, hsound]
        have hlt64 : (vm.getReg dst.val.toUInt8).toNat / d.toNat < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (vm.getReg dst.val.toUInt8).toBitVec.isLt
        change (vm.getReg dst.val.toUInt8).toNat / d.toNat =
          ((vm.getReg dst.val.toUInt8).toNat / d.toNat) % 2 ^ 64
        exact (Nat.mod_eq_of_lt hlt64).symm
  | mulAddShift mLow sh =>
    have hchk : checkUdiv64MagicAdd d.toNat mLow.toNat sh = true := hvalid
    have hshBounds : 1 ≤ sh ∧ sh ≤ 64 := by
      unfold checkUdiv64MagicAdd at hchk; simp only [decide_eq_true_eq] at hchk; exact ⟨hchk.2.2.1, hchk.2.2.2.1⟩
    dsimp only [emitX64ConstUdiv64Plan, constUdiv64Steps] at hem ⊢
    let b1 := emitImm64Compact b rax mLow
    let b2 := emitMul64 b1 (hostReg dst)
    let b3 := emitAlu64rr b2 .sub (hostReg dst) rdx
    let b4 := emitShift64imm b3 .shr (hostReg dst) 1
    let b5 := emitAlu64rr b4 .add (hostReg dst) rdx
    let b6 := if sh ≤ 1 then b5 else emitShift64imm b5 .shr (hostReg dst) (sh - 1).toUInt8
    have hle1 := (isPrefix_emitImm64Compact b rax mLow).1
    have hp12 := isPrefix_emitMul64 b1 (hostReg dst)
    have hp23 := isPrefix_emitAlu64rr b2 .sub (hostReg dst) rdx
    have hp34 := isPrefix_emitShift64imm b3 .shr (hostReg dst) 1
    have hp45 := isPrefix_emitAlu64rr b4 .add (hostReg dst) rdx
    have hp56 : CodeBuf.IsPrefix b5.bytes b6.bytes := by
      by_cases h : sh ≤ 1
      · simp only [b6, h, ↓reduceIte]; exact CodeBuf.IsPrefix.refl _
      · simp only [b6, h, ↓reduceIte]; exact isPrefix_emitShift64imm _ _ _ _
    obtain ⟨hem1, hemR1⟩ := emittedAt_split hle1
      (hp12.trans (hp23.trans (hp34.trans (hp45.trans hp56)))) hem
    obtain ⟨hem2, hemR2⟩ := emittedAt_split hp12.1 (hp23.trans (hp34.trans (hp45.trans hp56))) hemR1
    obtain ⟨hem3, hemR3⟩ := emittedAt_split hp23.1 (hp34.trans (hp45.trans hp56)) hemR2
    obtain ⟨hem4, hemR4⟩ := emittedAt_split hp34.1 (hp45.trans hp56) hemR3
    obtain ⟨hem5, hem6⟩ := emittedAt_split hp45.1 hp56 hemR4
    let d1 := b1.bytes.size - b.bytes.size
    let d2 := b2.bytes.size - b1.bytes.size
    let d3 := b3.bytes.size - b2.bytes.size
    let d4 := b4.bytes.size - b3.bytes.size
    let d5 := b5.bytes.size - b4.bytes.size
    let d6 := b6.bytes.size - b5.bytes.size
    have hszTot : b6.bytes.size - b.bytes.size = d1 + d2 + d3 + d4 + d5 + d6 := by
      have h01 : b.bytes.size ≤ b1.bytes.size := hle1
      have h12 : b1.bytes.size ≤ b2.bytes.size := hp12.1
      have h23 : b2.bytes.size ≤ b3.bytes.size := hp23.1
      have h34 : b3.bytes.size ≤ b4.bytes.size := hp34.1
      have h45 : b4.bytes.size ≤ b5.bytes.size := hp45.1
      have h56 : b5.bytes.size ≤ b6.bytes.size := hp56.1
      dsimp only [d1, d2, d3, d4, d5, d6]; omega
    have hspec1 := x64Spec_emitImm64Compact prof zones b buf base off rax mLow hem1
    have hstep1to5 : ∀ s, s.cpu.rflags.tf = false →
        s.cpu.rip = base.add off → CodeBuf.LoadedX64 prof.feat s base buf → X64SimRel vm s →
        ExecSteps prof 5 s (fun s5 =>
          X64Frame prof.feat zones (regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) 0 s s5 ∧
          s5.cpu.rip = base.add (off + d1 + d2 + d3 + d4 + d5) ∧
          CodeBuf.LoadedX64 prof.feat s5 base buf ∧
          (s5.cpu.gpr.get (hostReg dst)).toNat =
            let t := ((vm.getReg dst.val.toUInt8).toNat * mLow.toNat) / 2 ^ 64
            t + ((vm.getReg dst.val.toUInt8).toNat - t) / 2) := by
      intro s htf hrip hload hrel
      let x := vm.getReg dst.val.toUInt8
      let t := (x.toNat * mLow.toNat) / 2 ^ 64
      have htle : t ≤ x.toNat := umulh_le_self x.toNat mLow.toNat mLow.toBitVec.isLt
      have hxlt : x.toNat < 2 ^ 64 := x.toBitVec.isLt
      refine ExecSteps.trans (n1 := 1) (n2 := 4) (hspec1.sound s htf ⟨hrip, hload⟩) fun s1 ⟨hf1, hrip1, hload1, hrax1⟩ => ?_
      obtain ⟨hb2, hd2⟩ := hem2.to_bytesAt hload1 (emitMul64_bytes b1 (hostReg dst))
      have hd2_eq : d2 = 3 := hd2
      refine ExecSteps.trans (n1 := 1) (n2 := 3) (step_mul64 prof s1 (hostReg dst) hf1.tf (by rw [hrip1]; exact hb2)) fun s2 hst2 => ?_
      have hload2 := loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq
      have hrip2 : s2.cpu.rip = base.add (off + d1 + d2) := by rw [hst2.rip_eq, hrip1, addr_add_add, hd2_eq]
      obtain ⟨hb3, hd3⟩ := hem3.to_bytesAt hload2 (emitAlu64rr_bytes b2 .sub (hostReg dst) rdx)
      have hd3_eq : d3 = 3 := hd3
      refine ExecSteps.trans (n1 := 1) (n2 := 2)
        (step_alu64rr prof s2 .sub (by decide) (hostReg dst) rdx hst2.tf_false (by rw [hrip2]; exact hb3)) fun s3 hst3 => ?_
      have hload3 := loadedX64_of_same_mem_pkru hload2 (by rw [hst3.proc_eq]) hst3.pkru_eq
      have hrip3 : s3.cpu.rip = base.add (off + d1 + d2 + d3) := by rw [hst3.rip_eq, hrip2, addr_add_add, hd3_eq]
      obtain ⟨hb4, hd4⟩ := hem4.to_bytesAt hload3 (emitShift64imm_bytes b3 .shr (hostReg dst) 1)
      have hd4_eq : d4 = 4 := hd4
      refine ExecSteps.trans (n1 := 1) (n2 := 1)
        (step_shift64imm prof s3 .shr (hostReg dst) 1 hst3.tf_false (by rw [hrip3]; exact hb4)) fun s4 hst4 => ?_
      have hload4 := loadedX64_of_same_mem_pkru hload3 (by rw [hst4.proc_eq]) hst4.pkru_eq
      have hrip4 : s4.cpu.rip = base.add (off + d1 + d2 + d3 + d4) := by rw [hst4.rip_eq, hrip3, addr_add_add, hd4_eq]
      obtain ⟨hb5, hd5⟩ := hem5.to_bytesAt hload4 (emitAlu64rr_bytes b4 .add (hostReg dst) rdx)
      have hd5_eq : d5 = 3 := hd5
      refine (step_alu64rr prof s4 .add (by decide) (hostReg dst) rdx hst4.tf_false (by rw [hrip4]; exact hb5)).mono fun s5 hst5 => ?_
      have hst25 := ((hst2.trans hst3).trans hst4).trans hst5
      have hf25 : X64Frame prof.feat zones (regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) 0 s1 s5 := by
        refine X64Frame.of_proc_eq hst5.tf_false hst25.pkru_eq hst25.proc_eq hst25.vec_eq hst25.thread_eq hst25.acdf_eq ?_
          (fun h0 => absurd (u32_and_or_eq_zero_right h0) (by decide))
        intro r hclear
        have hneD : hostReg dst ≠ r := fun h => by subst h; rw [mask_dst02f_self dst] at hclear; cases hclear
        have hne0 : rax ≠ r := fun h => by subst h; rw [mask_dst02f_rax dst] at hclear; cases hclear
        have hne2 : rdx ≠ r := fun h => by subst h; rw [mask_dst02f_rdx dst] at hclear; cases hclear
        rw [hst5.gprs_eq, gprs_get_set_ne _ hneD, hst4.gprs_eq, gprs_get_set_ne _ hneD,
            hst3.gprs_eq, gprs_get_set_ne _ hneD, hst2.gprs_eq, gprs_get_set_ne _ hne2,
            gprs_get_set_ne _ hne0]
      have hf1w := hf1.weaken (z₂ := 0) (mask_sub_0f_dst02f dst) (by decide)
      have hfAll := (hf1w.trans hf25).weaken (z₂ := 0) (u32_self_subset _) (by decide)
      have hdst1 : s1.cpu.gpr.get (hostReg dst) = x.toBitVec := by
        rw [hf1.gpr (hostReg dst) (mask_0f_disj_dst dst), hrel.2.2 dst]
      have hrdx2 : (s2.cpu.gpr.get rdx).toNat = t := by
        rw [hst2.gprs_eq, gprs_get_set_self, hrax1, hdst1, bv_mul64_hi_toNat, Nat.mul_comm]; rfl
      have hdst2 : s2.cpu.gpr.get (hostReg dst) = x.toBitVec := by
        rw [hst2.gprs_eq, gprs_get_set_ne _ (hostReg_ne_rdx dst).symm,
            gprs_get_set_ne _ (hostReg_ne_rax dst).symm, hdst1]
      have hdst3 : (s3.cpu.gpr.get (hostReg dst)).toNat = x.toNat - t := by
        rw [hst3.gprs_eq, gprs_get_set_self]
        dsimp only [evalX64Alu]
        rw [BitVec.toNat_sub, hdst2, hrdx2]
        have hrew : 2 ^ 64 - t + x.toNat = (x.toNat - t) + 2 ^ 64 := by omega
        change (2 ^ 64 - t + x.toNat) % 2 ^ 64 = x.toNat - t
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hdst4 : (s4.cpu.gpr.get (hostReg dst)).toNat = (x.toNat - t) / 2 := by
        rw [hst4.gprs_eq, gprs_get_set_self]
        simp only [evalX64Shift, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hdst3]
        rfl
      have hrdx4 : (s4.cpu.gpr.get rdx).toNat = t := by
        rw [hst4.gprs_eq, gprs_get_set_ne _ (hostReg_ne_rdx dst),
            hst3.gprs_eq, gprs_get_set_ne _ (hostReg_ne_rdx dst), hrdx2]
      refine ⟨hfAll, ?_, x64Frame_preserve_loadedX64_pure hfAll hload, ?_⟩
      · rw [hst5.rip_eq, hrip4, addr_add_add, hd5_eq]
      · rw [hst5.gprs_eq, gprs_get_set_self]
        dsimp only [evalX64Alu]
        rw [BitVec.toNat_add, hdst4, hrdx4, Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    by_cases hsh1 : sh ≤ 1
    · have hshEq : sh = 1 := by omega
      subst hshEq
      have hd6z : d6 = 0 := by simp [d6, b6]
      simp only [Nat.le_refl, ↓reduceIte]
      refine ⟨fun s htf ⟨hrip, hload, hrel⟩ =>
        (hstep1to5 s htf hrip hload hrel).mono fun s5 ⟨hf, hrip5, hload5, hval5⟩ => ?_⟩
      have hsound := checkUdiv64MagicAdd_sound d.toNat mLow.toNat 1 (vm.getReg dst.val.toUInt8) hchk
      simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one] at hsound
      refine ⟨hf, ?_, hload5, x64SimRel_update_of_frame hrel hf hdisjOther ?_⟩
      · change s5.cpu.rip = base.add (off + (b6.bytes.size - b.bytes.size))
        rw [hrip5, hszTot, hd6z]; simp only [Nat.add_zero, Nat.add_assoc]
      · apply BitVec.eq_of_toNat_eq
        rw [hval5, hsound]
        have hlt64 : (vm.getReg dst.val.toUInt8).toNat / d.toNat < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (vm.getReg dst.val.toUInt8).toBitVec.isLt
        exact (Nat.mod_eq_of_lt hlt64).symm
    · simp only [hsh1, ↓reduceIte]
      have hb6_def : b6 = emitShift64imm b5 .shr (hostReg dst) (sh - 1).toUInt8 := by
        simp only [b6, hsh1, ↓reduceIte]
      have hb6_eq : b6.bytes = CodeBuf.pushBytes b5.bytes ((shift64imm .shr (hostReg dst) (sh - 1).toUInt8).map byteToU8) := by
        rw [hb6_def, emitShift64imm_bytes]
      refine ⟨fun s htf ⟨hrip, hload, hrel⟩ =>
        ExecSteps.trans (n1 := 5) (n2 := 1) (hstep1to5 s htf hrip hload hrel) fun s5 ⟨hf5, hrip5, hload5, hval5⟩ => ?_⟩
      obtain ⟨hb6, hd6⟩ := hem6.to_bytesAt hload5 hb6_eq
      have hd6_eq : d6 = 4 := hd6
      refine (step_shift64imm prof s5 .shr (hostReg dst) (sh - 1).toUInt8 hf5.tf (by rw [hrip5]; exact hb6)).mono fun s6 hst6 => ?_
      have hf6 : X64Frame prof.feat zones (regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) 0 s5 s6 := by
        refine X64Frame.of_proc_eq hst6.tf_false hst6.pkru_eq hst6.proc_eq hst6.vec_eq hst6.thread_eq hst6.acdf_eq ?_
          (fun h0 => absurd (u32_and_or_eq_zero_right h0) (by decide))
        intro r hclear
        have hneD : hostReg dst ≠ r := fun h => by subst h; rw [mask_dst02f_self dst] at hclear; cases hclear
        rw [hst6.gprs_eq, gprs_get_set_ne _ hneD]
      have hfAll := (hf5.trans hf6).weaken (z₂ := 0) (u32_self_subset _) (by decide)
      have hshMod : (sh - 1).toUInt8.toNat % 64 = sh - 1 := by
        simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show sh - 1 < 256 by omega),
                   Nat.mod_eq_of_lt (show sh - 1 < 64 by omega)]
      have hsound := checkUdiv64MagicAdd_sound d.toNat mLow.toNat sh (vm.getReg dst.val.toUInt8) hchk
      refine ⟨hfAll, ?_, x64Frame_preserve_loadedX64_pure hfAll hload, x64SimRel_update_of_frame hrel hfAll hdisjOther ?_⟩
      · rw [← hb6_def, hst6.rip_eq, hrip5, addr_add_add, hszTot, hd6_eq]; simp only [Nat.add_assoc]
      · rw [hst6.gprs_eq, gprs_get_set_self]
        apply BitVec.eq_of_toNat_eq
        dsimp only [evalX64Shift]
        rw [hshMod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hval5, hsound]
        have hlt64 : (vm.getReg dst.val.toUInt8).toNat / d.toNat < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (vm.getReg dst.val.toUInt8).toBitVec.isLt
        change (vm.getReg dst.val.toUInt8).toNat / d.toNat =
          ((vm.getReg dst.val.toUInt8).toNat / d.toNat) % 2 ^ 64
        exact (Nat.mod_eq_of_lt hlt64).symm

/-- **Single-Source `emitX64ConstUdiv32Plan` Soundness (All 3 Plans — Zero Post-Shift `UMULH`):**
    Proves directly on `X64EmitOps.emitX64ConstUdiv32Plan` that `.one`, `.pow2`, and `.umulh`
    compute exact `zext32(x.toUInt32 / d)` across ALL `x : UInt64`, updating `X64SimRel` and
    preserving `rcx` and all other guest registers! -/
theorem x64Spec_emitX64ConstUdiv32Plan (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (dst : Fin 10) (d : UInt32) (plan : Udiv32Magic)
    (hvalid : Udiv32MagicValid d plan)
    (hem : EmittedAt b (emitX64ConstUdiv32Plan b (hostReg dst) plan) buf off) :
    X64StepSpec prof zones (constUdiv32Steps plan)
      (regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off + ((emitX64ConstUdiv32Plan b (hostReg dst) plan).bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8 ((vm.getReg dst.val.toUInt8).toUInt32 / d).toUInt64) s') := by
  have hdisjOther : ∀ i : Fin 10, i ≠ dst →
      (((regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) &&& regBit (hostReg i).val) == 0) = true := by
    have h := hostReg_mask_disj_other dst (regBit 0 ||| regBit 2 ||| flagsBit) (by decide)
    simpa [UInt32.or_assoc] using h
  cases plan with
  | one =>
    have hd1 : d = 1 := hvalid
    subst hd1
    dsimp only [emitX64ConstUdiv32Plan, constUdiv32Steps] at hem ⊢
    obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitMov32rr_bytes b (hostReg dst) (hostReg dst))
    have h1 := x64StepSpec_weaken (z₂ := 0) (x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off) (bs := mov32rr (hostReg dst) (hostReg dst))
      (valFn := fun s => ((s.cpu.gpr.get (hostReg dst)).setWidth 32).setWidth 64)
      (fun s htf hb => step_mov32rr prof s (hostReg dst) (hostReg dst) htf hb) hsl)
      (mask_sub_dstf_dst02f dst) (by decide)
    refine h1.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
    intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
    rw [hsz]
    refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf hdisjOther ?_⟩
    rw [hdst, hrel.2.2 dst, uint32_toUInt64_toBitVec]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
  | pow2 k =>
    obtain ⟨_, hk32, hdk⟩ := hvalid
    dsimp only [emitX64ConstUdiv32Plan, constUdiv32Steps] at hem ⊢
    obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitShift32imm_bytes b .shr (hostReg dst) k.toUInt8)
    have h1 := x64StepSpec_weaken (z₂ := 0) (x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off) (bs := shift32imm .shr (hostReg dst) k.toUInt8)
      (valFn := fun s => (((s.cpu.gpr.get (hostReg dst)).setWidth 32) >>> (k.toUInt8.toNat % 32)).setWidth 64)
      (fun s htf hb => (step_shift32imm prof s .shr (hostReg dst) k.toUInt8 htf hb).mono fun s' hst => by
        simpa [evalX64Shift] using hst) hsl)
      (mask_sub_dstf_dst02f dst) (by decide)
    refine h1.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
    intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
    rw [hsz]
    refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf hdisjOther ?_⟩
    rw [hdst, hrel.2.2 dst, uint32_toUInt64_toBitVec]
    congr 1
    have hkMod : k.toUInt8.toNat % 32 = k := by
      simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show k < 256 by omega),
                 Nat.mod_eq_of_lt hk32]
    rw [hkMod]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hdk]
    change (vm.getReg dst.val.toUInt8).toUInt32.toNat / d.toNat =
      ((vm.getReg dst.val.toUInt8).toUInt32 / d).toNat
    rw [UInt32.toNat_div]
  | umulh m =>
    have hchk : checkUdiv32Magic d.toNat m.toNat = true := hvalid
    dsimp only [emitX64ConstUdiv32Plan, constUdiv32Steps] at hem ⊢
    let b1 := emitMov32rr b rax (hostReg dst)
    let b2 := emitImm64Compact b1 rdx m
    let b3 := emitMul64 b2 rdx
    let b4 := emitMov64rr b3 (hostReg dst) rdx
    have hle1 := (isPrefix_emitMov32rr b rax (hostReg dst)).1
    have hp12 := isPrefix_emitImm64Compact b1 rdx m
    have hp23 := isPrefix_emitMul64 b2 rdx
    have hp34 := isPrefix_emitMov64rr b3 (hostReg dst) rdx
    obtain ⟨hem1, hemR1⟩ := emittedAt_split hle1 (hp12.trans (hp23.trans hp34)) hem
    obtain ⟨hem2, hemR2⟩ := emittedAt_split hp12.1 (hp23.trans hp34) hemR1
    obtain ⟨hem3, hem4⟩ := emittedAt_split hp23.1 hp34 hemR2
    let d1 := b1.bytes.size - b.bytes.size
    let d2 := b2.bytes.size - b1.bytes.size
    let d3 := b3.bytes.size - b2.bytes.size
    let d4 := b4.bytes.size - b3.bytes.size
    have hszTot : b4.bytes.size - b.bytes.size = d1 + d2 + d3 + d4 := by
      have h01 : b.bytes.size ≤ b1.bytes.size := hle1
      have h12 : b1.bytes.size ≤ b2.bytes.size := hp12.1
      have h23 : b2.bytes.size ≤ b3.bytes.size := hp23.1
      have h34 : b3.bytes.size ≤ b4.bytes.size := hp34.1
      dsimp only [d1, d2, d3, d4]; omega
    have hspec2 := x64Spec_emitImm64Compact prof zones b1 buf base (off + d1) rdx m hem2
    refine ⟨fun s htf ⟨hrip, hload, hrel⟩ => ?_⟩
    obtain ⟨hb1, hd1⟩ := hem1.to_bytesAt hload (emitMov32rr_bytes b rax (hostReg dst))
    have hd1_eq : (mov32rr rax (hostReg dst)).length = d1 := hd1.symm
    refine ExecSteps.trans (n1 := 1) (n2 := 3)
      (step_mov32rr prof s rax (hostReg dst) htf (by rw [hrip]; exact hb1)) fun s1 hst1 => ?_
    have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
    have hrip1 : s1.cpu.rip = base.add (off + d1) := by rw [hst1.rip_eq, hrip, addr_add_add, hd1_eq]
    refine ExecSteps.trans (n1 := 1) (n2 := 2) (hspec2.sound s1 hst1.tf_false ⟨hrip1, hload1⟩) fun s2 ⟨hf2, hrip2, hload2, hrdx2⟩ => ?_
    obtain ⟨hb3, hd3⟩ := hem3.to_bytesAt hload2 (emitMul64_bytes b2 rdx)
    have hd3_eq : d3 = 3 := hd3
    refine ExecSteps.trans (n1 := 1) (n2 := 1)
      (step_mul64 prof s2 rdx hf2.tf (by rw [hrip2]; exact hb3)) fun s3 hst3 => ?_
    have hload3 := loadedX64_of_same_mem_pkru hload2 (by rw [hst3.proc_eq]) hst3.pkru_eq
    have hrip3 : s3.cpu.rip = base.add (off + d1 + d2 + d3) := by
      rw [hst3.rip_eq, hrip2, addr_add_add, hd3_eq]
    obtain ⟨hb4, hd4⟩ := hem4.to_bytesAt hload3 (emitMov64rr_bytes b3 (hostReg dst) rdx)
    have hd4_eq : d4 = 3 := hd4
    refine (step_mov64rr prof s3 (hostReg dst) rdx hst3.tf_false (by rw [hrip3]; exact hb4)).mono fun s4 hst4 => ?_
    have hf1 : X64Frame prof.feat zones (regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) 0 s s1 := by
      refine X64Frame.of_proc_eq hst1.tf_false hst1.pkru_eq hst1.proc_eq hst1.vec_eq hst1.thread_eq hst1.acdf_eq ?_
        (fun h0 => absurd (u32_and_or_eq_zero_right h0) (by decide))
      intro r hclear
      have hne0 : rax ≠ r := fun h => by subst h; rw [mask_dst02f_rax dst] at hclear; cases hclear
      rw [hst1.gprs_eq, gprs_get_set_ne _ hne0]
    have hf2w := hf2.weaken (z₂ := 0) (mask_sub_2f_dst02f dst) (by decide)
    have hst34 := hst3.trans hst4
    have hf34 : X64Frame prof.feat zones (regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) 0 s2 s4 := by
      refine X64Frame.of_proc_eq hst4.tf_false hst34.pkru_eq hst34.proc_eq hst34.vec_eq hst34.thread_eq hst34.acdf_eq ?_
        (fun h0 => absurd (u32_and_or_eq_zero_right h0) (by decide))
      intro r hclear
      have hneD : hostReg dst ≠ r := fun h => by subst h; rw [mask_dst02f_self dst] at hclear; cases hclear
      have hne0 : rax ≠ r := fun h => by subst h; rw [mask_dst02f_rax dst] at hclear; cases hclear
      have hne2 : rdx ≠ r := fun h => by subst h; rw [mask_dst02f_rdx dst] at hclear; cases hclear
      rw [hst4.gprs_eq, gprs_get_set_ne _ hneD, hst3.gprs_eq, gprs_get_set_ne _ hne2,
          gprs_get_set_ne _ hne0]
    have hfAll := ((hf1.trans hf2w).weaken (z₂ := 0) (u32_self_subset _) (by decide) |>.trans hf34).weaken
      (z₂ := 0) (u32_self_subset _) (by decide)
    have hrax2 : s2.cpu.gpr.get rax = ((vm.getReg dst.val.toUInt8).toUInt32.toBitVec).setWidth 64 := by
      rw [hf2.gpr rax (by decide), hst1.gprs_eq, gprs_get_set_self, hrel.2.2 dst]; rfl
    have hsound := checkUdiv32Magic_sound d.toNat m.toNat (vm.getReg dst.val.toUInt8).toUInt32 hchk
    refine ⟨hfAll, ?_, x64Frame_preserve_loadedX64_pure hfAll hload, x64SimRel_update_of_frame hrel hfAll hdisjOther ?_⟩
    · change s4.cpu.rip = base.add (off + (b4.bytes.size - b.bytes.size))
      rw [hst4.rip_eq, hrip3, addr_add_add, hszTot, hd4_eq]; simp only [Nat.add_assoc]
    · rw [hst4.gprs_eq, gprs_get_set_self, hst3.gprs_eq, gprs_get_set_self]
      apply BitVec.eq_of_toNat_eq
      rw [bv_mul64_hi_toNat, hrax2, hrdx2]
      have hx32 : (((vm.getReg dst.val.toUInt8).toUInt32.toBitVec).setWidth 64).toNat =
          (vm.getReg dst.val.toUInt8).toUInt32.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (vm.getReg dst.val.toUInt8).toUInt32.toBitVec.isLt (by decide))]
        rfl
      rw [hx32]
      change ((vm.getReg dst.val.toUInt8).toUInt32.toNat * m.toNat) / 2 ^ 64 =
        (((vm.getReg dst.val.toUInt8).toUInt32 / d).toUInt64).toBitVec.toNat
      rw [hsound, UInt32.toBitVec_toUInt64, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_trans ((vm.getReg dst.val.toUInt8).toUInt32 / d).toBitVec.isLt (by omega))]
      exact (UInt32.toNat_div ..).symm

end ConstDivProofs

#trjitt_verify_axioms x64Spec_emitX64ConstUdiv64Plan
#trjitt_verify_axioms x64Spec_emitX64ConstUdiv32Plan

end Trjitt.Backend.X64Proofs
