import Trjitt.Backend.X64ConstDivProofs

/-!
# Single-Source Zen 5 `MacroKind` Proofs (`Trjitt.Backend.X64MacroProofs`)

Pure-kernel (`0 sorry`, `0 bv_decide`, `0 native_decide`, `0` mirror emitters, strictly standard
Lean axioms `[propext, Classical.choice, Quot.sound]` gated by `#trjitt_verify_axioms`)
`ZellicX86` `X64StepSpec` proofs directly on `X64EmitOps.emitX64MacroStraightLine`,
`X64EmitOps.emitX64MacroCuRefund`, `X64EmitOps.emitX64Cmp64Imm`, and `X64EmitOps.emitX64Cmp64Reg`,
certifying all 16 pure-register/flag `MacroKind`s (`.rot64Imm`, `.rot32Imm`, `.leaImm64`,
`.shiftAdd64`, `.zextShift64`, `.sextShift64`, `.ubfx64`, `.csel64`, `.boolCset64`,
`.satSub64`, `.uMin64`, `.uMax64`, `.u128Add`, `.u128Sub`, `.constUdiv64`, `.constUdiv32`).
Memory-pair and 256-bit `Pubkey` macros (`.winLoadPair64`, `.winStorePair64`, `.pubkeyEqBranch`)
are certified in `Trjitt.Backend.X64MemCallProofs`.
-/

namespace Trjitt.Backend.X64Proofs

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.ConstDiv
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit

/-! ## 1. Reusable `Fin 10`, Flag-Preserving Step, Compare, & Branchless CU-Refund Lemmas -/

section MacroHelpers

theorem fin10_toUInt8_toNat (r : Fin 10) : r.val.toUInt8.toNat = r.val := by
  simp only [Nat.toUInt8, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)

theorem fin10_not_ge10 (r : Fin 10) : ¬ (r.val.toUInt8.toNat ≥ 10) := by
  rw [fin10_toUInt8_toNat]; omega

theorem fin10_lt10 (r : Fin 10) : r.val.toUInt8.toNat < 10 := by
  rw [fin10_toUInt8_toNat]; exact r.isLt

theorem hostRegOf_fin10 (r : Fin 10) : hostRegOf r.val.toUInt8 = hostReg r := by
  unfold hostRegOf
  simp only [fin10_lt10 r, ↓reduceDIte]
  congr 1; exact Fin.ext (fin10_toUInt8_toNat r)

theorem fin10_u8_beq_iff (a b : Fin 10) : (a.val.toUInt8 == b.val.toUInt8) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : a.val.toUInt8 ≠ b.val.toUInt8 := by
      intro heq; apply h; apply Fin.ext
      have := congrArg UInt8.toNat heq
      rw [fin10_toUInt8_toNat, fin10_toUInt8_toNat] at this; exact this
    simp [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

theorem hostReg_ne_rsp (r : Fin 10) : hostReg r ≠ rsp := by revert r; decide
theorem hostReg_ne_x64Cu (r : Fin 10) : hostReg r ≠ x64Cu := by revert r; decide
theorem hostReg_ne_rbp (r : Fin 10) : hostReg r ≠ rbp := by revert r; decide
theorem winHostReg_ne_rsp (slot : UInt8) : winHostReg slot ≠ rsp := by
  unfold winHostReg
  by_cases h0 : (slot == 0) = true
  · simp only [h0, ↓reduceIte]; decide
  · by_cases h1 : (slot == 1) = true
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]; decide
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]; decide
theorem winHostReg_ne_rax (slot : UInt8) : winHostReg slot ≠ rax := by
  unfold winHostReg
  by_cases h0 : (slot == 0) = true
  · simp only [h0, ↓reduceIte]; decide
  · by_cases h1 : (slot == 1) = true
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]; decide
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]; decide
theorem winHostReg_ne_r11 (slot : UInt8) : winHostReg slot ≠ r11 := by
  unfold winHostReg
  by_cases h0 : (slot == 0) = true
  · simp only [h0, ↓reduceIte]; decide
  · by_cases h1 : (slot == 1) = true
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]; decide
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]; decide
theorem winHostReg_ne_hostReg (slot : UInt8) (r : Fin 10) : winHostReg slot ≠ hostReg r := by
  unfold winHostReg; split
  · exact (hostReg_ne_rdx r).symm
  · split
    · exact (hostReg_ne_rcx r).symm
    · exact (hostReg_ne_rbp r).symm

theorem rflags_cond_rf_false (f : Rflags) (cc : X64Cond) :
    ({ f with rf := false } : Rflags).cond cc.code = f.cond cc.code := by
  cases cc <;> rfl

theorem rflags_cond_invertCond (f : Rflags) (cc : X64Cond) :
    f.cond (invertCond cc).code = !f.cond cc.code := by
  cases cc <;> simp [invertCond, X64Cond.code, Rflags.cond] <;>
    cases f.zf <;> cases f.cf <;> cases f.sf <;> cases f.of <;> rfl

/-- `CMOVcc r64, r64` with explicit `RFLAGS` preservation (`f' = { f with rf := false }`). -/
theorem step_cmovcc64rr_flags (prof : Profile) (s : State) (cc : X64Cond) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (cmovcc64rr cc dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add 4)
        (if s.cpu.rflags.cond cc.code then s.cpu.gpr.set dst (s.cpu.gpr.get src) else s.cpu.gpr)
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_cmovcc64rr prof.feat f cc dst src) ?_
  simp only [exec, Sem.cmovcc]
  trjitt_x86_req
  by_cases hc : s.cpu.rflags.cond cc.code = true
  · have hc' : ({ s.cpu.rflags with rf := false } : Rflags).cond cc.code = true := by
      rw [rflags_cond_rf_false]; exact hc
    simp only [hc, hc', ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [htf], by simp⟩, rfl⟩⟩
  · have hc' : ({ s.cpu.rflags with rf := false } : Rflags).cond cc.code = false := by
      rw [rflags_cond_rf_false]; exact Bool.eq_false_iff.mpr hc
    simp only [hc, hc', Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [htf], rfl⟩, rfl⟩⟩

/-- `MOV r64, r64` with explicit `RFLAGS` preservation (`f' = { f with rf := false }`). -/
theorem step_mov64rr_flags (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64rr dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add 3) (s.cpu.gpr.set dst (s.cpu.gpr.get src))
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64rr prof.feat f dst src) ?_
  trjitt_x86_req
  exact ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [htf], by simp⟩, rfl⟩⟩

/-- `MOV r32, imm32` with explicit `RFLAGS` preservation (`f' = { f with rf := false }`). -/
theorem step_mov32ri_flags (prof : Profile) (s : State) (dst : X64Reg) (imm : UInt32)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov32ri dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add (mov32ri dst imm).length)
        (s.cpu.gpr.set dst (imm.toBitVec.setWidth 64))
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov32ri prof.feat f dst imm) ?_
  have himm : BitVec.ofNat 32 imm.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp
  trjitt_x86_req
  exact ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [htf], by simp [himm]⟩, rfl⟩⟩

/-- `OR r64, r64` exposing exact `RFLAGS.ZF = (dst ||| src == 0#64)` for branchless `pubkeyEqBranch`. -/
theorem step_or64rr_zf (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64rr .or dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add 3)
        (s.cpu.gpr.set dst (s.cpu.gpr.get dst ||| s.cpu.gpr.get src))
        (fun f' => f'.zf = ((s.cpu.gpr.get dst ||| s.cpu.gpr.get src) == 0#64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64rr prof.feat f .or dst src) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], by simp⟩, ?_⟩⟩
  simp [Rflags.arith]

theorem isPrefix_emitLea64Disp (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    CodeBuf.IsPrefix b.bytes (emitLea64Disp b dst base disp).bytes := by
  rw [emitLea64Disp_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitLea64Sib (b : CodeBuf) (dst base idx : X64Reg) (sc : Fin 4) (disp : Int32) :
    CodeBuf.IsPrefix b.bytes (emitLea64Sib b dst base idx sc disp).bytes := by
  rw [emitLea64Sib_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitCmovcc64rr (b : CodeBuf) (cc : X64Cond) (dst src : X64Reg) :
    CodeBuf.IsPrefix b.bytes (emitCmovcc64rr b cc dst src).bytes := by
  rw [emitCmovcc64rr_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitSetcc8r (b : CodeBuf) (cc : X64Cond) (dst : X64Reg) :
    CodeBuf.IsPrefix b.bytes (emitSetcc8r b cc dst).bytes := by
  rw [emitSetcc8r_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitMovzx8_64 (b : CodeBuf) (dst src : X64Reg) :
    CodeBuf.IsPrefix b.bytes (emitMovzx8_64 b dst src).bytes := by
  rw [emitMovzx8_64_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitMovzx16_64 (b : CodeBuf) (dst src : X64Reg) :
    CodeBuf.IsPrefix b.bytes (emitMovzx16_64 b dst src).bytes := by
  rw [emitMovzx16_64_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitAlu32rr (b : CodeBuf) (op : X64AluOp) (dst src : X64Reg) :
    CodeBuf.IsPrefix b.bytes (emitAlu32rr b op dst src).bytes := by
  rw [emitAlu32rr_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitAlu64ri32 (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32) :
    CodeBuf.IsPrefix b.bytes (emitAlu64ri32 b op dst imm).bytes := by
  rw [emitAlu64ri32_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitMov32ri (b : CodeBuf) (dst : X64Reg) (imm : UInt32) :
    CodeBuf.IsPrefix b.bytes (emitMov32ri b dst imm).bytes := by
  rw [emitMov32ri_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitRor64ri8 (b : CodeBuf) (dst : X64Reg) (imm : UInt8) :
    CodeBuf.IsPrefix b.bytes (emitRor64ri8 b dst imm).bytes := by
  rw [emitRor64ri8_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitRor32ri8 (b : CodeBuf) (dst : X64Reg) (imm : UInt8) :
    CodeBuf.IsPrefix b.bytes (emitRor32ri8 b dst imm).bytes := by
  rw [emitRor32ri8_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitAdc64rr (b : CodeBuf) (dst src : X64Reg) :
    CodeBuf.IsPrefix b.bytes (emitAdc64rr b dst src).bytes := by
  rw [emitAdc64rr_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitSbb64rr (b : CodeBuf) (dst src : X64Reg) :
    CodeBuf.IsPrefix b.bytes (emitSbb64rr b dst src).bytes := by
  rw [emitSbb64rr_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitLoadGuestReg_fin10 (b : CodeBuf) (dst : X64Reg) (src : Fin 10) :
    CodeBuf.IsPrefix b.bytes (emitLoadGuestReg b dst src.val.toUInt8).bytes := by
  unfold emitLoadGuestReg
  simp only [fin10_lt10 src, ↓reduceIte, hostRegOf_fin10]
  split
  · exact CodeBuf.IsPrefix.refl _
  · exact isPrefix_emitMov64rr _ _ _

theorem isPrefix_emitX64Cmp64Imm_fin10 (b : CodeBuf) (cond : JmpCond) (lhs : Fin 10) (imm : Int32) :
    CodeBuf.IsPrefix b.bytes (emitX64Cmp64Imm b cond lhs.val.toUInt8 imm).bytes := by
  unfold emitX64Cmp64Imm resolveGuestSrc
  simp only [fin10_lt10 lhs, ↓reduceIte, hostRegOf_fin10]
  cases cond with
  | set => rw [emitTest64ri32_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
  | eq | ne | gt | ge | lt | le | sgt | sge | slt | sle =>
    dsimp only
    split
    · rw [emitTest64rr_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
    · rw [emitAlu64ri32_bytes]; exact CodeBuf.isPrefix_pushBytes _ _

theorem isPrefix_emitX64Cmp64Reg_fin10 (b : CodeBuf) (cond : JmpCond) (lhs rhs : Fin 10) :
    CodeBuf.IsPrefix b.bytes (emitX64Cmp64Reg b cond lhs.val.toUInt8 rhs.val.toUInt8).bytes := by
  unfold emitX64Cmp64Reg
  simp only [fin10_lt10 lhs, fin10_lt10 rhs, decide_true, Bool.and_true, ↓reduceIte, hostRegOf_fin10]
  cases cond with
  | set => rw [emitTest64rr_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
  | eq | ne | gt | ge | lt | le | sgt | sge | slt | sle =>
    exact isPrefix_emitAlu64rr _ _ _ _

theorem isPrefix_emitX64MacroCuRefund (b : CodeBuf) (tmp : X64Reg) (cc : X64Cond) (cuT cuA : UInt8) :
    CodeBuf.IsPrefix b.bytes (emitX64MacroCuRefund b tmp cc cuT cuA).bytes := by
  dsimp only [emitX64MacroCuRefund]
  by_cases h1 : (decodeMacroCuX64 cuT == decodeMacroCuX64 cuA) = true
  · simp only [h1, ↓reduceIte]; exact CodeBuf.IsPrefix.refl _
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : decodeMacroCuX64 cuT < decodeMacroCuX64 cuA
    · simp only [h2, ↓reduceIte]; exact (isPrefix_emitLea64Disp _ _ _ _).trans (isPrefix_emitCmovcc64rr _ _ _ _)
    · simp only [h2, ↓reduceIte]; exact (isPrefix_emitLea64Disp _ _ _ _).trans (isPrefix_emitCmovcc64rr _ _ _ _)

/-- Reusable frame builder for a pure (`proc`/`pkru`-preserving) step modifying a subset of `m`. -/
theorem x64Frame_of_stateAt_mask {feat : Features} {zones : ZoneMap} {m : UInt32}
    {s s' : State} {rip' : Addr} {g' : Gprs}
    (hst : StateAt s s' rip' g')
    (hreg : ∀ r : X64Reg, ((m &&& regBit r.val) == 0) = true → g'.get r = s.cpu.gpr.get r)
    (hflg : ((m &&& flagsBit) == 0) = false) :
    X64Frame feat zones m 0 s s' :=
  X64Frame.of_proc_eq hst.tf_false hst.pkru_eq hst.proc_eq
    (fun r hr => by rw [hst.gprs_eq]; exact hreg r hr)
    (fun h0 => by rw [h0] at hflg; cases hflg)

/-- Exact step count of `emitLoadGuestReg b dst src.val.toUInt8`. -/
def loadGuestRegSteps (dst : X64Reg) (src : Fin 10) : Nat :=
  if hostReg src == dst then 0 else 1

/-- **Single-Source `emitLoadGuestReg` Soundness (Preserving `RFLAGS`):**
    Executes `0` steps if `hostReg src == dst` else `1` `MOV` step, loading `src` into `dst`
    while preserving all `RFLAGS` condition bits and `CF`. -/
theorem x64Spec_emitLoadGuestReg_fin10 (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (dst : X64Reg) (src : Fin 10)
    (hem : EmittedAt b (emitLoadGuestReg b dst src.val.toUInt8) buf off) :
    X64StepSpec prof zones (loadGuestRegSteps dst src) (regBit dst.val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf)
      (fun s s' =>
        s'.cpu.rip = base.add (off + ((emitLoadGuestReg b dst src.val.toUInt8).bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        s'.cpu.gpr.get dst = s.cpu.gpr.get (hostReg src) ∧
        s'.cpu.rflags.cf = s.cpu.rflags.cf ∧
        ∀ cc : X64Cond, s'.cpu.rflags.cond cc.code = s.cpu.rflags.cond cc.code) := by
  unfold emitLoadGuestReg at hem ⊢
  unfold loadGuestRegSteps
  simp only [fin10_lt10 src, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  by_cases heq : (hostReg src == dst) = true
  · have hdeq : hostReg src = dst := beq_iff_eq.mp heq
    simp only [heq, ↓reduceIte] at hem ⊢
    refine ⟨fun s htf ⟨hrip, hload⟩ =>
      ExecSteps.zero ⟨(X64Frame.refl prof.feat zones s htf).weaken (z₂ := 0) (u32_zero_subset _) (by decide),
        by simpa [Nat.sub_self, addr_add_zero] using hrip, hload, by rw [hdeq], rfl, fun _ => rfl⟩⟩
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hem ⊢
    obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitMov64rr_bytes b dst (hostReg src))
    have hself : (((regBit dst.val ||| flagsBit) &&& regBit dst.val) == 0) = false :=
      (show ∀ d : X64Reg, (((regBit d.val ||| flagsBit) &&& regBit d.val) == 0) = false by decide) dst
    have hflm : (((regBit dst.val ||| flagsBit) &&& flagsBit) == 0) = false :=
      (show ∀ d : X64Reg, (((regBit d.val ||| flagsBit) &&& flagsBit) == 0) = false by decide) dst
    refine ⟨fun s htf ⟨hrip, hload⟩ =>
      (step_mov64rr_flags prof s dst (hostReg src) htf (by rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl)).mono
        fun s' ⟨hst, hfl⟩ => ?_⟩
    have hfr : X64Frame prof.feat zones (regBit dst.val ||| flagsBit) 0 s s' :=
      x64Frame_of_stateAt_mask hst
        (fun r hr => by
          have hne : dst ≠ r := fun h => by subst h; rw [hself] at hr; cases hr
          exact gprs_get_set_ne s.cpu.gpr hne _)
        hflm
    refine ⟨hfr, ?_, x64Frame_preserve_loadedX64_pure hfr hload, ?_, ?_, ?_⟩
    · rw [hst.rip_eq, hrip, addr_add_add, hsz]; rfl
    · rw [hst.gprs_eq, gprs_get_set_self]
    · rw [hfl]
    · intro cc; rw [hfl, rflags_cond_rf_false]

/-- Exact step count of `emitX64MacroCuRefund`. -/
def macroCuRefundSteps (cuTaken cuAlt : UInt8) : Nat :=
  if decodeMacroCuX64 cuTaken == decodeMacroCuX64 cuAlt then 0 else 2

/-- Exact CU refund added to `x64Cu` (`r15`) after block-header pre-deduction of `max(ct, ca)`. -/
def macroCuRefundVal (cuTaken cuAlt : UInt8) (taken : Bool) : Nat :=
  let ct := decodeMacroCuX64 cuTaken
  let ca := decodeMacroCuX64 cuAlt
  if taken then max ct ca - ct else max ct ca - ca

private theorem int32_ofNat_small_sext64 (n : Nat) (hlt : n < 256) :
    (Int32.ofInt (n : Int)).toBitVec.signExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have htoNat : (Int32.ofInt (n : Int)).toBitVec.toNat = n := by
    change (BitVec.ofInt 32 (n : Int)).toNat = n
    rw [BitVec.toNat_ofInt]
    have hmod : (n : Int) % ((2 ^ 32 : Nat) : Int) = (n : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]; exact Int.toNat_natCast n
  have hmsb : (Int32.ofInt (n : Int)).toBitVec.msb = false := by
    rw [BitVec.msb_eq_toInt, BitVec.toInt, htoNat]
    have hlt2 : 2 * n < 2 ^ 32 := by omega
    simp only [hlt2, ↓reduceIte]; exact decide_eq_false (by omega)
  rw [BitVec.toNat_signExtend, hmsb]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, BitVec.toNat_setWidth, htoNat,
             BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

/-- **Single-Source Universal `emitX64MacroCuRefund` Soundness (`LEA tmp, [r15 + diff]; CMOVcc r15, tmp`):**
    Proves directly on `X64EmitOps.emitX64MacroCuRefund` that for ANY `tmp ≠ x64Cu` (`rax`/`rcx`)
    and ANY `cuTaken, cuAlt : UInt8`, executing `0` or `2` host instructions refunds the exact
    `macroCuRefundVal cuTaken cuAlt (s.cpu.rflags.cond ccTaken.code)` into `x64Cu`, while preserving
    `RFLAGS.cf`, all `RFLAGS.cond`, and ALL other registers (including every guest register `r0..r9`)! -/
theorem x64Spec_emitX64MacroCuRefund (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (tmp : X64Reg) (htmp_ne : tmp ≠ x64Cu) (ccTaken : X64Cond) (cuTaken cuAlt : UInt8)
    (hem : EmittedAt b (emitX64MacroCuRefund b tmp ccTaken cuTaken cuAlt) buf off) :
    X64StepSpec prof zones (macroCuRefundSteps cuTaken cuAlt) (regBit tmp.val ||| regBit x64Cu.val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf)
      (fun s s' =>
        s'.cpu.rip = base.add (off + ((emitX64MacroCuRefund b tmp ccTaken cuTaken cuAlt).bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        s'.cpu.rflags.cf = s.cpu.rflags.cf ∧
        (∀ cc : X64Cond, s'.cpu.rflags.cond cc.code = s.cpu.rflags.cond cc.code) ∧
        s'.cpu.gpr.get x64Cu =
          s.cpu.gpr.get x64Cu + BitVec.ofNat 64 (macroCuRefundVal cuTaken cuAlt (s.cpu.rflags.cond ccTaken.code))) := by
  unfold emitX64MacroCuRefund at hem ⊢
  unfold macroCuRefundSteps macroCuRefundVal
  generalize hct : decodeMacroCuX64 cuTaken = ct at hem ⊢
  generalize hca : decodeMacroCuX64 cuAlt = ca at hem ⊢
  have hct_lt : ct < 256 := by
    rw [← hct]; unfold decodeMacroCuX64
    by_cases h0 : (cuTaken == 0) = true
    · simp only [h0, ↓reduceIte]; omega
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact cuTaken.toBitVec.isLt
  have hca_lt : ca < 256 := by
    rw [← hca]; unfold decodeMacroCuX64
    by_cases h0 : (cuAlt == 0) = true
    · simp only [h0, ↓reduceIte]; omega
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact cuAlt.toBitVec.isLt
  have hmask_tmp : (((regBit tmp.val ||| regBit x64Cu.val ||| flagsBit) &&& regBit tmp.val) == 0) = false :=
    (show ∀ t : X64Reg, (((regBit t.val ||| regBit x64Cu.val ||| flagsBit) &&& regBit t.val) == 0) = false by decide) tmp
  have hmask_cu : (((regBit tmp.val ||| regBit x64Cu.val ||| flagsBit) &&& regBit x64Cu.val) == 0) = false :=
    (show ∀ t : X64Reg, (((regBit t.val ||| regBit x64Cu.val ||| flagsBit) &&& regBit x64Cu.val) == 0) = false by decide) tmp
  have hmask_fl : (((regBit tmp.val ||| regBit x64Cu.val ||| flagsBit) &&& flagsBit) == 0) = false :=
    (show ∀ t : X64Reg, (((regBit t.val ||| regBit x64Cu.val ||| flagsBit) &&& flagsBit) == 0) = false by decide) tmp
  have mkTwo : ∀ (diff : Nat), diff < 256 → ∀ (ccRef : X64Cond),
      EmittedAt b (emitCmovcc64rr (emitLea64Disp b tmp x64Cu (Int32.ofInt diff)) ccRef x64Cu tmp) buf off →
      X64StepSpec prof zones 2 (regBit tmp.val ||| regBit x64Cu.val ||| flagsBit) 0
        (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf)
        (fun s s' =>
          s'.cpu.rip = base.add (off + ((emitCmovcc64rr (emitLea64Disp b tmp x64Cu (Int32.ofInt diff)) ccRef x64Cu tmp).bytes.size - b.bytes.size)) ∧
          CodeBuf.LoadedX64 prof.feat s' base buf ∧
          s'.cpu.rflags.cf = s.cpu.rflags.cf ∧
          (∀ cc : X64Cond, s'.cpu.rflags.cond cc.code = s.cpu.rflags.cond cc.code) ∧
          s'.cpu.gpr.get x64Cu =
            s.cpu.gpr.get x64Cu + BitVec.ofNat 64 (if s.cpu.rflags.cond ccRef.code then diff else 0)) := by
    intro diff hdiff ccRef hem2
    let b1 := emitLea64Disp b tmp x64Cu (Int32.ofInt diff)
    let b2 := emitCmovcc64rr b1 ccRef x64Cu tmp
    have hp1 := isPrefix_emitLea64Disp b tmp x64Cu (Int32.ofInt diff)
    have hp2 := isPrefix_emitCmovcc64rr b1 ccRef x64Cu tmp
    obtain ⟨hem1, hemR⟩ := emittedAt_split hp1.1 hp2 hem2
    have hsz : b2.bytes.size - b.bytes.size = (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size) := by
      have h1 : b.bytes.size ≤ b1.bytes.size := hp1.1
      have h2 : b1.bytes.size ≤ b2.bytes.size := hp2.1
      omega
    refine ⟨fun s htf ⟨hrip, hload⟩ => ?_⟩
    obtain ⟨hb1, hd1⟩ := hem1.to_bytesAt hload (emitLea64Disp_bytes b tmp x64Cu (Int32.ofInt diff))
    refine ExecSteps.trans (n1 := 1) (n2 := 1)
      (step_lea64Disp prof s tmp x64Cu (Int32.ofInt diff) htf (by rw [hrip]; exact hb1)) fun s1 ⟨hst1, hfl1⟩ => ?_
    have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
    obtain ⟨hb2, hd2⟩ := hemR.to_bytesAt hload1 (emitCmovcc64rr_bytes b1 ccRef x64Cu tmp)
    have hrip1 : s1.cpu.rip = base.add (off + (b1.bytes.size - b.bytes.size)) := by
      rw [hst1.rip_eq, hrip, addr_add_add, hd1]
    refine (step_cmovcc64rr_flags prof s1 ccRef x64Cu tmp hst1.tf_false (by rw [hrip1]; exact hb2)).mono
      fun s2 ⟨hst2, hfl2⟩ => ?_
    have hst12 := hst1.trans hst2
    have hfr : X64Frame prof.feat zones (regBit tmp.val ||| regBit x64Cu.val ||| flagsBit) 0 s s2 :=
      x64Frame_of_stateAt_mask hst12
        (fun r hr => by
          have hneT : tmp ≠ r := fun h => by subst h; rw [hmask_tmp] at hr; cases hr
          have hneC : x64Cu ≠ r := fun h => by subst h; rw [hmask_cu] at hr; cases hr
          by_cases hc : s1.cpu.rflags.cond ccRef.code = true
          · simp only [hc, ↓reduceIte, gprs_get_set_ne _ hneC, hst1.gprs_eq, gprs_get_set_ne _ hneT]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, hst1.gprs_eq, gprs_get_set_ne _ hneT])
        hmask_fl
    have hcEq : s1.cpu.rflags.cond ccRef.code = s.cpu.rflags.cond ccRef.code := by
      rw [hfl1, rflags_cond_rf_false]
    refine ⟨hfr, ?_, x64Frame_preserve_loadedX64_pure hfr hload, ?_, ?_, ?_⟩
    · have hd2_4 : b2.bytes.size - b1.bytes.size = 4 := hd2
      rw [hst2.rip_eq, hrip1, addr_add_add, hsz, hd2_4, Nat.add_assoc]
    · rw [hfl2, hfl1]
    · intro cc; rw [hfl2, hfl1, rflags_cond_rf_false, rflags_cond_rf_false]
    · rw [hst2.gprs_eq, hcEq]
      cases hcond : s.cpu.rflags.cond ccRef.code
      · simp only [Bool.false_eq_true, ↓reduceIte, hst1.gprs_eq, gprs_get_set_ne _ htmp_ne]
        exact (BitVec.add_zero _).symm
      · simp only [↓reduceIte, gprs_get_set_self, hst1.gprs_eq, int32_ofNat_small_sext64 diff hdiff]
  by_cases heq : (ct == ca) = true
  · have hctca : ct = ca := beq_iff_eq.mp heq
    simp only [heq, ↓reduceIte] at hem ⊢
    refine ⟨fun s htf ⟨hrip, hload⟩ =>
      ExecSteps.zero ⟨(X64Frame.refl prof.feat zones s htf).weaken (z₂ := 0) (u32_zero_subset _) (by decide),
        by simpa [Nat.sub_self, addr_add_zero] using hrip, hload, rfl, fun _ => rfl, ?_⟩⟩
    have hz : (if s.cpu.rflags.cond ccTaken.code = true then max ct ca - ct else max ct ca - ca) = 0 := by
      rw [hctca]; cases s.cpu.rflags.cond ccTaken.code <;> simp
    rw [hz]; exact (BitVec.add_zero _).symm
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hem ⊢
    by_cases hlt : ct < ca
    · simp only [hlt, ↓reduceIte] at hem ⊢
      have hint : ((ca : Int) - (ct : Int)) = ((ca - ct : Nat) : Int) := by omega
      rw [hint] at hem ⊢
      refine (mkTwo (ca - ct) (by omega) ccTaken hem).conseq (fun _ p => p) ?_
      intro s s' _ _ _ ⟨hrip', hload', hcf', hcond', hcu'⟩
      refine ⟨hrip', hload', hcf', hcond', ?_⟩
      rw [hcu']; congr 2
      have hmax : max ct ca = ca := Nat.max_eq_right (by omega)
      rw [hmax, Nat.sub_self]
    · simp only [hlt, ↓reduceIte] at hem ⊢
      have hint : ((ct : Int) - (ca : Int)) = ((ct - ca : Nat) : Int) := by omega
      rw [hint] at hem ⊢
      refine (mkTwo (ct - ca) (by omega) (invertCond ccTaken) hem).conseq (fun _ p => p) ?_
      intro s s' _ _ _ ⟨hrip', hload', hcf', hcond', hcu'⟩
      refine ⟨hrip', hload', hcf', hcond', ?_⟩
      rw [hcu', rflags_cond_invertCond]; congr 2
      have hmax : max ct ca = ct := Nat.max_eq_left (by omega)
      rw [hmax, Nat.sub_self]
      cases s.cpu.rflags.cond ccTaken.code <;> rfl

/-- **Single-Source `emitX64Cmp64Imm` Soundness (Including `imm == 0 → TEST r, r` & `.set → TEST`):**
    Proves directly on `X64EmitOps.emitX64Cmp64Imm` for any guest `lhs : Fin 10` and `imm : Int32`
    that 1 host instruction sets `RFLAGS.cond (jmpCondToX64 cond).code = evalJcc64 cond lhs (sext32To64 imm)`
    while preserving EVERY GPR! -/
theorem x64Spec_emitX64Cmp64Imm_fin10 (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (cond : JmpCond) (lhs : Fin 10) (imm : Int32)
    (hem : EmittedAt b (emitX64Cmp64Imm b cond lhs.val.toUInt8 imm) buf off) :
    X64StepSpec prof zones 1 flagsBit 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off + ((emitX64Cmp64Imm b cond lhs.val.toUInt8 imm).bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel vm s' ∧
        s'.cpu.rflags.cond (jmpCondToX64 cond).code =
          evalJcc64 cond (vm.getReg lhs.val.toUInt8) (sext32To64 imm)) := by
  unfold emitX64Cmp64Imm resolveGuestSrc at hem ⊢
  simp only [fin10_lt10 lhs, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  cases cond with
  | set =>
    obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitTest64ri32_bytes b (hostReg lhs) imm)
    refine ⟨fun s htf ⟨hrip, hload, hrel⟩ =>
      (step_test64ri32 prof s (hostReg lhs) imm htf (by rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl)).mono
        fun s' ⟨hst, af, hfl⟩ => ?_⟩
    have hfr : X64Frame prof.feat zones flagsBit 0 s s' :=
      x64Frame_of_stateAt_mask hst (fun _ _ => rfl) (by decide)
    refine ⟨hfr, ?_, x64Frame_preserve_loadedX64_pure hfr hload,
            ⟨hst.tf_false, hrel.2.1, fun i => by rw [hst.gprs_eq]; exact hrel.2.2 i⟩, ?_⟩
    · rw [hst.rip_eq, hrip, addr_add_add, hsz]; rfl
    · rw [hfl, hrel.2.2 lhs, ← sext32To64_toBitVec]
      simp only [jmpCondToX64, X64Cond.code, Rflags.cond, Rflags.arith, evalJcc64]
      have hne : (((vm.getReg lhs.val.toUInt8).toBitVec &&& (sext32To64 imm).toBitVec) == 0) =
          (vm.getReg lhs.val.toUInt8 &&& sext32To64 imm == 0) := by
        rw [← UInt64.toBitVec_and]
        by_cases h : vm.getReg lhs.val.toUInt8 &&& sext32To64 imm = 0
        · rw [h]; rfl
        · have hbv : (vm.getReg lhs.val.toUInt8 &&& sext32To64 imm).toBitVec ≠ (0 : BitVec 64) :=
            fun hb => h (UInt64.eq_of_toBitVec_eq hb)
          rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hbv]
      exact congrArg (!·) hne
  | eq | ne | gt | ge | lt | le | sgt | sge | slt | sle =>
    have hns : ∀ c, c ≠ JmpCond.set → True := fun _ _ => trivial
    by_cases hi0 : (imm == 0) = true
    · have hi0' : imm = 0 := beq_iff_eq.mp hi0
      subst hi0'
      simp only [beq_self_eq_true, ↓reduceIte] at hem ⊢
      obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitTest64rr_bytes b (hostReg lhs) (hostReg lhs))
      refine ⟨fun s htf ⟨hrip, hload, hrel⟩ =>
        (step_test64rr prof s (hostReg lhs) (hostReg lhs) htf (by rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl)).mono
          fun s' ⟨hst, af, hfl⟩ => ?_⟩
      have hfr : X64Frame prof.feat zones flagsBit 0 s s' :=
        x64Frame_of_stateAt_mask hst (fun _ _ => rfl) (by decide)
      refine ⟨hfr, ?_, x64Frame_preserve_loadedX64_pure hfr hload,
              ⟨hst.tf_false, hrel.2.1, fun i => by rw [hst.gprs_eq]; exact hrel.2.2 i⟩, ?_⟩
      · rw [hst.rip_eq, hrip, addr_add_add, hsz]; rfl
      · rw [hfl, hrel.2.2 lhs]
        have hsext0 : sext32To64 0 = 0 := rfl
        rw [hsext0]
        exact test_self_rflags_cond_eq_evalJcc64_zero _ (by decide) (vm.getReg lhs.val.toUInt8)
          { s.cpu.rflags with rf := false } af
    · simp only [hi0, Bool.false_eq_true, ↓reduceIte] at hem ⊢
      obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitAlu64ri32_bytes b .cmp (hostReg lhs) imm)
      refine ⟨fun s htf ⟨hrip, hload, hrel⟩ =>
        (step_cmp64ri32 prof s (hostReg lhs) imm htf (by rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl)).mono
          fun s' ⟨hst, hfl⟩ => ?_⟩
      have hfr : X64Frame prof.feat zones flagsBit 0 s s' :=
        x64Frame_of_stateAt_mask hst (fun _ _ => rfl) (by decide)
      refine ⟨hfr, ?_, x64Frame_preserve_loadedX64_pure hfr hload,
              ⟨hst.tf_false, hrel.2.1, fun i => by rw [hst.gprs_eq]; exact hrel.2.2 i⟩, ?_⟩
      · rw [hst.rip_eq, hrip, addr_add_add, hsz]
      · rw [hfl, hrel.2.2 lhs, ← sext32To64_toBitVec]
        exact rflags_cond_eq_evalJcc64 _ (by decide) (vm.getReg lhs.val.toUInt8) (sext32To64 imm)
          { s.cpu.rflags with rf := false }

/-- **Single-Source `emitX64Cmp64Reg` Soundness:**
    Proves directly on `X64EmitOps.emitX64Cmp64Reg` for guest `lhs, rhs : Fin 10` that 1 host
    instruction sets `RFLAGS.cond (jmpCondToX64 cond).code = evalJcc64 cond lhs rhs` while
    preserving EVERY GPR! -/
theorem x64Spec_emitX64Cmp64Reg_fin10 (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (cond : JmpCond) (lhs rhs : Fin 10)
    (hem : EmittedAt b (emitX64Cmp64Reg b cond lhs.val.toUInt8 rhs.val.toUInt8) buf off) :
    X64StepSpec prof zones 1 flagsBit 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off + ((emitX64Cmp64Reg b cond lhs.val.toUInt8 rhs.val.toUInt8).bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel vm s' ∧
        s'.cpu.rflags.cond (jmpCondToX64 cond).code =
          evalJcc64 cond (vm.getReg lhs.val.toUInt8) (vm.getReg rhs.val.toUInt8)) := by
  unfold emitX64Cmp64Reg at hem ⊢
  simp only [fin10_lt10 lhs, fin10_lt10 rhs, decide_true, Bool.and_true, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  cases cond with
  | set =>
    obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitTest64rr_bytes b (hostReg lhs) (hostReg rhs))
    refine ⟨fun s htf ⟨hrip, hload, hrel⟩ =>
      (step_test64rr prof s (hostReg lhs) (hostReg rhs) htf (by rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl)).mono
        fun s' ⟨hst, af, hfl⟩ => ?_⟩
    have hfr : X64Frame prof.feat zones flagsBit 0 s s' :=
      x64Frame_of_stateAt_mask hst (fun _ _ => rfl) (by decide)
    refine ⟨hfr, ?_, x64Frame_preserve_loadedX64_pure hfr hload,
            ⟨hst.tf_false, hrel.2.1, fun i => by rw [hst.gprs_eq]; exact hrel.2.2 i⟩, ?_⟩
    · rw [hst.rip_eq, hrip, addr_add_add, hsz]; rfl
    · rw [hfl, hrel.2.2 lhs, hrel.2.2 rhs]
      simp only [jmpCondToX64, X64Cond.code, Rflags.cond, Rflags.arith, evalJcc64]
      have hne : (((vm.getReg lhs.val.toUInt8).toBitVec &&& (vm.getReg rhs.val.toUInt8).toBitVec) == 0) =
          (vm.getReg lhs.val.toUInt8 &&& vm.getReg rhs.val.toUInt8 == 0) := by
        rw [← UInt64.toBitVec_and]
        by_cases h : vm.getReg lhs.val.toUInt8 &&& vm.getReg rhs.val.toUInt8 = 0
        · rw [h]; rfl
        · have hbv : (vm.getReg lhs.val.toUInt8 &&& vm.getReg rhs.val.toUInt8).toBitVec ≠ (0 : BitVec 64) :=
            fun hb => h (UInt64.eq_of_toBitVec_eq hb)
          rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hbv]
      exact congrArg (!·) hne
  | eq | ne | gt | ge | lt | le | sgt | sge | slt | sle =>
    obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitAlu64rr_bytes b .cmp (hostReg lhs) (hostReg rhs))
    refine ⟨fun s htf ⟨hrip, hload, hrel⟩ =>
      (step_cmp64rr prof s (hostReg lhs) (hostReg rhs) htf (by rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl)).mono
        fun s' ⟨hst, hfl⟩ => ?_⟩
    have hfr : X64Frame prof.feat zones flagsBit 0 s s' :=
      x64Frame_of_stateAt_mask hst (fun _ _ => rfl) (by decide)
    refine ⟨hfr, ?_, x64Frame_preserve_loadedX64_pure hfr hload,
            ⟨hst.tf_false, hrel.2.1, fun i => by rw [hst.gprs_eq]; exact hrel.2.2 i⟩, ?_⟩
    · rw [hst.rip_eq, hrip, addr_add_add, hsz]; rfl
    · rw [hfl, hrel.2.2 lhs, hrel.2.2 rhs]
      exact rflags_cond_eq_evalJcc64 _ (by decide) (vm.getReg lhs.val.toUInt8) (vm.getReg rhs.val.toUInt8)
        { s.cpu.rflags with rf := false }

end MacroHelpers

/-! ## 2. Direct Single-Source Proofs for Pure-Register & Flag `MacroKind`s (1–16 of 19) -/

section MacroKinds1To16

/-! ### 2.1 `.rot64Imm` & `.rot32Imm` (`ROR`) -/

/-- **Macro 1/19 (`.rot64Imm`) Soundness:** Directly certifies `emitX64MacroStraightLine ... .rot64Imm`
    computing exact `evalRotl64 (vm.getReg src) arg0.toNat` via native `ROR r64, imm8`. -/
theorem x64Spec_macro_rot64Imm (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (cuT cuA : UInt8) (dst src : Fin 10) (r2 r3 : UInt8) (arg0 arg1 : UInt32)
    (hem : EmittedAt b (emitX64MacroStraightLine b .rot64Imm cuT cuA dst.val.toUInt8 src.val.toUInt8 r2 r3 arg0 arg1).1 buf off) :
    ∃ k, X64StepSpec prof zones k (regBit (hostReg dst).val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off + ((emitX64MacroStraightLine b .rot64Imm cuT cuA dst.val.toUInt8 src.val.toUInt8 r2 r3 arg0 arg1).1.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8 (evalRotl64 (vm.getReg src.val.toUInt8) arg0.toNat)) s') := by
  dsimp only [emitX64MacroStraightLine] at hem ⊢
  simp only [fin10_not_ge10 dst, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  let b1 := emitLoadGuestReg b (hostReg dst) src.val.toUInt8
  let k := arg0.toNat % 64
  let rorAmt := ((64 - k) % 64).toUInt8
  have hp01 := isPrefix_emitLoadGuestReg_fin10 b (hostReg dst) src
  by_cases h0 : (rorAmt == 0) = true
  · have hk0 : k = 0 := by
      have hr0 : rorAmt.toNat = 0 := by rw [beq_iff_eq.mp h0]; rfl
      have : rorAmt.toNat = (64 - k) % 64 := by
        simp only [rorAmt, Nat.toUInt8, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      omega
    have hval0 : evalRotl64 (vm.getReg src.val.toUInt8) arg0.toNat = vm.getReg src.val.toUInt8 := by
      unfold evalRotl64
      have hk0' : arg0.toNat % 64 = 0 := hk0
      simp only [hk0', Nat.sub_zero, Nat.mod_self]
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      simp
    have h0' : ((((64 - arg0.toNat % 64) % 64).toUInt8) == 0) = true := h0
    simp only [h0', ↓reduceIte] at hem ⊢
    refine ⟨loadGuestRegSteps (hostReg dst) src,
      (x64Spec_emitLoadGuestReg_fin10 prof zones b buf base off (hostReg dst) src hem).conseq
        (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_⟩
    intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst, _, _⟩
    refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
      (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
    rw [hdst, hrel.2.2 src, hval0]
  · have hkPos : 1 ≤ k ∧ k < 64 := by
      have hrNe : rorAmt.toNat ≠ 0 := fun hz =>
        h0 (beq_iff_eq.mpr (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz)))
      have : rorAmt.toNat = (64 - k) % 64 := by
        simp only [rorAmt, Nat.toUInt8, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      omega
    have h0' : ((((64 - arg0.toNat % 64) % 64).toUInt8) == 0) = false := Bool.eq_false_iff.mpr h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte] at hem ⊢
    have hp12 := isPrefix_emitRor64ri8 b1 (hostReg dst) rorAmt
    obtain ⟨hem1, hem2⟩ := emittedAt_split hp01.1 hp12 hem
    let d1 := b1.bytes.size - b.bytes.size
    let d2 := (emitRor64ri8 b1 (hostReg dst) rorAmt).bytes.size - b1.bytes.size
    have hszTot : (emitRor64ri8 b1 (hostReg dst) rorAmt).bytes.size - b.bytes.size = d1 + d2 := by
      have h1 : b.bytes.size ≤ b1.bytes.size := hp01.1
      have h2 : b1.bytes.size ≤ (emitRor64ri8 b1 (hostReg dst) rorAmt).bytes.size := hp12.1
      dsimp only [d1, d2]; omega
    have hs1 := x64Spec_emitLoadGuestReg_fin10 prof zones b buf base off (hostReg dst) src hem1
    obtain ⟨hsl2, hsz2⟩ := hem2.to_sliceAt (emitRor64ri8_bytes b1 (hostReg dst) rorAmt)
    have hs2 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off + d1) (bs := ror64ri8 (hostReg dst) rorAmt)
      (valFn := fun s => (s.cpu.gpr.get (hostReg dst)).rotateRight (rorAmt.toNat % 64))
      (fun s htf hb => (step_ror64ri8 prof s (hostReg dst) rorAmt htf hb).mono fun s' hst => hst) hsl2
    refine ⟨loadGuestRegSteps (hostReg dst) src + 1,
      x64StepSpec_weaken (z₂ := 0) (X64StepSpec.seq (hs1.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩)
        (fun _ _ _ _ _ p => p)) hs2
        (fun _ _ _ _ _ ⟨hrip1, hload1, _⟩ => ⟨hrip1, hload1⟩) ?_) (u32_self_subset _) (by decide)⟩
    intro s s1 s2 _ ⟨_, _, hrel⟩ hf1 ⟨_, _, hd1v, _, _⟩ hf2 ⟨hrip2, hload2, hd2v⟩
    have hfr := (hf1.trans hf2).weaken (z₂ := 0) (u32_self_subset _) (by decide)
    have hrorMod : rorAmt.toNat % 64 = 64 - k := by
      simp only [rorAmt, Nat.toUInt8, UInt8.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hrotEq : (evalRotl64 (vm.getReg src.val.toUInt8) arg0.toNat).toBitVec =
        (vm.getReg src.val.toUInt8).toBitVec.rotateRight (64 - k) := by
      have harg : evalRotl64 (vm.getReg src.val.toUInt8) arg0.toNat =
          evalRotl64 (vm.getReg src.val.toUInt8) k := by
        unfold evalRotl64; simp only [k, Nat.mod_mod]
      rw [harg]; exact rotl64_eq_rotateRight (vm.getReg src.val.toUInt8) k hkPos.1 hkPos.2
    refine ⟨?_, hload2, x64SimRel_update_of_frame hrel hfr
      (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
    · rw [hrip2, hszTot, ← hsz2, Nat.add_assoc]
    · rw [hd2v, hd1v, hrel.2.2 src, hrorMod, ← hrotEq]

/-- **Macro 2/19 (`.rot32Imm`) Soundness:** Directly certifies `emitX64MacroStraightLine ... .rot32Imm`
    computing exact `evalRotl32 (vm.getReg src) arg0.toNat` via native `ROR r32, imm8`. -/
theorem x64Spec_macro_rot32Imm (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (cuT cuA : UInt8) (dst src : Fin 10) (r2 r3 : UInt8) (arg0 arg1 : UInt32)
    (hem : EmittedAt b (emitX64MacroStraightLine b .rot32Imm cuT cuA dst.val.toUInt8 src.val.toUInt8 r2 r3 arg0 arg1).1 buf off) :
    ∃ k, X64StepSpec prof zones k (regBit (hostReg dst).val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off + ((emitX64MacroStraightLine b .rot32Imm cuT cuA dst.val.toUInt8 src.val.toUInt8 r2 r3 arg0 arg1).1.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8 (evalRotl32 (vm.getReg src.val.toUInt8) arg0.toNat)) s') := by
  dsimp only [emitX64MacroStraightLine, resolveGuestSrc] at hem ⊢
  simp only [fin10_not_ge10 dst, fin10_lt10 src, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  let k := arg0.toNat % 32
  let rorAmt := ((32 - k) % 32).toUInt8
  by_cases h0 : (rorAmt == 0) = true
  · have hk0 : k = 0 := by
      have hr0 : rorAmt.toNat = 0 := by rw [beq_iff_eq.mp h0]; rfl
      have : rorAmt.toNat = (32 - k) % 32 := by
        simp only [rorAmt, Nat.toUInt8, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      omega
    have hval0 : (evalRotl32 (vm.getReg src.val.toUInt8) arg0.toNat).toBitVec =
        ((vm.getReg src.val.toUInt8).toBitVec.setWidth 32).setWidth 64 := by
      unfold evalRotl32
      have hk0' : arg0.toNat % 32 = 0 := hk0
      simp only [hk0', Nat.sub_zero, Nat.mod_self, UInt32.toBitVec_toUInt64]
      congr 1; apply BitVec.eq_of_toNat_eq; simp
    have h0' : ((((32 - arg0.toNat % 32) % 32).toUInt8) == 0) = true := h0
    have hne : ((((32 - arg0.toNat % 32) % 32).toUInt8) != 0) = false := by simp [bne, h0']
    simp only [h0', hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hem ⊢
    obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitMov32rr_bytes b (hostReg dst) (hostReg src))
    refine ⟨1, (x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off) (bs := mov32rr (hostReg dst) (hostReg src))
      (valFn := fun s => ((s.cpu.gpr.get (hostReg src)).setWidth 32).setWidth 64)
      (fun s htf hb => step_mov32rr prof s (hostReg dst) (hostReg src) htf hb) hsl).conseq
      (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_⟩
    intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
    rw [hsz]
    refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
      (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
    rw [hdst, hrel.2.2 src, hval0]
  · have hkPos : 1 ≤ k ∧ k < 32 := by
      have hrNe : rorAmt.toNat ≠ 0 := fun hz =>
        h0 (beq_iff_eq.mpr (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz)))
      have : rorAmt.toNat = (32 - k) % 32 := by
        simp only [rorAmt, Nat.toUInt8, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      omega
    have hne : (rorAmt != 0) = true := by simp [bne, h0]
    have hrorMod : rorAmt.toNat % 32 = 32 - k := by
      simp only [rorAmt, Nat.toUInt8, UInt8.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hrotEq : (evalRotl32 (vm.getReg src.val.toUInt8) arg0.toNat).toBitVec =
        (((vm.getReg src.val.toUInt8).toBitVec.setWidth 32).rotateRight (32 - k)).setWidth 64 := by
      have harg : evalRotl32 (vm.getReg src.val.toUInt8) arg0.toNat =
          evalRotl32 (vm.getReg src.val.toUInt8) k := by
        unfold evalRotl32; simp only [k, Nat.mod_mod]
      rw [harg]; exact rotl32_eq_rotateRight (vm.getReg src.val.toUInt8) k hkPos.1 hkPos.2
    have h0' : ((((32 - arg0.toNat % 32) % 32).toUInt8) == 0) = false := Bool.eq_false_iff.mpr h0
    have hne' : ((((32 - arg0.toNat % 32) % 32).toUInt8) != 0) = true := by simp [bne, h0']
    simp only [h0', hne', Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hem ⊢
    by_cases hsame : (hostReg dst == hostReg src) = true
    · have heq : dst = src := hostReg_injective (beq_iff_eq.mp hsame)
      subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at hem ⊢
      obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitRor32ri8_bytes b (hostReg dst) rorAmt)
      refine ⟨1, (x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
        (base := base) (buf := buf) (off := off) (bs := ror32ri8 (hostReg dst) rorAmt)
        (valFn := fun s => (((s.cpu.gpr.get (hostReg dst)).setWidth 32).rotateRight (rorAmt.toNat % 32)).setWidth 64)
        (fun s htf hb => step_ror32ri8 prof s (hostReg dst) rorAmt htf hb) hsl).conseq
        (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_⟩
      intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
      rw [hsz]
      refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
        (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
      rw [hdst, hrel.2.2 dst, hrorMod, hrotEq]
    · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at hem ⊢
      let b1 := emitMov32rr b (hostReg dst) (hostReg src)
      have hp1 := isPrefix_emitMov32rr b (hostReg dst) (hostReg src)
      have hp2 := isPrefix_emitRor32ri8 b1 (hostReg dst) rorAmt
      obtain ⟨hem1, hem2⟩ := emittedAt_split hp1.1 hp2 hem
      obtain ⟨hsl1, hsz1⟩ := hem1.to_sliceAt (emitMov32rr_bytes b (hostReg dst) (hostReg src))
      obtain ⟨hsl2, hsz2⟩ := hem2.to_sliceAt (emitRor32ri8_bytes b1 (hostReg dst) rorAmt)
      have hszTot : (emitRor32ri8 b1 (hostReg dst) rorAmt).bytes.size - b.bytes.size =
          (b1.bytes.size - b.bytes.size) + ((emitRor32ri8 b1 (hostReg dst) rorAmt).bytes.size - b1.bytes.size) := by
        have h1 : b.bytes.size ≤ b1.bytes.size := hp1.1
        have h2 : b1.bytes.size ≤ (emitRor32ri8 b1 (hostReg dst) rorAmt).bytes.size := hp2.1
        omega
      have hs1 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
        (base := base) (buf := buf) (off := off) (bs := mov32rr (hostReg dst) (hostReg src))
        (valFn := fun s => ((s.cpu.gpr.get (hostReg src)).setWidth 32).setWidth 64)
        (fun s htf hb => step_mov32rr prof s (hostReg dst) (hostReg src) htf hb) hsl1
      have hs2 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
        (base := base) (buf := buf) (off := off + (b1.bytes.size - b.bytes.size)) (bs := ror32ri8 (hostReg dst) rorAmt)
        (valFn := fun s => (((s.cpu.gpr.get (hostReg dst)).setWidth 32).rotateRight (rorAmt.toNat % 32)).setWidth 64)
        (fun s htf hb => step_ror32ri8 prof s (hostReg dst) rorAmt htf hb) hsl2
      refine ⟨1 + 1, x64StepSpec_weaken (z₂ := 0)
        (X64StepSpec.seq (hs1.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) (fun _ _ _ _ _ p => p)) hs2
          (fun _ _ _ _ _ ⟨hrip1, hload1, _⟩ => ⟨by rw [hrip1, hsz1], hload1⟩) ?_)
        (u32_self_subset _) (by decide)⟩
      intro s s1 s2 _ ⟨_, _, hrel⟩ hf1 ⟨_, _, hd1⟩ hf2 ⟨hrip2, hload2, hd2⟩
      have hfr := (hf1.trans hf2).weaken (z₂ := 0) (u32_self_subset _) (by decide)
      refine ⟨?_, hload2, x64SimRel_update_of_frame hrel hfr
        (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
      · rw [hrip2, hszTot, ← hsz2, Nat.add_assoc]
      · rw [hd2, hd1, hrel.2.2 src, hrorMod, hrotEq]
        have hsw32 : (((vm.getReg src.val.toUInt8).toBitVec.setWidth 32).setWidth 64).setWidth 32 =
            (vm.getReg src.val.toUInt8).toBitVec.setWidth 32 := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
        rw [hsw32]

/-! ### 2.2 `.leaImm64` & `.shiftAdd64` (1-Instruction 3-Operand `LEA`) -/

/-- **Macro 3/19 (`.leaImm64`) Soundness:** Directly certifies 1-instruction `LEA dst, [src + disp]`
    inside `emitX64MacroStraightLine ... .leaImm64`! -/
theorem x64Spec_macro_leaImm64 (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (cuT cuA : UInt8) (dst src : Fin 10) (r2 r3 : UInt8) (arg0 arg1 : UInt32)
    (hem : EmittedAt b (emitX64MacroStraightLine b .leaImm64 cuT cuA dst.val.toUInt8 src.val.toUInt8 r2 r3 arg0 arg1).1 buf off) :
    X64StepSpec prof zones 1 (regBit (hostReg dst).val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off + ((emitX64MacroStraightLine b .leaImm64 cuT cuA dst.val.toUInt8 src.val.toUInt8 r2 r3 arg0 arg1).1.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8 (vm.getReg src.val.toUInt8 + sext32To64 (Int32.ofUInt32 arg0))) s') := by
  dsimp only [emitX64MacroStraightLine, resolveGuestSrc] at hem ⊢
  simp only [fin10_not_ge10 dst, fin10_lt10 src, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitLea64Disp_bytes b (hostReg dst) (hostReg src) (Int32.ofUInt32 arg0))
  have h1 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
    (base := base) (buf := buf) (off := off) (bs := lea64Disp (hostReg dst) (hostReg src) (Int32.ofUInt32 arg0))
    (valFn := fun s => s.cpu.gpr.get (hostReg src) + (Int32.ofUInt32 arg0).toBitVec.signExtend 64)
    (fun s htf hb => (step_lea64Disp prof s (hostReg dst) (hostReg src) (Int32.ofUInt32 arg0) htf hb).mono fun _ h => h.1) hsl
  refine h1.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
  intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
  rw [hsz]
  refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
    (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
  rw [hdst, hrel.2.2 src, ← sext32To64_toBitVec]; rfl

/-- **Macro 4/19 (`.shiftAdd64`) Soundness:** Directly certifies 1-instruction `LEA dst, [base + idx*(1<<sh)]`
    for `sh < 4` (and 3-insn `MOV+SHL+LEA` for `4 ≤ sh < 64`) inside `emitX64MacroStraightLine ... .shiftAdd64`! -/
theorem x64Spec_macro_shiftAdd64 (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (cuT cuA : UInt8) (dst rBase rIdx : Fin 10) (r3 : UInt8) (arg0 arg1 : UInt32)
    (hsh : arg0.toNat < 64)
    (hem : EmittedAt b (emitX64MacroStraightLine b .shiftAdd64 cuT cuA dst.val.toUInt8 rBase.val.toUInt8 rIdx.val.toUInt8 r3 arg0 arg1).1 buf off) :
    ∃ k, X64StepSpec prof zones k (regBit (hostReg dst).val ||| regBit rax.val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off + ((emitX64MacroStraightLine b .shiftAdd64 cuT cuA dst.val.toUInt8 rBase.val.toUInt8 rIdx.val.toUInt8 r3 arg0 arg1).1.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8
          (evalShiftAdd64 (vm.getReg rBase.val.toUInt8) (vm.getReg rIdx.val.toUInt8) arg0.toNat)) s') := by
  dsimp only [emitX64MacroStraightLine] at hem ⊢
  simp only [fin10_not_ge10 dst, fin10_lt10 rBase, fin10_lt10 rIdx, decide_true, Bool.and_true, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  have hdisj : ∀ i : Fin 10, i ≠ dst →
      (((regBit (hostReg dst).val ||| regBit rax.val ||| flagsBit) &&& regBit (hostReg i).val) == 0) = true := by
    have h := hostReg_mask_disj_other dst (regBit rax.val ||| flagsBit) (by decide)
    simpa [UInt32.or_assoc] using h
  have hsubD : (((regBit (hostReg dst).val ||| flagsBit) &&&
      (regBit (hostReg dst).val ||| regBit rax.val ||| flagsBit)) == (regBit (hostReg dst).val ||| flagsBit)) = true :=
    (show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&&
      (regBit (hostReg d).val ||| regBit rax.val ||| flagsBit)) == (regBit (hostReg d).val ||| flagsBit)) = true by decide) dst
  have hsub0 : (((regBit rax.val ||| flagsBit) &&&
      (regBit (hostReg dst).val ||| regBit rax.val ||| flagsBit)) == (regBit rax.val ||| flagsBit)) = true :=
    (show ∀ d : Fin 10, (((regBit rax.val ||| flagsBit) &&&
      (regBit (hostReg d).val ||| regBit rax.val ||| flagsBit)) == (regBit rax.val ||| flagsBit)) = true by decide) dst
  by_cases h4 : arg0.toNat < 4
  · simp only [h4, ↓reduceDIte] at hem ⊢
    obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitLea64Sib_bytes b (hostReg dst) (hostReg rBase) (hostReg rIdx) ⟨arg0.toNat, h4⟩ 0)
    have h1 := x64StepSpec_weaken (z₂ := 0) (x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off)
      (bs := lea64Sib (hostReg dst) (hostReg rBase) (hostReg rIdx) ⟨arg0.toNat, h4⟩ 0)
      (valFn := fun s => s.cpu.gpr.get (hostReg rBase) + s.cpu.gpr.get (hostReg rIdx) * BitVec.ofNat 64 (2 ^ arg0.toNat) + (0 : Int32).toBitVec.signExtend 64)
      (fun s htf hb => (step_lea64Sib prof s (hostReg dst) (hostReg rBase) (hostReg rIdx) ⟨arg0.toNat, h4⟩ 0
        (hostReg_ne_rsp rIdx) htf hb).mono fun _ h => h.1) hsl) hsubD (by decide)
    refine ⟨1, h1.conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_⟩
    intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
    rw [hsz]
    refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf hdisj ?_⟩
    rw [hdst, hrel.2.2 rBase, hrel.2.2 rIdx]
    unfold evalShiftAdd64
    have h0sext : (0 : Int32).toBitVec.signExtend 64 = 0#64 := by decide
    rw [h0sext, BitVec.add_zero, UInt64.toBitVec_add]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have hpowLe : 2 ^ arg0.toNat < 2 ^ 64 := by
      have : ∀ n : Fin 4, 2 ^ n.val < 2 ^ 64 := by decide
      exact this ⟨arg0.toNat, h4⟩
    have hshNat : ((UInt64.ofNat arg0.toNat).toBitVec % 64).toNat = arg0.toNat := by
      have : ∀ n : Fin 4, ((UInt64.ofNat n.val).toBitVec % 64).toNat = n.val := by decide
      exact this ⟨arg0.toNat, h4⟩
    rw [BitVec.toNat_mul, UInt64.toBitVec_shiftLeft]
    change ((vm.getReg rIdx.val.toUInt8).toBitVec.toNat * (BitVec.ofNat 64 (2 ^ arg0.toNat)).toNat) % 2 ^ 64 =
      ((vm.getReg rIdx.val.toUInt8).toBitVec <<< ((UInt64.ofNat arg0.toNat).toBitVec % 64).toNat).toNat
    rw [hshNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpowLe]
  · simp only [h4, ↓reduceDIte] at hem ⊢
    let b1 := emitLoadGuestReg b rax rIdx.val.toUInt8
    let b2 := emitShift64imm b1 .shl rax (arg0.toNat % 64).toUInt8
    let b3 := emitLea64Sib b2 (hostReg dst) (hostReg rBase) rax ⟨0, by decide⟩ 0
    have hp1 := isPrefix_emitLoadGuestReg_fin10 b rax rIdx
    have hp2 := isPrefix_emitShift64imm b1 .shl rax (arg0.toNat % 64).toUInt8
    have hp3 := isPrefix_emitLea64Sib b2 (hostReg dst) (hostReg rBase) rax ⟨0, by decide⟩ 0
    obtain ⟨hem1, hem23⟩ := emittedAt_split hp1.1 (hp2.trans hp3) hem
    obtain ⟨hem2, hem3⟩ := emittedAt_split hp2.1 hp3 hem23
    have hszTot : b3.bytes.size - b.bytes.size =
        (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size) + (b3.bytes.size - b2.bytes.size) := by
      have h1 : b.bytes.size ≤ b1.bytes.size := hp1.1
      have h2 : b1.bytes.size ≤ b2.bytes.size := hp2.1
      have h3 : b2.bytes.size ≤ b3.bytes.size := hp3.1
      omega
    have hs1 := x64Spec_emitLoadGuestReg_fin10 prof zones b buf base off rax rIdx hem1
    obtain ⟨hsl2, hsz2⟩ := hem2.to_sliceAt (emitShift64imm_bytes b1 .shl rax (arg0.toNat % 64).toUInt8)
    have hlen4 : (shift64imm .shl rax (arg0.toNat % 64).toUInt8).length = 4 := rfl
    have hs2 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := rax)
      (base := base) (buf := buf) (off := off + (b1.bytes.size - b.bytes.size))
      (bs := shift64imm .shl rax (arg0.toNat % 64).toUInt8)
      (valFn := fun s => s.cpu.gpr.get rax <<< ((arg0.toNat % 64).toUInt8.toNat % 64))
      (fun s htf hb => (step_shift64imm prof s .shl rax (arg0.toNat % 64).toUInt8 htf hb).mono fun _ h => by
        rw [hlen4]; simpa [evalX64Shift] using h) hsl2
    obtain ⟨hsl3, hsz3⟩ := hem3.to_sliceAt (emitLea64Sib_bytes b2 (hostReg dst) (hostReg rBase) rax ⟨0, by decide⟩ 0)
    have hs3 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off + (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size))
      (bs := lea64Sib (hostReg dst) (hostReg rBase) rax ⟨0, by decide⟩ 0)
      (valFn := fun s => s.cpu.gpr.get (hostReg rBase) + s.cpu.gpr.get rax * BitVec.ofNat 64 (2 ^ 0) + (0 : Int32).toBitVec.signExtend 64)
      (fun s htf hb => (step_lea64Sib prof s (hostReg dst) (hostReg rBase) rax ⟨0, by decide⟩ 0 (by decide) htf hb).mono fun _ h => h.1) hsl3
    refine ⟨loadGuestRegSteps rax rIdx + 2, ⟨fun s htf ⟨hrip, hload, hrel⟩ => ?_⟩⟩
    refine ExecSteps.trans (n1 := loadGuestRegSteps rax rIdx) (n2 := 2)
      (hs1.sound s htf ⟨hrip, hload⟩) fun s1 ⟨hf1, hrip1, hload1, hrax1, _, _⟩ => ?_
    refine ExecSteps.trans (n1 := 1) (n2 := 1) (hs2.sound s1 hf1.tf ⟨hrip1, hload1⟩) fun s2 ⟨hf2, hrip2, hload2, hrax2⟩ => ?_
    have hrip2' : s2.cpu.rip = base.add (off + (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size)) := by
      rw [hrip2, ← hsz2]
    refine (hs3.sound s2 hf2.tf ⟨hrip2', hload2⟩).mono fun s3 ⟨hf3, hrip3, hload3, hdst3⟩ => ?_
    have hf12 := (hf1.trans hf2).weaken (z₂ := 0) (u32_self_subset _) (by decide)
    have hfAll := ((hf12.weaken (z₂ := 0) hsub0 (by decide)).trans (hf3.weaken (z₂ := 0) hsubD (by decide))).weaken
      (z₂ := 0) (u32_self_subset _) (by decide)
    have hbase2 : s2.cpu.gpr.get (hostReg rBase) = (vm.getReg rBase.val.toUInt8).toBitVec := by
      rw [hf12.gpr (hostReg rBase) (mask_0f_disj_dst rBase), hrel.2.2 rBase]
    have h0sext : (0 : Int32).toBitVec.signExtend 64 = 0#64 := by decide
    have hshMod : (arg0.toNat % 64).toUInt8.toNat % 64 = arg0.toNat := by
      simp only [Nat.toUInt8, UInt8.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hshNat : ((UInt64.ofNat arg0.toNat).toBitVec % 64).toNat = arg0.toNat := by
      have : ∀ n : Fin 64, ((UInt64.ofNat n.val).toBitVec % 64).toNat = n.val := by decide
      exact this ⟨arg0.toNat, hsh⟩
    refine ⟨hfAll, ?_, hload3, x64SimRel_update_of_frame hrel hfAll hdisj ?_⟩
    · rw [hrip3, hszTot, ← hsz3]; dsimp only [b3, b2, b1]; congr 1; omega
    · rw [hdst3, hbase2, hrax2, hrax1, hrel.2.2 rIdx, h0sext, BitVec.add_zero, hshMod]
      unfold evalShiftAdd64
      rw [UInt64.toBitVec_add, UInt64.toBitVec_shiftLeft]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, show (BitVec.ofNat 64 (2 ^ 0)).toNat = 1 by decide, Nat.mul_one]
      change ((vm.getReg rIdx.val.toUInt8).toBitVec <<< arg0.toNat).toNat % 2 ^ 64 =
        ((vm.getReg rIdx.val.toUInt8).toBitVec <<< ((UInt64.ofNat arg0.toNat).toBitVec % 64).toNat).toNat
      rw [hshNat, Nat.mod_eq_of_lt (BitVec.isLt _)]

/-! ### 2.3 `.zextShift64` & `.sextShift64` (`MOVZX`/`MOVSX`/`MOV32`/`MOVSXD`) -/

private theorem bv_setWidth8_64_eq_and_ff (x : UInt64) :
    (x.toBitVec.setWidth 8).setWidth 64 = (x &&& 0xFF).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, UInt64.toBitVec_and, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  have hm : (0xFF : UInt64).toBitVec.getLsbD i = decide (i < 8) :=
    (show ∀ k : Fin 64, (0xFF : UInt64).toBitVec.getLsbD k.val = decide (k.val < 8) by decide) ⟨i, hi⟩
  rw [hm]; cases decide (i < 8) <;> simp

private theorem bv_setWidth16_64_eq_and_ffff' (x : UInt64) :
    (x.toBitVec.setWidth 16).setWidth 64 = (x &&& 0xFFFF).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, UInt64.toBitVec_and, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  have hm : (0xFFFF : UInt64).toBitVec.getLsbD i = decide (i < 16) :=
    (show ∀ k : Fin 64, (0xFFFF : UInt64).toBitVec.getLsbD k.val = decide (k.val < 16) by decide) ⟨i, hi⟩
  rw [hm]; cases decide (i < 16) <;> simp

/-- **Macro 5/19 (`.zextShift64`) Soundness (All 3 Canonical Widths `8`/`16`/`32`):**
    Directly certifies 1-instruction `MOVZX8_64`/`MOVZX16_64`/`MOV32` inside
    `emitX64MacroStraightLine ... .zextShift64`, matching `PackedSem.stepMacroOp`! -/
theorem x64Spec_macro_zextShift64 (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (cuT cuA : UInt8) (dst src : Fin 10) (r2 r3 : UInt8) (arg0 arg1 : UInt32)
    (hw : arg0 = 8 ∨ arg0 = 16 ∨ arg0 = 32)
    (hem : EmittedAt b (emitX64MacroStraightLine b .zextShift64 cuT cuA dst.val.toUInt8 src.val.toUInt8 r2 r3 arg0 arg1).1 buf off) :
    X64StepSpec prof zones 1 (regBit (hostReg dst).val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off + ((emitX64MacroStraightLine b .zextShift64 cuT cuA dst.val.toUInt8 src.val.toUInt8 r2 r3 arg0 arg1).1.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8
          (match arg0 with | 8 => vm.getReg src.val.toUInt8 &&& 0xFF | 16 => vm.getReg src.val.toUInt8 &&& 0xFFFF | _ => zext32 (vm.getReg src.val.toUInt8))) s') := by
  dsimp only [emitX64MacroStraightLine, resolveGuestSrc] at hem ⊢
  simp only [fin10_not_ge10 dst, fin10_lt10 src, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  rcases hw with rfl | rfl | rfl
  · obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitMovzx8_64_bytes b (hostReg dst) (hostReg src))
    have hlen : (movzx8_64 (hostReg dst) (hostReg src)).length = 4 := rfl
    refine (x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off) (bs := movzx8_64 (hostReg dst) (hostReg src))
      (valFn := fun s => ((s.cpu.gpr.get (hostReg src)).setWidth 8).setWidth 64)
      (fun s htf hb => (step_movzx8_64 prof s (hostReg dst) (hostReg src) htf hb).mono fun _ h => by
        rw [hlen]; exact h.1) hsl).conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
    intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
    rw [hsz]
    refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
      (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
    rw [hdst, hrel.2.2 src, bv_setWidth8_64_eq_and_ff]; rfl
  · obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitMovzx16_64_bytes b (hostReg dst) (hostReg src))
    have hlen : (movzx16_64 (hostReg dst) (hostReg src)).length = 4 := rfl
    refine (x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off) (bs := movzx16_64 (hostReg dst) (hostReg src))
      (valFn := fun s => ((s.cpu.gpr.get (hostReg src)).setWidth 16).setWidth 64)
      (fun s htf hb => (step_movzx16_64 prof s (hostReg dst) (hostReg src) htf hb).mono fun _ h => by
        rw [hlen]; exact h.1) hsl).conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
    intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
    rw [hsz]
    refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
      (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
    rw [hdst, hrel.2.2 src, bv_setWidth16_64_eq_and_ffff']; rfl
  · obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitMov32rr_bytes b (hostReg dst) (hostReg src))
    refine (x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off) (bs := mov32rr (hostReg dst) (hostReg src))
      (valFn := fun s => ((s.cpu.gpr.get (hostReg src)).setWidth 32).setWidth 64)
      (fun s htf hb => step_mov32rr prof s (hostReg dst) (hostReg src) htf hb) hsl).conseq
      (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
    intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
    rw [hsz]
    refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
      (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
    rw [hdst, hrel.2.2 src, ← zext32_toBitVec]; rfl

private theorem bv_sext_eq_arsh64 (x : UInt64) (w : Nat) (hw1 : 0 < w) (hw2 : w < 64) :
    (x.toBitVec.setWidth w).signExtend 64 =
      (arsh64 (x <<< UInt64.ofNat (64 - w)) (UInt64.ofNat (64 - w))).toBitVec := by
  have hsh := bv64_shl_ashr_eq_sext x.toBitVec w hw1 hw2
  have har := arsh64_toBitVec_eq_sshiftRight (x <<< UInt64.ofNat (64 - w)) (64 - w) (by omega) (by omega)
  have hshMod : ((UInt64.ofNat (64 - w)).toBitVec % 64).toNat = 64 - w :=
    (show ∀ n : Fin 64, ((UInt64.ofNat n.val).toBitVec % 64).toNat = n.val by decide) ⟨64 - w, by omega⟩
  have hshEq : (x <<< UInt64.ofNat (64 - w)).toBitVec = x.toBitVec <<< (64 - w) := by
    apply BitVec.eq_of_toNat_eq
    rw [UInt64.toBitVec_shiftLeft]
    change (x.toBitVec <<< ((UInt64.ofNat (64 - w)).toBitVec % 64).toNat).toNat = (x.toBitVec <<< (64 - w)).toNat
    rw [hshMod]
  rw [← bv_extractLsb'_zero_eq_setWidth, ← hsh, ← hshEq]
  exact har.symm

/-- **Macro 6/19 (`.sextShift64`) Soundness (All 3 Canonical Widths `8`/`16`/`32`):**
    Directly certifies 1-instruction `MOVSX8_64`/`MOVSX16_64`/`MOVSXD` inside
    `emitX64MacroStraightLine ... .sextShift64` via `BitVecBridges.bv64_shl_ashr_eq_sext`! -/
theorem x64Spec_macro_sextShift64 (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (cuT cuA : UInt8) (dst src : Fin 10) (r2 r3 : UInt8) (arg0 arg1 : UInt32)
    (hw : arg0 = 8 ∨ arg0 = 16 ∨ arg0 = 32)
    (hem : EmittedAt b (emitX64MacroStraightLine b .sextShift64 cuT cuA dst.val.toUInt8 src.val.toUInt8 r2 r3 arg0 arg1).1 buf off) :
    X64StepSpec prof zones 1 (regBit (hostReg dst).val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off + ((emitX64MacroStraightLine b .sextShift64 cuT cuA dst.val.toUInt8 src.val.toUInt8 r2 r3 arg0 arg1).1.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8
          (arsh64 (vm.getReg src.val.toUInt8 <<< UInt64.ofNat (64 - arg0.toNat)) (UInt64.ofNat (64 - arg0.toNat)))) s') := by
  dsimp only [emitX64MacroStraightLine, resolveGuestSrc] at hem ⊢
  simp only [fin10_not_ge10 dst, fin10_lt10 src, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  rcases hw with rfl | rfl | rfl
  · obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitMovsx8_64_bytes b (hostReg dst) (hostReg src))
    have hlen : (movsx8_64 (hostReg dst) (hostReg src)).length = 4 := rfl
    refine (x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off) (bs := movsx8_64 (hostReg dst) (hostReg src))
      (valFn := fun s => ((s.cpu.gpr.get (hostReg src)).setWidth 8).signExtend 64)
      (fun s htf hb => (step_movsx8_64 prof s (hostReg dst) (hostReg src) htf hb).mono fun _ h => by
        rw [hlen]; exact h) hsl).conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
    intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
    rw [hsz]
    refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
      (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
    rw [hdst, hrel.2.2 src]
    exact bv_sext_eq_arsh64 (vm.getReg src.val.toUInt8) 8 (by decide) (by decide)
  · obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitMovsx16_64_bytes b (hostReg dst) (hostReg src))
    have hlen : (movsx16_64 (hostReg dst) (hostReg src)).length = 4 := rfl
    refine (x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off) (bs := movsx16_64 (hostReg dst) (hostReg src))
      (valFn := fun s => ((s.cpu.gpr.get (hostReg src)).setWidth 16).signExtend 64)
      (fun s htf hb => (step_movsx16_64 prof s (hostReg dst) (hostReg src) htf hb).mono fun _ h => by
        rw [hlen]; exact h) hsl).conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
    intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
    rw [hsz]
    refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
      (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
    rw [hdst, hrel.2.2 src]
    exact bv_sext_eq_arsh64 (vm.getReg src.val.toUInt8) 16 (by decide) (by decide)
  · obtain ⟨hsl, hsz⟩ := hem.to_sliceAt (emitMovsxd_bytes b (hostReg dst) (hostReg src))
    have hlen : (movsxd (hostReg dst) (hostReg src)).length = 3 := rfl
    refine (x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off) (bs := movsxd (hostReg dst) (hostReg src))
      (valFn := fun s => ((s.cpu.gpr.get (hostReg src)).setWidth 32).signExtend 64)
      (fun s htf hb => (step_movsxd prof s (hostReg dst) (hostReg src) htf hb).mono fun _ h => by
        rw [hlen]; exact h) hsl).conseq (fun _ ⟨hrip, hload, _⟩ => ⟨hrip, hload⟩) ?_
    intro s s' _ ⟨_, _, hrel⟩ hf ⟨hrip', hload', hdst⟩
    rw [hsz]
    refine ⟨hrip', hload', x64SimRel_update_of_frame hrel hf
      (hostReg_mask_disj_other dst flagsBit (by decide)) ?_⟩
    rw [hdst, hrel.2.2 src]
    exact bv_sext_eq_arsh64 (vm.getReg src.val.toUInt8) 32 (by decide) (by decide)

/-! ### 2.4 `.ubfx64` (`SHR` + Width-Specialized `MOVZX`/`MOV32`/`AND`) -/

private theorem bv_and_mask_width_lt31 (w : Nat) (hw : w < 31) :
    (Int32.ofInt ((1 <<< w) - 1)).toBitVec.signExtend 64 = (((1 : UInt64) <<< UInt64.ofNat w) - 1).toBitVec :=
  (show ∀ n : Fin 31, (Int32.ofInt ((1 <<< n.val) - 1)).toBitVec.signExtend 64 =
      (((1 : UInt64) <<< UInt64.ofNat n.val) - 1).toBitVec by decide) ⟨w, hw⟩

/-- **Macro 7/19 (`.ubfx64`) Soundness (All Width Tiers `0 < width < 64`):**
    Directly certifies `emitX64MacroStraightLine ... .ubfx64` computing exact `evalUbfx64 x lsb width`
    across `MOVZX8`, `MOVZX16`, `MOV32`, `AND imm32`, and `emitImm64Compact + AND`! -/
theorem x64Spec_macro_ubfx64 (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (cuT cuA : UInt8) (dst src : Fin 10) (r2 r3 : UInt8) (arg0 arg1 : UInt32)
    (hlsb : arg0.toNat < 64) (hwPos : 0 < arg1.toNat) (hwLt : arg1.toNat < 64)
    (hem : EmittedAt b (emitX64MacroStraightLine b .ubfx64 cuT cuA dst.val.toUInt8 src.val.toUInt8 r2 r3 arg0 arg1).1 buf off) :
    ∃ k, X64StepSpec prof zones k (regBit (hostReg dst).val ||| regBit rax.val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off + ((emitX64MacroStraightLine b .ubfx64 cuT cuA dst.val.toUInt8 src.val.toUInt8 r2 r3 arg0 arg1).1.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8 (evalUbfx64 (vm.getReg src.val.toUInt8) arg0.toNat arg1.toNat)) s') := by
  dsimp only [emitX64MacroStraightLine] at hem ⊢
  simp only [fin10_not_ge10 dst, ↓reduceIte, hostRegOf_fin10] at hem ⊢
  have hdisj : ∀ i : Fin 10, i ≠ dst →
      (((regBit (hostReg dst).val ||| regBit rax.val ||| flagsBit) &&& regBit (hostReg i).val) == 0) = true := by
    have h := hostReg_mask_disj_other dst (regBit rax.val ||| flagsBit) (by decide)
    simpa [UInt32.or_assoc] using h
  have hsubD : (((regBit (hostReg dst).val ||| flagsBit) &&&
      (regBit (hostReg dst).val ||| regBit rax.val ||| flagsBit)) == (regBit (hostReg dst).val ||| flagsBit)) = true :=
    (show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit) &&&
      (regBit (hostReg d).val ||| regBit rax.val ||| flagsBit)) == (regBit (hostReg d).val ||| flagsBit)) = true by decide) dst
  have hsub0 : (((regBit rax.val ||| flagsBit) &&&
      (regBit (hostReg dst).val ||| regBit rax.val ||| flagsBit)) == (regBit rax.val ||| flagsBit)) = true :=
    (show ∀ d : Fin 10, (((regBit rax.val ||| flagsBit) &&&
      (regBit (hostReg d).val ||| regBit rax.val ||| flagsBit)) == (regBit rax.val ||| flagsBit)) = true by decide) dst
  let lsb := arg0.toNat % 64
  let width := arg1.toNat
  have hlsbEq : lsb = arg0.toNat := Nat.mod_eq_of_lt hlsb
  let b1 := emitLoadGuestReg b (hostReg dst) src.val.toUInt8
  let b2 := if lsb == 0 then b1 else emitShift64imm b1 .shr (hostReg dst) lsb.toUInt8
  have hp01 := isPrefix_emitLoadGuestReg_fin10 b (hostReg dst) src
  have hp12 : CodeBuf.IsPrefix b1.bytes b2.bytes := by
    by_cases h0 : (lsb == 0) = true
    · simp only [b2, h0, ↓reduceIte]; exact CodeBuf.IsPrefix.refl _
    · simp only [b2, h0, Bool.false_eq_true, ↓reduceIte]; exact isPrefix_emitShift64imm _ _ _ _
  let b3 :=
    if width == 8 then emitMovzx8_64 b2 (hostReg dst) (hostReg dst)
    else if width == 16 then emitMovzx16_64 b2 (hostReg dst) (hostReg dst)
    else if width == 32 then emitMov32rr b2 (hostReg dst) (hostReg dst)
    else if width == 0 then emitAlu32rr b2 .xor (hostReg dst) (hostReg dst)
    else if width < 31 then emitAlu64ri32 b2 .and (hostReg dst) (Int32.ofInt ((1 <<< width) - 1))
    else if width < 64 then
      let b2' := emitImm64Compact b2 rax (((1 : UInt64) <<< width.toUInt64) - 1)
      emitAlu64rr b2' .and (hostReg dst) rax
    else b2
  have hp23 : CodeBuf.IsPrefix b2.bytes b3.bytes := by
    dsimp only [b3]
    by_cases c1 : (width == 8) = true
    · simp only [c1, ↓reduceIte]; exact isPrefix_emitMovzx8_64 _ _ _
    · simp only [c1, Bool.false_eq_true, ↓reduceIte]
      by_cases c2 : (width == 16) = true
      · simp only [c2, ↓reduceIte]; exact isPrefix_emitMovzx16_64 _ _ _
      · simp only [c2, Bool.false_eq_true, ↓reduceIte]
        by_cases c3 : (width == 32) = true
        · simp only [c3, ↓reduceIte]; exact isPrefix_emitMov32rr _ _ _
        · simp only [c3, Bool.false_eq_true, ↓reduceIte]
          by_cases c4 : (width == 0) = true
          · simp only [c4, ↓reduceIte]; exact isPrefix_emitAlu32rr _ _ _ _
          · simp only [c4, Bool.false_eq_true, ↓reduceIte]
            by_cases c5 : width < 31
            · simp only [c5, ↓reduceIte]; exact isPrefix_emitAlu64ri32 _ _ _ _
            · simp only [c5, ↓reduceIte]
              by_cases c6 : width < 64
              · simp only [c6, ↓reduceIte]; exact (isPrefix_emitImm64Compact _ _ _).trans (isPrefix_emitAlu64rr _ _ _ _)
              · simp only [c6, ↓reduceIte]; exact CodeBuf.IsPrefix.refl _
  obtain ⟨hem1, hem23⟩ := emittedAt_split hp01.1 (hp12.trans hp23) hem
  obtain ⟨hem2, hem3'⟩ := emittedAt_split hp12.1 hp23 hem23
  have hoff2 : off + (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size) =
      off + (b2.bytes.size - b.bytes.size) := by
    have h1 : b.bytes.size ≤ b1.bytes.size := hp01.1
    have h2 : b1.bytes.size ≤ b2.bytes.size := hp12.1
    omega
  have hem3 : EmittedAt b2 b3 buf (off + (b2.bytes.size - b.bytes.size)) := hoff2 ▸ hem3'
  let shifted : UInt64 := vm.getReg src.val.toUInt8 >>> UInt64.ofNat arg0.toNat
  -- Stage 1+2: load + optional shift yields `shifted.toBitVec` in `hostReg dst`
  have hStage12 : ∃ k12, X64StepSpec prof zones k12 (regBit (hostReg dst).val ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s2 =>
        s2.cpu.rip = base.add (off + (b2.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s2 base buf ∧
        s2.cpu.gpr.get (hostReg dst) = shifted.toBitVec) := by
    have hs1 := x64Spec_emitLoadGuestReg_fin10 prof zones b buf base off (hostReg dst) src hem1
    by_cases h0 : (lsb == 0) = true
    · have hl0 : arg0.toNat = 0 := by have := beq_iff_eq.mp h0; omega
      have hb2eq : b2 = b1 := by simp only [b2, h0, ↓reduceIte]
      refine ⟨loadGuestRegSteps (hostReg dst) src, hs1.conseq (fun _ ⟨hr, hl, _⟩ => ⟨hr, hl⟩) ?_⟩
      intro s s1 _ ⟨_, _, hrel⟩ _ ⟨hrip1, hload1, hd1, _, _⟩
      refine ⟨by rw [hb2eq]; exact hrip1, hload1, ?_⟩
      rw [hd1, hrel.2.2 src]; unfold shifted; rw [hl0]
      apply BitVec.eq_of_toNat_eq; simp
    · have hb2eq : b2 = emitShift64imm b1 .shr (hostReg dst) lsb.toUInt8 := by
        simp only [b2, h0, Bool.false_eq_true, ↓reduceIte]
      have hb2_bytes : b2.bytes = CodeBuf.pushBytes b1.bytes ((shift64imm .shr (hostReg dst) lsb.toUInt8).map byteToU8) := by
        rw [hb2eq, emitShift64imm_bytes]
      obtain ⟨hsl2, hsz2⟩ := hem2.to_sliceAt hb2_bytes
      have hlen4 : (shift64imm .shr (hostReg dst) lsb.toUInt8).length = 4 := rfl
      have hs2 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
        (base := base) (buf := buf) (off := off + (b1.bytes.size - b.bytes.size))
        (bs := shift64imm .shr (hostReg dst) lsb.toUInt8)
        (valFn := fun s => s.cpu.gpr.get (hostReg dst) >>> (lsb.toUInt8.toNat % 64))
        (fun s htf hb => (step_shift64imm prof s .shr (hostReg dst) lsb.toUInt8 htf hb).mono fun _ h => by
          rw [hlen4]; simpa [evalX64Shift] using h) hsl2
      have hsz12 : b2.bytes.size - b.bytes.size = (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size) := by
        have h1 : b.bytes.size ≤ b1.bytes.size := hp01.1
        have h2 : b1.bytes.size ≤ b2.bytes.size := hp12.1
        omega
      refine ⟨loadGuestRegSteps (hostReg dst) src + 1, x64StepSpec_weaken (z₂ := 0)
        (X64StepSpec.seq (hs1.conseq (fun _ ⟨hr, hl, _⟩ => ⟨hr, hl⟩) (fun _ _ _ _ _ p => p)) hs2
          (fun _ _ _ _ _ ⟨hrip1, hload1, _⟩ => ⟨hrip1, hload1⟩) ?_) (u32_self_subset _) (by decide)⟩
      intro s s1 s2 _ ⟨_, _, hrel⟩ _ ⟨_, _, hd1, _, _⟩ _ ⟨hrip2, hload2, hd2⟩
      refine ⟨by rw [hrip2, hsz12, ← hsz2]; dsimp only [b2, b1]; congr 1; omega, hload2, ?_⟩
      rw [hd2, hd1, hrel.2.2 src]
      have hlMod : lsb.toUInt8.toNat % 64 = arg0.toNat := by
        rw [hlsbEq]
        simp only [Nat.toUInt8, UInt8.toNat_ofNat']
        rw [Nat.mod_eq_of_lt (show arg0.toNat < 2 ^ 8 by omega), Nat.mod_eq_of_lt hlsb]
      have hshNat : ((UInt64.ofNat arg0.toNat).toBitVec % 64).toNat = arg0.toNat :=
        (show ∀ n : Fin 64, ((UInt64.ofNat n.val).toBitVec % 64).toNat = n.val by decide) ⟨arg0.toNat, hlsb⟩
      rw [hlMod]; unfold shifted
      apply BitVec.eq_of_toNat_eq
      rw [UInt64.toBitVec_shiftRight]
      change (vm.getReg src.val.toUInt8).toBitVec.toNat >>> arg0.toNat =
        ((vm.getReg src.val.toUInt8).toBitVec >>> ((UInt64.ofNat arg0.toNat).toBitVec % 64).toNat).toNat
      rw [hshNat, BitVec.toNat_ushiftRight]
  obtain ⟨k12, hs12⟩ := hStage12
  have hszAll : b3.bytes.size - b.bytes.size = (b2.bytes.size - b.bytes.size) + (b3.bytes.size - b2.bytes.size) := by
    have h02 : b.bytes.size ≤ b2.bytes.size := (hp01.trans hp12).1
    have h23 : b2.bytes.size ≤ b3.bytes.size := hp23.1
    omega
  -- Stage 3: mask `shifted` to `width` bits across all active width tiers!
  have mkMask1 : ∀ (bs : List Byte) (valFn : State → BitVec 64),
      b3.bytes = CodeBuf.pushBytes b2.bytes (bs.map byteToU8) →
      (∀ s, s.cpu.rflags.tf = false → BytesAt prof.feat s s.cpu.rip bs →
        ExecSteps prof 1 s (fun s' => StateAt s s' (s.cpu.rip.add bs.length) (s.cpu.gpr.set (hostReg dst) (valFn s)))) →
      (∀ s2, s2.cpu.gpr.get (hostReg dst) = shifted.toBitVec →
        valFn s2 = (evalUbfx64 (vm.getReg src.val.toUInt8) arg0.toNat arg1.toNat).toBitVec) →
      ∃ k, X64StepSpec prof zones k (regBit (hostReg dst).val ||| regBit rax.val ||| flagsBit) 0
        (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
        (fun _ s' => s'.cpu.rip = base.add (off + (b3.bytes.size - b.bytes.size)) ∧
                     CodeBuf.LoadedX64 prof.feat s' base buf ∧
                     X64SimRel (vm.setReg dst.val.toUInt8 (evalUbfx64 (vm.getReg src.val.toUInt8) arg0.toNat arg1.toNat)) s') := by
    intro bs valFn hb3eq hstep hval
    obtain ⟨hsl3, hsz3⟩ := hem3.to_sliceAt hb3eq
    have hs3 := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
      (base := base) (buf := buf) (off := off + (b2.bytes.size - b.bytes.size)) (bs := bs) (valFn := valFn) hstep hsl3
    have hsubDD : (((regBit (hostReg dst).val ||| flagsBit ||| (regBit (hostReg dst).val ||| flagsBit)) &&&
        (regBit (hostReg dst).val ||| regBit rax.val ||| flagsBit)) ==
        (regBit (hostReg dst).val ||| flagsBit ||| (regBit (hostReg dst).val ||| flagsBit))) = true :=
      (show ∀ d : Fin 10, (((regBit (hostReg d).val ||| flagsBit ||| (regBit (hostReg d).val ||| flagsBit)) &&&
        (regBit (hostReg d).val ||| regBit rax.val ||| flagsBit)) ==
        (regBit (hostReg d).val ||| flagsBit ||| (regBit (hostReg d).val ||| flagsBit))) = true by decide) dst
    refine ⟨k12 + 1, x64StepSpec_weaken (z₂ := 0) (X64StepSpec.seq hs12 hs3
      (fun _ _ _ _ _ ⟨hrip2, hload2, _⟩ => ⟨hrip2, hload2⟩) ?_) hsubDD (by decide)⟩
    intro s s2 s3 _ ⟨_, _, hrel⟩ hf12 ⟨_, _, hsh2⟩ hf3 ⟨hrip3, hload3, hd3⟩
    have hfr := ((hf12.trans hf3).weaken (z₂ := 0) (u32_self_subset _) (by decide)).weaken (z₂ := 0) hsubD (by decide)
    refine ⟨by rw [hrip3, hszAll, ← hsz3, Nat.add_assoc], hload3,
            x64SimRel_update_of_frame hrel hfr hdisj (by rw [hd3, hval s2 hsh2])⟩
  by_cases hw8 : (width == 8) = true
  · have hwe : arg1.toNat = 8 := beq_iff_eq.mp hw8
    refine mkMask1 (movzx8_64 (hostReg dst) (hostReg dst))
      (fun s => ((s.cpu.gpr.get (hostReg dst)).setWidth 8).setWidth 64)
      (by simp only [b3, hw8, ↓reduceIte, emitMovzx8_64_bytes])
      (fun s htf hb => (step_movzx8_64 prof s (hostReg dst) (hostReg dst) htf hb).mono fun _ h => h.1) ?_
    intro s2 hsh2; rw [hsh2, bv_setWidth8_64_eq_and_ff]; unfold evalUbfx64 shifted; rw [hwe]; rfl
  · by_cases hw16 : (width == 16) = true
    · have hwe : arg1.toNat = 16 := beq_iff_eq.mp hw16
      refine mkMask1 (movzx16_64 (hostReg dst) (hostReg dst))
        (fun s => ((s.cpu.gpr.get (hostReg dst)).setWidth 16).setWidth 64)
        (by simp only [b3, hw8, hw16, Bool.false_eq_true, ↓reduceIte, emitMovzx16_64_bytes])
        (fun s htf hb => (step_movzx16_64 prof s (hostReg dst) (hostReg dst) htf hb).mono fun _ h => h.1) ?_
      intro s2 hsh2; rw [hsh2, bv_setWidth16_64_eq_and_ffff']; unfold evalUbfx64 shifted; rw [hwe]; rfl
    · by_cases hw32 : (width == 32) = true
      · have hwe : arg1.toNat = 32 := beq_iff_eq.mp hw32
        refine mkMask1 (mov32rr (hostReg dst) (hostReg dst))
          (fun s => ((s.cpu.gpr.get (hostReg dst)).setWidth 32).setWidth 64)
          (by simp only [b3, hw8, hw16, hw32, Bool.false_eq_true, ↓reduceIte, emitMov32rr_bytes])
          (fun s htf hb => step_mov32rr prof s (hostReg dst) (hostReg dst) htf hb) ?_
        intro s2 hsh2; rw [hsh2, ← zext32_toBitVec]; unfold evalUbfx64 shifted zext32; rw [hwe]
        apply BitVec.eq_of_toNat_eq; rfl
      · have hw0 : (width == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        by_cases hw31 : width < 31
        · refine mkMask1 (alu64ri32 .and (hostReg dst) (Int32.ofInt ((1 <<< width) - 1)))
            (fun s => s.cpu.gpr.get (hostReg dst) &&& (Int32.ofInt ((1 <<< width) - 1)).toBitVec.signExtend 64)
            (by simp only [b3, hw8, hw16, hw32, hw0, hw31, Bool.false_eq_true, ↓reduceIte, emitAlu64ri32_bytes])
            (fun s htf hb => (step_alu64ri32 prof s .and (by decide) (hostReg dst) (Int32.ofInt ((1 <<< width) - 1)) htf hb).mono fun _ h => by
              simpa [evalX64Alu] using h) ?_
          intro s2 hsh2
          rw [hsh2, bv_and_mask_width_lt31 width hw31]
          unfold evalUbfx64 shifted width; rfl
        · -- `31 ≤ width < 64`: `emitImm64Compact b2 rax mask; AND hDst, rax`
          let mask : UInt64 := ((1 : UInt64) <<< width.toUInt64) - 1
          let b2' := emitImm64Compact b2 rax mask
          have hb3def : b3 = emitAlu64rr b2' .and (hostReg dst) rax := by
            have hw64 : width < 64 := hwLt
            simp only [b3, b2', mask, hw8, hw16, hw32, hw0, hw31, hw64, Bool.false_eq_true, ↓reduceIte]
          have hp22' := isPrefix_emitImm64Compact b2 rax mask
          have hp2'3 := isPrefix_emitAlu64rr b2' .and (hostReg dst) rax
          obtain ⟨hemM, hemAnd⟩ := emittedAt_split hp22'.1 hp2'3 (by rw [← hb3def]; exact hem3)
          have hSpecM := x64Spec_emitImm64Compact prof zones b2 buf base (off + (b2.bytes.size - b.bytes.size)) rax mask hemM
          obtain ⟨hslA, hszA⟩ := hemAnd.to_sliceAt (emitAlu64rr_bytes b2' .and (hostReg dst) rax)
          have hlen3 : (alu64rr .and (hostReg dst) rax).length = 3 := rfl
          have hSpecA := x64Spec_reg_of_bytes (prof := prof) (zones := zones) (dst := hostReg dst)
            (base := base) (buf := buf)
            (off := off + (b2.bytes.size - b.bytes.size) + (b2'.bytes.size - b2.bytes.size))
            (bs := alu64rr .and (hostReg dst) rax)
            (valFn := fun s => s.cpu.gpr.get (hostReg dst) &&& s.cpu.gpr.get rax)
            (fun s htf hb => (step_alu64rr prof s .and (by decide) (hostReg dst) rax htf hb).mono fun _ h => by
              rw [hlen3]; simpa [evalX64Alu] using h) hslA
          have hsz23 : b3.bytes.size - b2.bytes.size = (b2'.bytes.size - b2.bytes.size) + (b3.bytes.size - b2'.bytes.size) := by
            have h1 : b2.bytes.size ≤ b2'.bytes.size := hp22'.1
            have h2 : b2'.bytes.size ≤ b3.bytes.size := by rw [hb3def]; exact hp2'3.1
            omega
          refine ⟨k12 + 2, ⟨fun s htf ⟨hrip, hload, hrel⟩ => ?_⟩⟩
          refine ExecSteps.trans (n1 := k12) (n2 := 2) (hs12.sound s htf ⟨hrip, hload, hrel⟩)
            fun s2 ⟨hf12, hrip2, hload2, hsh2⟩ => ?_
          refine ExecSteps.trans (n1 := 1) (n2 := 1) (hSpecM.sound s2 hf12.tf ⟨hrip2, hload2⟩)
            fun s3 ⟨hfM, hrip3, hload3, hrax3⟩ => ?_
          refine (hSpecA.sound s3 hfM.tf ⟨hrip3, hload3⟩).mono fun s4 ⟨hfA, hrip4, hload4, hdst4⟩ => ?_
          have hdst3 : s3.cpu.gpr.get (hostReg dst) = shifted.toBitVec := by
            rw [hfM.gpr (hostReg dst) (mask_0f_disj_dst dst), hsh2]
          have hfAll := (((hf12.weaken (z₂ := 0) hsubD (by decide)).trans (hfM.weaken (z₂ := 0) hsub0 (by decide))).weaken
            (z₂ := 0) (u32_self_subset _) (by decide) |>.trans (hfA.weaken (z₂ := 0) hsubD (by decide))).weaken
            (z₂ := 0) (u32_self_subset _) (by decide)
          have hmaskEq : mask = ((1 : UInt64) <<< UInt64.ofNat arg1.toNat) - 1 := rfl
          refine ⟨hfAll, ?_, hload4, x64SimRel_update_of_frame hrel hfAll hdisj ?_⟩
          · rw [hrip4, hszAll, hsz23, hb3def, ← hszA]; dsimp only [b2']; congr 1; omega
          · rw [hdst4, hdst3, hrax3, hmaskEq]; unfold evalUbfx64 shifted; rfl

/-! ### 2.5 `.constUdiv64` & `.constUdiv32` (Direct Dispatch to `X64ConstDivProofs`) -/

/-- **Macro 8/19 (`.constUdiv64`) Soundness:** Directly certifies `emitX64MacroStraightLine ... .constUdiv64`
    (quotient path, both `zextImm` and `sextImm` divisor modes) via `chooseUdiv64Magic_valid` +
    `x64Spec_emitX64ConstUdiv64Plan`! -/
theorem x64Spec_macro_constUdiv64 (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (cuT cuA : UInt8) (dst : Fin 10) (r1 r2 r3 : UInt8) (arg0 arg1 : UInt32)
    (hdiv : (arg0 &&& 1) = 0) (plan : Udiv64Magic)
    (hplan : chooseUdiv64Magic (if ((arg0 >>> 1) &&& 1) == 1 then arg1.toUInt64 else sext32To64 (Int32.ofUInt32 arg1)) = some plan)
    (hem : EmittedAt b (emitX64MacroStraightLine b .constUdiv64 cuT cuA dst.val.toUInt8 r1 r2 r3 arg0 arg1).1 buf off) :
    X64StepSpec prof zones (constUdiv64Steps plan)
      (regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s' =>
        let d := if ((arg0 >>> 1) &&& 1) == 1 then arg1.toUInt64 else sext32To64 (Int32.ofUInt32 arg1)
        s'.cpu.rip = base.add (off + ((emitX64MacroStraightLine b .constUdiv64 cuT cuA dst.val.toUInt8 r1 r2 r3 arg0 arg1).1.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8 (UInt64.ofNat ((vm.getReg dst.val.toUInt8).toNat / d.toNat))) s') := by
  dsimp only [emitX64MacroStraightLine] at hem ⊢
  simp only [fin10_not_ge10 dst, ↓reduceIte, hostRegOf_fin10, hdiv, hplan,
             show ((0 : UInt32) == 1) = false by decide, Bool.not_false, ↓reduceIte] at hem ⊢
  exact x64Spec_emitX64ConstUdiv64Plan prof zones b buf base off vm dst _ plan
    (chooseUdiv64Magic_valid _ plan hplan) hem

/-- **Macro 9/19 (`.constUdiv32`) Soundness:** Directly certifies `emitX64MacroStraightLine ... .constUdiv32`
    (quotient path) via `chooseUdiv32Magic_valid` + `x64Spec_emitX64ConstUdiv32Plan`! -/
theorem x64Spec_macro_constUdiv32 (prof : Profile) (zones : ZoneMap)
    (b : CodeBuf) (buf : ByteArray) (base : Addr) (off : Nat)
    (vm : VmState) (cuT cuA : UInt8) (dst : Fin 10) (r1 r2 r3 : UInt8) (arg0 arg1 : UInt32)
    (hdiv : (arg0 &&& 1) = 0) (plan : Udiv32Magic)
    (hplan : chooseUdiv32Magic arg1 = some plan)
    (hem : EmittedAt b (emitX64MacroStraightLine b .constUdiv32 cuT cuA dst.val.toUInt8 r1 r2 r3 arg0 arg1).1 buf off) :
    X64StepSpec prof zones (constUdiv32Steps plan)
      (regBit (hostReg dst).val ||| regBit 0 ||| regBit 2 ||| flagsBit) 0
      (fun s => s.cpu.rip = base.add off ∧ CodeBuf.LoadedX64 prof.feat s base buf ∧ X64SimRel vm s)
      (fun _ s' =>
        s'.cpu.rip = base.add (off + ((emitX64MacroStraightLine b .constUdiv32 cuT cuA dst.val.toUInt8 r1 r2 r3 arg0 arg1).1.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' base buf ∧
        X64SimRel (vm.setReg dst.val.toUInt8 ((vm.getReg dst.val.toUInt8).toUInt32 / arg1).toUInt64) s') := by
  dsimp only [emitX64MacroStraightLine] at hem ⊢
  simp only [fin10_not_ge10 dst, ↓reduceIte, hostRegOf_fin10, hdiv, hplan,
             show ((0 : UInt32) == 1) = false by decide, Bool.not_false, ↓reduceIte] at hem ⊢
  exact x64Spec_emitX64ConstUdiv32Plan prof zones b buf base off vm dst arg1 plan
    (chooseUdiv32Magic_valid arg1 plan hplan) hem

end MacroKinds1To16

#trjitt_verify_axioms x64Spec_emitLoadGuestReg_fin10
#trjitt_verify_axioms x64Spec_emitX64MacroCuRefund
#trjitt_verify_axioms x64Spec_emitX64Cmp64Imm_fin10
#trjitt_verify_axioms x64Spec_emitX64Cmp64Reg_fin10
#trjitt_verify_axioms x64Spec_macro_rot64Imm
#trjitt_verify_axioms x64Spec_macro_rot32Imm
#trjitt_verify_axioms x64Spec_macro_leaImm64
#trjitt_verify_axioms x64Spec_macro_shiftAdd64
#trjitt_verify_axioms x64Spec_macro_zextShift64
#trjitt_verify_axioms x64Spec_macro_sextShift64
#trjitt_verify_axioms x64Spec_macro_ubfx64
#trjitt_verify_axioms x64Spec_macro_constUdiv64
#trjitt_verify_axioms x64Spec_macro_constUdiv32

end Trjitt.Backend.X64Proofs
