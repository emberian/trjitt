import Trjitt.Backend.Arm64OpSimAlu

/-!
# Host code of the ARM64 branch family

`ja`, every `jcc64*` / `jcc32*` (register and immediate, all eleven conditions, near and far
targets) and `fusedCmpBranch`. A far target is reached by the inverted condition over one word
and an unconditional `B`.

A `fusedCmpBranch` whose ALU op is `and` tests and writes no guest register (`TBZ`/`TBNZ`, `TST`,
or `AND` into a scratch register and a compare). Any other op is its ALU half followed by the
branch, and its proof reuses `AluHost`.
-/

namespace Trjitt.Backend.Arm64BranchHost

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.BitVecBridges hiding uint64_toUInt32_toBitVec
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64IsaLemmas (xCu xTmp1 xTmp2 xTmp3 xFrameTop sbpfGpr_ne_31 sbpfGpr_ne_xTmp1
  sbpfGpr_ne_xTmp2 sbpfGpr_ne_xCu sbpfGpr_inj jmpCondToArmCond)

/-! ## Targets -/

/-- Block id `tgt` resolves to word `j` of the final image, within `bits` signed bits of every
    word in `[i, i + len)`. -/
structure Link (cb : CodeBuf) (offs : Array UInt32) (tgt : UInt32) (i len j bits : Nat) : Prop where
  wf : CodeBufFixupsWf cb
  small : cb.bytes.size < 2 ^ 32
  bound : tgt.toNat < offs.size
  dest : offs[tgt.toNat]!.toNat = 4 * j
  reach : ∀ q, i ≤ q → q < i + len →
    -(2 ^ bits : Int) ≤ (j : Int) - q ∧ (j : Int) - q < 2 ^ bits

section
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {tgt : UInt32}
  {i q len j bits : Nat} {s : ArmState}

local notation "img" => applyArm64Fixups cb offs

theorem Link.site (L : Link cb offs tgt i len j bits) (h : Here base img b q s)
    (hle : b.bytes.size ≤ cb.bytes.size) (h1 : i ≤ q) (h2 : q < i + len) :
    BranchSite b cb offs tgt q j bits :=
  ⟨L.wf, h.pos, Nat.lt_of_le_of_lt hle L.small, L.bound, L.dest, (L.reach q h1 h2).1,
    (L.reach q h1 h2).2⟩

theorem Link.sub (L : Link cb offs tgt i len j bits) {i' len' : Nat} (h1 : i ≤ i')
    (h2 : i' + len' ≤ i + len) : Link cb offs tgt i' len' j bits :=
  ⟨L.wf, L.small, L.bound, L.dest, fun q a c => L.reach q (by omega) (by omega)⟩

/-- Host steps from `s` that end at word `q`, changing only registers in `m`. -/
def Jumps (base : BitVec 64) (im : ByteArray) (m : UInt32) (s : ArmState) (q : Nat) : Prop :=
  ∃ (k : Nat) (t : ArmState), StepN arm64HostMachine k s t ∧ Arm64Frame defaultZoneMap m 0 s t ∧
    AtWord base im q t

theorem Jumps.of_step {k : Nat} {P : ArmState → Prop} {m : UInt32} {f : ArmState → Nat}
    (h : Arm64StepSpec stepi_arm64_ext defaultZoneMap k m 0 P (fun s t => AtWord base img (f s) t))
    (he : r .ERR s = .None) (hp : P s) : Jumps base img m s (f s) :=
  have ⟨hf, ha⟩ := h.sound s he hp
  ⟨k, _, stepN_arm64HostMachine_of_runSteps k s, hf, ha⟩

theorem HostRun.jumps {m₁ m₂ : UInt32} {t : ArmState} {b' : CodeBuf} {p : Nat}
    (h₁ : HostRun base img m₁ s b' p t) (h₂ : Jumps base img m₂ t q) :
    Jumps base img (m₁ ||| m₂) s q := by
  obtain ⟨k₁, r₁⟩ := h₁.run
  obtain ⟨k₂, u, r₂, f₂, a₂⟩ := h₂
  exact ⟨k₁ + k₂, u, r₁.trans r₂, h₁.frame.trans f₂, a₂⟩

/-! ## A word that skips the next one -/

/-- The word `op` steps over the following word exactly when `test` holds. -/
def SkipSpec (op : BitVec 32) (test : ArmState → Bool) : Prop :=
  ∀ (addr : BitVec 64) (s : ArmState), r .ERR s = .None → r .PC s = addr →
    fetch_inst addr s = some op →
    stepi_arm64_ext s = w .PC (if test s then addr + 8#64 else addr + 4#64) s

theorem skip_bcond (cond : BitVec 4) :
    SkipSpec (encodeBcond cond 2#19) (fun s => ConditionHolds cond s) := fun addr s he hp hf => by
  rw [stepi_ext_eq_stepi_of_decode he hp hf (decode_encodeBcond cond 2#19)
    ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h),
    stepi_encodeBcond_gen s addr cond 2#19 he hp hf, signExtend_plus2_imm19]

/-- `x` compared with zero at either width. -/
def zeroHolds (is32 ne : Bool) (x : BitVec 64) : Bool :=
  if is32 then if ne then decide (setWidth 32 x ≠ 0#32) else decide (setWidth 32 x = 0#32)
  else if ne then decide (x ≠ 0#64) else decide (x = 0#64)

theorem skip_zero (rt : BitVec 5) (hr : rt ≠ 31#5) (is32 ne : Bool) :
    SkipSpec (if is32 then (if ne then encodeCbz32 rt 2#19 else encodeCbnz32 rt 2#19)
        else (if ne then encodeCbz64 rt 2#19 else encodeCbnz64 rt 2#19))
      (fun s => !(zeroHolds is32 ne (r (.GPR rt) s))) := by
  intro addr s he hp hf
  cases is32 <;> cases ne <;> simp only [zeroHolds, Bool.false_eq_true, ↓reduceIte] at hf ⊢
  · rw [stepi_ext_eq_stepi_of_decode he hp hf (decode_encodeCbnz64 rt 2#19)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h),
      Arm64IsaLemmas.stepi_encodeCbnz64 s addr rt 2#19 hr he hp hf, signExtend_plus2_imm19]
    by_cases hz : r (.GPR rt) s = 0#64 <;> simp [hz]
  · rw [stepi_ext_eq_stepi_of_decode he hp hf (decode_encodeCbz64 rt 2#19)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h),
      stepi_encodeCbz64 s addr rt 2#19 hr he hp hf, signExtend_plus2_imm19]
    by_cases hz : r (.GPR rt) s = 0#64 <;> simp [hz]
  · rw [stepi_ext_eq_stepi_of_decode he hp hf (decode_encodeCbnz32 rt 2#19)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h),
      Arm64IsaLemmas.stepi_encodeCbnz32 s addr rt 2#19 hr he hp hf, signExtend_plus2_imm19]
    by_cases hz : setWidth 32 (r (.GPR rt) s) = 0#32 <;> simp [hz]
  · rw [stepi_ext_eq_stepi_of_decode he hp hf (decode_encodeCbz32 rt 2#19)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h),
      Arm64IsaLemmas.stepi_encodeCbz32 s addr rt 2#19 hr he hp hf, signExtend_plus2_imm19]
    by_cases hz : setWidth 32 (r (.GPR rt) s) = 0#32 <;> simp [hz]

theorem skip_bit (rt : BitVec 5) (hr : rt ≠ 31#5) (ne : Bool) :
    SkipSpec (encodeTestBit0 (!ne) rt 2#14) (fun s => !((r (.GPR rt) s).getLsbD 0 == ne)) := by
  intro addr s he hp hf
  rw [stepTestBit0 s addr rt (!ne) 2#14 hr he hp hf,
    show signExtend 64 ((2#14 : BitVec 14) ++ (0#2 : BitVec 2)) = 8#64 by decide]
  have hb : ∀ x : Bool, (x == !ne) = !(x == ne) := by cases ne <;> decide
  rw [hb]

/-- The far form: a skip over an unconditional `B`. -/
theorem run_far {op : BitVec 32} {test : ArmState → Bool}
    (spec : SkipSpec op (fun s => !(test s))) (h : Here base img b i s)
    (ext : CodeBufExtends (emitBToTarget (b.emitArm64Word op) tgt) cb)
    (L : Link cb offs tgt i 2 j 25) :
    Jumps base img 0 s (if test s then j else i + 2) := by
  have hle := ext.bytesPrefix.1
  rw [emitBToTarget_size] at hle
  have hsz1 : (b.emitArm64Word op).bytes.size ≤ cb.bytes.size := by omega
  have e1 : CodeBufExtends (b.emitArm64Word op) cb :=
    (CodeBufExtends.emitFixupWord _ (encodeB 0#26) tgt fixupB26
      (Nat.lt_of_le_of_lt hsz1 L.small)).trans ext
  have hs := spec _ s h.err h.at'.2 (fetch_emitted_word h.wf h.pos e1 h.at'.1)
  have hf := arm64Frame_w_pc defaultZoneMap
    (if !(test s) then wordAddr base i + 8#64 else wordAddr base i + 4#64) h.err
  have hstep : StepN arm64HostMachine 1 s (w .PC (if !(test s) then wordAddr base i + 8#64
      else wordAddr base i + 4#64) s) := by
    rw [← hs]; exact stepN_arm64HostMachine_of_runSteps 1 s
  cases ht : test s <;> rw [ht] at hf hstep
  · refine ⟨1, _, hstep, hf, loadedArm64_of_program_eq h.at'.1 hf.prog, ?_⟩
    rw [r_of_w_same]
    simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    rw [← wordAddr_succ base (i + 1), ← wordAddr_succ base i, BitVec.add_assoc (wordAddr base i)]
    rfl
  · have here : Here base img (b.emitArm64Word op) (i + 1) _ := ⟨hf.err, h.wf.emitArm64Word op,
      by rw [emitArm64Word_size, h.pos]; omega, loadedArm64_of_program_eq h.at'.1 hf.prog,
      r_of_w_same.trans (wordAddr_succ _ _)⟩
    have hj := Jumps.of_step (f := fun _ => j) (emitBToTarget_spec defaultZoneMap base
      (L.site here hsz1 (by omega) (by omega)) ext) hf.err here.at'
    obtain ⟨k, t, r2, f2, a2⟩ := hj
    exact ⟨1 + k, t, hstep.trans r2, hf.trans f2, a2⟩

/-- Reach of a conditional branch emitted with the near or the far form. -/
abbrev condBits (near : Bool) : Nat := if near then 18 else 25

theorem run_bcond {cond : BitVec 4} (near : Bool) (h14 : cond ≠ 14#4) (h15 : cond ≠ 15#4)
    (h : Here base img b i s) (ext : CodeBufExtends (emitBcondToTarget b cond tgt near) cb)
    (L : Link cb offs tgt i (measureBcondWords near) j (condBits near)) :
    Jumps base img 0 s (if ConditionHolds cond s then j else i + measureBcondWords near) := by
  have hle := ext.bytesPrefix.1
  rw [emitBcondToTarget_size] at hle
  cases near
  · refine run_far (test := fun s => ConditionHolds cond s) ?_ h ext L
    have hsk := skip_bcond (cond ^^^ 1#4)
    simp only [conditionHolds_invert cond h14 h15] at hsk
    exact hsk
  · exact Jumps.of_step (f := fun s => if ConditionHolds cond s then j else i + 1)
      (emitBcondToTarget_spec defaultZoneMap base cond
        (L.site h (by omega) (Nat.le_refl _) (by simp [measureBcondWords])) ext) h.err h.at'

theorem run_zero {rt : BitVec 5} (hr : rt ≠ 31#5) (is32 ne near : Bool)
    (h : Here base img b i s) (ext : CodeBufExtends (emitZeroBranch b is32 ne rt tgt near) cb)
    (L : Link cb offs tgt i (measureBcondWords near) j (condBits near)) :
    Jumps base img 0 s
      (if zeroHolds is32 ne (r (.GPR rt) s) then j else i + measureBcondWords near) := by
  have hle := ext.bytesPrefix.1
  rw [emitZeroBranch_size] at hle
  cases near
  · have hsk := skip_zero rt hr is32 ne
    have ext' : CodeBufExtends (emitBToTarget (b.emitArm64Word
        (if is32 then (if ne then encodeCbz32 rt 2#19 else encodeCbnz32 rt 2#19)
          else (if ne then encodeCbz64 rt 2#19 else encodeCbnz64 rt 2#19))) tgt) cb := by
      cases is32 <;> cases ne <;>
        simpa only [emitZeroBranch, emitCbzToTarget, emitCbnzToTarget, Bool.false_eq_true,
          ↓reduceIte] using ext
    exact run_far (test := fun s => zeroHolds is32 ne (r (.GPR rt) s)) hsk h ext' L
  · have hz := zeroBranch_spec defaultZoneMap base rt is32 ne hr
      (L.site h (by omega) (Nat.le_refl _) (by simp [measureBcondWords])) ext
    exact Jumps.of_step (f := fun s => if zeroHolds is32 ne (r (.GPR rt) s) then j else i + 1)
      hz h.err h.at'

theorem run_bit {rt : BitVec 5} (hr : rt ≠ 31#5) (ne near : Bool)
    (h : Here base img b i s) (ext : CodeBufExtends (emitBitBranch b ne rt tgt near) cb)
    (L : Link cb offs tgt i (measureBcondWords near) j (if near then 13 else 25)) :
    Jumps base img 0 s
      (if (r (.GPR rt) s).getLsbD 0 == ne then j else i + measureBcondWords near) := by
  have hle := ext.bytesPrefix.1
  rw [emitBitBranch_size] at hle
  cases near
  · exact run_far (test := fun s => (r (.GPR rt) s).getLsbD 0 == ne) (skip_bit rt hr ne) h ext L
  · exact Jumps.of_step (f := fun s => if (r (.GPR rt) s).getLsbD 0 == ne then j else i + 1)
      (bitBranch_spec defaultZoneMap base rt ne hr
        (L.site h (by omega) (Nat.le_refl _) (by simp [measureBcondWords])) ext) h.err h.at'

/-! ## Comparisons -/

/-- Executing `op` sets the flags so that condition `cc` holds exactly when `test` does. -/
def FlagSpec (op : BitVec 32) (cc : BitVec 4) (test : ArmState → Bool) : Prop :=
  ∀ (addr : BitVec 64) (s : ArmState), r .ERR s = .None → r .PC s = addr →
    fetch_inst addr s = some op →
    Arm64Frame defaultZoneMap flagsBit 0 s (stepi_arm64_ext s) ∧
    r .PC (stepi_arm64_ext s) = addr + 4#64 ∧ ConditionHolds cc (stepi_arm64_ext s) = test s

theorem FlagSpec.of_pstate {op : BitVec 32} {cc : BitVec 4} {test : ArmState → Bool}
    (ps : ArmState → PState)
    (h : ∀ (addr : BitVec 64) (s : ArmState), r .ERR s = .None → r .PC s = addr →
      fetch_inst addr s = some op →
      stepi_arm64_ext s = write_pstate (ps s) (w .PC (addr + 4#64) s))
    (ht : ∀ s u, ConditionHolds cc (write_pstate (ps s) u) = test s) : FlagSpec op cc test := by
  intro addr s he hp hf
  rw [h addr s he hp hf]
  exact ⟨arm64Frame_write_pstate_w_pc _ _ _ he, by rw [r_pc_write_pstate, r_of_w_same], ht _ _⟩

theorem flag_cmp64 {rn rm : BitVec 5} (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) {cond : JmpCond}
    (hc : cond ≠ .set) : FlagSpec (encodeCmpReg64 rn rm) (jmpCondToArmCond cond)
      (fun s => evalJcc64 cond (.ofBitVec (r (.GPR rn) s)) (.ofBitVec (r (.GPR rm) s))) :=
  fun addr s he hp hf =>
    have ⟨a, b', c⟩ := (stepSpec_cmpReg64 defaultZoneMap addr rn rm hn hm).sound s he ⟨hp, hf⟩
    ⟨a, b', c cond hc⟩

theorem flag_cmpImm64 {rn : BitVec 5} (imm : BitVec 12) {cond : JmpCond} (hc : cond ≠ .set) :
    FlagSpec (Arm64Emit.encodeCmpImm64 rn imm) (jmpCondToArmCond cond)
      (fun s => evalJcc64 cond (.ofBitVec (r (.GPR rn) s)) (.ofBitVec (zeroExtend 64 imm))) :=
  fun addr s he hp hf =>
    have ⟨a, b', c⟩ := (stepSpec_cmpImm64 defaultZoneMap addr rn imm).sound s he ⟨hp, hf⟩
    ⟨a, b', c cond hc⟩

theorem flag_tst64 {rn rm : BitVec 5} (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    FlagSpec (encodeTstReg64 rn rm) Cond.ne
      (fun s => evalJcc64 .set (.ofBitVec (r (.GPR rn) s)) (.ofBitVec (r (.GPR rm) s))) :=
  fun addr s he hp hf => (stepSpec_tstReg64 defaultZoneMap addr rn rm hn hm).sound s he ⟨hp, hf⟩

theorem flag_cmp32 {rn rm : BitVec 5} (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) {cond : JmpCond}
    (hc : cond ≠ .set) : FlagSpec (encodeCmpReg32 rn rm) (jmpCondToArmCond cond)
      (fun s => evalJcc32 cond (.ofBitVec (r (.GPR rn) s)) (.ofBitVec (r (.GPR rm) s))) :=
  .of_pstate (fun s => (AddWithCarry (setWidth 32 (r (.GPR rn) s))
      (~~~(setWidth 32 (r (.GPR rm) s))) 1#1).2)
    (fun addr s he hp hf => by
      rw [stepi_ext_eq_stepi_of_decode he hp hf (decode_encodeSubsReg32 31#5 rn rm 0#2 0#6)
        ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)]
      exact stepper_CMP_reg32 lnsymNativeStepper s addr rn rm hn hm he hp hf)
    (fun s u => conditionHolds_cmp32_eq_evalJcc32 cond hc _ _ u)

theorem flag_tst32 {rn rm : BitVec 5} (hn : rn ≠ 31#5) (hm : rm ≠ 31#5) :
    FlagSpec (encodeTstReg32 rn rm) Cond.ne
      (fun s => evalJcc32 .set (.ofBitVec (r (.GPR rn) s)) (.ofBitVec (r (.GPR rm) s))) :=
  .of_pstate (fun s => DPR.logical_shifted_reg_update_pstate
      (setWidth 32 (r (.GPR rn) s &&& r (.GPR rm) s)))
    (fun addr s he hp hf => by
      rw [stepi_ext_eq_stepi_of_decode he hp hf (decode_encodeAndsReg32 31#5 rn rm 0#2 0#6)
        ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)]
      exact stepper_TST_reg32 lnsymNativeStepper s addr rn rm hn hm he hp hf)
    (fun s u => conditionHolds_tst32_eq_evalJcc32_set _ _ u)

theorem flag_cmpImm32 {rn : BitVec 5} (imm : BitVec 12) {cond : JmpCond} (hc : cond ≠ .set) :
    FlagSpec (encodeCmpImm32 rn imm) (jmpCondToArmCond cond)
      (fun s => evalJcc32 cond (.ofBitVec (r (.GPR rn) s)) (.ofBitVec (zeroExtend 64 imm))) :=
  .of_pstate (fun s => (AddWithCarry (setWidth 32 (r (.GPR rn) s))
      (~~~(setWidth 32 (zeroExtend 64 imm))) 1#1).2)
    (fun addr s he hp hf => by
      rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ he hp hf
        (decode_encodeSubsImm32 31#5 rn imm 0#1)]
      have h0 : setWidth 32 (zeroExtend 64 imm) = zeroExtend 32 imm := by
        apply BitVec.eq_of_toNat_eq
        simp only [zeroExtend_eq_setWidth, toNat_setWidth]
        omega
      have himm : zeroExtend 32 (~~~(0#52 ++ imm)) = ~~~(zeroExtend 32 imm) := by
        apply BitVec.eq_of_toNat_eq
        simp only [zeroExtend_eq_setWidth, toNat_setWidth, toNat_append, toNat_not, toNat_ofNat,
          Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
        omega
      rw [h0]
      simp [exec_inst_arm64_ext, MemAndCallSim.exec_inst_arm64_full, exec_inst_arm64, exec_inst,
        DPI.exec_add_sub_imm, read_gpr, write_gpr_zr, read_pc, hp, write_pc, himm])
    (fun s u => conditionHolds_cmp32_eq_evalJcc32 cond hc _ _ u)

/-- A flag-setting word, positioned at the next one. -/
theorem run_flag {op : BitVec 32} {cc : BitVec 4} {test : ArmState → Bool}
    (spec : FlagSpec op cc test) (h : Here base img b i s)
    (ext : CodeBufExtends (b.emitArm64Word op) cb) :
    ∃ t, HostRun base img flagsBit s (b.emitArm64Word op) (i + 1) t ∧
      ConditionHolds cc t = test s := by
  obtain ⟨hf, hp, hv⟩ := spec _ s h.err h.at'.2 (fetch_emitted_word h.wf h.pos ext h.at'.1)
  exact ⟨_, ⟨⟨1, stepN_arm64HostMachine_of_runSteps 1 s⟩, hf, hf.err, h.wf.emitArm64Word op,
    by rw [emitArm64Word_size, h.pos]; omega,
    loadedArm64_of_program_eq h.at'.1 hf.prog, hp.trans (wordAddr_succ _ _)⟩, hv⟩

/-- The condition is a real one, so its inversion negates it. -/
def RealCond (cc : BitVec 4) : Prop := cc ≠ 14#4 ∧ cc ≠ 15#4

theorem real_ne : RealCond Cond.ne := by unfold RealCond; decide
theorem real_eq : RealCond Cond.eq := by unfold RealCond; decide
theorem real_jmp (c : JmpCond) : RealCond (jmpCondToArmCond c) := by
  unfold RealCond; cases c <;> decide

/-- Host code that leaves `cc` equal to `res`, touching only scratch registers and flags. -/
def FlagHost (base : BitVec 64) (im : ByteArray) (s : ArmState) (b' : CodeBuf) (p : Nat)
    (cc : BitVec 4) (res : Bool) : Prop :=
  RealCond cc ∧ ∃ (m : UInt32) (t : ArmState), HostRun base im m s b' p t ∧
    Keeps m (fun _ => True) ∧ ConditionHolds cc t = res

theorem flags_word {op : BitVec 32} {cc : BitVec 4} {test : ArmState → Bool} {res : Bool}
    (hcc : RealCond cc) (spec : FlagSpec op cc test) (h : Here base img b i s)
    (ext : CodeBufExtends (b.emitArm64Word op) cb) (hv : test s = res) :
    FlagHost base img s (b.emitArm64Word op) (i + 1) cc res := by
  obtain ⟨t, hr, ht⟩ := run_flag spec h ext
  exact ⟨hcc, _, t, hr, keeps_flags _, ht.trans hv⟩

theorem flags_tmp {op : BitVec 32} {cc : BitVec 4} {test : ArmState → Bool} {res : Bool}
    {lhs : BitVec 5} (hl : lhs ≠ xTmp1) (u : UInt64) (hcc : RealCond cc)
    (spec : FlagSpec op cc test) (h : Here base img b i s)
    (ext : CodeBufExtends ((emitMovImm64ToBuf b xTmp1 u).emitArm64Word op) cb)
    (hv : ∀ t, r (.GPR lhs) t = r (.GPR lhs) s → r (.GPR xTmp1) t = u.toBitVec → test t = res) :
    FlagHost base img s ((emitMovImm64ToBuf b xTmp1 u).emitArm64Word op)
      (i + (measureMovImm64Words u + 1)) cc res := by
  obtain ⟨t, hr, ht⟩ := run_mov (rd := xTmp1) (by decide) u h ((CodeBufExtends.emitArm64Word _ op).trans ext)
  obtain ⟨t', hr', ht'⟩ := run_flag spec hr.here ext
  exact ⟨hcc, _, t', hr.trans hr', (keeps_tmp1 _).or (keeps_flags _),
    ht'.trans (hv t (hr.frame.gpr _ (spares_regBit hl.symm)) ht)⟩

theorem evalJcc32_congr (c : JmpCond) {a a' x x' : UInt64} (ha : a.toUInt32 = a'.toUInt32)
    (hx : x.toUInt32 = x'.toUInt32) : evalJcc32 c a x = evalJcc32 c a' x' := by
  unfold evalJcc32; rw [ha, hx]

theorem set_beq {cond : JmpCond} (h : (cond == .set) = true) : cond = .set := by
  cases cond <;> first | rfl | exact absurd h (by decide)
theorem set_bne {cond : JmpCond} (h : ¬(cond == .set) = true) : cond ≠ .set :=
  fun e => h (by rw [e]; rfl)

theorem cmpImm_small (imm : Int32) (h0 : 0 ≤ imm.toInt) (h1 : imm.toInt < 4096) :
    UInt64.ofBitVec (zeroExtend 64 (BitVec.ofNat 12 imm.toInt.toNat)) = sext32To64 imm := by
  apply UInt64.eq_of_toBitVec_eq
  rw [sext32To64_eq_sextInt64, UInt64.toBitVec_ofBitVec]
  change _ = BitVec.ofInt 64 imm.toInt
  trjitt_bv_arith

/-- **64-bit flags for every condition**, register or immediate operand. -/
theorem cmp64_host {lhs rhs : BitVec 5} {cond : JmpCond} {isImm : Bool} {imm : Int32}
    {a c : UInt64} (hl : lhs ≠ 31#5) (hlt : lhs ≠ xTmp1) (hla : r (.GPR lhs) s = a.toBitVec)
    (hr : isImm = false → rhs ≠ 31#5 ∧ r (.GPR rhs) s = c.toBitVec)
    (hi : isImm = true → c = sext32To64 imm) (h : Here base img b i s)
    (ext : CodeBufExtends (emitCmp64FlagsToBuf b cond lhs isImm rhs imm).1 cb) :
    FlagHost base img s (emitCmp64FlagsToBuf b cond lhs isImm rhs imm).1
      (i + measureCmp64FlagsWords cond isImm imm) (emitCmp64FlagsToBuf b cond lhs isImm rhs imm).2
      (evalJcc64 cond a c) := by
  have ht1 : xTmp1 ≠ 31#5 := by decide
  unfold emitCmp64FlagsToBuf at ext ⊢; unfold measureCmp64FlagsWords
  cases isImm <;> simp only [Bool.false_eq_true, ↓reduceIte] at ext ⊢
  · obtain ⟨h3, h4⟩ := hr rfl
    by_cases hc : (cond == .set) = true <;>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at ext ⊢
    · obtain rfl := set_beq hc
      exact flags_word real_ne (flag_tst64 hl h3) h ext (by rw [hla, h4])
    · exact flags_word (real_jmp _) (flag_cmp64 hl h3 (set_bne hc)) h ext (by rw [hla, h4])
  · obtain rfl := hi rfl
    by_cases hc : (cond == .set) = true <;>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at ext ⊢
    · obtain rfl := set_beq hc
      exact flags_tmp hlt _ real_ne (flag_tst64 hl ht1) h ext
        (fun t e1 e2 => by rw [e1, e2, hla])
    · split at ext <;> rename_i hv <;> simp only [hv, ↓reduceIte, Bool.false_eq_true]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        exact flags_word (real_jmp _) (flag_cmpImm64 _ (set_bne hc)) h ext
          (by rw [hla, cmpImm_small imm hv.1 hv.2])
      · exact flags_tmp hlt _ (real_jmp _) (flag_cmp64 hl ht1 (set_bne hc)) h ext
          (fun t e1 e2 => by rw [e1, e2, hla])

theorem toUInt32_toUInt64 (x : UInt32) : x.toUInt64.toUInt32 = x := by
  apply UInt32.eq_of_toBitVec_eq
  rw [uint64_toUInt32_toBitVec, low32_u64]

/-- **32-bit flags for every condition**, register or immediate operand. -/
theorem cmp32_host {lhs rhs : BitVec 5} {cond : JmpCond} {isImm : Bool} {imm : Int32}
    {a c : UInt64} (hl : lhs ≠ 31#5) (hlt : lhs ≠ xTmp1) (hla : r (.GPR lhs) s = a.toBitVec)
    (hr : isImm = false → rhs ≠ 31#5 ∧ r (.GPR rhs) s = c.toBitVec)
    (hi : isImm = true → c = sext32To64 imm) (h : Here base img b i s)
    (ext : CodeBufExtends (emitCmp32FlagsToBuf b cond lhs isImm rhs imm).1 cb) :
    FlagHost base img s (emitCmp32FlagsToBuf b cond lhs isImm rhs imm).1
      (i + measureCmp32FlagsWords cond isImm imm) (emitCmp32FlagsToBuf b cond lhs isImm rhs imm).2
      (evalJcc32 cond a c) := by
  have ht1 : xTmp1 ≠ 31#5 := by decide
  have himm : (imm.toUInt32.toUInt64).toUInt32 = (sext32To64 imm).toUInt32 := by
    rw [toUInt32_toUInt64, low32_sext]
  unfold emitCmp32FlagsToBuf at ext ⊢; unfold measureCmp32FlagsWords
  cases isImm <;> simp only [Bool.false_eq_true, ↓reduceIte] at ext ⊢
  · obtain ⟨h3, h4⟩ := hr rfl
    by_cases hc : (cond == .set) = true <;>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at ext ⊢
    · obtain rfl := set_beq hc
      exact flags_word real_ne (flag_tst32 hl h3) h ext (by rw [hla, h4])
    · exact flags_word (real_jmp _) (flag_cmp32 hl h3 (set_bne hc)) h ext (by rw [hla, h4])
  · obtain rfl := hi rfl
    by_cases hc : (cond == .set) = true <;>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at ext ⊢
    · obtain rfl := set_beq hc
      exact flags_tmp hlt _ real_ne (flag_tst32 hl ht1) h ext
        (fun t e1 e2 => by rw [e1, e2, hla]; exact evalJcc32_congr _ rfl himm)
    · split at ext <;> rename_i hv <;> simp only [hv, ↓reduceIte]
      · refine flags_word (real_jmp _) (flag_cmpImm32 _ (set_bne hc)) h ext ?_
        rw [hla]
        refine evalJcc32_congr _ rfl ?_
        rw [low32_sext]
        apply UInt32.eq_of_toBitVec_eq
        apply BitVec.eq_of_toNat_eq
        rw [uint64_toUInt32_toBitVec, UInt64.toBitVec_ofBitVec, toNat_setWidth,
          zeroExtend_eq_setWidth, toNat_setWidth, toNat_ofNat]
        change _ = imm.toUInt32.toNat
        omega
      · exact flags_tmp hlt _ (real_jmp _) (flag_cmp32 hl ht1 (set_bne hc)) h ext
          (fun t e1 e2 => by rw [e1, e2, hla]; exact evalJcc32_congr _ rfl himm)

theorem keeps_tmp2 (P : Nat → Prop) : Keeps (regBit xTmp2.toNat) P :=
  ⟨spares_regBit (by decide), fun _ hj _ => spares_regBit (Ne.symm (sbpfGpr_ne_xTmp2 hj)),
    by unfold Scratch; decide⟩

theorem FlagHost.prepend {b₁ b₂ : CodeBuf} {p q : Nat} {m : UInt32} {t : ArmState}
    {cc : BitVec 4} {res : Bool} (h₁ : HostRun base img m s b₁ p t) (hk : Keeps m (fun _ => True))
    (h₂ : FlagHost base img t b₂ q cc res) : FlagHost base img s b₂ q cc res := by
  obtain ⟨hcc, m₂, u, hr, hk₂, hv⟩ := h₂
  exact ⟨hcc, _, u, h₁.trans hr, hk.or hk₂, hv⟩

theorem FlagSpec.invert {op : BitVec 32} {test : ArmState → Bool} (h : FlagSpec op Cond.ne test) :
    FlagSpec op Cond.eq (fun s => !(test s)) := by
  intro addr s he hp hf
  obtain ⟨h1, h2, h3⟩ := h addr s he hp hf
  refine ⟨h1, h2, ?_⟩
  show _ = !(test s)
  rw [← h3, ← conditionHolds_invert Cond.ne (by decide) (by decide)]
  rfl

theorem ext_cmp64 (b : CodeBuf) (cond : JmpCond) (lhs : BitVec 5) (isImm : Bool)
    (rhs : BitVec 5) (imm : Int32) :
    CodeBufExtends b (emitCmp64FlagsToBuf b cond lhs isImm rhs imm).1 := by
  unfold emitCmp64FlagsToBuf
  dsimp only
  repeat' split
  all_goals first
    | exact CodeBufExtends.emitArm64Word _ _
    | exact (ext_mov _ _ _).trans (CodeBufExtends.emitArm64Word _ _)

theorem ext_cmp32 (b : CodeBuf) (cond : JmpCond) (lhs : BitVec 5) (isImm : Bool)
    (rhs : BitVec 5) (imm : Int32) :
    CodeBufExtends b (emitCmp32FlagsToBuf b cond lhs isImm rhs imm).1 := by
  unfold emitCmp32FlagsToBuf
  dsimp only
  repeat' split
  all_goals first
    | exact CodeBufExtends.emitArm64Word _ _
    | exact (ext_mov _ _ _).trans (CodeBufExtends.emitArm64Word _ _)

theorem ext_bcond (b : CodeBuf) (cc : BitVec 4) (tgt : UInt32) (near : Bool)
    (hfit : (emitBcondToTarget b cc tgt near).bytes.size < 2 ^ 32) :
    CodeBufExtends b (emitBcondToTarget b cc tgt near) := by
  rw [emitBcondToTarget_size] at hfit
  cases near
  · exact (CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitFixupWord _ _ _ _ (by
      rw [emitArm64Word_size]; simp [measureBcondWords] at hfit; omega))
  · exact CodeBufExtends.emitFixupWord _ _ _ _ (by omega)

theorem ext_zero (b : CodeBuf) (is32 ne : Bool) (rt : BitVec 5) (tgt : UInt32) (near : Bool)
    (hfit : (emitZeroBranch b is32 ne rt tgt near).bytes.size < 2 ^ 32) :
    CodeBufExtends b (emitZeroBranch b is32 ne rt tgt near) := by
  rw [emitZeroBranch_size] at hfit
  have h1 : b.bytes.size < 2 ^ 32 := by omega
  have h2 : near = false → ∀ w, (b.emitArm64Word w).bytes.size < 2 ^ 32 := fun e w => by
    subst e; rw [emitArm64Word_size]; simp [measureBcondWords] at hfit; omega
  cases is32 <;> cases near <;> cases ne <;>
    simp only [emitZeroBranch, emitCbzToTarget, emitCbnzToTarget, Bool.false_eq_true, ↓reduceIte] <;>
    first
      | exact CodeBufExtends.emitFixupWord _ _ _ _ h1
      | exact (CodeBufExtends.emitArm64Word _ _).trans
          (CodeBufExtends.emitFixupWord _ _ _ _ (h2 rfl _))

theorem ext_immJcc (b : CodeBuf) (is32 : Bool) (cond : JmpCond) (dst : Reg) (imm : Int32)
    (tgt : UInt32) (near : Bool)
    (hfit : (emitImmJcc b is32 cond dst imm tgt near).bytes.size < 2 ^ 32) :
    CodeBufExtends b (emitImmJcc b is32 cond dst imm tgt near) := by
  unfold emitImmJcc at hfit ⊢
  split
  · rename_i hz
    rw [ite_eq_left hz] at hfit
    exact ext_zero _ _ _ _ _ _ hfit
  · rename_i hz
    rw [ite_eq_right hz] at hfit
    cases is32
    · exact (ext_cmp64 b cond (gprOf dst) true 31#5 imm).trans (ext_bcond _ _ _ _ hfit)
    · exact (ext_cmp32 b cond (gprOf dst) true 31#5 imm).trans (ext_bcond _ _ _ _ hfit)

/-- Flags and the branch on them. -/
theorem FlagHost.branch {b₁ : CodeBuf} {p : Nat} {cc : BitVec 4} {res : Bool} (near : Bool)
    (h : CodeBufExtends b₁ cb → FlagHost base img s b₁ p cc res)
    (ext : CodeBufExtends (emitBcondToTarget b₁ cc tgt near) cb)
    (L : Link cb offs tgt p (measureBcondWords near) j (condBits near)) :
    ∃ m, Keeps m (fun _ => True) ∧
      Jumps base img m s (if res then j else p + measureBcondWords near) := by
  have e1 := ext_bcond b₁ cc tgt near (Nat.lt_of_le_of_lt ext.bytesPrefix.1 L.small)
  obtain ⟨⟨c1, c2⟩, m, t, hr, hk, ht⟩ := h (e1.trans ext)
  have hj := run_bcond near c1 c2 hr.here ext L
  rw [ht] at hj
  exact ⟨_, hk.or (keeps_zero _), HostRun.jumps hr hj⟩

end

#trjitt_verify_axioms run_far
#trjitt_verify_axioms run_bcond
#trjitt_verify_axioms run_zero
#trjitt_verify_axioms run_bit
#trjitt_verify_axioms cmp64_host
#trjitt_verify_axioms cmp32_host
#trjitt_verify_axioms FlagHost.branch

end Trjitt.Backend.Arm64BranchHost
