import Trjitt.AxiomGate
import Trjitt.Emit.Arm64Stepper

/-!
# Frame lemmas for the shipped ARMv8-A control-transfer emitters (`Trjitt.Emit.Arm64BranchFrames`)

Per-op facts about the words the shipped emitter produces for every IR control transfer:
`emitSbpfInsnAt` on `ja`, `jcc64Imm`, `jcc64Reg`, `jcc32Imm`, `jcc32Reg` (used both by the hot
path through `emitSbpfInsnFastAt` and by the cold per-op path through `emitIrOpAt`).

Each lemma starts from a host state whose `PC` is the word offset `curOff` of an image loaded at
`cb`, with the emitted words in the instruction memory, and shows that the code runs to word
offset `pcMap[target]` when the sBPF branch condition (read from the host registers pinned to the
guest registers) holds, and to the fall-through offset otherwise. Only the scratch registers
`xTmp1`/`xTmp2` and the flags may change (`BranchFrame`). The only side condition is that the
encoded displacement fits its immediate field, which the layout guarantees.
-/

namespace Trjitt.Emit.Arm64BranchFrames

open BitVec
open Trjitt.Sbpf
open Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64
open Trjitt.Emit.Arm64Stepper

/-- Host address of word offset `o` in an image loaded at `cb`. -/
abbrev wordAddr (cb : BitVec 64) (o : Nat) : BitVec 64 := cb + BitVec.ofNat 64 (4 * o)

theorem wordAddr_add (cb : BitVec 64) (o k : Nat) :
    wordAddr cb o + BitVec.ofNat 64 (4 * k) = wordAddr cb (o + k) := by
  simp only [wordAddr, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem wordAddr_succ (cb : BitVec 64) (o : Nat) : wordAddr cb o + 4#64 = wordAddr cb (o + 1) := by
  simpa using wordAddr_add cb o 1

/-- A `w`-bit PC-relative word displacement `tgt - fromOff` encoded at `wordAddr cb fromOff`
lands at `wordAddr cb tgt`. -/
theorem wordAddr_disp (cb : BitVec 64) (w : Nat) (hw : 2 ≤ w) (hw62 : w ≤ 62) (fromOff tgt : Nat)
    (hr : BranchDispInRange w ((tgt : Int) - (fromOff : Int))) :
    wordAddr cb fromOff +
      BitVec.signExtend 64 (BitVec.ofInt w ((tgt : Int) - (fromOff : Int)) ++ (0b00#2 : BitVec 2)) =
    wordAddr cb tgt := by
  rw [signExtend_branchDisp_append_00 w hw hw62 _ hr]
  simp only [wordAddr, BitVec.add_assoc]
  congr 1
  rw [← BitVec.ofInt_natCast 64 (4 * fromOff), ← BitVec.ofInt_add, ← BitVec.ofInt_natCast 64 (4 * tgt)]
  congr 1
  push_cast
  omega

/-- Frame of a control-transfer sequence: `ERR` stays clear, `PC` is `pc'`, every general register
other than the scratch pair `xTmp1`/`xTmp2` (including `SP`/`X31` and the link register) is
unchanged, and instruction and data memory are untouched. Flags may change. -/
structure BranchFrame (s s' : ArmState) (pc' : BitVec 64) : Prop where
  err  : r .ERR s' = .None
  pc   : r .PC s' = pc'
  gpr  : ∀ reg : BitVec 5, reg ≠ xTmp1 → reg ≠ xTmp2 → r (.GPR reg) s' = r (.GPR reg) s
  prog : s'.program = s.program
  mem  : s'.mem = s.mem

theorem BranchFrame.of_w_pc {s : ArmState} {pc' : BitVec 64} (h_err : r .ERR s = .None) :
    BranchFrame s (w .PC pc' s) pc' :=
  ⟨by rw [r_of_w_different (by decide)]; exact h_err, r_of_w_same,
   fun _ _ _ => r_of_w_different (fun h => StateField.noConfusion h),
   by simp [w_program], by rw [ArmState.mem_w_eq_mem]⟩

theorem BranchFrame.of_pstate_pc {s : ArmState} (ps : PState) (pc' : BitVec 64)
    (h_err : r .ERR s = .None) :
    BranchFrame s (write_pstate ps (w .PC pc' s)) pc' :=
  ⟨by rw [r_err_write_pstate, r_of_w_different (by decide)]; exact h_err,
   (r_pc_write_pstate _ _).trans r_of_w_same,
   fun _ _ _ => by rw [r_gpr_write_pstate, r_of_w_different (fun h => StateField.noConfusion h)],
   by simp [write_pstate, w_program], by simp [write_pstate, ArmState.mem_w_eq_mem]⟩

theorem BranchFrame.trans {s s₁ s₂ : ArmState} {pc₁ pc₂ : BitVec 64}
    (h₁ : BranchFrame s s₁ pc₁) (h₂ : BranchFrame s₁ s₂ pc₂) : BranchFrame s s₂ pc₂ :=
  ⟨h₂.err, h₂.pc, fun reg h1 h2 => (h₂.gpr reg h1 h2).trans (h₁.gpr reg h1 h2),
   h₂.prog.trans h₁.prog, h₂.mem.trans h₁.mem⟩

/-- Value of guest register `reg` as read from its pinned host register. -/
abbrev hostReg (s : ArmState) (reg : Reg) : UInt64 := UInt64.ofBitVec (r (.GPR (sbpfGpr reg.toNat)) s)

theorem sbpfGpr_ne_tmp1 {i : Nat} (hi : i < 11) : sbpfGpr i ≠ xTmp1 := Trjitt.Emit.Arm64.sbpfGpr_ne_xTmp1 hi
theorem sbpfGpr_ne_tmp2 {i : Nat} (hi : i < 11) : sbpfGpr i ≠ xTmp2 := Trjitt.Emit.Arm64.sbpfGpr_ne_xTmp2 hi


theorem runSteps_add (stepFn : ArmState → ArmState) (a b : Nat) (s : ArmState) :
    runSteps stepFn (a + b) s = runSteps stepFn b (runSteps stepFn a s) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [show n + 1 + b = (n + b) + 1 by omega]
    exact ih (stepFn s)

theorem uint64_ofBitVec_ofNat_toNat (u : UInt64) : UInt64.ofBitVec (BitVec.ofNat 64 u.toNat) = u := by
  apply UInt64.toBitVec_inj.mp
  simp

theorem sext32To64_zero : sext32To64 0 = 0 := by decide

/-- `CMP Xn, #imm12` compares against `sext32To64 imm` whenever `0 ≤ imm < 4096`. -/
theorem zeroExtend_imm12_eq_sext (imm : Int32) (h0 : 0 ≤ imm.toInt) (h1 : imm.toInt < 4096) :
    BitVec.zeroExtend 64 (BitVec.ofNat 12 imm.toInt.toNat) = (sext32To64 imm).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, sext32To64]
  simp
  have hse : (BitVec.signExtend 64 imm.toBitVec).toInt = imm.toBitVec.toInt :=
    BitVec.toInt_signExtend_of_le (by omega)
  have hti : imm.toInt = imm.toBitVec.toInt := rfl
  have hc := BitVec.toInt_eq_toNat_cond (BitVec.signExtend 64 imm.toBitVec)
  have hcn : (imm.toNatClampNeg : Int) = imm.toInt := by rw [Int32.toNatClampNeg]; omega
  split at hc <;> omega

theorem evalJcc64_eq_zero (x : BitVec 64) :
    evalJcc64 .eq (UInt64.ofBitVec x) (sext32To64 0) = decide (x = 0#64) := by
  rw [sext32To64_zero]; simp only [evalJcc64]
  rw [Bool.eq_iff_iff]; simp [← UInt64.toBitVec_inj]

theorem evalJcc64_ne_zero (x : BitVec 64) :
    evalJcc64 .ne (UInt64.ofBitVec x) (sext32To64 0) = decide (x ≠ 0#64) := by
  rw [sext32To64_zero]; simp only [evalJcc64]
  rw [Bool.eq_iff_iff]; simp [← UInt64.toBitVec_inj]

theorem evalJcc32_eq_zero (x : BitVec 64) :
    evalJcc32 .eq (UInt64.ofBitVec x) (sext32To64 0) = decide (BitVec.setWidth 32 x = 0#32) := by
  rw [sext32To64_zero]; simp only [evalJcc32]
  rw [Bool.eq_iff_iff]; simp [← UInt32.toBitVec_inj]

theorem evalJcc32_ne_zero (x : BitVec 64) :
    evalJcc32 .ne (UInt64.ofBitVec x) (sext32To64 0) = decide (BitVec.setWidth 32 x ≠ 0#32) := by
  rw [sext32To64_zero]; simp only [evalJcc32]
  rw [Bool.eq_iff_iff]; simp [← UInt32.toBitVec_inj]

theorem jmpCond_eq_of_beq {c d : JmpCond} (h : (c == d) = true) : c = d := by
  cases c <;> cases d <;> first | rfl | exact absurd h (by decide)

theorem ite_wordAddr (cb : BitVec 64) (p : Prop) [Decidable p] (a b : Nat) :
    (if p then wordAddr cb a else wordAddr cb b) = wordAddr cb (if p then a else b) := by
  split <;> rfl

/-- The immediate compare-and-branch word sequence emitted for `jcc64Imm` (and, followed by an
optional fall-through `B`, for the immediate fused branches). Equal by `rfl` to the shipped
emitter's output (`emitSbpfInsnAt_jcc64Imm_eq`). -/
def jccImm64Words (cond : JmpCond) (rd : BitVec 5) (tgtOff off0 : Nat) (imm : Int32) :
    List (BitVec 32) :=
  let relOf (tgt fromOff : Nat) : Int := (tgt : Int) - (fromOff : Int)
  if imm == 0 && cond == .eq then
    [encodeCbz64 rd (BitVec.ofInt 19 (relOf tgtOff off0))]
  else if imm == 0 && cond == .ne then
    [encodeCbnz64 rd (BitVec.ofInt 19 (relOf tgtOff off0))]
  else if cond != .set && 0 ≤ imm.toInt && imm.toInt < 4096 then
    [encodeCmpImm64 rd (BitVec.ofNat 12 imm.toInt.toNat),
     encodeBcond (jmpCondToArmCond cond) (BitVec.ofInt 19 (relOf tgtOff (off0 + 1)))]
  else
    let iw := emitMovImm64 xTmp1 (Sbpf.sext32To64 imm)
    let cmpW := if cond == .set then encodeTstReg64 rd xTmp1 else encodeCmpReg64 rd xTmp1
    let brOff := off0 + iw.length + 1
    iw ++ [cmpW, encodeBcond (jmpCondToArmCond cond) (BitVec.ofInt 19 (relOf tgtOff brOff))]

section Frames

variable {stepFn : ArmState → ArmState} (S : Arm64NativeStepper stepFn)
include S

/-- `B.cond` encoded with displacement `tgt - fromOff` at offset `fromOff`. -/
theorem stepper_bcond_to (s : ArmState) (cb : BitVec 64) (cond : BitVec 4) (fromOff tgt : Nat)
    (hr : BranchDispInRange 19 ((tgt : Int) - (fromOff : Int)))
    (h_err : r .ERR s = .None) (h_pc : r .PC s = wordAddr cb fromOff)
    (h_fetch : fetch_inst (wordAddr cb fromOff) s =
      some (encodeBcond cond (BitVec.ofInt 19 ((tgt : Int) - (fromOff : Int))))) :
    BranchFrame s (stepFn s) (wordAddr cb (if ConditionHolds cond s then tgt else fromOff + 1)) := by
  rw [S.step_eq h_err h_pc h_fetch (fun _ h => by rw [decode_encodeBcond] at h; cases h; trivial),
    stepi_encodeBcond_gen s _ cond _ h_err h_pc h_fetch, wordAddr_disp cb 19 (by omega) (by omega) _ _ hr,
    wordAddr_succ]
  have : (if ConditionHolds cond s = true then wordAddr cb tgt else wordAddr cb (fromOff + 1)) =
      wordAddr cb (if ConditionHolds cond s then tgt else fromOff + 1) := by
    split <;> rfl
  rw [this]
  exact BranchFrame.of_w_pc h_err

/-- `B` encoded with displacement `tgt - fromOff` at offset `fromOff`. -/
theorem stepper_b_to (s : ArmState) (cb : BitVec 64) (fromOff tgt : Nat)
    (hr : BranchDispInRange 26 ((tgt : Int) - (fromOff : Int)))
    (h_err : r .ERR s = .None) (h_pc : r .PC s = wordAddr cb fromOff)
    (h_fetch : fetch_inst (wordAddr cb fromOff) s =
      some (encodeB (BitVec.ofInt 26 ((tgt : Int) - (fromOff : Int))))) :
    BranchFrame s (stepFn s) (wordAddr cb tgt) := by
  rw [S.step_eq h_err h_pc h_fetch (fun _ h => by rw [decode_encodeB] at h; cases h; trivial),
    stepi_encodeB s _ _ h_err h_pc h_fetch, wordAddr_disp cb 26 (by omega) (by omega) _ _ hr]
  exact BranchFrame.of_w_pc h_err

/-- A 64-bit register compare (`TST` for `.set`, `CMP` otherwise) sets the flags so that
`jmpCondToArmCond cond` holds exactly when `evalJcc64 cond` does. -/
theorem stepper_cmpReg64_cond (s : ArmState) (cb : BitVec 64) (cond : JmpCond) (o : Nat)
    (rn rm : BitVec 5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = wordAddr cb o)
    (h_fetch : fetch_inst (wordAddr cb o) s =
      some (if cond == .set then encodeTstReg64 rn rm else encodeCmpReg64 rn rm)) :
    BranchFrame s (stepFn s) (wordAddr cb (o + 1)) ∧
    ConditionHolds (jmpCondToArmCond cond) (stepFn s) =
      evalJcc64 cond (UInt64.ofBitVec (r (.GPR rn) s)) (UInt64.ofBitVec (r (.GPR rm) s)) := by
  by_cases hset : cond = .set
  · subst hset
    rw [if_pos (by decide)] at h_fetch
    rw [stepper_TST_reg64 S s _ rn rm h_rn h_rm h_err h_pc h_fetch, wordAddr_succ]
    refine ⟨BranchFrame.of_pstate_pc _ _ h_err, ?_⟩
    simpa [jmpCondToArmCond] using
      SuperInsnArm64.conditionHolds_tst_eq_evalJcc64_set (r (.GPR rn) s) (r (.GPR rm) s)
        (w .PC (wordAddr cb (o + 1)) s)
  · have hb : ¬ ((cond == .set) = true) := by revert hset; cases cond <;> decide
    rw [if_neg hb] at h_fetch
    rw [stepper_CMP_reg64 S s _ rn rm h_rn h_rm h_err h_pc h_fetch, wordAddr_succ]
    refine ⟨BranchFrame.of_pstate_pc _ _ h_err, ?_⟩
    rw [jmpCondToArmCond_eq_super]
    exact SuperInsnArm64.conditionHolds_cmp_eq_evalJcc64 cond hset (r (.GPR rn) s) (r (.GPR rm) s) _

/-- **`jcc64Reg` frame lemma** for the shipped `emitSbpfInsnAt`. -/
theorem jcc64Reg_frame (ver : Version) (hasCalls : Bool) (pc : Nat) (cond : JmpCond)
    (dst src : Reg) (off : Int16) (curOff remInBlk : Nat) (pcMap : Array Nat) (ep : EpilogueOffs)
    (divT accT : Nat) (cb : BitVec 64) (s : ArmState)
    (hdst : dst.toNat < 11) (hsrc : src.toNat < 11)
    (hdisp : BranchDispInRange 19
      ((pcMap[jumpTargetPc pc off]! : Int) - ((curOff + 1 : Nat) : Int)))
    (h_err : r .ERR s = .None) (h_pc : r .PC s = wordAddr cb curOff)
    (h_prog : ProgramLoadedAt s (wordAddr cb curOff)
      (emitSbpfInsnAt ver hasCalls pc (.jcc64Reg cond dst src off) curOff remInBlk pcMap ep divT accT)) :
    (emitSbpfInsnAt ver hasCalls pc (.jcc64Reg cond dst src off) curOff remInBlk pcMap ep divT accT).length = 2 ∧
    BranchFrame s (runSteps stepFn 2 s)
      (wordAddr cb (if evalJcc64 cond (hostReg s dst) (hostReg s src)
        then pcMap[jumpTargetPc pc off]! else curOff + 2)) := by
  simp only [emitSbpfInsnAt] at h_prog ⊢
  refine ⟨rfl, ?_⟩
  have hf0 := h_prog.fetch_at 0 (by simp)
  simp only [Nat.mul_zero, List.getElem_cons_zero] at hf0
  rw [show wordAddr cb curOff + BitVec.ofNat 64 0 = wordAddr cb curOff by simp [wordAddr]] at hf0
  obtain ⟨hfr1, hcond⟩ := stepper_cmpReg64_cond S s cb cond curOff _ _
    (sbpfGpr_ne_31 hdst) (sbpfGpr_ne_31 hsrc) h_err h_pc hf0
  have hf1 := h_prog.fetch_at 1 (by simp)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hf1
  rw [show wordAddr cb curOff + BitVec.ofNat 64 (4 * 1) = wordAddr cb (curOff + 1) from
    wordAddr_add cb curOff 1, fetch_inst_from_program, ← hfr1.prog, ← fetch_inst_from_program] at hf1
  have h2 := stepper_bcond_to S (stepFn s) cb (jmpCondToArmCond cond) (curOff + 1) _ hdisp
    hfr1.err hfr1.pc hf1
  rw [hcond] at h2
  have : runSteps stepFn 2 s = stepFn (stepFn s) := rfl
  rw [this]
  exact hfr1.trans h2

/-- `CBZ`/`CBNZ` (64- or 32-bit) encoded with displacement `tgt - fromOff` at offset `fromOff`. -/
theorem stepper_cbz64_to (s : ArmState) (cb : BitVec 64) (rt : BitVec 5) (h_rt : rt ≠ 31#5)
    (fromOff tgt : Nat) (hr : BranchDispInRange 19 ((tgt : Int) - (fromOff : Int)))
    (h_err : r .ERR s = .None) (h_pc : r .PC s = wordAddr cb fromOff)
    (h_fetch : fetch_inst (wordAddr cb fromOff) s =
      some (encodeCbz64 rt (BitVec.ofInt 19 ((tgt : Int) - (fromOff : Int))))) :
    BranchFrame s (stepFn s) (wordAddr cb (if r (.GPR rt) s = 0#64 then tgt else fromOff + 1)) := by
  rw [S.step_eq h_err h_pc h_fetch (fun _ h => by rw [decode_encodeCbz64] at h; cases h; trivial),
    stepi_encodeCbz64 s _ rt _ h_rt h_err h_pc h_fetch, wordAddr_disp cb 19 (by omega) (by omega) _ _ hr,
    wordAddr_succ]
  have : (if r (.GPR rt) s = 0#64 then wordAddr cb tgt else wordAddr cb (fromOff + 1)) =
      wordAddr cb (if r (.GPR rt) s = 0#64 then tgt else fromOff + 1) := by split <;> rfl
  rw [this]; exact BranchFrame.of_w_pc h_err

theorem stepper_cbnz64_to (s : ArmState) (cb : BitVec 64) (rt : BitVec 5) (h_rt : rt ≠ 31#5)
    (fromOff tgt : Nat) (hr : BranchDispInRange 19 ((tgt : Int) - (fromOff : Int)))
    (h_err : r .ERR s = .None) (h_pc : r .PC s = wordAddr cb fromOff)
    (h_fetch : fetch_inst (wordAddr cb fromOff) s =
      some (encodeCbnz64 rt (BitVec.ofInt 19 ((tgt : Int) - (fromOff : Int))))) :
    BranchFrame s (stepFn s) (wordAddr cb (if r (.GPR rt) s ≠ 0#64 then tgt else fromOff + 1)) := by
  rw [S.step_eq h_err h_pc h_fetch (fun _ h => by rw [decode_encodeCbnz64] at h; cases h; trivial),
    stepi_encodeCbnz64 s _ rt _ h_rt h_err h_pc h_fetch, wordAddr_disp cb 19 (by omega) (by omega) _ _ hr,
    wordAddr_succ]
  have : (if r (.GPR rt) s ≠ 0#64 then wordAddr cb tgt else wordAddr cb (fromOff + 1)) =
      wordAddr cb (if r (.GPR rt) s ≠ 0#64 then tgt else fromOff + 1) := by split <;> rfl
  rw [this]; exact BranchFrame.of_w_pc h_err

theorem stepper_cbz32_to (s : ArmState) (cb : BitVec 64) (rt : BitVec 5) (h_rt : rt ≠ 31#5)
    (fromOff tgt : Nat) (hr : BranchDispInRange 19 ((tgt : Int) - (fromOff : Int)))
    (h_err : r .ERR s = .None) (h_pc : r .PC s = wordAddr cb fromOff)
    (h_fetch : fetch_inst (wordAddr cb fromOff) s =
      some (encodeCbz32 rt (BitVec.ofInt 19 ((tgt : Int) - (fromOff : Int))))) :
    BranchFrame s (stepFn s)
      (wordAddr cb (if BitVec.setWidth 32 (r (.GPR rt) s) = 0#32 then tgt else fromOff + 1)) := by
  rw [S.step_eq h_err h_pc h_fetch (fun _ h => by rw [decode_encodeCbz32] at h; cases h; trivial),
    stepi_encodeCbz32 s _ rt _ h_rt h_err h_pc h_fetch, wordAddr_disp cb 19 (by omega) (by omega) _ _ hr,
    wordAddr_succ]
  have : (if BitVec.setWidth 32 (r (.GPR rt) s) = 0#32 then wordAddr cb tgt else wordAddr cb (fromOff + 1)) =
      wordAddr cb (if BitVec.setWidth 32 (r (.GPR rt) s) = 0#32 then tgt else fromOff + 1) := by
    split <;> rfl
  rw [this]; exact BranchFrame.of_w_pc h_err

theorem stepper_cbnz32_to (s : ArmState) (cb : BitVec 64) (rt : BitVec 5) (h_rt : rt ≠ 31#5)
    (fromOff tgt : Nat) (hr : BranchDispInRange 19 ((tgt : Int) - (fromOff : Int)))
    (h_err : r .ERR s = .None) (h_pc : r .PC s = wordAddr cb fromOff)
    (h_fetch : fetch_inst (wordAddr cb fromOff) s =
      some (encodeCbnz32 rt (BitVec.ofInt 19 ((tgt : Int) - (fromOff : Int))))) :
    BranchFrame s (stepFn s)
      (wordAddr cb (if BitVec.setWidth 32 (r (.GPR rt) s) ≠ 0#32 then tgt else fromOff + 1)) := by
  rw [S.step_eq h_err h_pc h_fetch (fun _ h => by rw [decode_encodeCbnz32] at h; cases h; trivial),
    stepi_encodeCbnz32 s _ rt _ h_rt h_err h_pc h_fetch, wordAddr_disp cb 19 (by omega) (by omega) _ _ hr,
    wordAddr_succ]
  have : (if BitVec.setWidth 32 (r (.GPR rt) s) ≠ 0#32 then wordAddr cb tgt else wordAddr cb (fromOff + 1)) =
      wordAddr cb (if BitVec.setWidth 32 (r (.GPR rt) s) ≠ 0#32 then tgt else fromOff + 1) := by
    split <;> rfl
  rw [this]; exact BranchFrame.of_w_pc h_err

/-- A 32-bit register compare (`TST` for `.set`, `CMP` otherwise) decides `evalJcc32 cond`. -/
theorem stepper_cmpReg32_cond (s : ArmState) (cb : BitVec 64) (cond : JmpCond) (o : Nat)
    (rn rm : BitVec 5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = wordAddr cb o)
    (h_fetch : fetch_inst (wordAddr cb o) s =
      some (if cond == .set then encodeTstReg32 rn rm else encodeCmpReg32 rn rm)) :
    BranchFrame s (stepFn s) (wordAddr cb (o + 1)) ∧
    ConditionHolds (jmpCondToArmCond cond) (stepFn s) =
      evalJcc32 cond (UInt64.ofBitVec (r (.GPR rn) s)) (UInt64.ofBitVec (r (.GPR rm) s)) := by
  by_cases hset : cond = .set
  · subst hset
    rw [if_pos (by decide)] at h_fetch
    rw [stepper_TST_reg32 S s _ rn rm h_rn h_rm h_err h_pc h_fetch, wordAddr_succ]
    refine ⟨BranchFrame.of_pstate_pc _ _ h_err, ?_⟩
    simpa [jmpCondToArmCond] using
      conditionHolds_tst32_eq_evalJcc32_set (r (.GPR rn) s) (r (.GPR rm) s)
        (w .PC (wordAddr cb (o + 1)) s)
  · have hb : ¬ ((cond == .set) = true) := by revert hset; cases cond <;> decide
    rw [if_neg hb] at h_fetch
    rw [stepper_CMP_reg32 S s _ rn rm h_rn h_rm h_err h_pc h_fetch, wordAddr_succ]
    exact ⟨BranchFrame.of_pstate_pc _ _ h_err,
      conditionHolds_cmp32_eq_evalJcc32 cond hset (r (.GPR rn) s) (r (.GPR rm) s) _⟩

omit S in
/-- Fetch word `i` of a list loaded at `wordAddr cb o`, at a later state with the same program. -/
theorem fetch_word {s s' : ArmState} {cb : BitVec 64} {o : Nat} {ws : List (BitVec 32)}
    (h : ProgramLoadedAt s (wordAddr cb o) ws) (hp : s'.program = s.program) (i : Nat)
    (hi : i < ws.length) :
    fetch_inst (wordAddr cb (o + i)) s' = some ws[i] := by
  rw [← wordAddr_add, fetch_inst_from_program, hp, ← fetch_inst_from_program]
  exact h.fetch_at i hi

/-- `emitMovImm64 xTmp1 imm` loads `imm` into the scratch register and nothing else. -/
theorem stepper_movImm_tmp1 (s : ArmState) (cb : BitVec 64) (o : Nat) (imm : UInt64)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = wordAddr cb o)
    (h_prog : ProgramLoadedAt s (wordAddr cb o) (emitMovImm64 xTmp1 imm)) :
    BranchFrame s (runSteps stepFn (emitMovImm64 xTmp1 imm).length s)
      (wordAddr cb (o + (emitMovImm64 xTmp1 imm).length)) ∧
    r (.GPR xTmp1) (runSteps stepFn (emitMovImm64 xTmp1 imm).length s) = BitVec.ofNat 64 imm.toNat := by
  obtain ⟨he, hpc, hrd, hgpr, hprog, hmem⟩ :=
    stepper_run_movImm64 S xTmp1 imm (by decide) s _ h_err h_pc h_prog
  refine ⟨⟨he, by rw [hpc, wordAddr_add], fun reg h1 _ => hgpr reg h1, hprog, hmem⟩, hrd⟩

/-- **`ja` frame lemma** for the shipped `emitSbpfInsnAt`. -/
theorem ja_frame (ver : Version) (hasCalls : Bool) (pc : Nat) (off : Int16)
    (curOff remInBlk : Nat) (pcMap : Array Nat) (ep : EpilogueOffs) (divT accT : Nat)
    (cb : BitVec 64) (s : ArmState)
    (hdisp : BranchDispInRange 26 ((pcMap[jumpTargetPc pc off]! : Int) - (curOff : Int)))
    (h_err : r .ERR s = .None) (h_pc : r .PC s = wordAddr cb curOff)
    (h_prog : ProgramLoadedAt s (wordAddr cb curOff)
      (emitSbpfInsnAt ver hasCalls pc (.ja off) curOff remInBlk pcMap ep divT accT)) :
    (emitSbpfInsnAt ver hasCalls pc (.ja off) curOff remInBlk pcMap ep divT accT).length = 1 ∧
    BranchFrame s (runSteps stepFn 1 s) (wordAddr cb pcMap[jumpTargetPc pc off]!) := by
  simp only [emitSbpfInsnAt] at h_prog ⊢
  refine ⟨rfl, ?_⟩
  have hf0 := fetch_word h_prog rfl 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero] at hf0
  exact stepper_b_to S s cb curOff _ hdisp h_err h_pc hf0

/-- **`jcc32Reg` frame lemma** for the shipped `emitSbpfInsnAt`. -/
theorem jcc32Reg_frame (ver : Version) (hasCalls : Bool) (pc : Nat) (cond : JmpCond)
    (dst src : Reg) (off : Int16) (curOff remInBlk : Nat) (pcMap : Array Nat) (ep : EpilogueOffs)
    (divT accT : Nat) (cb : BitVec 64) (s : ArmState)
    (hdst : dst.toNat < 11) (hsrc : src.toNat < 11)
    (hdisp : BranchDispInRange 19
      ((pcMap[jumpTargetPc pc off]! : Int) - ((curOff + 1 : Nat) : Int)))
    (h_err : r .ERR s = .None) (h_pc : r .PC s = wordAddr cb curOff)
    (h_prog : ProgramLoadedAt s (wordAddr cb curOff)
      (emitSbpfInsnAt ver hasCalls pc (.jcc32Reg cond dst src off) curOff remInBlk pcMap ep divT accT)) :
    (emitSbpfInsnAt ver hasCalls pc (.jcc32Reg cond dst src off) curOff remInBlk pcMap ep divT accT).length = 2 ∧
    BranchFrame s (runSteps stepFn 2 s)
      (wordAddr cb (if evalJcc32 cond (hostReg s dst) (hostReg s src)
        then pcMap[jumpTargetPc pc off]! else curOff + 2)) := by
  simp only [emitSbpfInsnAt] at h_prog ⊢
  refine ⟨rfl, ?_⟩
  have hf0 := fetch_word h_prog rfl 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero] at hf0
  obtain ⟨hfr1, hcond⟩ := stepper_cmpReg32_cond S s cb cond curOff _ _
    (sbpfGpr_ne_31 hdst) (sbpfGpr_ne_31 hsrc) h_err h_pc hf0
  have hf1 := fetch_word h_prog hfr1.prog 1 (by simp)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hf1
  have h2 := stepper_bcond_to S (stepFn s) cb (jmpCondToArmCond cond) (curOff + 1) _ hdisp
    hfr1.err hfr1.pc hf1
  rw [hcond] at h2
  exact hfr1.trans h2

/-- `emitMovImm64 xTmp1 imm` loads `imm` into `xTmp1` and leaves every other register alone. -/
theorem stepper_movImm_tmp1' (s : ArmState) (cb : BitVec 64) (o : Nat) (imm : UInt64)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = wordAddr cb o)
    (h_prog : ProgramLoadedAt s (wordAddr cb o) (emitMovImm64 xTmp1 imm)) :
    BranchFrame s (runSteps stepFn (emitMovImm64 xTmp1 imm).length s)
      (wordAddr cb (o + (emitMovImm64 xTmp1 imm).length)) ∧
    r (.GPR xTmp1) (runSteps stepFn (emitMovImm64 xTmp1 imm).length s) = BitVec.ofNat 64 imm.toNat ∧
    ∀ reg : BitVec 5, reg ≠ xTmp1 →
      r (.GPR reg) (runSteps stepFn (emitMovImm64 xTmp1 imm).length s) = r (.GPR reg) s := by
  obtain ⟨he, hpc, hrd, hgpr, hprog, hmem⟩ :=
    stepper_run_movImm64 S xTmp1 imm (by decide) s _ h_err h_pc h_prog
  exact ⟨⟨he, by rw [hpc, wordAddr_add], fun reg h1 _ => hgpr reg h1, hprog, hmem⟩, hrd, hgpr⟩

/-- **Core frame lemma for the immediate compare-and-branch sequence** shared by
`emitSbpfInsnAt (.jcc64Imm ..)` and the fused-branch emitter. -/
theorem jccImm64Words_frame (cond : JmpCond) (rd : BitVec 5) (tgtOff off0 : Nat) (imm : Int32)
    (cb : BitVec 64) (s : ArmState) (hrd : rd ≠ 31#5) (hrd1 : rd ≠ xTmp1)
    (hdisp : BranchDispInRange 19 ((tgtOff : Int) -
      ((off0 + ((jccImm64Words cond rd tgtOff off0 imm).length - 1) : Nat) : Int)))
    (h_err : r .ERR s = .None) (h_pc : r .PC s = wordAddr cb off0)
    (h_prog : ProgramLoadedAt s (wordAddr cb off0) (jccImm64Words cond rd tgtOff off0 imm)) :
    ∃ k, BranchFrame s (runSteps stepFn k s)
      (wordAddr cb (if evalJcc64 cond (UInt64.ofBitVec (r (.GPR rd) s)) (sext32To64 imm)
        then tgtOff else off0 + (jccImm64Words cond rd tgtOff off0 imm).length)) := by
  generalize hw : jccImm64Words cond rd tgtOff off0 imm = ws at h_prog hdisp ⊢
  simp only [jccImm64Words] at hw
  split at hw
  · rename_i hz
    obtain ⟨hi, hc⟩ := Bool.and_eq_true _ _ |>.mp hz
    have himm : imm = 0 := by simpa using hi
    subst himm; subst hw
    rw [jmpCond_eq_of_beq hc] at ⊢
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel, Nat.add_zero, Nat.zero_add] at hdisp ⊢
    have hf0 := fetch_word h_prog rfl 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hf0
    refine ⟨1, ?_⟩
    have h := stepper_cbz64_to S s cb _ hrd off0 _ hdisp h_err h_pc hf0
    rw [evalJcc64_eq_zero]
    by_cases h0 : r (.GPR rd) s = 0#64 <;> simp_all [runSteps]
  · split at hw
    · rename_i _ hz
      obtain ⟨hi, hc⟩ := Bool.and_eq_true _ _ |>.mp hz
      have himm : imm = 0 := by simpa using hi
      subst himm; subst hw
      rw [jmpCond_eq_of_beq hc] at ⊢
      simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel, Nat.add_zero, Nat.zero_add] at hdisp ⊢
      have hf0 := fetch_word h_prog rfl 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at hf0
      refine ⟨1, ?_⟩
      have h := stepper_cbnz64_to S s cb _ hrd off0 _ hdisp h_err h_pc hf0
      rw [evalJcc64_ne_zero]
      by_cases h0 : r (.GPR rd) s = 0#64 <;> simp_all [runSteps]
    · split at hw
      · rename_i _ _ hcmp
        have hns : cond ≠ .set := by
          intro h; subst h; simp at hcmp; exact absurd hcmp.1.1 (by decide)
        have h0 : 0 ≤ imm.toInt := by simp at hcmp; omega
        have h1 : imm.toInt < 4096 := by simp at hcmp; omega
        subst hw
        simp only [List.length_cons, List.length_nil] at hdisp ⊢
        have hf0 := fetch_word h_prog rfl 0 (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero] at hf0
        have hs1 := stepper_CMP_imm S s _ _ _ h_err h_pc hf0
        rw [zeroExtend_imm12_eq_sext imm h0 h1, wordAddr_succ] at hs1
        have hfr1 : BranchFrame s (stepFn s) (wordAddr cb (off0 + 1)) := by
          rw [hs1]; exact BranchFrame.of_pstate_pc _ _ h_err
        have hf1 := fetch_word h_prog hfr1.prog 1 (by simp)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hf1
        have h2 := stepper_bcond_to S (stepFn s) cb (jmpCondToArmCond cond) (off0 + 1) _
          (by simpa using hdisp) hfr1.err hfr1.pc hf1
        have hc : ConditionHolds (jmpCondToArmCond cond) (stepFn s) =
            evalJcc64 cond (UInt64.ofBitVec (r (.GPR rd) s)) (sext32To64 imm) := by
          rw [hs1, jmpCondToArmCond_eq_super,
            SuperInsnArm64.conditionHolds_cmp_eq_evalJcc64 cond hns _ _ _]
        rw [hc] at h2
        exact ⟨2, hfr1.trans h2⟩
      · subst hw
        have hpre := h_prog.append_left
        obtain ⟨hfr1, hx, hkeep⟩ := stepper_movImm_tmp1' S s cb off0 _ h_err h_pc hpre
        have hf0 := fetch_word h_prog hfr1.prog (emitMovImm64 xTmp1 (sext32To64 imm)).length (by simp)
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero] at hf0
        obtain ⟨hfr2, hcond⟩ := stepper_cmpReg64_cond S _ cb cond
          (off0 + (emitMovImm64 xTmp1 (sext32To64 imm)).length) _ _ hrd (by decide)
          hfr1.err hfr1.pc hf0
        have hf1 := fetch_word h_prog (hfr2.prog.trans hfr1.prog)
          ((emitMovImm64 xTmp1 (sext32To64 imm)).length + 1) (by simp)
        rw [List.getElem_append_right (by omega)] at hf1
        simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero,
          ← Nat.add_assoc] at hf1
        simp only [List.length_append, List.length_cons, List.length_nil] at hdisp ⊢
        have h3 := stepper_bcond_to S _ cb (jmpCondToArmCond cond)
          (off0 + (emitMovImm64 xTmp1 (sext32To64 imm)).length + 1) _
          (by rw [show off0 + (emitMovImm64 xTmp1 (sext32To64 imm)).length + 1 =
              off0 + ((emitMovImm64 xTmp1 (sext32To64 imm)).length + (0 + 1 + 1) - 1) by omega]
              exact hdisp)
          hfr2.err hfr2.pc hf1
        rw [hcond, hkeep rd hrd1, hx, uint64_ofBitVec_ofNat_toNat] at h3
        refine ⟨(emitMovImm64 xTmp1 (sext32To64 imm)).length + 1 + 1, ?_⟩
        rw [runSteps_add, runSteps_add]
        rw [show off0 + ((emitMovImm64 xTmp1 (sext32To64 imm)).length + (0 + 1 + 1)) =
          off0 + (emitMovImm64 xTmp1 (sext32To64 imm)).length + 1 + 1 by omega]
        exact hfr1.trans (hfr2.trans h3)

omit S in
theorem emitSbpfInsnAt_jcc64Imm_eq (ver : Version) (hasCalls : Bool) (pc : Nat) (cond : JmpCond)
    (dst : Reg) (off : Int16) (imm : Int32) (curOff remInBlk : Nat) (pcMap : Array Nat)
    (ep : EpilogueOffs) (divT accT : Nat) :
    emitSbpfInsnAt ver hasCalls pc (.jcc64Imm cond dst off imm) curOff remInBlk pcMap ep divT accT =
      jccImm64Words cond (sbpfGpr dst.toNat) pcMap[jumpTargetPc pc off]! curOff imm := rfl

/-- **`jcc64Imm` frame lemma** for the shipped `emitSbpfInsnAt` (all four encodings:
`CBZ`, `CBNZ`, `CMP #imm12; B.cond`, and `MOV xTmp1, imm; CMP/TST; B.cond`). The branch is the
last emitted word, so the displacement side condition is taken at `curOff + length - 1`. -/
theorem jcc64Imm_frame (ver : Version) (hasCalls : Bool) (pc : Nat) (cond : JmpCond)
    (dst : Reg) (off : Int16) (imm : Int32) (curOff remInBlk : Nat) (pcMap : Array Nat)
    (ep : EpilogueOffs) (divT accT : Nat) (cb : BitVec 64) (s : ArmState)
    (hdst : dst.toNat < 11)
    (hdisp : BranchDispInRange 19 ((pcMap[jumpTargetPc pc off]! : Int) -
      ((curOff + ((emitSbpfInsnAt ver hasCalls pc (.jcc64Imm cond dst off imm) curOff remInBlk
        pcMap ep divT accT).length - 1) : Nat) : Int)))
    (h_err : r .ERR s = .None) (h_pc : r .PC s = wordAddr cb curOff)
    (h_prog : ProgramLoadedAt s (wordAddr cb curOff)
      (emitSbpfInsnAt ver hasCalls pc (.jcc64Imm cond dst off imm) curOff remInBlk pcMap ep divT accT)) :
    ∃ k, BranchFrame s (runSteps stepFn k s)
      (wordAddr cb (if evalJcc64 cond (hostReg s dst) (sext32To64 imm)
        then pcMap[jumpTargetPc pc off]!
        else curOff + (emitSbpfInsnAt ver hasCalls pc (.jcc64Imm cond dst off imm) curOff remInBlk
          pcMap ep divT accT).length)) := by
  rw [emitSbpfInsnAt_jcc64Imm_eq] at hdisp h_prog ⊢
  exact jccImm64Words_frame S cond _ _ curOff imm cb s (sbpfGpr_ne_31 hdst) (sbpfGpr_ne_tmp1 hdst)
    hdisp h_err h_pc h_prog

/-- **`jcc32Imm` frame lemma** for the shipped `emitSbpfInsnAt` (`CBZ`/`CBNZ` on `Wn`, or
`MOV xTmp1, imm; CMP/TST Wn, Wtmp1; B.cond`). -/
theorem jcc32Imm_frame (ver : Version) (hasCalls : Bool) (pc : Nat) (cond : JmpCond)
    (dst : Reg) (off : Int16) (imm : Int32) (curOff remInBlk : Nat) (pcMap : Array Nat)
    (ep : EpilogueOffs) (divT accT : Nat) (cb : BitVec 64) (s : ArmState)
    (hdst : dst.toNat < 11)
    (hdisp : BranchDispInRange 19 ((pcMap[jumpTargetPc pc off]! : Int) -
      ((curOff + ((emitSbpfInsnAt ver hasCalls pc (.jcc32Imm cond dst off imm) curOff remInBlk
        pcMap ep divT accT).length - 1) : Nat) : Int)))
    (h_err : r .ERR s = .None) (h_pc : r .PC s = wordAddr cb curOff)
    (h_prog : ProgramLoadedAt s (wordAddr cb curOff)
      (emitSbpfInsnAt ver hasCalls pc (.jcc32Imm cond dst off imm) curOff remInBlk pcMap ep divT accT)) :
    ∃ k, BranchFrame s (runSteps stepFn k s)
      (wordAddr cb (if evalJcc32 cond (hostReg s dst) (sext32To64 imm)
        then pcMap[jumpTargetPc pc off]!
        else curOff + (emitSbpfInsnAt ver hasCalls pc (.jcc32Imm cond dst off imm) curOff remInBlk
          pcMap ep divT accT).length)) := by
  have hrd := sbpfGpr_ne_31 hdst
  generalize hw : emitSbpfInsnAt ver hasCalls pc (.jcc32Imm cond dst off imm) curOff remInBlk
    pcMap ep divT accT = ws at h_prog hdisp ⊢
  simp only [emitSbpfInsnAt] at hw
  split at hw
  · rename_i hz
    obtain ⟨hi, hc⟩ := Bool.and_eq_true _ _ |>.mp hz
    have himm : imm = 0 := by simpa using hi
    subst himm; subst hw
    rw [jmpCond_eq_of_beq hc] at ⊢
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel, Nat.add_zero, Nat.zero_add] at hdisp ⊢
    have hf0 := fetch_word h_prog rfl 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hf0
    refine ⟨1, ?_⟩
    have h := stepper_cbz32_to S s cb _ hrd curOff _ hdisp h_err h_pc hf0
    rw [hostReg, evalJcc32_eq_zero]
    by_cases h0 : BitVec.setWidth 32 (r (.GPR (sbpfGpr dst.toNat)) s) = 0#32 <;> simp_all [runSteps]
  · split at hw
    · rename_i _ hz
      obtain ⟨hi, hc⟩ := Bool.and_eq_true _ _ |>.mp hz
      have himm : imm = 0 := by simpa using hi
      subst himm; subst hw
      rw [jmpCond_eq_of_beq hc] at ⊢
      simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel, Nat.add_zero, Nat.zero_add] at hdisp ⊢
      have hf0 := fetch_word h_prog rfl 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at hf0
      refine ⟨1, ?_⟩
      have h := stepper_cbnz32_to S s cb _ hrd curOff _ hdisp h_err h_pc hf0
      rw [hostReg, evalJcc32_ne_zero]
      by_cases h0 : BitVec.setWidth 32 (r (.GPR (sbpfGpr dst.toNat)) s) = 0#32 <;> simp_all [runSteps]
    · subst hw
      have hpre := h_prog.append_left
      obtain ⟨hfr1, hx⟩ := stepper_movImm_tmp1 S s cb curOff _ h_err h_pc hpre
      have hf0 := fetch_word h_prog hfr1.prog (emitMovImm64 xTmp1 (sext32To64 imm)).length (by simp)
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at hf0
      obtain ⟨hfr2, hcond⟩ := stepper_cmpReg32_cond S _ cb cond
        (curOff + (emitMovImm64 xTmp1 (sext32To64 imm)).length) _ _ hrd (by decide)
        hfr1.err hfr1.pc hf0
      have hf1 := fetch_word h_prog (hfr2.prog.trans hfr1.prog)
        ((emitMovImm64 xTmp1 (sext32To64 imm)).length + 1) (by simp)
      rw [List.getElem_append_right (by omega)] at hf1
      simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero,
        ← Nat.add_assoc] at hf1
      simp only [List.length_append, List.length_cons, List.length_nil] at hdisp ⊢
      have h3 := stepper_bcond_to S _ cb (jmpCondToArmCond cond)
        (curOff + (emitMovImm64 xTmp1 (sext32To64 imm)).length + 1) _
        (by rw [show curOff + (emitMovImm64 xTmp1 (sext32To64 imm)).length + 1 =
            curOff + ((emitMovImm64 xTmp1 (sext32To64 imm)).length + (0 + 1 + 1) - 1) by omega]
            exact hdisp)
        hfr2.err hfr2.pc hf1
      have hreg := hfr1.gpr _ (sbpfGpr_ne_tmp1 hdst) (sbpfGpr_ne_tmp2 hdst)
      rw [hcond, hreg, hx, uint64_ofBitVec_ofNat_toNat] at h3
      refine ⟨(emitMovImm64 xTmp1 (sext32To64 imm)).length + 1 + 1, ?_⟩
      rw [runSteps_add, runSteps_add]
      rw [show curOff + ((emitMovImm64 xTmp1 (sext32To64 imm)).length + (0 + 1 + 1)) =
        curOff + (emitMovImm64 xTmp1 (sext32To64 imm)).length + 1 + 1 by omega]
      exact hfr1.trans (hfr2.trans h3)

/-- Optional fall-through `B` emitted after a fused branch. -/
def fallWords (pcMap : Array Nat) (fallPc fromOff : Nat) (fallIsNext : Bool) : List (BitVec 32) :=
  if fallIsNext then [] else [encodeB (BitVec.ofInt 26 ((pcMap[fallPc]! : Int) - (fromOff : Int)))]

omit S in
theorem emitFusedBranchFast_movJcc64Imm_eq (ver : Version) (cond : JmpCond) (src : Reg)
    (tgt fall : Nat) (imm : Int32) (curOff : Nat) (pcMap : Array Nat) (fallIsNext : Bool) :
    emitFusedBranchFast ver (.movJcc64Imm cond src tgt fall imm) curOff pcMap fallIsNext =
      jccImm64Words cond (sbpfGpr src.toNat) pcMap[tgt]! curOff imm ++
        fallWords pcMap fall (curOff + (jccImm64Words cond (sbpfGpr src.toNat) pcMap[tgt]! curOff imm).length)
          fallIsNext := by
  simp only [emitFusedBranchFast, jccImm64Words, fallWords]
  by_cases h1 : (imm == 0 && cond == .eq) = true
  · simp only [h1, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
  · by_cases h2 : (imm == 0 && cond == .ne) = true
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        List.length_cons, List.length_nil]
    · by_cases h3 : (cond != .set && decide (0 ≤ imm.toInt) && decide (imm.toInt < 4096)) = true
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
          List.length_cons, List.length_nil]
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append,
          List.nil_append, List.length_append, List.length_cons, List.length_nil]
        congr 3

/-- After a compare-and-branch that fell through at `o`, the optional `B` reaches the fused
branch's fall-through target. -/
theorem fallWords_frame (pcMap : Array Nat) (fall o : Nat) (fallIsNext : Bool) (cb : BitVec 64)
    (s : ArmState) (hdisp : fallIsNext = false →
      BranchDispInRange 26 ((pcMap[fall]! : Int) - (o : Int)))
    (h_err : r .ERR s = .None) (h_pc : r .PC s = wordAddr cb o)
    (h_prog : ProgramLoadedAt s (wordAddr cb o) (fallWords pcMap fall o fallIsNext)) :
    ∃ k, BranchFrame s (runSteps stepFn k s)
      (wordAddr cb (if fallIsNext then o else pcMap[fall]!)) := by
  cases hf : fallIsNext
  · simp only [fallWords, hf, Bool.false_eq_true, ↓reduceIte] at h_prog ⊢
    have hf0 := fetch_word h_prog rfl 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hf0
    exact ⟨1, stepper_b_to S s cb o _ (hdisp hf) h_err h_pc hf0⟩
  · simp only [↓reduceIte]
    refine ⟨0, ?_⟩
    rw [← h_pc]
    exact ⟨h_err, rfl, fun _ _ _ => rfl, rfl, rfl⟩

/-- **Fused `mov + jcc64 #imm` frame lemma** for the shipped `emitFusedBranchFast`: the host
reaches `pcMap[tgt]` exactly when `evalJcc64 cond src (sext imm)` holds (the IR's
`evalFusedBranch`), and the fall-through target otherwise. -/
theorem movJcc64Imm_frame (ver : Version) (cond : JmpCond) (src : Reg) (tgt fall : Nat)
    (imm : Int32) (curOff : Nat) (pcMap : Array Nat) (fallIsNext : Bool)
    (cb : BitVec 64) (s : ArmState) (hsrc : src.toNat < 11)
    (hdisp19 : BranchDispInRange 19 ((pcMap[tgt]! : Int) -
      ((curOff + ((jccImm64Words cond (sbpfGpr src.toNat) pcMap[tgt]! curOff imm).length - 1) : Nat) : Int)))
    (hdisp26 : fallIsNext = false → BranchDispInRange 26 ((pcMap[fall]! : Int) -
      ((curOff + (jccImm64Words cond (sbpfGpr src.toNat) pcMap[tgt]! curOff imm).length : Nat) : Int)))
    (h_err : r .ERR s = .None) (h_pc : r .PC s = wordAddr cb curOff)
    (h_prog : ProgramLoadedAt s (wordAddr cb curOff)
      (emitFusedBranchFast ver (.movJcc64Imm cond src tgt fall imm) curOff pcMap fallIsNext)) :
    ∃ k, BranchFrame s (runSteps stepFn k s)
      (wordAddr cb (if evalJcc64 cond (hostReg s src) (sext32To64 imm) then pcMap[tgt]!
        else if fallIsNext then
          curOff + (emitFusedBranchFast ver (.movJcc64Imm cond src tgt fall imm) curOff pcMap fallIsNext).length
        else pcMap[fall]!)) := by
  rw [emitFusedBranchFast_movJcc64Imm_eq] at h_prog ⊢
  obtain ⟨k1, h1⟩ := jccImm64Words_frame S cond _ _ curOff imm cb s (sbpfGpr_ne_31 hsrc)
    (sbpfGpr_ne_tmp1 hsrc) hdisp19 h_err h_pc h_prog.append_left
  by_cases ht : evalJcc64 cond (hostReg s src) (sext32To64 imm) = true
  · refine ⟨k1, ?_⟩
    simp only [hostReg] at ht
    simpa [ht] using h1
  · simp only [hostReg] at ht
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    have hrest := h_prog.append_right.of_program_eq h1.prog
    rw [wordAddr_add] at hrest
    obtain ⟨k2, h2⟩ := fallWords_frame S pcMap fall _ fallIsNext cb _ hdisp26 h1.err h1.pc hrest
    refine ⟨k1 + k2, ?_⟩
    rw [runSteps_add]
    have := h1.trans h2
    cases fallIsNext <;> simpa [fallWords] using this

/-- **Fused `mov + jcc64 reg` frame lemma** for the shipped `emitFusedBranchFast`. -/
theorem movJcc64Reg_frame (ver : Version) (cond : JmpCond) (lhs rhs : Reg) (tgt fall : Nat)
    (curOff : Nat) (pcMap : Array Nat) (fallIsNext : Bool)
    (cb : BitVec 64) (s : ArmState) (hl : lhs.toNat < 11) (hr : rhs.toNat < 11)
    (hdisp19 : BranchDispInRange 19 ((pcMap[tgt]! : Int) - ((curOff + 1 : Nat) : Int)))
    (hdisp26 : fallIsNext = false →
      BranchDispInRange 26 ((pcMap[fall]! : Int) - ((curOff + 2 : Nat) : Int)))
    (h_err : r .ERR s = .None) (h_pc : r .PC s = wordAddr cb curOff)
    (h_prog : ProgramLoadedAt s (wordAddr cb curOff)
      (emitFusedBranchFast ver (.movJcc64Reg cond lhs rhs tgt fall) curOff pcMap fallIsNext)) :
    ∃ k, BranchFrame s (runSteps stepFn k s)
      (wordAddr cb (if evalJcc64 cond (hostReg s lhs) (hostReg s rhs) then pcMap[tgt]!
        else if fallIsNext then curOff + 2 else pcMap[fall]!)) := by
  have hw : emitFusedBranchFast ver (.movJcc64Reg cond lhs rhs tgt fall) curOff pcMap fallIsNext =
      [if cond == .set then encodeTstReg64 (sbpfGpr lhs.toNat) (sbpfGpr rhs.toNat)
         else encodeCmpReg64 (sbpfGpr lhs.toNat) (sbpfGpr rhs.toNat),
       encodeBcond (jmpCondToArmCond cond)
         (BitVec.ofInt 19 ((pcMap[tgt]! : Int) - ((curOff + 1 : Nat) : Int)))] ++
      fallWords pcMap fall (curOff + 2) fallIsNext := by
    simp only [emitFusedBranchFast, fallWords]
  rw [hw] at h_prog
  have hf0 := fetch_word h_prog rfl 0 (by simp)
  simp only [Nat.add_zero, List.cons_append, List.getElem_cons_zero] at hf0
  obtain ⟨hfr1, hcond⟩ := stepper_cmpReg64_cond S s cb cond curOff _ _
    (sbpfGpr_ne_31 hl) (sbpfGpr_ne_31 hr) h_err h_pc hf0
  have hf1 := fetch_word h_prog hfr1.prog 1 (by simp)
  simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at hf1
  have h2 := stepper_bcond_to S (stepFn s) cb (jmpCondToArmCond cond) (curOff + 1) _ hdisp19
    hfr1.err hfr1.pc hf1
  rw [hcond] at h2
  have h12 : BranchFrame s (runSteps stepFn 2 s) _ := hfr1.trans h2
  by_cases ht : evalJcc64 cond (hostReg s lhs) (hostReg s rhs) = true
  · exact ⟨2, by simpa [hostReg, ht] using h12⟩
  · simp only [hostReg] at ht
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at h12 ⊢
    have hrest := h_prog.append_right.of_program_eq h12.prog
    rw [wordAddr_add] at hrest
    simp only [List.length_cons, List.length_nil] at hrest
    obtain ⟨k2, h3⟩ := fallWords_frame S pcMap fall (curOff + 2) fallIsNext cb _ hdisp26
      h12.err h12.pc hrest
    refine ⟨2 + k2, ?_⟩
    rw [runSteps_add]
    exact h12.trans h3

end Frames


#trjitt_verify_axioms wordAddr_add
#trjitt_verify_axioms wordAddr_disp
#trjitt_verify_axioms stepper_bcond_to
#trjitt_verify_axioms stepper_b_to
#trjitt_verify_axioms stepper_cmpReg64_cond
#trjitt_verify_axioms jcc64Reg_frame
#trjitt_verify_axioms ja_frame
#trjitt_verify_axioms jcc32Reg_frame
#trjitt_verify_axioms jccImm64Words_frame
#trjitt_verify_axioms emitSbpfInsnAt_jcc64Imm_eq
#trjitt_verify_axioms jcc64Imm_frame
#trjitt_verify_axioms jcc32Imm_frame
#trjitt_verify_axioms emitFusedBranchFast_movJcc64Imm_eq
#trjitt_verify_axioms fallWords_frame
#trjitt_verify_axioms movJcc64Imm_frame
#trjitt_verify_axioms movJcc64Reg_frame

end Trjitt.Emit.Arm64BranchFrames
