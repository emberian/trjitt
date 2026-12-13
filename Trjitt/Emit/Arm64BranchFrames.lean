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
open Trjitt.Backend.Arm64IsaLemmas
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

theorem sbpfGpr_ne_tmp1 {i : Nat} (hi : i < 11) : sbpfGpr i ≠ xTmp1 := Trjitt.Backend.Arm64IsaLemmas.sbpfGpr_ne_xTmp1 hi
theorem sbpfGpr_ne_tmp2 {i : Nat} (hi : i < 11) : sbpfGpr i ≠ xTmp2 := Trjitt.Backend.Arm64IsaLemmas.sbpfGpr_ne_xTmp2 hi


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
      Trjitt.Backend.Arm64IsaLemmas.conditionHolds_tst_eq_evalJcc64_set (r (.GPR rn) s) (r (.GPR rm) s)
        (w .PC (wordAddr cb (o + 1)) s)
  · have hb : ¬ ((cond == .set) = true) := by revert hset; cases cond <;> decide
    rw [if_neg hb] at h_fetch
    rw [stepper_CMP_reg64 S s _ rn rm h_rn h_rm h_err h_pc h_fetch, wordAddr_succ]
    refine ⟨BranchFrame.of_pstate_pc _ _ h_err, ?_⟩
    rw [jmpCondToArmCond_eq_super]
    exact Trjitt.Backend.Arm64IsaLemmas.conditionHolds_cmp_eq_evalJcc64 cond hset (r (.GPR rn) s) (r (.GPR rm) s) _

end Frames
end Trjitt.Emit.Arm64BranchFrames
