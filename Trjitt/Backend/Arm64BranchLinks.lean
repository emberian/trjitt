import Trjitt.Backend.Arm64CallDivDriver
import Trjitt.Backend.Arm64OpSimBranch

/-!
# Direct branches in the relocated ARM64 image

The relocated word of a direct branch slot is its last one (`branch_last`), and no such slot is longer than the
slack `relocOk` leaves (`branch_short`). So `relocOk` alone gives the `Link` that `sim_branch` asks for.
-/

namespace Trjitt.Backend.Arm64Relocation
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64OpSimBranch

/-- `b'` ends in one word relocated to `tgt` with reach `bits`. -/
def EndsIn (tgt : UInt32) (bits : Nat) (b' : CodeBuf) : Prop :=
  ∃ b0 w kind, b' = emitFixupWord b0 w tgt kind ∧ kindBits kind = some bits

theorem endsIn_bcond (b : CodeBuf) (c : BitVec 4) (t : UInt32) (n : Bool) : EndsIn t (condBits n) (emitBcondToTarget b c t n) := by
  cases n
  · exact ⟨_, _, fixupB26, rfl, rfl⟩
  · exact ⟨_, _, fixupBcond19, rfl, rfl⟩

theorem endsIn_zero (b : CodeBuf) (w ne : Bool) (rt : BitVec 5) (t : UInt32) (n : Bool) : EndsIn t (condBits n) (emitZeroBranch b w ne rt t n) := by
  unfold emitZeroBranch
  cases n <;> cases ne <;> cases w <;> first
    | exact ⟨_, _, fixupB26, rfl, rfl⟩
    | exact ⟨_, _, _, rfl, by decide⟩

theorem endsIn_bit (b : CodeBuf) (ne : Bool) (rt : BitVec 5) (t : UInt32) (n : Bool) : EndsIn t (if n then 13 else 25) (emitBitBranch b ne rt t n) := by
  unfold emitBitBranch
  cases n <;> cases ne <;> exact ⟨_, _, _, rfl, by decide⟩

theorem endsIn_immJcc (b : CodeBuf) (w : Bool) (c : JmpCond) (d : Reg) (i : Int32) (t : UInt32) (n : Bool) :
    EndsIn t (condBits n) (emitImmJcc b w c d i t n) := by
  unfold emitImmJcc
  split
  · exact endsIn_zero _ _ _ _ _ _
  · split <;> exact endsIn_bcond _ _ _ _

theorem endsIn_and (b : CodeBuf) (w m : Bool) (c : JmpCond) (d r : Reg) (i j : Int32) (t : UInt32) (n : Bool) :
    EndsIn t (condBits n) (emitFusedAndTest b w m c d r i j t n) := by
  unfold emitFusedAndTest
  dsimp only
  repeat' split
  all_goals exact endsIn_bcond _ _ _ _

/-- **The relocated word of a direct branch is its last.** -/
theorem branch_last (b : CodeBuf) (env : EmitEnv) (pc : Nat) {op : IrOpView} (h : branchSlot op = true) :
    EndsIn (env.pcToBlockId (takenPc pc op)) (reachBits env (env.pcToBlockId (takenPc pc op)) op) (emitOpToBuf b env pc op) := by
  cases op <;> simp only [branchSlot, Bool.false_eq_true] at h
  case ja => exact ⟨_, _, fixupB26, rfl, rfl⟩
  case jcc64Imm => exact endsIn_immJcc _ _ _ _ _ _ _
  case jcc32Imm => exact endsIn_immJcc _ _ _ _ _ _ _
  case jcc64Reg => exact endsIn_bcond _ _ _ _
  case jcc32Reg => exact endsIn_bcond _ _ _ _
  case fusedCmpBranch w m aop c d r o i j =>
    show EndsIn _ (if (m && aop == .and && i == 1 && zeroTest c j) = true then _ else _) (if (m && aop == .and && i == 1 && zeroTest c j) = true then _ else _)
    by_cases h1 : (m && aop == .and && i == 1 && zeroTest c j) = true
    · rw [ite_eq_left h1, ite_eq_left h1]; exact endsIn_bit _ _ _ _ _
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : (!fusedWritesDst aop) = true
      · rw [ite_eq_left h2]; exact endsIn_and _ _ _ _ _ _ _ _ _ _
      · rw [ite_eq_right h2]; exact endsIn_immJcc _ _ _ _ _ _ _

theorem mov_le (u : UInt64) : measureMovImm64Words u ≤ 4 := by unfold measureMovImm64Words; dsimp only; (repeat' split) <;> omega

/-- One constant and a few words. -/
theorem mov_add (u : UInt64) (a b : Nat) {k : Nat} (h : a + b + 4 ≤ k) : measureMovImm64Words u + a + b ≤ k := by have := mov_le u; omega

/-- Every leaf of a slot measure is a literal, or one constant and a few words. -/
macro "leaf" : tactic => `(tactic| first | decide | exact Nat.le_trans (mov_le _) (by decide) | exact mov_add _ _ 0 (by decide) | exact mov_add _ _ _ (by decide) | omega)

theorem near_le (n : Bool) : 1 ≤ measureBcondWords n ∧ measureBcondWords n ≤ 2 := by cases n <;> decide

theorem cmp64_le (c : JmpCond) (i : Int32) : measureCmp64FlagsWords c true i ≤ 6 := by unfold measureCmp64FlagsWords; dsimp only; (repeat' split) <;> leaf
theorem cmp32_le (c : JmpCond) (i : Int32) : measureCmp32FlagsWords c true i ≤ 6 := by unfold measureCmp32FlagsWords; dsimp only; (repeat' split) <;> leaf

theorem immJcc_le (w : Bool) (c : JmpCond) (i : Int32) (n : Bool) : 1 ≤ measureImmJcc w c i n ∧ measureImmJcc w c i n ≤ 8 := by
  have hn := near_le n
  have h1 := cmp64_le c i
  have h2 := cmp32_le c i
  unfold measureImmJcc
  (repeat' split) <;> omega

theorem and_le (w m : Bool) (c : JmpCond) (i j : Int32) (n : Bool) : 1 ≤ measureFusedAndTest w m c i j n ∧ measureFusedAndTest w m c i j n ≤ 20 := by
  have hn := near_le n
  have h1 := mov_le (if w = true then i.toUInt32.toUInt64 else sext32To64 i)
  have h2 := cmp64_le c j
  have h3 := cmp32_le c j
  unfold measureFusedAndTest
  generalize measureMovImm64Words _ = x at *
  (repeat' split) <;> omega

theorem alu64Imm_le (v : Version) (o : AluOp) (i : Int32) : measureAlu64ImmWords v o i ≤ 12 := by
  unfold measureAlu64ImmWords measureAddFarWords
  cases o <;> dsimp only <;> (repeat' split) <;> leaf

theorem alu32Imm_le (v : Version) (o : AluOp) (i : Int32) : measureAlu32ImmWords v o i ≤ 12 := by
  unfold measureAlu32ImmWords
  cases o <;> dsimp only <;> (repeat' split) <;> leaf

theorem alu64Reg_le (o : AluOp) (d r : Reg) : measureAlu64RegWords o d r ≤ 12 := by
  unfold measureAlu64RegWords
  cases o <;> dsimp only <;> (repeat' split) <;> leaf

theorem alu32Reg_le (v : Version) (o : AluOp) : measureAlu32RegWords v o ≤ 12 := by
  unfold measureAlu32RegWords
  cases o <;> dsimp only <;> (repeat' split) <;> leaf

/-- **No direct branch slot is empty, or longer than the slack.** -/
theorem branch_short (env : EmitEnv) (pc : Nat) {op : IrOpView} (h : branchSlot op = true) : 1 ≤ measureOpWords env pc op ∧ measureOpWords env pc op ≤ slack := by
  have near := near_le
  show _ ∧ _ ≤ 32
  cases op <;> simp only [branchSlot, Bool.false_eq_true] at h
  case ja => exact ⟨Nat.le_refl 1, (by decide : 1 ≤ 32)⟩
  case jcc64Imm c d o i =>
    have := immJcc_le false c i (env.isNearBlock (env.pcToBlockId (jumpPcOf pc o)))
    show _ ≤ measureImmJcc _ _ _ _ ∧ measureImmJcc _ _ _ _ ≤ 32
    omega
  case jcc32Imm c d o i =>
    have := immJcc_le true c i (env.isNearBlock (env.pcToBlockId (jumpPcOf pc o)))
    show _ ≤ measureImmJcc _ _ _ _ ∧ measureImmJcc _ _ _ _ ≤ 32
    omega
  case jcc64Reg c d r o =>
    show _ ≤ measureCmp64FlagsWords c false 0 + measureBcondWords _ ∧ measureCmp64FlagsWords c false 0 + measureBcondWords _ ≤ 32
    have := near (env.isNearBlock (env.pcToBlockId (jumpPcOf pc o)))
    unfold measureCmp64FlagsWords; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  case jcc32Reg c d r o =>
    show _ ≤ measureCmp32FlagsWords c false 0 + measureBcondWords _ ∧ measureCmp32FlagsWords c false 0 + measureBcondWords _ ≤ 32
    have := near (env.isNearBlock (env.pcToBlockId (jumpPcOf pc o)))
    unfold measureCmp32FlagsWords; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  case fusedCmpBranch w m aop c d r o i j =>
    unfold measureOpWords
    dsimp only
    split
    · have := near (env.bitNear (env.pcToBlockId (jumpPcOf (pc + 1) o))); omega
    split
    · have := and_le w m c i j (env.isNearBlock (env.pcToBlockId (jumpPcOf (pc + 1) o))); omega
    · have h1 := immJcc_le w c j (env.isNearBlock (env.pcToBlockId (jumpPcOf (pc + 1) o)))
      have a1 := alu32Imm_le env.ver aop i
      have a2 := alu32Reg_le env.ver aop
      have a3 := alu64Imm_le env.ver aop i
      have a4 := alu64Reg_le aop d r
      (repeat' split) <;> omega

/-- A slot with a `TBZ` is that word. -/
theorem bit_short (env : EmitEnv) (pc : Nat) {op : IrOpView} (h : reachBits env (env.pcToBlockId (takenPc pc op)) op = 13) : measureOpWords env pc op ≤ 3 := by
  have cond : ∀ n, condBits n ≠ 13 := by intro n; cases n <;> decide
  cases op
  case ja => exact absurd h (by decide : (25 : Nat) ≠ 13)
  case fusedCmpBranch w m aop c d r o i j =>
    unfold reachBits at h
    unfold measureOpWords
    dsimp only at h ⊢
    split at h
    · rename_i hb
      rw [ite_eq_left (show (m && aop == .and && i == 1 && zeroTest c j) = true from hb)]
      have := (near_le (env.bitNear (env.pcToBlockId (jumpPcOf (pc + 1) o)))).2
      omega
    · exact absurd h (cond _)
  all_goals exact absurd h (cond _)

/-- **The link of a direct branch slot.** -/
theorem branch_link {b cb : CodeBuf} {offs : Array UInt32} {env : EmitEnv} {pc i : Nat} {op : IrOpView} (R : relocOk cb offs = true)
    (h : branchSlot op = true) (hs : b.bytes.size = 4 * i) (ext : CodeBufExtends (emitOpToBuf b env pc op) cb) :
    Link cb offs (env.pcToBlockId (takenPc pc op)) i (measureOpWords env pc op) (wordOf offs (env.pcToBlockId (takenPc pc op)))
      (reachBits env (env.pcToBlockId (takenPc pc op)) op) := by
  obtain ⟨b0, w, kind, e, hk⟩ := branch_last b env pc h
  have hz := emitOpToBuf_size b env pc op
  rw [e] at ext hz
  rw [emitFixupWord_size, hs] at hz
  have hp := branch_short env pc h
  exact relocOk_link (q := i + measureOpWords env pc op - 1) R ext hk (by omega) (by omega) (by omega) hp.2 (bit_short env pc)

#trjitt_verify_axioms branch_link
#trjitt_verify_axioms branch_last

end Trjitt.Backend.Arm64Relocation
