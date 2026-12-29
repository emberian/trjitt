import Trjitt.Ir.QuickFrontAccess

/-! # The word that `lower` writes for an access -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.StackAliasFold.Rep Trjitt.Ir.StackAliasFold.Rep.mask Trjitt.Ir.StackAliasFold.foldBaseOff from Trjitt.Ir.StackAliasFold

/-! ## The constants of a program -/

/-- The size of a frame, 0 where the program moves frames by hand. -/
def frameSize (ver : Version) (cfg : AgaveConfig) : Nat := if ver.manualStackFrameBump then 0 else min cfg.stackFrameSize 32768

theorem frameSize_le (ver : Version) (cfg : AgaveConfig) : frameSize ver cfg ≤ 32768 := by unfold frameSize; split <;> omega

theorem cf_split (ver : Version) (cfg : AgaveConfig) (hcr : Bool) :
    ∃ x : UInt64, x.toNat = frameSize ver cfg ∧ configOf ver cfg hcr =
      x ||| ((if cfg.enableStackFrameGaps then 0 else 0x10000) ||| (if hcr then 0x20000 else 0) ||| (ver.ctorIdx.toUInt64 ◁ 24)) := by
  refine ⟨if ver.manualStackFrameBump then 0 else (min cfg.stackFrameSize 32768).toUInt64, ?_, ?_⟩
  · unfold frameSize
    split
    · rfl
    · exact Nat.mod_eq_of_lt (by show min _ _ < 2 ^ 64; omega)
  · unfold configOf; simp only [UInt64.or_assoc]

theorem or_and64 (a b c : UInt64) : (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> rfl
theorem or_and32 (a b c : UInt32) : (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> rfl

theorem and_small {x : UInt64} (hx : x.toNat < 65536) (k : UInt64) (hk : k = 0x10000 ∨ k = 0x20000) : x &&& k = 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_testBit]
  by_cases hi : i < 16
  · have : k.toNat.testBit i = false := by
      rcases hk with rfl | rfl
      · rw [show (0x10000 : UInt64).toNat = 2 ^ 16 from rfl, Nat.testBit_two_pow]; simp; omega
      · rw [show (0x20000 : UInt64).toNat = 2 ^ 17 from rfl, Nat.testBit_two_pow]; simp; omega
    rw [this, Bool.and_false]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (by show 2 ^ 16 ≤ _; exact Nat.pow_le_pow_right (by decide) (by omega))), Bool.false_and]

theorem cf_win (ver : Version) (cfg : AgaveConfig) (hcr : Bool) : configOf ver cfg hcr &&& 0x10000 = if cfg.enableStackFrameGaps then 0 else 0x10000 := by
  obtain ⟨x, hx, e⟩ := cf_split ver cfg hcr
  have := frameSize_le ver cfg
  rw [e, or_and64, and_small (by omega) _ (.inl rfl), UInt64.zero_or]
  cases cfg.enableStackFrameGaps <;> cases hcr <;> cases ver <;> decide

theorem cf_hcr (ver : Version) (cfg : AgaveConfig) (hcr : Bool) : (configOf ver cfg hcr &&& 0x20000 != 0) = hcr := by
  obtain ⟨x, hx, e⟩ := cf_split ver cfg hcr
  have := frameSize_le ver cfg
  rw [e, or_and64, and_small (by omega) _ (.inr rfl), UInt64.zero_or]
  cases cfg.enableStackFrameGaps <;> cases hcr <;> cases ver <;> decide

theorem cf_ver (ver : Version) (cfg : AgaveConfig) (hcr : Bool) : verOf (configOf ver cfg hcr) = ver.ctorIdx.toUInt64 := by
  obtain ⟨x, hx, e⟩ := cf_split ver cfg hcr
  have := frameSize_le ver cfg
  have h : ∀ c : UInt64, (x ||| c) ▷ 24 = c ▷ 24 := by
    intro c
    apply UInt64.toNat_inj.mp
    show ((x ||| c) >>> 24).toNat = (c >>> 24).toNat
    rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_or, show (24 : UInt64).toNat % 64 = 24 from rfl, Nat.shiftRight_or_distrib,
      Nat.shiftRight_eq_div_pow x.toNat, Nat.div_eq_of_lt (by omega), Nat.zero_or]
  unfold verOf
  rw [e, h]
  cases cfg.enableStackFrameGaps <;> cases hcr <;> cases ver <;> decide

theorem cf_size (ver : Version) (cfg : AgaveConfig) (hcr : Bool) : ((configOf ver cfg hcr).toUInt32 &&& 0xFFFF).toNat = frameSize ver cfg := by
  obtain ⟨x, hx, e⟩ := cf_split ver cfg hcr
  have := frameSize_le ver cfg
  rw [e, UInt64.toUInt32_or, or_and32]
  have : ((if cfg.enableStackFrameGaps then (0 : UInt64) else 0x10000) ||| (if hcr then 0x20000 else 0) ||| (ver.ctorIdx.toUInt64 ◁ 24)).toUInt32 &&& 0xFFFF = 0 := by
    cases cfg.enableStackFrameGaps <;> cases hcr <;> cases ver <;> decide
  rw [this, UInt32.or_zero, UInt32.toNat_and, UInt64.toNat_toUInt32, show (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hx]
  omega

theorem negW {w : UInt8} (h : w < 4) : (FusedPipeline.negWidth w).toInt = -((2 ^ w.toNat : Nat) : Int) :=
  u8_all (P := fun w => w < 4 → (FusedPipeline.negWidth w).toInt = -((2 ^ w.toNat : Nat) : Int)) (by decide +kernel) w h

theorem width_nat {w : UInt8} (h : w < 4) : (((1 : UInt8) ◁ w).toUInt32).toNat = 2 ^ w.toNat ∧ 2 ^ w.toNat ≤ 8 :=
  u8_all (P := fun w => w < 4 → (((1 : UInt8) ◁ w).toUInt32).toNat = 2 ^ w.toNat ∧ 2 ^ w.toNat ≤ 8) (by decide +kernel) w h

theorem frameMin_int (ver : Version) (cfg : AgaveConfig) :
    (FusedPipeline.frameMin ver cfg).toInt = if ver.manualStackFrameBump then 32767 else -((min cfg.stackFrameSize 32768 : Nat) : Int) := by
  unfold FusedPipeline.frameMin
  split
  · rfl
  · split
    · rw [show (-32768 : Int16).toInt = -32768 from rfl]; omega
    · rw [Int16.toInt_ofInt_of_le (by omega) (by omega)]; omega

/-- The two tests for the frame. -/
theorem framed_eq (ver : Version) (cfg : AgaveConfig) (hcr : Bool) (off : UInt16) {w : UInt8} (hw : w < 4) :
    framed (configOf ver cfg hcr) (signed off) ((1 : UInt8) ◁ w).toUInt32 =
      decide (FusedPipeline.frameMin ver cfg ≤ Int16.ofUInt16 off ∧ Int16.ofUInt16 off ≤ FusedPipeline.negWidth w) := by
  have h1 := cf_size ver cfg hcr
  have h2 := frameSize_le ver cfg
  obtain ⟨h3, h4⟩ := width_nat hw
  have h5 := signed_toNat off
  have h6 := s16 off
  have h7 := off.toNat_lt
  have h8 : 1 ≤ 2 ^ w.toNat := Nat.one_le_two_pow
  have h9 := negW hw
  have hm := frameMin_int ver cfg
  unfold framed
  generalize (configOf ver cfg hcr).toUInt32 &&& 0xFFFF = sz at *
  generalize ((1 : UInt8) ◁ w).toUInt32 = wd at *
  generalize 2 ^ w.toNat = W at *
  generalize signed off = x at *
  dsimp only
  have e1 : (x + sz).toNat = (x.toNat + sz.toNat) % 4294967296 := UInt32.toNat_add _ _
  have e2 : (x + sz + wd).toNat = ((x + sz).toNat + wd.toNat) % 4294967296 := UInt32.toNat_add _ _
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, Int16.le_iff_toInt_le]
  rw [hm, h9, e2, e1]
  have := x.toNat_lt
  clear e1 e2 hm h9 hw
  rw [h3, h1]
  unfold frameSize at h2 ⊢
  generalize (Int16.ofUInt16 off).toInt = io at *
  cases hv : ver.manualStackFrameBump <;> rw [hv] at h2
  · simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
    split at h6 <;> omega
  · simp only [↓reduceIte] at h2 ⊢
    split at h6 <;> omega

end Trjitt.Ir.QuickFront.Fuse
