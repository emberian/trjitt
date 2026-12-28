-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64ColdPrice

/-!
# What the emitter writes between two runs of the cold stepper

The code that pays for an operation, as the lists `settle_run` and `price_run` are about.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ProofBase Trjitt.Backend.BitVecBridges Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64MemCallProofs (AtWord Boundary)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 sbpfGpr)
open Trjitt.Backend.X64ColdMacro (HaltsAt Alike)
open Trjitt.Backend.X64OpSimMacro (SpanSucc guest_cond_of_eq)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)


set_option autoImplicit false

theorem plain_word {op : BitVec 32} {l : List L} (h : plain l = true) : plain (.w op :: l) = true := h

theorem plain_rungs : ∀ l : List (Nat × Nat), plain (rungsL l) = true
  | [] => rfl
  | _ :: l => plain_append rfl (plain_rungs l)

theorem plain_short (l : List (Nat × Nat)) (ooc : UInt32) : plain (shortL l ooc) = true := plain_append rfl (plain_append (plain_rungs l) rfl)

theorem plain_settle (l : List (Nat × Nat)) (ooc : UInt32) : plain (settleL l ooc) = true := plain_append rfl (plain_word (plain_short l ooc))

theorem plain_price (ct ca : Nat) (l : List (Nat × Nat)) (ooc : UInt32) : plain (priceL ct ca l ooc) = true := plain_append rfl (plain_settle l ooc)

theorem rungs_measure : ∀ l : List (Nat × Nat), measureRungsWords l = len (rungsL l)
  | [] => rfl
  | p :: l => by
    show 2 + measureMovImm64Words (UInt64.ofNat p.2) + measureRungsWords l = len (rungL p ++ rungsL l)
    rw [len_append, rungs_measure l]
    simp only [rungL, len, L.len]
    omega

theorem rungs_code : ∀ (l : List (Nat × Nat)) (b : CodeBuf), emitRungsToBuf b l = codeOf (rungsL l) b
  | [], _ => rfl
  | p :: l, b => by
    rw [show rungsL (p :: l) = rungL p ++ rungsL l from rfl, codeOf_append rfl (plain_rungs l), ← rungs_code l]
    rfl

theorem short_words (l : List (Nat × Nat)) (ooc : UInt32) : len (shortL l ooc) + 1 = measureRungsWords l + 5 := by
  unfold shortL
  rw [len_append, len_append, len_append, ws_len, ws_len, rungs_measure]
  simp only [len, L.len, List.length_cons, List.length_nil]
  omega

theorem codeOf_word (op : BitVec 32) (l : List L) (b : CodeBuf) : codeOf (.w op :: l) b = codeOf l (b.emitArm64Word op) := rfl

theorem settle_code (b : CodeBuf) (l : List (Nat × Nat)) (ooc : UInt32) : emitSettleToBuf b l ooc = codeOf (settleL l ooc) b := by
  unfold emitSettleToBuf settleL
  rw [short_words]
  generalize BitVec.ofNat 19 (measureRungsWords l + 5) = w
  rw [codeOf_append rfl (plain_word (plain_short l ooc)), codeOf_word]
  unfold shortL
  rw [codeOf_append rfl (plain_append (plain_rungs l) rfl), codeOf_append (plain_rungs l) rfl, ← rungs_code]
  rfl

theorem price_code (b : CodeBuf) (ct ca : Nat) (l : List (Nat × Nat)) (ooc : UInt32) : emitPriceToBuf b ct ca l ooc = codeOf (priceL ct ca l ooc) b := by
  unfold emitPriceToBuf priceL
  rw [codeOf_append rfl (plain_settle _ ooc), ← settle_code]
  rfl

/-- The code that pays `cost` units in front of the operation at `pc`. -/
def paidL (cost pc : Nat) (ooc : UInt32) : List L :=
  ws [movR 16#5 12#5, movz 13#5 (BitVec.ofNat 16 cost) 0#2, movz 17#5 0#16 0#2] ++ settleL (rungsOf (fun _ i => pc + i) (cost - 1)) ooc

theorem paid_code (b : CodeBuf) (cost pc : Nat) (ooc : UInt32) : emitPaidToBuf b cost pc ooc = codeOf (paidL cost pc ooc) b := by
  unfold emitPaidToBuf paidL
  rw [codeOf_append rfl (plain_settle _ ooc), ← settle_code]
  rfl

theorem plain_paid (cost pc : Nat) (ooc : UInt32) : plain (paidL cost pc ooc) = true := plain_append rfl (plain_settle _ ooc)

/-- The look at the meter in front of the operation at `pc`. -/
def doorL (pc : Nat) (ooc : UInt32) : List L :=
  ws [cmpI 12#5 0#12] ++ (.w (encodeBcond Cond.gt (BitVec.ofNat 19 (measureMovImm64Words (UInt64.ofNat pc) + 3))) :: .mv 13#5 (UInt64.ofNat pc) :: (ws [str64I 13#5 0#5 24#12] ++ [bTo ooc]))

theorem door_code (b : CodeBuf) (pc : Nat) (ooc : UInt32) : emitDoorToBuf b pc ooc = codeOf (doorL pc ooc) b := rfl

/-- An empty slot's trap. -/
def emptyL (pc : Nat) (inv : UInt32) : List L :=
  ws [subI 12#5 12#5 1#12] ++ (.mv 13#5 (UInt64.ofNat pc) :: (ws [str64I 13#5 0#5 24#12, movz 14#5 (BitVec.ofNat 16 faultKindUnsupported.toNat) 0#2, str32I 14#5 0#5 65#12] ++ [bTo inv]))

theorem empty_code (b : CodeBuf) (pc : Nat) (inv : UInt32) : emitEmptyToBuf b pc inv = codeOf (emptyL pc inv) b := rfl

theorem last_empty (b : CodeBuf) (pc : Nat) (ooc inv last : UInt32) : emitLastToBuf b .empty pc ooc inv last = codeOf (emptyL pc inv) b := rfl

theorem last_paid {op : IrOpView} (h : op ≠ .empty) (b : CodeBuf) (pc : Nat) (ooc inv last : UInt32) :
    emitLastToBuf b op pc ooc inv last = codeOf (paidL op.maxCu pc ooc ++ [bTo last]) b := by
  rw [codeOf_append (plain_paid _ _ _) rfl, ← paid_code]
  cases op <;> first | rfl | exact absurd rfl h

#trjitt_verify_axioms settle_code
#trjitt_verify_axioms price_code
#trjitt_verify_axioms paid_code

end Trjitt.Backend.Arm64Cold
