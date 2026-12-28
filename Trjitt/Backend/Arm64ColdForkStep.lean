-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64ColdFork
import Trjitt.Backend.Arm64ColdCode
import Trjitt.Backend.Arm64ColdForkGuest

/-!
# A macro with two prices, in a block the guest may not be able to pay for

`forkCode` is what the emitter writes for one and `fork_step` its run: the guest takes the macro's step, or stops inside it for want of units.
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

open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64BlockRun (Took)
open Trjitt.Backend.Arm64Driver hiding set_size set_get set_get_ne

open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64BlockRun (Took)
open Trjitt.Backend.Arm64Driver hiding set_size set_get set_get_ne
open Trjitt.Backend.Arm64OpSimMacro Trjitt.Backend.Arm64Relocation Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.RegMacro (stopAt nextJcc)
open Trjitt.Backend.X64OpSimMacro (MacroCond spanSucc_wroteSpan spanSucc_setReg2)

set_option maxHeartbeats 400000
set_option autoImplicit false

/-- Where the guest stops in the macro at `pc`, for either outcome. -/
abbrev forkStops (ir : PackedIrProg) (pc : Nat) (k : MacroKind) (sp ct : UInt8) (t : Bool) (i : Nat) : Nat := stopAt k (spanOf sp) (decodeMacroCu ct) (nextJcc ir pc) t pc i

abbrev forkRungs (ir : PackedIrProg) (pc : Nat) (k : MacroKind) (sp ct ca : UInt8) : List (Nat × Nat) :=
  rungsOf (forkStops ir pc k sp ct) (max (decodeMacroCu ct) (decodeMacroCu ca) - 1)

/-- The meter is kept in `x16`, the macro runs with prices 1 and 2, and its outcome is priced. -/
def forkCode (ir : PackedIrProg) (env : EmitEnv) (pc : Nat) (k : MacroKind) (sp ct ca r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32) (ooc : UInt32) (b : CodeBuf) : CodeBuf :=
  codeOf (priceL (decodeMacroCu ct) (decodeMacroCu ca) (forkRungs ir pc k sp ct ca) ooc)
    (emitOpToBuf (b.emitArm64Word (movR 16#5 12#5).op) env pc (.macroOp k sp 1 2 r0 r1 r2 r3 a0 a1))

theorem rungsL_append : ∀ l l' : List (Nat × Nat), rungsL (l ++ l') = rungsL l ++ rungsL l'
  | [], _ => rfl
  | p :: l, l' => by show rungL p ++ rungsL (l ++ l') = _; rw [rungsL_append]; exact (List.append_assoc _ _ _).symm

theorem rungs_len (stop : Bool → Nat → Nat) : ∀ m : Nat, len (rungsL (rungsOf stop m)) ≤ 12 * m
  | 0 => Nat.le_refl _
  | m + 1 => by
    rw [show rungsOf stop (m + 1) = rungsOf stop m ++ [(2 * (m + 1), stop false (m + 1)), (2 * (m + 1) + 1, stop true (m + 1))] from rfl, rungsL_append, len_append]
    have h := rungs_len stop m
    have a := mov_le (UInt64.ofNat (stop false (m + 1)))
    have b := mov_le (UInt64.ofNat (stop true (m + 1)))
    simp only [rungsL, rungL, len, L.len, List.cons_append, List.nil_append, List.append_nil]
    omega

theorem short_len (stop : Bool → Nat → Nat) {m : Nat} (h : m ≤ 1000) (ooc : UInt32) : len (shortL (rungsOf stop m) ooc) + 1 < 2 ^ 18 := by
  have := rungs_len stop m
  unfold shortL
  rw [len_append, len_append, len_append, ws_len, ws_len]
  simp only [len, L.len, List.length_cons, List.length_nil]
  omega

theorem fork_costs {ver : Version} {n pc : Nat} {k : MacroKind} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32} (h : (condSlot (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) || wideSlot (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1)) = true)
    (hok : macroOperandOk k ct ca r0 r1 r2 r3 a0 = true) :
    macroOperandOk k 1 2 r0 r1 r2 r3 a0 = true ∧ (condSlot (.macroOp k sp 1 2 r0 r1 r2 r3 a0 a1) = true ∨ wideSlot (.macroOp k sp 1 2 r0 r1 r2 r3 a0 a1) = true) := by
  cases k <;> simp only [condSlot, wideSlot, Bool.or_false, Bool.false_or, Bool.false_eq_true, Bool.and_eq_true] at h
  case csel64 => exact ⟨hok, .inl (by simp only [condSlot, h.2]; rfl)⟩
  case boolCset64 => exact ⟨hok, .inl (by simp only [condSlot, h.2]; rfl)⟩
  case u128Add => exact ⟨hok, .inr rfl⟩
  case u128Sub => exact ⟨hok, .inr rfl⟩
  all_goals exact ⟨hok, .inl rfl⟩

/-- What the emitter writes for a macro with two prices. -/
theorem metered_fork {ir : PackedIrProg} {env : EmitEnv} {pc : Nat} {k : MacroKind} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32} (h : isForkKind k = true) (b : CodeBuf) :
    emitMeteredToBuf b ir env pc (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) = forkCode ir env pc k sp ct ca r0 r1 r2 r3 a0 a1 env.epOoc b := by
  unfold emitMeteredToBuf forkCode
  dsimp only
  rw [if_pos h, price_code]
  rfl

#trjitt_verify_axioms metered_fork
#trjitt_verify_axioms fork_costs
#trjitt_verify_axioms short_len

end Trjitt.Backend.Arm64Cold
