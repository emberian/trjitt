-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64ColdBroke
import Trjitt.Backend.Arm64ColdSettle
import Trjitt.Backend.Arm64OpSimWide
import Trjitt.Backend.X64GuestFacts

/-!
# A macro in a block the guest may not be able to pay for

The words of the macro run first, with prices 1 and 2 in them: the change of the meter is then the outcome. `priceL` turns the outcome into the guest's price and settles it.
`priced` is one guest step over such a macro, or the guest's halt inside it, seen by the C caller.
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

set_option maxHeartbeats 400000
set_option autoImplicit false

/-! ## The rungs -/

theorem pick_append (key : Nat) : ∀ (l l' : List (Nat × Nat)) (d : BitVec 64), pick key (l ++ l') d = pick key l' (pick key l d)
  | [], _, _ => rfl
  | p :: l, l', d => pick_append key l l' _

theorem rungs_small (stop : Bool → Nat → Nat) : ∀ {m : Nat}, m ≤ 1024 → ∀ p ∈ rungsOf stop m, p.1 < 4096
  | 0, _, _, h => by cases h
  | m + 1, hm, p, h => by
    rcases List.mem_append.mp h with h | h
    · exact rungs_small stop (by omega) p h
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl <;> dsimp only <;> omega

/-- The rung of `i` units and outcome `t` is taken, and no later one. -/
theorem pick_rung (stop : Bool → Nat → Nat) {i : Nat} (t : Bool) (h1 : 1 ≤ i) : ∀ {m : Nat} (d : BitVec 64), i ≤ m →
    pick (2 * i + t.toNat) (rungsOf stop m) d = BitVec.ofNat 64 (stop t i)
  | 0, _, h => absurd h (by omega)
  | m + 1, d, h => by
    rw [show rungsOf stop (m + 1) = rungsOf stop m ++ [(2 * (m + 1), stop false (m + 1)), (2 * (m + 1) + 1, stop true (m + 1))] from rfl, pick_append]
    by_cases e : i = m + 1
    · subst e
      cases t
      · show (if 2 * (m + 1) + 1 = 2 * (m + 1) + 0 then _ else if 2 * (m + 1) = 2 * (m + 1) + 0 then _ else _) = _
        rw [ite_eq_right (by omega), ite_eq_left (Nat.add_zero _).symm]
      · show (if 2 * (m + 1) + 1 = 2 * (m + 1) + 1 then _ else _) = _
        rw [ite_eq_left rfl]
    · rw [pick_rung stop t h1 d (by omega)]
      have : t.toNat ≤ 1 := by cases t <;> decide
      show (if 2 * (m + 1) + 1 = 2 * i + t.toNat then _ else if 2 * (m + 1) = 2 * i + t.toNat then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ## The price of the outcome -/

def priceL (ct ca : Nat) (rungs : List (Nat × Nat)) (ooc : UInt32) : List L :=
  ws [subR 17#5 12#5 16#5, movz 13#5 (BitVec.ofNat 16 ct) 0#2, movz 14#5 (BitVec.ofNat 16 ca) 0#2, cmpI 17#5 0#12, csel 13#5 13#5 14#5 Cond.ne] ++ settleL rungs ooc

theorem movz_small {k : Nat} (h : k < 65536) : (BitVec.partInstall ((0#2 : BitVec 2) ++ 0b0000#4).toNat 16 (BitVec.ofNat 16 k) 0#64 : BitVec 64) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  have : (BitVec.partInstall ((0#2 : BitVec 2) ++ 0b0000#4).toNat 16 (BitVec.ofNat 16 k) 0#64 : BitVec 64) = (BitVec.ofNat 16 k).setWidth 64 := by
    generalize BitVec.ofNat 16 k = x
    revert x
    unfold BitVec.partInstall
    intro x
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp
  rw [this]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

section
variable {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat}

theorem price_run {rungs : List (Nat × Nat)} {ooc : UInt32} {k ct ca : Nat} {cu : Int64} {b : Bool} {G : Regs} {F : BitVec 4 → Option Bool} {M : Memory} {t : ArmState}
    (C : LAt base img T n k (priceL ct ca rungs ooc)) (h : On base img k ⟨G, F, M⟩ t) (h16 : G 16#5 = cu.toBitVec) (h12 : G 12#5 = cu.toBitVec + BitVec.ofNat 64 b.toNat)
    (h0 : 0 < cu.toInt) (ht : ct ≤ 1024) (ha : ca ≤ 1024) (hl : ∀ p ∈ rungs, p.1 < 4096) (hz : len (shortL rungs ooc) + 1 < 2 ^ 18) :
    Go t (fun u => ∃ G', Same [13#5, 14#5, 17#5] G G' ∧ Settled base img rungs cu (if b then ct else ca) b G' M (k + len (priceL ct ca rungs ooc)) (T ooc) u) := by
  obtain ⟨c1, c2⟩ := lat_append.mp C
  rw [ws_len] at c2
  refine Go.trans (h.run _ c1 ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩) fun u hu => ?_
  have e17 : hu.sy.G 17#5 = BitVec.ofNat 64 b.toNat := by
    show G 12#5 - G 16#5 = _
    rw [h12, h16, BitVec.add_comm, BitVec.add_sub_cancel]
  have e : evalJcc64 .ne (.ofBitVec (G 12#5 - G 16#5)) (.ofBitVec (zeroExtend 64 0#12)) = b := by
    rw [jcc_ne, show G 12#5 - G 16#5 = _ from e17]
    cases b <;> decide
  have e13 : hu.sy.G 13#5 = BitVec.ofNat 64 (if b then ct else ca) := by
    show (if some (evalJcc64 .ne (.ofBitVec (G 12#5 - G 16#5)) (.ofBitVec (zeroExtend 64 0#12))) = some true then BitVec.partInstall _ _ _ _ else BitVec.partInstall _ _ _ _) = _
    rw [e]
    cases b
    · rw [ite_eq_right (by decide)]; exact movz_small (by omega)
    · rw [ite_eq_left rfl]; exact movz_small (by omega)
  refine (settle_run (G := hu.sy.G) (b := b) (price := if b then ct else ca) c2 hu ((show hu.sy.G 16#5 = G 16#5 from rfl).trans h16) e13 e17 h0 (by cases b <;> assumption) hl hz).mono fun u2 h2 => ⟨hu.sy.G, by same, ?_⟩
  have : k + 5 + len (settleL rungs ooc) = k + len (priceL ct ca rungs ooc) := by unfold priceL; rw [len_append, ws_len]; simp only [List.length_cons, List.length_nil]; omega
  rw [← this]; exact h2

end

#trjitt_verify_axioms pick_rung
#trjitt_verify_axioms price_run

end Trjitt.Backend.Arm64Cold
