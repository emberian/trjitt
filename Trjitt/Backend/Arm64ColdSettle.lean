-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64ColdLeave
import Trjitt.Backend.Arm64ColdRun
import Trjitt.Backend.Arm64ColdJump

/-!
# Paying a price on a cold path

A guest that cannot pay for a whole block may still pay for a macro in it, and what the macro costs depends on its outcome. `settleL` takes the price in `x13` from the units
in `x16`. If they suffice the code goes on behind it. If not, the units and the outcome in `x17` select the slot where the guest stopped, and the host leaves with that halt.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ProofBase Trjitt.Backend.BitVecBridges
open Trjitt.Backend.Arm64MemCallProofs (AtWord Boundary)

set_option maxHeartbeats 400000
set_option autoImplicit false

/-- The slot of a rung, if the key in `x15` is its own. -/
def rungL (p : Nat × Nat) : List L := [.w (cmpI 15#5 (BitVec.ofNat 12 p.1)).op, .mv 14#5 (UInt64.ofNat p.2), .w (csel 13#5 14#5 13#5 Cond.eq).op]

def rungsL : List (Nat × Nat) → List L
  | [] => []
  | p :: l => rungL p ++ rungsL l

/-- What the rungs select. -/
def pick (key : Nat) : List (Nat × Nat) → BitVec 64 → BitVec 64
  | [], d => d
  | p :: l, d => pick key l (if p.1 = key then BitVec.ofNat 64 p.2 else d)

def shortL (rungs : List (Nat × Nat)) (ooc : UInt32) : List L :=
  ws [addLsl 15#5 17#5 16#5 1#6] ++ (rungsL rungs ++ (ws [str64I 13#5 0#5 24#12, movz 12#5 0#16 0#2] ++ [bTo ooc]))

def settleL (rungs : List (Nat × Nat)) (ooc : UInt32) : List L :=
  ws [subR 12#5 16#5 13#5, cmpI 12#5 0#12] ++ (.w (encodeBcond Cond.ge (BitVec.ofNat 19 (len (shortL rungs ooc) + 1))) :: shortL rungs ooc)

section
variable {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat}

theorem imm12 {k : Nat} (h : k < 4096) : (zeroExtend 64 (BitVec.ofNat 12 k) : BitVec 64) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem rungs_run : ∀ (l : List (Nat × Nat)) {k key : Nat} {G : Regs} {F : BitVec 4 → Option Bool} {M : Memory} {t : ArmState}, LAt base img T n k (rungsL l) → On base img k ⟨G, F, M⟩ t →
    G 15#5 = BitVec.ofNat 64 key → key < 4096 → (∀ p ∈ l, p.1 < 4096) →
    Go t (fun u => ∃ G', On base img (k + len (rungsL l)) ⟨G', noF, M⟩ u ∧ Same [13#5, 14#5] G G' ∧ G' 13#5 = pick key l (G 13#5))
  | [], k, key, G, F, M, t, _, h, _, _, _ => .refl ⟨G, h.forget, fun _ _ => rfl, rfl⟩
  | p :: l, k, key, G, F, M, t, C, h, h15, hk, hl => by
    obtain ⟨c1, c2⟩ := lat_append.mp (show LAt base img T n k (rungL p ++ rungsL l) from C)
    obtain ⟨a1, a2, a3, -⟩ := c1
    have hp := hl p List.mem_cons_self
    refine Go.trans (h.run (T := T) (n := n) [cmpI 15#5 (BitVec.ofNat 12 p.1)] ⟨a1, trivial⟩ ⟨trivial, trivial⟩) fun u hu => ?_
    refine Go.trans (hu.mov (by decide) a2) fun u2 hu2 => ?_
    refine Go.trans (hu2.run (T := T) (n := n) [csel 13#5 14#5 13#5 Cond.eq] ⟨a3, trivial⟩ ⟨rfl, trivial⟩) fun u3 hu3 => ?_
    have e : evalJcc64 .eq (.ofBitVec (G 15#5)) (.ofBitVec (zeroExtend 64 (BitVec.ofNat 12 p.1))) = decide (p.1 = key) := by
      rw [jcc_eq', h15, imm12 hp]
      refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => by rw [h]⟩
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
    have e13 : hu3.sy.G 13#5 = if p.1 = key then BitVec.ofNat 64 p.2 else G 13#5 := by
      show (if some (evalJcc64 .eq (.ofBitVec (G 15#5)) (.ofBitVec (zeroExtend 64 (BitVec.ofNat 12 p.1)))) = some true then (UInt64.ofNat p.2).toBitVec else G 13#5) = _
      rw [e]
      by_cases hc : p.1 = key
      · rw [decide_eq_true hc, ite_eq_left rfl, ite_eq_left hc]; rfl
      · rw [decide_eq_false hc, ite_eq_right (by decide), ite_eq_right hc]
    refine (rungs_run l (G := hu3.sy.G) (key := key) c2 (hu3.cast (by simp only [rungL, len, L.len, List.length_cons, List.length_nil]; omega)) (Eq.trans rfl h15) hk
      (fun q hq => hl q (List.mem_cons_of_mem _ hq))).mono fun u4 ⟨G', h4, s4, v4⟩ => ⟨G', h4.cast (by rw [show rungsL (p :: l) = rungL p ++ rungsL l from rfl, len_append]; omega), ?_, ?_⟩
    · exact fun rn hr => (s4 rn hr).trans ((show Same [13#5, 14#5] G hu3.sy.G by same) rn hr)
    · rw [v4, e13]; rfl

/-- Where the settlement leaves the host. -/
inductive Settled (base : BitVec 64) (img : ByteArray) (rungs : List (Nat × Nat)) (cu : Int64) (price : Nat) (t : Bool) (G : Regs) (M : Memory) (done ooc : Nat) (u : ArmState) : Prop
  | paid (G' : Regs) (h : (price : Int) ≤ cu.toInt) (on : On base img done ⟨G', noF, M⟩ u) (keep : Same [12#5] G G') (left : G' 12#5 = (cu - Int64.ofInt price).toBitVec)
  | short (G' : Regs) (h : cu.toInt < price)
      (on : On base img ooc ⟨G', noF, Memory.write_bytes 8 (G 0#5 + 192#64) (pick (2 * cu.toInt.toNat + t.toNat) rungs (BitVec.ofNat 64 price)) M⟩ u)
      (keep : Same [12#5, 13#5, 14#5, 15#5] G G') (none' : G' 12#5 = 0#64)

theorem sub_price {cu : Int64} {price : Nat} (h0 : 0 < cu.toInt) (hp : price < 2 ^ 31) : (cu.toBitVec - BitVec.ofNat 64 price).toInt = cu.toInt - price := by
  have h1 := cu.toInt_lt
  have e : cu.toBitVec.toInt = cu.toInt := rfl
  have e2 : (BitVec.ofNat 64 price).toInt = price := by rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  rw [BitVec.toInt_sub, e, e2]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- **Paying.** -/
theorem settle_run {rungs : List (Nat × Nat)} {ooc : UInt32} {k price : Nat} {cu : Int64} {b : Bool} {G : Regs} {F : BitVec 4 → Option Bool} {M : Memory} {t : ArmState}
    (C : LAt base img T n k (settleL rungs ooc)) (h : On base img k ⟨G, F, M⟩ t) (h16 : G 16#5 = cu.toBitVec) (h13 : G 13#5 = BitVec.ofNat 64 price) (h17 : G 17#5 = BitVec.ofNat 64 b.toNat)
    (h0 : 0 < cu.toInt) (hp : price ≤ 1024) (hl : ∀ p ∈ rungs, p.1 < 4096) (hz : len (shortL rungs ooc) + 1 < 2 ^ 18) :
    Go t (Settled base img rungs cu price b G M (k + len (settleL rungs ooc)) (T ooc)) := by
  obtain ⟨c1, c2, c3⟩ := lat_append.mp C
  rw [ws_len] at c2 c3
  refine Go.trans (h.run _ c1 ⟨trivial, trivial, trivial⟩) fun u hu => ?_
  have hd : (G 16#5 - G 13#5).toInt = cu.toInt - price := by rw [h16, h13]; exact sub_price h0 (by omega)
  have e : evalJcc64 .sge (.ofBitVec (G 16#5 - G 13#5)) (.ofBitVec (zeroExtend 64 0#12)) = decide ((price : Int) ≤ cu.toInt) := by
    show decide (BitVec.toInt (zeroExtend 64 0#12) ≤ (G 16#5 - G 13#5).toInt) = _
    rw [hd]
    exact decide_eq_decide.mpr ⟨fun h => by have : (0 : Int) ≤ cu.toInt - price := h; omega, fun h => show (0 : Int) ≤ cu.toInt - price by omega⟩
  have e12 : (cu - Int64.ofInt price).toBitVec = G 16#5 - G 13#5 := by
    rw [h16, h13]
    show cu.toBitVec - BitVec.ofInt 64 (price : Int) = _
    rw [BitVec.ofInt_natCast]
  by_cases hc : (price : Int) ≤ cu.toInt
  · refine (hu.skip hz c2 (b := true) (congrArg some (e.trans (decide_eq_true hc)))).mono fun u2 hu2 => ?_
    refine .paid hu2.sy.G hc (hu2.forget.cast ?_) (by same) e12.symm
    unfold settleL
    rw [len_append, ws_len, ite_eq_left rfl]
    simp only [len, L.len, List.length_cons, List.length_nil]
    omega
  · refine Go.trans (hu.skip hz c2 (b := false) (congrArg some (e.trans (decide_eq_false hc)))) fun u2 hu2 => ?_
    obtain ⟨d1, d2⟩ := lat_append.mp c3
    obtain ⟨d2, d3⟩ := lat_append.mp d2
    obtain ⟨d3, d4⟩ := lat_append.mp d3
    rw [ws_len] at d2 d3 d4
    rw [ws_len] at d4
    refine Go.trans ((show On base img (k + 2 + 1) hu.sy u2 from hu2).run _ d1 ⟨trivial, trivial⟩) fun u3 hu3 => ?_
    have key : hu3.sy.G 15#5 = BitVec.ofNat 64 (2 * cu.toInt.toNat + b.toNat) := by
      show G 17#5 + (G 16#5 <<< (1#6 : BitVec 6).toNat) = _
      rw [h17, h16]
      have : cu.toBitVec.toNat = cu.toInt.toNat := by
        have : cu.toInt = cu.toBitVec.toInt := rfl
        rw [this, BitVec.toInt_eq_toNat_of_lt (by have := BitVec.toInt_eq_toNat_cond cu.toBitVec; have := cu.toBitVec.isLt; split at * <;> omega)]; rfl
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, this, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]
      omega
    refine Go.trans (rungs_run rungs (G := hu3.sy.G) d2 hu3 key (by cases b <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega) hl) fun u4 ⟨G4, h4, s4, v4⟩ => ?_
    refine Go.trans (h4.run _ d3 ⟨trivial, trivial, trivial⟩) fun u5 hu5 => ?_
    refine (hu5.b d4.1).mono fun u6 hu6 => ?_
    have g0 : G4 0#5 = G 0#5 := (s4 _ (by decide)).trans (Eq.trans rfl rfl)
    have g13 : G4 13#5 = pick (2 * cu.toInt.toNat + b.toNat) rungs (BitVec.ofNat 64 price) := v4.trans (by rw [show hu3.sy.G 13#5 = G 13#5 from rfl, h13])
    refine .short hu5.sy.G (by omega) ?_ ?_ (by show BitVec.partInstall _ _ _ _ = _; decide)
    · refine hu6.weak (fun _ => rfl) ?_ (fun _ _ h => (by cases h))
      show Memory.write_bytes 8 (G4 0#5 + zeroExtend 64 24#12 <<< 3) (G4 13#5) M = _
      rw [g0, g13]; rfl
    · intro rn hr
      have a : hu5.sy.G rn = G4 rn := (show Same [12#5] G4 hu5.sy.G by same) rn (fun h => hr (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h ⊢; exact .inl h))
      have b' : G4 rn = hu3.sy.G rn := s4 rn (fun h => hr (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h ⊢; rcases h with h | h <;> simp [h]))
      exact a.trans (b'.trans ((show Same [12#5, 15#5] G hu3.sy.G by same) rn (fun h => hr (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h ⊢; rcases h with h | h <;> simp [h]))))

end

#trjitt_verify_axioms rungs_run
#trjitt_verify_axioms settle_run

end Trjitt.Backend.Arm64Cold
