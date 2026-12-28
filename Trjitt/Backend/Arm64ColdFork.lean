-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64ColdPrice
import Trjitt.Backend.Arm64ColdMoved

/-!
# One guest step over a priced macro

`priced`: the words of the macro have run and `priceL` follows. The guest takes its step, or stops inside the macro for want of units, and the host is behind `priceL` or at the
out-of-compute epilogue with that halt.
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

set_option maxHeartbeats 400000
set_option autoImplicit false

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

theorem toInt_le_zero {cu : Int64} (h : ¬ cu ≤ 0) : 0 < cu.toInt := by
  rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at h; omega

theorem priced (X : Setting ir plan H base fb) {st next : PackedIrState} {vmR : VmState} {i j ct ca m n : Nat} {s t : ArmState} {b : Bool} {f : Nat → Nat} {stop : Bool → Nat → Nat} {T : UInt32 → Nat}
    {ooc : UInt32} (L : Live ir plan env base sp ra fb st 0 i s) (ha : AtWord base (image ir plan) j t) (he : r .ERR t = .None) (hm : t.mem = s.mem)
    (hg : ∀ rn, rn ∉ slotRegs → rn ≠ 16#5 → rn ≠ 17#5 → r (.GPR rn) t = r (.GPR rn) s) (h16 : r (.GPR 16#5) t = st.vm.cu.toBitVec)
    (h12 : r (.GPR 12#5) t = st.vm.cu.toBitVec + BitVec.ofNat 64 b.toNat) (hr : ∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) t = (vmR.getReg k.val.toUInt8).toBitVec)
    (C : LAt base (image ir plan) T n j (priceL ct ca (rungsOf stop m) ooc)) (hz : len (shortL (rungsOf stop m) ooc) + 1 < 2 ^ 18) (hcu : ¬ st.vm.cu ≤ 0)
    (step : stepPackedIr ir sys st = stepMacroCond { st with coldMidBlock := false } (if b then ct else ca) f next) (hf : ∀ i, f i = stop b i) (S : SpanSucc st next (if b then ct else ca) vmR)
    (hct : 1 ≤ ct ∧ ct ≤ m + 1) (hca : 1 ≤ ca ∧ ca ≤ m + 1) (hm' : m ≤ 1000) :
    Go t fun u => (Took ir sys (if b then ct else ca) st next ∧ Live ir plan env base sp ra fb next 0 (j + len (priceL ct ca (rungsOf stop m) ooc)) u) ∨
      ∃ vm vm', HaltsAt ir sys .outOfCompute vm' st ∧ Alike .outOfCompute vm vm' ∧ Leaving env (r (.GPR 31#5) s) fb (r (.GPR 30#5) s) (r (.GPR 19#5) s) base (image ir plan) vm s.mem (T ooc) u := by
  have h0 := toInt_le_zero hcu
  have g0 := Live.ground X L
  have hc := g0.lines
  generalize hp : (if b then ct else ca) = p at step S ⊢
  have p1 : 1 ≤ p ∧ p ≤ m + 1 := by subst hp; cases b <;> assumption
  refine (price_run (b := b) C (On.start he ha) h16 h12 h0 (by omega) (by omega) (rungs_small stop (by omega)) hz).mono fun u ⟨G1, s1, h⟩ => ?_
  rw [hp] at h
  have key : ∀ k : Fin 11, sbpfGpr k.val ∉ ([12#5, 13#5, 14#5, 15#5, 17#5] : List (BitVec 5)) := by decide
  have val : ∀ {G' : Regs}, Same [12#5, 13#5, 14#5, 15#5] G1 G' → ∀ rn, rn ∉ ([12#5, 13#5, 14#5, 15#5, 17#5] : List (BitVec 5)) → G' rn = r (.GPR rn) t := fun k rn h => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, _root_.not_or] at h
    refine (k rn ?_).trans (s1 rn ?_) <;> simp only [List.mem_cons, List.mem_nil_iff, or_false, _root_.not_or]
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · exact ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩
  have gets : ∀ q, next.vm.getReg q = vmR.getReg q := fun q => by unfold VmState.getReg; rw [S.regs]
  cases h with
  | paid G' hle on keep left =>
    have o : ∀ rn, r (.GPR rn) u = G' rn := on.gpr
    have v := val (G' := G') fun rn hr => keep rn fun h => hr (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h ⊢; exact .inl h)
    refine .inl ⟨?_, L.moved on.at' (on.mem.trans hm) (fun rn a b c => ?_) ⟨on.err, ?_, fun k => ?_⟩ S.mem S.frames S.r10 S.size S.cold⟩
    · rcases guest_cond_of_eq step p1.1 (by show (p : Int) ≤ st.vm.cu.toInt; exact hle) with ⟨h, e⟩ | ⟨short, h, e⟩
      · exact .inl ⟨h, e⟩
      · exact .inr ⟨short, h, e⟩
    · rw [o]
      refine (v rn fun h => ?_).trans (hg rn a b c)
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with h | h | h | h | h
      · exact a (by rw [h]; decide)
      · exact a (by rw [h]; decide)
      · exact a (by rw [h]; decide)
      · exact a (by rw [h]; decide)
      · exact c h
    · rw [show xCu = 12#5 from rfl, o, left, S.cu]; exact (BitVec.sub_zero _).symm
    · rw [o, v _ (key k), hr k, gets]
  | short G' hlt on keep none' =>
    have o : ∀ rn, r (.GPR rn) u = G' rn := on.gpr
    have v := val (G' := G') keep
    have hi : 1 ≤ st.vm.cu.toInt.toNat ∧ st.vm.cu.toInt.toNat ≤ m := by omega
    have e0 : G1 0#5 = env.ctx := (s1 _ (by decide)).trans ((hg _ (by decide) (by decide) (by decide)).trans L.ctx)
    have Sd : Side env.ctx (f st.vm.cu.toInt.toNat) t.mem u.mem := by
      rw [on.mem]
      show Side _ _ _ (Memory.write_bytes 8 (G1 0#5 + 192#64) _ _)
      rw [e0, pick_rung stop b hi.1 _ hi.2, ← hf]
      exact Side.first hc.ctx
    refine .inr ⟨{ next.vm with cu := 0, pc := f st.vm.cu.toInt.toNat }, _, X64ColdMacro.cond_short hi.1 (by omega) (by omega) step, ⟨rfl, rfl, fun h => (by cases h)⟩, ?_⟩
    · refine ⟨on.at', ⟨on.err, ?_, fun k => ?_⟩, ?_, ?_, ?_, Sd.halt, fun x a b c => ?_⟩
      · rw [show xCu = 12#5 from rfl, o, none']; show 0#64 = (0 : Int64).toBitVec - 0#64; decide
      · rw [o, v _ (key k), hr k, ← gets]; rfl
      · exact (o _).trans ((v _ (by decide)).trans ((hg _ (by decide) (by decide) (by decide)).trans L.ctx))
      · rw [o, v _ (by decide), hg _ (by decide) (by decide) (by decide)]; exact L.fp
      · rw [o, v _ (by decide), hg _ (by decide) (by decide) (by decide)]
      · rw [Sd.out x (by have := hc.apart; have := g0.lo; omega), hm]

end

#trjitt_verify_axioms priced

end Trjitt.Backend.Arm64Cold
