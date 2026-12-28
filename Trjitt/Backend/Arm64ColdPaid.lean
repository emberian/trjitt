-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64ColdFork
import Trjitt.Backend.Arm64ColdCode

/-!
# Paying for an operation with one price, on a cold path

`paid_step`: behind `paidL` the host stands in front of the operation as in compiled code, with its price taken from the meter. Or the guest runs out of units inside it.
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

/-- **The door**: the guest halts here for want of units, or the host goes on and there is one. -/
theorem door_step (X : Setting ir plan H base fb) {st : PackedIrState} {i n : Nat} {s : ArmState} {T : UInt32 → Nat} {ooc : UInt32} (L : Live ir plan env base sp ra fb st 0 i s)
    (C : LAt base (image ir plan) T n i (doorL st.vm.pc ooc)) :
    Go s fun u => (¬ st.vm.cu ≤ 0 ∧ Live ir plan env base sp ra fb st 0 (i + len (doorL st.vm.pc ooc)) u) ∨
      (HaltsAt ir sys .outOfCompute st.vm st ∧ Leaving env (r (.GPR 31#5) s) fb (r (.GPR 30#5) s) (r (.GPR 19#5) s) base (image ir plan) st.vm s.mem (T ooc) u) := by
  have hc := (Live.ground X L).lines
  have glo := (Live.ground X L).lo
  obtain ⟨c1, c2, c3, c4⟩ := lat_append.mp C
  obtain ⟨c4, c5⟩ := lat_append.mp c4
  simp only [ws_len, List.length_cons, List.length_nil, Nat.zero_add] at c2 c3 c4 c5
  have e12 : (here s).G 12#5 = st.vm.cu.toBitVec := L.rel.2.1.trans (BitVec.sub_zero _)
  refine Go.trans ((On.start L.rel.1 L.at').run _ c1 ⟨trivial, trivial⟩) fun u hu => ?_
  have e : evalJcc64 .sgt (.ofBitVec ((here s).G 12#5)) (.ofBitVec (zeroExtend 64 0#12)) = decide (¬ st.vm.cu ≤ 0) := by
    rw [e12]
    show decide (BitVec.toInt (zeroExtend 64 0#12) < st.vm.cu.toInt) = _
    refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => toInt_le_zero h⟩
    rw [Int64.le_iff_toInt_le, Int64.toInt_zero]
    have h : (0 : Int) < st.vm.cu.toInt := h
    omega
  have hm := Arm64Relocation.mov_le (UInt64.ofNat st.vm.pc)
  by_cases hz : st.vm.cu ≤ 0
  · refine Go.trans (hu.skip (by omega) c2 (b := false) (congrArg some (e.trans (decide_eq_false (fun h => h hz))))) fun u2 hu2 => ?_
    refine Go.trans ((show On base _ (i + 1 + 1) hu.sy u2 from hu2).mov (by decide) c3) fun u3 hu3 => ?_
    refine Go.trans (hu3.run _ c4 ⟨trivial, trivial⟩) fun u4 hu4 => ?_
    refine (hu4.b c5.1).mono fun u5 hu5 => .inr ⟨.now (stepPackedIr_cu_le_zero ir sys st hz), ?_⟩
    have o : ∀ rn, rn ≠ 13#5 → r (.GPR rn) u5 = r (.GPR rn) s := fun rn h => (hu5.gpr rn).trans (up_ne _ _ h)
    have key : ∀ k : Fin 11, sbpfGpr k.val ≠ 13#5 := by decide
    have Sd : Side env.ctx st.vm.pc s.mem u5.mem := by
      rw [hu5.mem]
      show Side _ _ _ (Memory.write_bytes 8 ((here s).G 0#5 + 192#64) (UInt64.ofNat st.vm.pc).toBitVec s.mem)
      rw [show (here s).G 0#5 = env.ctx from L.ctx]
      exact Side.first hc.ctx
    exact ⟨hu5.at', ⟨hu5.err, (o _ (by decide)).trans L.rel.2.1, fun k => (o _ (key k)).trans (L.rel.2.2 k)⟩, (o _ (by decide)).trans L.ctx, (o _ (by decide)).trans L.fp, o _ (by decide), Sd.halt,
      fun x a b c => Sd.out x (by have := hc.apart; omega)⟩
  · refine (hu.skip (by omega) c2 (b := true) (congrArg some (e.trans (decide_eq_true hz)))).mono fun u2 hu2 => .inl ⟨hz, ?_⟩
    have o : ∀ rn, r (.GPR rn) u2 = r (.GPR rn) s := hu2.gpr
    refine L.moved ?_ hu2.mem (fun rn _ _ _ => o rn) ⟨hu2.err, (o _).trans L.rel.2.1, fun k => (o _).trans (L.rel.2.2 k)⟩ rfl rfl rfl rfl L.cold
    have := hu2.at'
    rw [ite_eq_left rfl] at this
    have hl : len (doorL st.vm.pc ooc) = measureMovImm64Words (UInt64.ofNat st.vm.pc) + 4 := by
      simp only [doorL, len_append, ws_len, len, Arm64Cold.L.len, List.length_cons, List.length_nil]; omega
    rw [hl, show i + (measureMovImm64Words (UInt64.ofNat st.vm.pc) + 4) = i + 1 + (measureMovImm64Words (UInt64.ofNat st.vm.pc) + 3) by omega]
    exact this

/-- **An empty slot** traps, in the guest and in the host. -/
theorem empty_step (X : Setting ir plan H base fb) {st : PackedIrState} {i n : Nat} {s : ArmState} {T : UInt32 → Nat} {inv : UInt32} (L : Live ir plan env base sp ra fb st 0 i s)
    (C : LAt base (image ir plan) T n i (emptyL st.vm.pc inv)) (hop : ir.getSlot st.vm.pc = .empty) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) :
    ∃ vm, HaltsAt ir sys .invalidCallTarget vm st ∧
      Go s fun u => Leaving env (r (.GPR 31#5) s) fb (r (.GPR 30#5) s) (r (.GPR 19#5) s) base (image ir plan) vm s.mem (T inv) u := by
  have hc := (Live.ground X L).lines
  have glo := (Live.ground X L).lo
  refine ⟨_, .now (stepPackedIr_hot hcu hpc L.cold hop), ?_⟩
  obtain ⟨c1, c2, c3⟩ := lat_append.mp C
  obtain ⟨c3, c4⟩ := lat_append.mp c3
  simp only [ws_len, List.length_cons, List.length_nil, Nat.zero_add] at c2 c3 c4
  refine Go.trans ((On.start L.rel.1 L.at').run _ c1 ⟨trivial, trivial⟩) fun u1 h1 => ?_
  refine Go.trans ((show On base _ (i + 1) h1.sy u1 from h1).mov (by decide) c2) fun u2 h2 => ?_
  refine Go.trans (h2.run _ c3 ⟨trivial, trivial, trivial, trivial⟩) fun u3 h3 => ?_
  refine (h3.b c4.1).mono fun u4 h4 => ?_
  have s1 : Same [12#5, 13#5, 14#5] (here s).G h3.sy.G := by same
  have o : ∀ rn, rn ∉ ([12#5, 13#5, 14#5] : List (BitVec 5)) → r (.GPR rn) u4 = r (.GPR rn) s := fun rn h => (h4.gpr rn).trans (s1 rn h)
  have key : ∀ k : Fin 11, sbpfGpr k.val ∉ ([12#5, 13#5, 14#5] : List (BitVec 5)) := by decide
  have Sd : Side env.ctx st.vm.pc s.mem u4.mem := by
    rw [h4.mem]
    show Side _ _ _ (Memory.write_bytes 4 ((here s).G 0#5 + BitVec.ofNat 64 260) _ (Memory.write_bytes 8 ((here s).G 0#5 + BitVec.ofNat 64 192) (UInt64.ofNat st.vm.pc).toBitVec s.mem))
    rw [show (here s).G 0#5 = env.ctx from L.ctx]
    exact (Side.first hc.ctx).more hc.ctx (by decide) (by decide) _
  refine ⟨h4.at', ⟨h4.err, (h4.gpr _).trans ?_, fun k => (o _ (key k)).trans (L.rel.2.2 k)⟩, (o _ (by decide)).trans L.ctx, (o _ (by decide)).trans L.fp, o _ (by decide), Sd.halt,
    fun x a b c => Sd.out x (by have := hc.apart; omega)⟩
  show (here s).G 12#5 - zeroExtend 64 1#12 = _
  rw [show (here s).G 12#5 = _ from L.rel.2.1.trans (BitVec.sub_zero _)]
  show st.vm.cu.toBitVec - 1#64 = (st.vm.cu - 1).toBitVec - 0#64
  rw [BitVec.sub_zero]; rfl

theorem paid_step (X : Setting ir plan H base fb) {st : PackedIrState} {i cost n : Nat} {s : ArmState} {T : UInt32 → Nat} {ooc : UInt32} (L : Live ir plan env base sp ra fb st 0 i s)
    (C : LAt base (image ir plan) T n i (paidL cost st.vm.pc ooc)) (hz : len (shortL (rungsOf (fun _ i => st.vm.pc + i) (cost - 1)) ooc) + 1 < 2 ^ 18) (hcu : ¬ st.vm.cu ≤ 0) (h1 : 1 ≤ cost) (h2 : cost ≤ 1000)
    (short : ∀ q : Nat, 1 ≤ q → q < cost → st.vm.cu.toInt = q → ∃ vm', HaltsAt ir sys .outOfCompute vm' st ∧ Alike .outOfCompute { st.vm with cu := 0, pc := st.vm.pc + q } vm') :
    Go s fun u => ((cost : Int) ≤ st.vm.cu.toInt ∧ Live ir plan env base sp ra fb st cost (i + len (paidL cost st.vm.pc ooc)) u) ∨
      ∃ vm vm', HaltsAt ir sys .outOfCompute vm' st ∧ Alike .outOfCompute vm vm' ∧ Leaving env (r (.GPR 31#5) s) fb (r (.GPR 30#5) s) (r (.GPR 19#5) s) base (image ir plan) vm s.mem (T ooc) u := by
  have h0 := toInt_le_zero hcu
  have hc := (Live.ground X L).lines
  have glo := (Live.ground X L).lo
  obtain ⟨c1, c2⟩ := lat_append.mp C
  rw [ws_len] at c2
  refine Go.trans ((On.start L.rel.1 L.at').run _ c1 ⟨trivial, trivial, trivial, trivial⟩) fun u hu => ?_
  have e16 : hu.sy.G 16#5 = st.vm.cu.toBitVec := L.rel.2.1.trans (BitVec.sub_zero _)
  refine (settle_run (G := hu.sy.G) (b := false) (price := cost) c2 hu e16 (movz_small (by omega)) (show BitVec.partInstall _ _ _ _ = _ by decide) h0 (by omega)
    (rungs_small _ (by omega)) hz).mono fun u2 h => ?_
  have s1 : Same [13#5, 16#5, 17#5] (here s).G hu.sy.G := by same
  have key : ∀ k : Fin 11, sbpfGpr k.val ∉ ([12#5, 13#5, 14#5, 15#5, 16#5, 17#5] : List (BitVec 5)) := by decide
  have val : ∀ {G' : Regs}, Same [12#5, 13#5, 14#5, 15#5] hu.sy.G G' → ∀ rn, rn ∉ ([12#5, 13#5, 14#5, 15#5, 16#5, 17#5] : List (BitVec 5)) → G' rn = r (.GPR rn) s := fun k rn h => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, _root_.not_or] at h
    refine (k rn ?_).trans (s1 rn ?_) <;> simp only [List.mem_cons, List.mem_nil_iff, or_false, _root_.not_or]
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · exact ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  have hlen : i + 3 + len (settleL (rungsOf (fun _ i => st.vm.pc + i) (cost - 1)) ooc) = i + len (paidL cost st.vm.pc ooc) := by
    unfold paidL; rw [len_append, ws_len]; simp only [List.length_cons, List.length_nil]; omega
  cases h with
  | paid G' hle on keep left =>
    have o : ∀ rn, r (.GPR rn) u2 = G' rn := on.gpr
    have v := val (G' := G') fun rn hr => keep rn fun h => hr (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h ⊢; exact .inl h)
    refine .inl ⟨hle, L.moved (by rw [← hlen]; exact on.at') on.mem (fun rn a b c => ?_) ⟨on.err, ?_, fun k => ?_⟩ rfl rfl rfl rfl L.cold⟩
    · refine (o rn).trans (v rn fun h => ?_)
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with h | h | h | h | h | h
      · exact a (by rw [h]; decide)
      · exact a (by rw [h]; decide)
      · exact a (by rw [h]; decide)
      · exact a (by rw [h]; decide)
      · exact b h
      · exact c h
    · refine (o _).trans (left.trans ?_)
      show st.vm.cu.toBitVec - BitVec.ofInt 64 (cost : Int) = _
      rw [BitVec.ofInt_natCast]
    · exact (o _).trans ((v _ (key k)).trans (L.rel.2.2 k))
  | short G' hlt on keep none' =>
    have o : ∀ rn, r (.GPR rn) u2 = G' rn := on.gpr
    have v := val (G' := G') keep
    have hi : 1 ≤ st.vm.cu.toInt.toNat ∧ st.vm.cu.toInt.toNat ≤ cost - 1 := by omega
    have Sd : Side env.ctx (st.vm.pc + st.vm.cu.toInt.toNat) s.mem u2.mem := by
      rw [on.mem]
      show Side _ _ _ (Memory.write_bytes 8 (hu.sy.G 0#5 + 192#64) _ s.mem)
      rw [show hu.sy.G 0#5 = env.ctx from L.ctx, pick_rung _ false hi.1 _ hi.2]
      exact Side.first hc.ctx
    obtain ⟨vm', halts, al⟩ := short _ hi.1 (by omega) (by omega)
    refine .inr ⟨_, vm', halts, al, ⟨on.at', ⟨on.err, ?_, fun k => ?_⟩, ?_, ?_, ?_, Sd.halt, fun x a b c => ?_⟩⟩
    · refine (o _).trans (none'.trans ?_); show 0#64 = (0 : Int64).toBitVec - 0#64; decide
    · exact (o _).trans ((v _ (key k)).trans (L.rel.2.2 k))
    · exact (o _).trans ((v _ (by decide)).trans L.ctx)
    · exact (o _).trans ((v _ (by decide)).trans L.fp)
    · exact (o _).trans (v _ (by decide))
    · exact Sd.out x (by have := hc.apart; omega)

/-! ## Giving a debit back -/

/-- The header's debit goes back. -/
def giveBackL (cost : Nat) : List L := .mv 13#5 (UInt64.ofNat cost) :: ws [addR 12#5 12#5 13#5]

theorem refund_code (b : CodeBuf) (cost : Nat) : emitRefundToBuf b cost = codeOf (giveBackL cost) b := rfl

/-- **A debit given back.** -/
theorem refund_step {st : PackedIrState} {N i n : Nat} {T : UInt32 → Nat} {s : ArmState} (L : Live ir plan env base sp ra fb st N i s) (C : LAt base (image ir plan) T n i (giveBackL N)) :
    Go s (Live ir plan env base sp ra fb st 0 (i + len (giveBackL N))) := by
  obtain ⟨c1, c2⟩ := C
  refine Go.trans ((On.start L.rel.1 L.at').mov (by decide) c1) fun u hu => ?_
  refine (hu.run _ c2 ⟨trivial, trivial⟩).mono fun u2 h2 => ?_
  have s1 : Same [12#5, 13#5] (here s).G h2.sy.G := by same
  have o : ∀ rn, rn ∉ ([12#5, 13#5] : List (BitVec 5)) → r (.GPR rn) u2 = r (.GPR rn) s := fun rn h => (h2.gpr rn).trans (s1 rn h)
  have key : ∀ k : Fin 11, sbpfGpr k.val ∉ ([12#5, 13#5] : List (BitVec 5)) := by decide
  have low : ∀ rn, rn ∉ slotRegs → rn ∉ ([12#5, 13#5] : List (BitVec 5)) := fun rn h e => h (by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at e
    rcases e with rfl | rfl <;> decide)
  refine L.moved (On.at' (h2.cast (by simp only [giveBackL, ws_len, len, Arm64Cold.L.len, List.length_cons, List.length_nil]; omega))) h2.mem (fun rn a _ _ => o rn (low rn a)) ⟨h2.err, (h2.gpr _).trans ?_, fun k => (o _ (key k)).trans (L.rel.2.2 k)⟩ rfl rfl rfl rfl L.cold
  show (here s).G 12#5 + (UInt64.ofNat N).toBitVec = _
  rw [show (here s).G 12#5 = _ from L.rel.2.1, show (UInt64.ofNat N).toBitVec = BitVec.ofNat 64 N from rfl, BitVec.sub_add_cancel, BitVec.sub_zero]

end

#trjitt_verify_axioms door_step
#trjitt_verify_axioms empty_step
#trjitt_verify_axioms paid_step
#trjitt_verify_axioms refund_step

end Trjitt.Backend.Arm64Cold
