-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64KeyLoop
import Trjitt.Backend.Arm64ColdPaid
import Trjitt.Backend.Arm64ColdLeave

/-!
# A comparison of two keys on a cold path

`key_cold`: with units left the host goes over `keyColdL` with no guest register written. All words were loaded and the guest pays sixteen units: the host is at the block of the outcome. Or the guest stops inside, at the
first load that faults or for want of units (`Stops`), and the host is at the epilogue of that halt.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.BitVecBridges Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64Driver hiding set_size set_get set_get_ne
open Trjitt.Backend.Arm64MemCallProofs (AtWord Boundary)
open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64OpSimWinMacro (pkIdx pkAddr pkIdx_lt)
open Trjitt.Backend.X64ColdMacro (Stops keyAddr idx_mono Cacheless)
open Trjitt.Backend.KeyStep Trjitt.Backend.PlanFlow
open Trjitt.Backend.Reach (Strides)
open Trjitt.Backend.X64BlockRun (Took)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 sbpfGpr)

set_option maxHeartbeats 400000
set_option autoImplicit false

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

/-- The guest stopped in `{ vm with cu, pc }`; the registers but for the scratch ones are as at `s`. -/
theorem key_leaves (X : Setting ir plan H base fb) {st : PackedIrState} {i j pc : Nat} {cu : Int64} {s v u : ArmState}
    (L : Live ir plan env base sp ra fb st 0 i s) (S : MissSpare env fb.toNat keyMissRegs s v)
    (at' : AtWord base (image ir plan) j u) (err : r .ERR u = .None) (h12 : r (.GPR 12#5) u = cu.toBitVec)
    (hg : ∀ rn, rn ∉ 12#5 :: keyMissRegs → r (.GPR rn) u = r (.GPR rn) v) (Sd : Side env.ctx pc v.mem u.mem) :
    Leaving env (r (.GPR 31#5) s) fb (r (.GPR 30#5) s) (r (.GPR 19#5) s) base (image ir plan) { st.vm with cu, pc } s.mem j u := by
  have g := Live.ground X L
  have hc := g.lines
  have glo := g.lo
  have o : ∀ rn, rn ∉ 12#5 :: keyMissRegs → r (.GPR rn) u = r (.GPR rn) s := fun rn h => (hg rn h).trans (S.gpr rn fun h' => h (List.mem_cons_of_mem _ h'))
  have key : ∀ k : Fin 11, sbpfGpr k.val ∉ 12#5 :: keyMissRegs := by decide
  exact ⟨at', ⟨err, h12.trans (BitVec.sub_zero _).symm, fun k => (o _ (key k)).trans (L.rel.2.2 k)⟩,
    (o _ (by decide)).trans L.ctx, (o _ (by decide)).trans L.fp, o _ (by decide), Sd.halt,
    fun x a b c => (Sd.out x (by have := hc.apart; omega)).trans (S.above x a b c)⟩

theorem toInt_small {k : Nat} (h : k < 2 ^ 63) : (BitVec.ofNat 64 k).toInt = k := by
  rw [BitVec.toInt_ofNat', Int.bmod_eq_of_le (by omega) (by omega)]

/-- Units left, as the host compares them. -/
theorem units_lt {cu : Int64} (k : Nat) (hk : k < 4096) : evalJcc64 .slt (.ofBitVec cu.toBitVec) (.ofBitVec (BitVec.ofNat 64 k)) = decide (cu.toInt < k) := by
  show decide (cu.toInt < (BitVec.ofNat 64 k).toInt) = _
  rw [toInt_small (by omega)]

theorem units_le {cu : Int64} (k : Nat) (hk : k < 4096) : evalJcc64 .sle (.ofBitVec cu.toBitVec) (.ofBitVec (BitVec.ofNat 64 k)) = decide (cu.toInt ≤ k) := by
  show decide (cu.toInt ≤ (BitVec.ofNat 64 k).toInt) = _
  rw [toInt_small (by omega)]

/-- The end of the units, from in front of its code. -/
theorem key_short (X : Setting ir plan H base fb) {st : PackedIrState} {i j n : Nat} {T : UInt32 → Nat} {ooc : UInt32} {z : Sy} {s v w : ArmState}
    (L : Live ir plan env base sp ra fb st 0 i s) (S : MissSpare env fb.toNat keyMissRegs s v)
    (C : LAt base (image ir plan) T n j (keyShortL st.vm.pc ooc)) (h : On base (image ir plan) j z w) (h12 : z.G 12#5 = st.vm.cu.toBitVec) (h0 : 0 < st.vm.cu.toInt) (hz : Same keyRegs (here v).G z.G) (hM : z.M = v.mem) :
    Go w fun u => Leaving env (r (.GPR 31#5) s) fb (r (.GPR 30#5) s) (r (.GPR 19#5) s) base (image ir plan) { st.vm with cu := 0, pc := st.vm.pc + st.vm.cu.toInt.toNat } s.mem (T ooc) u := by
  obtain ⟨c1, C⟩ := C
  obtain ⟨c2, c3⟩ := lat_append.mp C
  refine Go.trans (h.mov (by decide) c1) fun u hu => Go.trans (hu.run _ c2 ⟨trivial, trivial, trivial, trivial⟩) fun u2 h2 => (h2.b c3.1).mono fun u3 h3 => ?_
  have s1 : Same [12#5, 13#5] z.G h2.sy.G := by same
  have e0 : z.G 0#5 = env.ctx := (hz _ (by decide)).trans ((S.gpr _ (by decide)).trans L.ctx)
  refine key_leaves X L S h3.at' h3.err ((h3.gpr _).trans ?_)
    (fun rn hn => (h3.gpr rn).trans ((s1 rn fun h => hn ?_).trans (hz rn fun h => hn (List.mem_cons_of_mem _ (by revert rn; decide))))) ?_
  · show BitVec.partInstall _ _ _ _ = (0 : Int64).toBitVec; decide
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h ⊢; rcases h with h | h <;> simp [h]
  · rw [h3.mem]
    show Side _ _ _ (Memory.write_bytes 8 (z.G 0#5 + BitVec.ofNat 64 192) ((UInt64.ofNat st.vm.pc).toBitVec + z.G 12#5) z.M)
    have e : (UInt64.ofNat st.vm.pc).toBitVec + z.G 12#5 = BitVec.ofNat 64 (st.vm.pc + st.vm.cu.toInt.toNat) := by
      rw [h12, BitVec.ofNat_add]
      congr 1
      apply BitVec.eq_of_toInt_eq
      have := Int64.toInt_lt st.vm.cu
      rw [toInt_small (by omega)]
      show st.vm.cu.toInt = _; omega
    rw [e0, hM, e]
    exact Side.first (Live.ground X L).lines.ctx

theorem sub_twice (a b c : BitVec 64) : a - b - c = a - (b + c) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add]; omega

/-- The slot of a load, from what the loop left. -/
theorem slot_of : ∀ j c : Nat, j < 8 → c ≤ 4 →
    let k := (evalUbfx64 (UInt64.ofBitVec (tally (j / 2) c)) 3 3).toBitVec
    let x := BitVec.ofNat 64 (j % 2) + k <<< (2#6 : BitVec 6).toNat
    (if some (evalJcc64 .ne (.ofBitVec k) (.ofBitVec (zeroExtend 64 0#12))) = some true then x - zeroExtend 64 1#12 else x) = BitVec.ofNat 64 (pkIdx j) := by
  have : ∀ j : Fin 8, ∀ c : Fin 5,
    let k := (evalUbfx64 (UInt64.ofBitVec (tally (j.val / 2) c.val)) 3 3).toBitVec
    let x := BitVec.ofNat 64 (j.val % 2) + k <<< (2#6 : BitVec 6).toNat
    (if some (evalJcc64 .ne (.ofBitVec k) (.ofBitVec (zeroExtend 64 0#12))) = some true then x - zeroExtend 64 1#12 else x) = BitVec.ofNat 64 (pkIdx j.val) := by decide
  exact fun j c hj hc => this ⟨j, hj⟩ ⟨c, by omega⟩

/-- **The comparison on a cold path.** -/
theorem key_cold (X : Setting ir plan H base fb) {g : HostSide} {st : PackedIrState} {i n : Nat} {T : UInt32 → Nat} {tgt next load ooc av : UInt32} {x y : Reg} {o1 o2 : Int} {isNe : Bool} {s : ArmState}
    (L : Live ir plan env base sp ra fb st 0 i s) (C : LAt base (image ir plan) T n i (keyColdL (gprOf x) (gprOf y) (sextInt64 o1) (sextInt64 o2) isNe st.vm.pc tgt next load ooc av))
    (hload : T load = wordOf (fin ir plan).2 (drvPar ir plan).tl) (hx : x.toNat < 11) (hy : y.toNat < 11) (hcu : ¬ st.vm.cu ≤ 0) :
    OGo H g s fun u => (16 ≤ st.vm.cu.toInt ∧ (∀ j, j < 8 → st.vm.mem.loadWithCfg ir.cfg .b8 (keyAddr st.vm x y o1 o2 j) ≠ none) ∧ ∃ eq : Bool,
        (eq = true ↔ ∀ k, k < 4 → st.vm.mem.loadWithCfg ir.cfg .b8 (keyAddr st.vm x y o1 o2 (2 * k)) = st.vm.mem.loadWithCfg ir.cfg .b8 (keyAddr st.vm x y o1 o2 (2 * k + 1))) ∧
        ∀ pc', Live ir plan env base sp ra fb { st with vm := { st.vm with cu := st.vm.cu - 16, pc := pc' } } 0 (T (if (if isNe then !eq else eq) then tgt else next)) u) ∨
      ∃ code vm, Stops ir st.vm x y o1 o2 code vm ∧ (code = .outOfCompute → st.vm.cu.toInt ≤ 15) ∧ (code = .outOfCompute ∨ code = .accessViolation) ∧
        Leaving env (r (.GPR 31#5) s) fb (r (.GPR 30#5) s) (r (.GPR 19#5) s) base (image ir plan) vm s.mem (T (if code = .outOfCompute then ooc else av)) u := by
  have hpos : 0 < st.vm.cu.toInt := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hcu; omega
  have G0 := Live.ground X L
  have hc := G0.lines
  have glo := G0.lo
  have ghi := G0.hi
  have gle := G0.le
  have key : ∀ k : Fin 11, sbpfGpr k.val ∉ keyMissRegs ∧ sbpfGpr k.val ≠ 31#5 := by decide
  have keyR : ∀ k : Fin 11, sbpfGpr k.val ∉ keyRegs := by decide
  have e12 : r (.GPR 12#5) s = st.vm.cu.toBitVec := L.rel.2.1.trans (BitVec.sub_zero _)
  obtain ⟨arena, o, I, F⟩ := L.inv
  obtain ⟨HL, hL, M⟩ := I.mapped
  have ld : ∀ j, st.vm.mem.loadWithCfg ir.cfg .b8 (keyAddr st.vm x y o1 o2 j) = keyWord st.vm.mem (st.vm.getReg x + sextInt64 o1) (st.vm.getReg y + sextInt64 o2) j := fun j => by
    unfold GuestMem.loadWithCfg; simp only [X.cov.wf.noGaps, Bool.not_false, ↓reduceIte]
  simp only [ld]
  -- the pieces
  obtain ⟨c0, C⟩ := lat_append.mp C
  obtain ⟨cR, C⟩ := lat_append.mp C
  rw [len_keyRound] at C
  obtain ⟨cG, C⟩ := lat_append.mp C
  obtain ⟨cS, C⟩ := lat_append.mp C
  obtain ⟨cL, C⟩ := C
  obtain ⟨cT, cO⟩ := lat_append.mp C
  have lS : len keySlotL = 7 := by decide
  have lG : ∀ m, len (keyGoL isNe m tgt next) = 7 := fun m => rfl
  have lT : len (keyTrapL st.vm.pc av) = measureMovImm64Words (UInt64.ofNat st.vm.pc) + 9 := by
    simp only [keyTrapL, len_append, ws_len, len, Arm64Cold.L.len, List.length_cons, List.length_nil]; omega
  have hp := mov_small (UInt64.ofNat st.vm.pc)
  rw [lG] at cS cL cT cO
  rw [lS] at cL cT cO
  rw [lT] at cO
  simp only [ws_len, List.length_cons, List.length_nil, Nat.zero_add] at cR cG cS cL cT cO
  generalize hw : measureKeyRoundWords (sextInt64 o1) (sextInt64 o2) = w at *
  generalize hmp : measureMovImm64Words (UInt64.ofNat st.vm.pc) = mp at *
  -- the loop
  refine OGo.trans ((On.start L.rel.1 L.at').run _ c0 ⟨trivial, trivial⟩).lift fun u hu => ?_
  have S0 : Spare keyRegs s u := hu.spare (by same) rfl
  have K0 : KeyHost ir.version env HL st.vm.mem fb.toNat (gprOf x) (gprOf y) (st.vm.getReg x) (st.vm.getReg y) s :=
    ⟨L.rel.1, I.spAligned, M, L.ctx, congrArg BitVec.toNat L.fp, by omega, gle, by omega, boundaryReg L.rel hx, boundaryReg L.rel hy⟩
  refine OGo.trans (key_loop H g cR (key ⟨x.toNat, hx⟩) (key ⟨y.toNat, hy⟩) X.wf (fun s hl => by rw [hload]; exact (Setting.helps X).load s hl) 3 0 0 (by decide) (Nat.le_refl _) (fun j h => absurd h (by omega))
    ⟨fun _ q h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩ (K0.next X.wf (keyR ⟨x.toNat, hx⟩) (keyR ⟨y.toNat, hy⟩) S0) hu.at' ((hu.gpr _).trans (by show BitVec.partInstall _ _ _ _ = _; decide))) fun v hv => ?_
  rw [hw] at hv
  cases hv with
  | all c ok hc4 same sp1 host1 h17 at' =>
    have Sm : MissSpare env fb.toNat keyMissRegs s v :=
      (S0.mono (l' := keyMissRegs) (by decide)).transMiss X.wf L.ctx (by omega) sp1 (by decide)
    obtain ⟨HL', flat', M'⟩ := host1
    have keyInv : ∀ rn ∈ ([0#5, 29#5, 30#5, 31#5, Arm64IsaLemmas.xCallDepth, Arm64IsaLemmas.xFrameTop] : List (BitVec 5)), rn ∉ keyMissRegs := by decide
    have L1 : Live ir plan env base sp ra fb st 0 (i + 1 + w) v :=
      L.afterOracle I F X.room hL flat' rfl rfl rfl (fun rn hr => Sm.gpr rn (keyInv rn hr)) Sm.above M'
        ⟨Sm.err, (Sm.gpr _ (by decide)).trans L.rel.2.1, fun k => (Sm.gpr _ (key k).1).trans (L.rel.2.2 k)⟩
        at' rfl L.cold
    obtain ⟨g1, g2, C⟩ := cG
    obtain ⟨g3, g4, g5, g6, -⟩ := lat_append.mp C
    have v12 : r (.GPR 12#5) v = st.vm.cu.toBitVec := (Sm.gpr _ (by decide)).trans e12
    refine (Go.trans ((On.start Sm.err at').run (T := T) (n := n) [cmpI 12#5 16#12] ⟨g1, trivial⟩ ⟨trivial, trivial⟩) fun w1 h1 => ?_).lift
    have f1 : h1.sy.F Cond.lt = some (decide (st.vm.cu.toInt < 16)) := by
      show some (evalJcc64 .slt (.ofBitVec (r (.GPR 12#5) v)) (.ofBitVec (BitVec.ofNat 64 16))) = _
      rw [v12]; exact congrArg some (units_lt 16 (by decide))
    by_cases hlt : st.vm.cu.toInt < 16
    · refine Go.trans (h1.skip (by omega) g2 (f1.trans (congrArg some (decide_eq_true hlt)))) fun w2 h2 => ?_
      rw [ite_eq_left rfl] at h2
      refine (key_short X L Sm (v := v) (z := h1.sy) cO (by
        rw [show i + 1 + w + 7 + 7 + 1 + (mp + 9) = i + 1 + w + [cmpI 12#5 16#12].length + (mp + 23) by simp only [List.length_cons, List.length_nil]; omega]; exact h2) v12 hpos (.refl _ _) rfl).mono fun z hz => ?_
      exact .inr ⟨_, _, .inr ⟨fun j hj _ => by rw [ld]; exact ok j hj, rfl, rfl, rfl⟩, fun _ => by omega, .inl rfl, hz⟩
    · refine Go.trans (h1.skip (by omega) g2 (f1.trans (congrArg some (decide_eq_false hlt)))) fun w2 h2 => ?_
      rw [ite_eq_right (by decide)] at h2
      refine Go.trans (h2.run _ g3 ⟨trivial, trivial, trivial⟩) fun w3 h3 => ?_
      have eq17 : decide (r (.GPR 17#5) v = zeroExtend 64 32#12) = decide (c = 0) := by
        rw [h17]
        have : ∀ c : Fin 5, decide (tally 4 c.val = zeroExtend 64 32#12) = decide (c.val = 0) := by decide
        exact this ⟨c, by omega⟩
      have f3 : h3.sy.F (if isNe then Cond.eq else Cond.ne) = some (if isNe then decide (c = 0) else !decide (c = 0)) := by
        cases isNe
        · show some (evalJcc64 .ne (.ofBitVec (r (.GPR 17#5) v)) _) = _
          rw [jcc_ne, eq17]; rfl
        · show some (evalJcc64 .eq (.ofBitVec (r (.GPR 17#5) v)) _) = _
          rw [jcc_eq', eq17]; rfl
      refine Go.trans (h3.skip (n := 2) (by decide) g4 f3) fun w4 h4 => ?_
      have go : Go w4 (On base (image ir plan) (T (if (if isNe then !decide (c = 0) else decide (c = 0)) then tgt else next)) h3.sy) := by
        cases isNe <;> cases hcz : decide (c = 0) <;> simp only [hcz, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true] at h4 ⊢
        · exact h4.b g6
        · exact h4.b g5
        · exact h4.b g5
        · exact h4.b g6
      refine go.mono fun z hz => .inl ⟨by omega, ok, decide (c = 0), by rw [decide_eq_true_eq]; exact same, fun pc' => ?_⟩
      have s1 : Same [12#5] (here v).G h3.sy.G := by same
      have o : ∀ rn, rn ∉ ([12#5] : List (BitVec 5)) → r (.GPR rn) z = r (.GPR rn) v := fun rn h => (hz.gpr rn).trans (s1 rn h)
      have key : ∀ k : Fin 11, sbpfGpr k.val ∉ ([12#5] : List (BitVec 5)) := by decide
      refine L1.moved hz.at' hz.mem (fun rn a _ _ => o rn fun h => a (by rw [List.mem_singleton.mp h]; decide)) ⟨hz.err, (hz.gpr _).trans ?_, fun k => (o _ (key k)).trans (L1.rel.2.2 k)⟩ rfl rfl rfl rfl L.cold
      show r (.GPR 12#5) v - zeroExtend 64 16#12 = _
      rw [v12, BitVec.sub_zero]; rfl
  | miss j c hj ok bad hc4 sp1 h17 h16 at' =>
    have S : MissSpare env fb.toNat keyMissRegs s v :=
      (S0.mono (l' := keyMissRegs) (by decide)).transMiss X.wf L.ctx (by omega) sp1 (by decide)
    have v12 : r (.GPR 12#5) v = st.vm.cu.toBitVec := (S.gpr _ (by decide)).trans e12
    obtain ⟨d1, d2⟩ := cS
    have hpk := pkIdx_lt hj
    -- `x16` is 1 for a load of the second key
    have go : Go v fun z => ∃ G : Regs, On base (image ir plan) (i + 1 + w + 8) ⟨G, noF, v.mem⟩ z ∧ Same [16#5] (here v).G G ∧ G 16#5 = BitVec.ofNat 64 (j % 2) := by
      by_cases hj2 : j % 2 = 0
      · rw [ite_eq_left hj2] at at'
        exact .refl ⟨_, On.start S.err at', .refl _ _, by rw [hj2]; exact h16 hj2⟩
      · rw [ite_eq_right hj2] at at'
        refine ((On.start S.err at').run (T := T) (n := n) [movz 16#5 1#16 0#2] ⟨d1, trivial⟩ ⟨trivial, trivial⟩).mono fun z hz => ⟨_, hz.forget, by same, ?_⟩
        rw [show j % 2 = 1 by omega]
        show BitVec.partInstall _ _ _ _ = _; decide
    refine (Go.trans go fun z ⟨G, hz, sG, g16⟩ => ?_).lift
    refine Go.trans (hz.run (T := T) (n := n) [ubfx 17#5 17#5 3 3, addLsl 16#5 16#5 17#5 2#6, cmpI 17#5 0#12, subI 13#5 16#5 1#12, csel 16#5 13#5 16#5 Cond.ne, cmpR 12#5 16#5] d2
      ⟨trivial, trivial, trivial, trivial, rfl, trivial, trivial⟩) fun w1 h1 => ?_
    have s1 : Same keyRegs G h1.sy.G := by same
    have q12 : h1.sy.G 12#5 = st.vm.cu.toBitVec := (s1 _ (by decide)).trans ((sG _ (by decide)).trans v12)
    have q16 : h1.sy.G 16#5 = BitVec.ofNat 64 (pkIdx j) := by
      have := slot_of j c hj hc4
      rw [← this, ← h17, ← g16, ← show G 17#5 = r (.GPR 17#5) v from sG _ (by decide)]
      rfl
    have f1 : h1.sy.F Cond.le = some (decide (st.vm.cu.toInt ≤ pkIdx j)) := by
      show some (evalJcc64 .sle (.ofBitVec (h1.sy.G 12#5)) (.ofBitVec (h1.sy.G 16#5))) = _
      rw [q12, q16]; exact congrArg some (units_le _ (by omega))
    have sV : Same keyRegs (here v).G h1.sy.G := (sG.mono (by decide)).trans s1
    have ep : i + 1 + w + 8 + [ubfx 17#5 17#5 3 3, addLsl 16#5 16#5 17#5 2#6, cmpI 17#5 0#12, subI 13#5 16#5 1#12, csel 16#5 13#5 16#5 Cond.ne, cmpR 12#5 16#5].length = i + 1 + w + 7 + 7 := rfl
    rw [ep] at h1
    by_cases hle : st.vm.cu.toInt ≤ pkIdx j
    · refine Go.trans (h1.skip (by omega) cL (f1.trans (congrArg some (decide_eq_true hle)))) fun w2 h2 => ?_
      rw [ite_eq_left rfl] at h2
      refine (key_short X L S (v := v) (z := h1.sy) cO (by
        rw [show i + 1 + w + 7 + 7 + 1 + (mp + 9) = i + 1 + w + 7 + 7 + (mp + 10) by omega]; exact h2) q12 hpos sV rfl).mono fun z hz => ?_
      refine .inr ⟨_, _, .inr ⟨fun q hq hlt => ?_, rfl, rfl, rfl⟩, fun _ => by omega, .inl rfl, hz⟩
      rw [ld]
      refine ok q ((idx_mono q j hq hj).mpr ?_)
      omega
    · refine Go.trans (h1.skip (by omega) cL (f1.trans (congrArg some (decide_eq_false hle)))) fun w2 h2 => ?_
      rw [ite_eq_right (by decide)] at h2
      obtain ⟨t1, t2, C⟩ := cT
      obtain ⟨t3, C⟩ := C
      obtain ⟨t4, t5⟩ := lat_append.mp C
      refine Go.trans (h2.run (T := T) (n := n) [subR 12#5 12#5 16#5, subI 12#5 12#5 1#12] ⟨t1, t2, trivial⟩ ⟨trivial, trivial, trivial⟩) fun w3 h3 => ?_
      refine Go.trans (h3.mov (by decide) t3) fun w4 h4 => ?_
      refine Go.trans (h4.run _ t4 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩) fun w5 h5 => ?_
      refine (h5.b t5.1).mono fun z hz => ?_
      have e0 : h1.sy.G 0#5 = env.ctx := (sV _ (by decide)).trans ((S.gpr _ (by decide)).trans L.ctx)
      have s2 : Same (12#5 :: keyRegs) h1.sy.G h5.sy.G := by same
      refine .inr ⟨.accessViolation, { st.vm with cu := st.vm.cu - Int64.ofInt (pkIdx j + 1 : Nat), pc := st.vm.pc + pkIdx j }, .inl ⟨j, hj, by omega, fun q hq => by rw [ld]; exact ok q hq, by rw [ld]; exact bad, rfl, rfl, ?_⟩,
        fun h => (by cases h), .inr rfl, key_leaves X L S hz.at' hz.err ((hz.gpr _).trans ?_)
          (fun rn hn => (hz.gpr rn).trans ((s2 rn fun h => hn (by revert rn; decide)).trans (sV rn fun h => hn (List.mem_cons_of_mem _ (by revert rn; decide))))) ?_⟩
      · exact X64ColdMacro.cu_minus _ (by omega)
      · show h1.sy.G 12#5 - h1.sy.G 16#5 - zeroExtend 64 1#12 = st.vm.cu.toBitVec - BitVec.ofInt 64 ((pkIdx j + 1 : Nat) : Int)
        rw [q12, q16, BitVec.ofInt_natCast, BitVec.ofNat_add, ← sub_twice]; rfl
      · rw [hz.mem]
        have e : (UInt64.ofNat st.vm.pc).toBitVec + h1.sy.G 16#5 = BitVec.ofNat 64 (st.vm.pc + pkIdx j) := by rw [q16, BitVec.ofNat_add]; rfl
        show Side _ _ _ (Memory.write_bytes 4 (h1.sy.G 0#5 + BitVec.ofNat 64 260) _ (Memory.write_bytes 4 (h1.sy.G 0#5 + BitVec.ofNat 64 256) _ (Memory.write_bytes 8 (h1.sy.G 0#5 + BitVec.ofNat 64 248) _
          (Memory.write_bytes 8 (h1.sy.G 0#5 + BitVec.ofNat 64 192) ((UInt64.ofNat st.vm.pc).toBitVec + h1.sy.G 16#5) v.mem))))
        rw [e0, e]
        exact (((Side.first hc.ctx).more (j := 8) (d := 248) hc.ctx (by decide) (by decide) _).more (j := 4) (d := 256) hc.ctx (by decide) (by decide) _).more (j := 4) (d := 260) hc.ctx (by decide) (by decide) _

/-- **The comparison at a slot of a cold path**: the host is at the block the guest goes to, or the C caller sees the guest's halt. -/
theorem key_slot_cold (X : Setting ir plan H base fb) {g : HostSide} {gs : List WindowGuardPlan} {st : PackedIrState} (K : KeyIn ir gs st.vm.pc) (hca : Cacheless ir st) {from' e : Nat} (B : Bounds ir from' e) (hst : Strides ir from' st.vm.pc)
    (hlt : st.vm.pc < e) {i : Nat} {s : ArmState} {isl : UInt32} {b : CodeBuf} (L : Live ir plan env base sp ra fb st 0 i s) (hcu : ¬ st.vm.cu ≤ 0) (hw : CodeBufFixupsWf b) (hz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitKeyToBuf b ir (coldEnv ir plan isl) st.vm.pc) (fin ir plan).1) :
    OGo H g s fun u => (∃ c st1, Took ir sys c st st1 ∧ st1.vm.mem = st.vm.mem ∧ Arrived ir plan env base sp ra fb st1 u) ∨ ∃ code vm, Fated ir sys code vm st ∧ Failed env sp ra code vm u := by
  obtain ⟨r2, r3, a0, a1, w3, t3, oa, da, w1, t1, ob, db, g0, g1, hop, h3, h1, -, -, -⟩ := K
  have W := X.cov.wf
  have hpc : st.vm.pc < ir.numSlots := Nat.lt_of_lt_of_le hlt B.le
  have wa := W.operands _ (X64ColdMacro.slot_ne_lt W.toPackedIrWf (k := st.vm.pc + 3) (by rw [h3]; simp))
  have wb := W.operands _ (X64ColdMacro.slot_ne_lt W.toPackedIrWf (k := st.vm.pc + 1) (by rw [h1]; simp))
  rw [h3] at wa; rw [h1] at wb
  simp only [IrOpView.operandOk, wregOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at wa wb
  have hwin := hca (X64ColdMacro.windowless W)
  -- the tail names the same keys
  have T0 := W.tails _ hpc
  rw [hop] at T0
  obtain ⟨a', b', oa', ob', T⟩ := X64ColdMacro.pkTailB_sound (X64ColdMacro.pkTailB_of_tail T0)
  obtain ⟨rfl, rfl⟩ : a' = g0.baseReg ∧ oa' = oa := by obtain ⟨_, _, _, h⟩ := T.first; rw [h3] at h; cases h; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ : b' = g1.baseReg ∧ ob' = ob := by obtain ⟨_, _, _, _, _, h, -⟩ := T.second; rw [h1] at h; cases h; exact ⟨rfl, rfl⟩
  unfold emitKeyToBuf at ext
  rw [hop, h3, h1] at ext
  dsimp only at ext
  rw [key_code] at ext
  have C := placed_plain (base := base) X.cov.reloc X.cov.fits.ids (plain_key ..) hw hz ext
  refine OGo.trans (key_cold X L C rfl (by omega) (by omega) hcu) fun u hu => ?_
  rcases hu with ⟨h16, ok, eq, heq, live⟩ | ⟨code, vm, stops, h15, hc, leave⟩
  · have took := key_took (sys := sys) W.noGaps hop h3 h1 hpc L.cold hwin h16 ok heq
    refine (Go.refl (.inl ⟨_, _, took, rfl, (key_lands W B X.cov.heads hst hlt hop _).1, ?_⟩)).lift
    have h := live (keyDest st.vm.pc a1 (if r2 != 0 then !eq else eq))
    generalize (if r2 != 0 then !eq else eq) = taken at h ⊢
    cases taken <;> exact h
  · obtain ⟨vm', hh, al⟩ := X64ColdMacro.guest_stops sys W.noGaps T hop hpc L.cold hcu (fun ws => hca.getWin (X64ColdMacro.windowless W) ws) h15 stops
    have hw' : (if code = .outOfCompute then (coldEnv ir plan isl).epOoc else (coldEnv ir plan isl).epAv) = (drvPar ir plan).exit code := by rcases hc with rfl | rfl <;> rfl
    rw [hw'] at leave
    obtain ⟨n', u', r4, ho⟩ := Leaving.halts X (hc.elim .inl fun h => .inr (.inr h)) L.caller (Live.ground X L) leave
    exact Go.lift ⟨n', u', r4, .inr ⟨_, vm', .now hh, Failed.alike ⟨by rcases hc with rfl | rfl <;> decide, ho⟩ al⟩⟩

end

#trjitt_verify_axioms key_cold
#trjitt_verify_axioms key_slot_cold

end Trjitt.Backend.Arm64Cold
