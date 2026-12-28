import Trjitt.Backend.Arm64ColdText

/-!
# The program's text on the ARM64 cold stepper

`text_step` is one guest step at a word in the middle of a block, whatever the instruction: the host is at the next word, at compiled code, or
back in the C caller with the guest's halt. With `call_out` and `resumed_stands` for the two directions of a call that is `cold_of`: the
stepper keeps every promise `Arm64ProgramSim.Cold` asks for.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64Call Trjitt.Backend.Arm64Rel
open Trjitt.Backend.Arm64MemCallProofs (AtWord Boundary)
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64Driver hiding set_size set_get set_get_ne
open Trjitt.Backend.Arm64FaultPath (Caller entry_halt common_halt)
open Trjitt.Backend.Arm64Walk
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdSim (TokAt WordAt ColdTok regOf regOf_num regOf_get)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 xCallDepth xFrameTop sbpfGpr)

set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option autoImplicit false

variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}
  {O : ExitCode → VmState → ArmState × X64HostOracle.HostSide → Prop}

/-! ## A call out of the text -/

/-- The address a table word names. -/
theorem entry_addr {e : BitVec 32} {j : Nat} (h : e.toNat = 4 * j) : base + e.setWidth 64 = wordAddr base j := by
  unfold wordAddr
  refine congrArg (base + ·) (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h]

/-- The frame of a call the stepper makes, piece by piece: its own pair, then the frame compiled code pushes. -/
theorem mid_framed {s u v t : ArmState} {x : BitVec 64} (room : 80 ≤ (r (.GPR 31#5) s).toNat) (hs : r (.GPR 31#5) u = r (.GPR 31#5) s - 16#64)
    (hu : u.mem = Memory.write_bytes 16 (r (.GPR 31#5) s - 16#64) (two (r (.GPR 30#5) s) x) s.mem)
    (hr : ∀ rn ∈ ([sbpfGpr 6, sbpfGpr 7, sbpfGpr 8, sbpfGpr 9, sbpfGpr 10, xFrameTop] : List (BitVec 5)), r (.GPR rn) u = r (.GPR rn) s) (P : Pushed u v) (ht : t.mem = v.mem) :
    Framed (r (.GPR 31#5) s - BitVec.ofNat 64 80) 80 64 s t ∧ read_mem_bytes 8 (r (.GPR 31#5) s - BitVec.ofNat 64 80 + 72#64) t = x := by
  have hlt := (r (.GPR 31#5) s).isLt
  have ep : r (.GPR 31#5) u - 64#64 = r (.GPR 31#5) s - BitVec.ofNat 64 80 := by rw [hs, BitVec.sub_sub]; rfl
  have n80 : (r (.GPR 31#5) s - BitVec.ofNat 64 80).toNat = (r (.GPR 31#5) s).toNat - 80 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have n16 : (r (.GPR 31#5) s - 16#64).toNat = (r (.GPR 31#5) s).toNat - 16 := by rw [BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega
  have nu : (r (.GPR 31#5) u).toNat = (r (.GPR 31#5) s).toNat - 16 := by rw [hs, n16]
  have rd : ∀ (n : Nat) (a : BitVec 64), read_mem_bytes n a t = read_mem_bytes n a v := read_mem_bytes_of_mem_eq ht
  have up : ∀ {d : Nat}, d = 0 ∨ d = 8 → read_mem_bytes 8 (r (.GPR 31#5) s - 16#64 + BitVec.ofNat 64 d) t = Memory.read_bytes 8 (r (.GPR 31#5) s - 16#64 + BitVec.ofNat 64 d) u.mem := fun {d} hd => by
    rw [rd, read_congr (s := u) (by decide) (fun k hk => P.mem _ (.inr ?_)), read_state]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, add_toNat (by omega), n16, nu]; omega
  have pair : Memory.read_bytes 16 (r (.GPR 31#5) s - 16#64) u.mem = two (r (.GPR 30#5) s) x := by rw [hu]; exact read_same (by omega) (by decide)
  obtain ⟨m, a6, a7, a8, a9, a10, at', -⟩ := P
  rw [ep] at a6 a7 a8 a9 a10 at'
  refine ⟨⟨fun a ha => ?_, (rd _ _).trans (a6.trans (hr _ (by simp))), (rd _ _).trans (a7.trans (hr _ (by simp))), (rd _ _).trans (a8.trans (hr _ (by simp))),
    (rd _ _).trans (a9.trans (hr _ (by simp))), (rd _ _).trans (a10.trans (hr _ (by simp))), (rd _ _).trans (at'.trans (hr _ (by simp))), ?_⟩, ?_⟩
  · rw [n80] at ha
    rw [congrFun ht a, m a (by omega), hu]
    rcases ha with ha | ha
    · exact Memory.write_bytes_eq_of_le (by omega) (by omega)
    · exact Memory.write_bytes_eq_of_ge (by omega) (by omega)
  · rw [show r (.GPR 31#5) s - BitVec.ofNat 64 80 + BitVec.ofNat 64 64 = r (.GPR 31#5) s - 16#64 + BitVec.ofNat 64 0 from by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega), add_toNat (by omega), n80, n16]; omega, up (.inl rfl), BitVec.add_zero, ← half_lo, pair, two_lo]
  · rw [show r (.GPR 31#5) s - BitVec.ofNat 64 80 + 72#64 = r (.GPR 31#5) s - 16#64 + BitVec.ofNat 64 8 from by
      apply BitVec.eq_of_toNat_eq; rw [show (72#64 : BitVec 64) = BitVec.ofNat 64 72 from rfl, add_toNat (by omega), add_toNat (by omega), n80, n16]; omega, up (.inr rfl)]
    rw [show (BitVec.ofNat 64 8 : BitVec 64) = 8#64 from rfl, ← half_hi, pair, two_hi]

/-- The callee's registers and meter. -/
theorem called_regs {st : PackedIrState} {s t : ArmState} {n tgt : Nat} {cold : Bool} (hrel : Boundary s st (n + 1)) (hsize : 11 ≤ st.vm.regs.size) (herr : r .ERR t = .None)
    (h10 : r (.GPR (sbpfGpr 10)) t = r (.GPR (sbpfGpr 10)) s + BitVec.ofNat 64 (callStackBumpBytes ir.version ir.cfg))
    (oth : ∀ rn, rn ∉ ([13#5, 14#5, 15#5, 16#5, 17#5, 19#5, 20#5, 30#5, 31#5, sbpfGpr 10] : List (BitVec 5)) → r (.GPR rn) t = r (.GPR rn) s) :
    Boundary t (called ir st tgt cold) n ∧ (called ir st tgt cold).vm.getReg 10 = st.vm.getReg 10 + callFrameBump ir.version ir.cfg := by
  have get10 : (called ir st tgt cold).vm.getReg 10 = st.vm.getReg 10 + callFrameBump ir.version ir.cfg := vmState_getReg_setReg_self _ 10 _ (by show 10 < st.vm.regs.size; omega)
  refine ⟨⟨herr, ?_, fun j => ?_⟩, get10⟩
  · rw [oth _ (by decide), hrel.2.1]
    exact Arm64OpSim.cu_refund_step st.vm.cu n
  · by_cases hj : j = 10
    · subst hj
      refine h10.trans ?_
      rw [show r (.GPR (sbpfGpr 10)) s = (st.vm.getReg 10).toBitVec from hrel.2.2 10, ← bump_bv, ← UInt64.toBitVec_add]
      exact congrArg _ get10.symm
    · have ne : ∀ k : Fin 11, k ≠ 10 → sbpfGpr k.val ∉ ([13#5, 14#5, 15#5, 16#5, 17#5, 19#5, 20#5, 30#5, 31#5, sbpfGpr 10] : List (BitVec 5)) ∧ (10 : UInt8) ≠ k.val.toUInt8 := by decide
      obtain ⟨a1, a7⟩ := ne j hj
      rw [oth _ a1, hrel.2.2 j]
      exact congrArg _ (vmState_getReg_setReg_ne _ 10 _ _ (Ne.symm a7)).symm

section
variable {HL : HostLayout} {sps lr dep : BitVec 64} {E : Memory} {rf rd : BitVec 64} {st : PackedIrState}

/-- **A call out of the text.** It returns into the stepper, with the slot behind the call on the stack. -/
theorem call_out (X : Setting ir plan H base fb) (hcr : CallxLive ir plan) (TT : TableText ir plan) (Rt : Root ir plan env base sp ra fb HL st.vm.frames sps lr dep E) (hz : 11 ≤ st.vm.regs.size)
    {tgt : Nat} (htgt : tgt < ir.numSlots) (hd : ¬ st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth) (back : st.vm.pc + 1 ≤ ir.numSlots ∧ (st.vm.pc + 1 < ir.numSlots → ir.isLeader (st.vm.pc + 1) = true))
    {s : ArmState} (h : CallAt ir.version env sps fb lr dep E base (image ir plan) HL st.vm.mem (regOf st.vm) (st.vm.cu - 1).toBitVec (fixedFrame4K plan.version plan.cfg) (st.vm.pc + 1) tgt
      (Tf ir plan (lid (coreN ir plan) 18)) s) (g : HostSide) :
    ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ Stands O ir plan H base sp ra fb (fun st s => InText ir plan env base sp ra fb st s) (called ir st tgt (!ir.isLeader tgt)) (t, g) := by
  obtain ⟨G, on, o, top, e16, e17⟩ := h
  have hic := calls_of X.cov hcr
  have g0 := Rt.ground X
  obtain ⟨arena, o', I0, F, -⟩ := Rt.back on o top
  rw [hic] at I0
  have I : MemInv ir.version arena env (fixedFrame4K plan.version plan.cfg) true fb (stk ir plan base (marked o' st.vm.frames.size true)) st s := MemInv.mark I0 true
  have hrel : Boundary s st (0 + 1) := o.boundary on rfl
  have deep := X.deep hic
  have hoff := ((stk ir plan base (marked o' st.vm.frames.size true)).off_bound (st.vm.frames.size + 1)).2
  have esp : r (.GPR 31#5) s = sps := (on.gpr _).trans o.sp
  have e30 : r (.GPR 30#5) s = lr := (on.gpr _).trans o.lr
  have hspn := I.sp_toNat
  have span : (stk ir plan base (marked o' st.vm.frames.size true)).span st.vm.frames.size = 80 := by
    unfold Stk.span; rw [show (stk ir plan base (marked o' st.vm.frames.size true)).out st.vm.frames.size = true from ite_eq_left rfl]; rfl
  have link : (stk ir plan base (marked o' st.vm.frames.size true)).linkAt st.vm.frames.size = 64 := by
    unfold Stk.linkAt; rw [show (stk ir plan base (marked o' st.vm.frames.size true)).out st.vm.frames.size = true from ite_eq_left rfl]; rfl
  have hon : (stk ir plan base (marked o' st.vm.frames.size true)).off (st.vm.frames.size + 1) = (stk ir plan base (marked o' st.vm.frames.size true)).off st.vm.frames.size + 80 := by rw [← span]; rfl
  have room : env.stack.base.toNat + 192 + (stk ir plan base (marked o' st.vm.frames.size true)).off (st.vm.frames.size + 1) ≤ fb.toNat := by omega
  have hsr := I.stackRoom
  have r80 : 80 ≤ (r (.GPR 31#5) s).toNat := by omega
  -- the code
  obtain ⟨kc, C⟩ := (Setting.mid X hcr).call
  have e19 := call_lab C
  unfold callL callA callB at C
  simp only [List.append_assoc] at C
  obtain ⟨c0, C⟩ := lat_append.mp C
  obtain ⟨c1, C⟩ := lat_append.mp C
  obtain ⟨c2, C⟩ := lat_append.mp C
  obtain ⟨-, C⟩ := lat_append.mp C
  obtain ⟨c3, -⟩ := lat_append.mp C
  have e18 : Tf ir plan (lid (coreN ir plan) 18) = kc := c0.1
  have hlen : len (callL (theMc ir plan)) = 3 + len (callPushL plan.version plan.cfg) + 3 := by
    unfold callL callA callB; simp only [len_append, ws_len, len, L.len, List.length_cons, List.length_nil]; omega
  -- the pair, and the callee's address
  have esp' : G 31#5 + signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3 = sps - 16#64 := by rw [o.sp, below16]
  have go1 : Go s (fun u => ∃ G2, On base (image ir plan) (kc + 3) ⟨G2, noF, u.mem⟩ u ∧ u.mem = Memory.write_bytes 16 (sps - 16#64) (two lr (BitVec.ofNat 64 (st.vm.pc + 1))) s.mem ∧
      G2 31#5 = sps - 16#64 ∧ Same [13#5, 14#5, 15#5, 16#5, 17#5, 30#5, 31#5] G G2 ∧ Looked base (fidWord ir plan 27) tgt (entOf ir plan tgt) G2) := by
    refine Go.trans ((on.cast (j := kc + len [L.lab 18]) (by rw [e18]; rfl)).run _ c1 ⟨by show Aligned (G 31#5) 4; rw [o.sp]; exact g0.align, trivial, trivial⟩) fun u hu => ?_
    have hm : u.mem = Memory.write_bytes 16 (sps - 16#64) (two lr (BitVec.ofNat 64 (st.vm.pc + 1))) s.mem := by
      refine hu.mem.trans ?_
      show Memory.write_bytes 16 (G 31#5 + signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3) (two (G 30#5) (G 16#5)) s.mem = _
      rw [esp', o.lr, e16]
    have Hd := o.held.park g0 hm
    refine Go.trans (look_run (Setting.look X hcr) Hd.image c2.1 (hu.weak (z' := ⟨hu.sy.G, noF, u.mem⟩) (fun _ => rfl) hu.mem.symm (fun _ _ h => (by cases h))) (pc := tgt) (show G 17#5 = _ from e17) htgt)
      fun u2 ⟨G2, h2, s2, l⟩ => .refl ⟨G2, (h2.weak (z' := ⟨G2, noF, u2.mem⟩) (fun _ => rfl) h2.mem.symm (fun _ _ h => h)).cast (by simp only [ws_len, len, L.len, List.length_cons, List.length_nil]), h2.mem.trans hm,
        (s2 _ (by decide)).trans esp', (show Same [13#5, 14#5, 15#5, 16#5, 17#5, 30#5, 31#5] G hu.sy.G by same).trans (s2.mono (by decide)), l⟩
  obtain ⟨k1, u, run1, G2, hu, hm, u31, s2, l⟩ := go1
  have old : ∀ rn, rn ∉ ([13#5, 14#5, 15#5, 16#5, 17#5, 30#5, 31#5] : List (BitVec 5)) → r (.GPR rn) u = r (.GPR rn) s := fun rn h => (hu.gpr rn).trans ((s2 rn h).trans (on.gpr rn).symm)
  have hu31 : r (.GPR 31#5) u = r (.GPR 31#5) s - 16#64 := by rw [hu.gpr, show Sy.G _ 31#5 = _ from u31, esp]
  have n16 : (r (.GPR 31#5) s - 16#64).toNat = (r (.GPR 31#5) s).toNat - 16 := by rw [BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega
  -- the frame
  obtain ⟨k2, v, run2, hv, En⟩ := Setting.push X hcr hu.err (by rw [e18]; exact hu.at') (align_of hu (by rw [show Sy.G _ 31#5 = _ from u31]; exact g0.align16)) (by rw [hu31, n16]; omega)
  have oldv : ∀ rn, rn ∉ ([13#5, 14#5, 15#5, 16#5, 17#5, 19#5, 20#5, 30#5, 31#5, sbpfGpr 10] : List (BitVec 5)) → r (.GPR rn) v = r (.GPR rn) s := fun rn h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at h
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := h
    rw [En.other rn n9 n6 n10 n7 n2]
    exact old rn (by simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or]; exact ⟨n1, n2, n3, n4, n5, n8, n9⟩)
  have v13 : r (.GPR 13#5) v = G2 13#5 := (En.other _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hu.gpr _)
  have v16 : r (.GPR 16#5) v = G2 16#5 := (En.other _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hu.gpr _)
  have v17 : r (.GPR 17#5) v = G2 17#5 := (En.other _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hu.gpr _)
  -- the branch
  generalize ht : w .PC (r (.GPR 13#5) v) (w (.GPR 30#5) (r .PC v + 4#64) v) = t
  have hblr : fetch_inst (r .PC v) v = some (encodeBlr 13#5) := by
    rw [hv.2]
    have := c3.1 v hv.1
    rw [e18]
    exact (show kc + len [L.lab 18] + len (ws [push' 30#5 16#5 (BitVec.ofInt 7 (-2)), movR 13#5 17#5]) + len [blTo (theMc ir plan).helperResolvePc] + len (callPushL (theMc ir plan).ver (theMc ir plan).cfg) =
      kc + 3 + len (callPushL plan.version plan.cfg) from rfl) ▸ this
  have step : (oracleMachine H).step (v, g) (t, g) := .inl ⟨.inr ⟨En.err, 13#5, .inl ⟨hblr, ht.symm⟩⟩, rfl⟩
  have rt : ∀ rn : BitVec 5, rn ≠ 30#5 → r (.GPR rn) t = r (.GPR rn) v := fun rn h => by rw [← ht, r_of_w_different (by simp), r_of_w_different (by simp [h])]
  have err : r .ERR t = .None := by rw [← ht, r_of_w_different (by decide), r_of_w_different (by decide)]; exact En.err
  have mt : t.mem = v.mem := by rw [← ht]; simp only [ArmState.mem_w_eq_mem]
  have prog : t.program = v.program := by rw [← ht]; simp only [w_program]
  have pc' : r .PC t = G2 13#5 := by rw [← ht, r_of_w_same, v13]
  have link' : r (.GPR 30#5) t = stepAt ir plan base := by
    rw [← ht, r_of_w_different (by decide), r_of_w_same, hv.2, wordAddr_succ]
    unfold stepAt
    congr 1
    show _ = Tf ir plan (lid (coreN ir plan) 19) - 2
    rw [show Tf ir plan (lid (coreN ir plan) 19) = _ from e19, hlen, e18]; omega
  -- the callee
  have hv' := vers X
  obtain ⟨Fr, slot⟩ := mid_framed (x := BitVec.ofNat 64 (st.vm.pc + 1)) r80 hu31 (by rw [hm, esp, e30]) (fun rn hrn => old rn (by
    have key : ∀ rn ∈ ([sbpfGpr 6, sbpfGpr 7, sbpfGpr 8, sbpfGpr 9, sbpfGpr 10, xFrameTop] : List (BitVec 5)), rn ∉ ([13#5, 14#5, 15#5, 16#5, 17#5, 30#5, 31#5] : List (BitVec 5)) := by decide
    exact key rn hrn)) En.pushed mt
  have hb := called_regs (ir := ir) (tgt := tgt) (cold := !ir.isLeader tgt) hrel hz err (by rw [rt _ (by decide), En.r10, old _ (by decide), hv'.1, hv'.2]) (fun rn h => (rt rn (fun e => h (by rw [e]; decide))).trans (oldv rn h))
  have I' : MemInv ir.version arena env (fixedFrame4K plan.version plan.cfg) true fb (stk ir plan base (marked o' st.vm.frames.size true)) (called ir st tgt (!ir.isLeader tgt)) t := by
    refine memInv_push I (cf := callerFrame st (st.vm.pc + 1)) (by rw [span, link]; exact Fr) (fun _ => by rw [span]; exact slot) hrel.2.2 ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl room ?_ ?_ ?_ ?_ ?_ ?_
    · exact (rt _ (by decide)).trans (oldv _ (by decide))
    · exact (rt _ (by decide)).trans (oldv _ (by decide))
    · rw [span, rt _ (by decide), En.sp, hu31, BitVec.sub_sub]; rfl
    · rw [rt _ (by decide), En.depth, old _ (by decide)]
    · rw [rt _ (by decide), En.top, old _ (by decide), I.inv.top, hb.2, hostFrameTop_add, bump_bv, hv'.1, hv'.2]
    · rw [link']; unfold Stk.addr; rw [show (stk ir plan base (marked o' st.vm.frames.size true)).out st.vm.frames.size = true from ite_eq_left rfl]; rfl
  have Fr' : FramesOk ir plan (marked o' st.vm.frames.size true) (called ir st tgt (!ir.isLeader tgt)).vm.frames := F.push hic (f := callerFrame st (st.vm.pc + 1)) (show BackTo ir plan true _ from ⟨hcr, back⟩)
  have cal : Caller env.ctx sp ra fb t.mem := by
    refine Caller.congr (Rt.callerAt X o.held) fun x h1 h2 => ?_
    rw [Fr.mem x (.inr (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega))]
  have size : 11 ≤ (called ir st tgt (!ir.isLeader tgt)).vm.regs.size := Nat.le_trans hz (Nat.le_of_eq (called_size _ _).symm)
  have run := ((stepN_oracle H g run1).trans (stepN_oracle H g run2)).trans (.succ step (.zero _))
  have loaded := loadedArm64_of_program_eq hv.1 prog
  cases hld : ir.isLeader tgt with
  | true =>
    rw [hld] at I' hb Fr' size
    obtain ⟨i, _, _, hw, hmsb⟩ := Setting.leader X hcr htgt hld
    have e13 := (l.resolve_right (fun h => by rw [hmsb] at h; cases h.1)).2.2
    refine ⟨_, t, run, .inr (.inl (atBlock_of X hcr (st := called ir st tgt (!true)) htgt hld hw ⟨loaded, ?_⟩ hb.1 (by rw [hic]; exact I') Fr' cal size rfl))⟩
    exact pc'.trans (e13.trans (entry_addr hw))
  | false =>
    rw [hld] at I' hb Fr' size
    have em := (Setting.word X hcr TT htgt hld).1
    obtain ⟨-, -, e13, e17', e16''⟩ := l.resolve_left (fun h => by rw [em] at h; cases h.1)
    have L : Landed ir plan env base sp ra fb (called ir st tgt (!false)) t := ⟨hb.1, loaded, ⟨fun h => absurd ((show (tableWord ir plan tgt).toBitVec.msb = true from em).symm.trans h) (by decide), fun _ => ⟨pc'.trans e13,
      (rt _ (by decide)).trans (v17.trans e17'), (rt _ (by decide)).trans (v16.trans e16'')⟩⟩, ⟨arena, _, by rw [hic]; exact I', Fr'⟩, cal, size, htgt, ⟨hld, rfl⟩⟩
    obtain ⟨k3, t', run3, tx⟩ := landed_text (H := H) X hcr TT L g
    exact ⟨_, t', run.trans run3, .inl tx⟩

/-! ## Back in the stepper -/

/-- **At the dispatch behind a call or a syscall**: slot `x13` starts a block or ends the program. -/
theorem disp_stands (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) (hcr : CallxLive ir plan) {s : ArmState} (hat : AtWord base (image ir plan) (Tf ir plan (lid (coreN ir plan) 19)) s)
    (hb : Boundary s st 0) {arena : NativeArena} {o : Nat → Bool} (I : MemInv ir.version arena env (fixedFrame4K plan.version plan.cfg) plan.hasInternalCalls fb (stk ir plan base o) st s)
    (F : FramesOk ir plan o st.vm.frames) (C : Caller env.ctx sp ra fb s.mem) (hz : 11 ≤ st.vm.regs.size) (hcold : st.vm.pc < ir.numSlots → st.coldMidBlock = false)
    (h13 : r (.GPR 13#5) s = BitVec.ofNat 64 st.vm.pc) (place : st.vm.pc ≤ ir.numSlots ∧ (st.vm.pc < ir.numSlots → ir.isLeader st.vm.pc = true)) (g : HostSide) :
    ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ Stands O ir plan H base sp ra fb (fun st s => InText ir plan env base sp ra fb st s) st (t, g) := by
  have hN := X.cov.wf.numSlots_lt
  have D := (Setting.mid X hcr).disp
  unfold dispL at D
  simp only [lat_append, len_append, ws_len, len, L.len, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.add_assoc, _root_.and_assoc] at D
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := D
  have on := On.start hb.1 hat
  have hsr := I.stackRoom
  have al : Aligned (r (.GPR 31#5) s) 4 := by simpa only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq] using I.spAligned
  have en : (UInt64.ofNat ir.numSlots).toBitVec.toNat = ir.numSlots := by show ir.numSlots % 2 ^ 64 = _; omega
  have e13 : (r (.GPR 13#5) s).toNat = st.vm.pc := by rw [h13, BitVec.toNat_ofNat]; omega
  have b : ∀ {x : Bool}, decide (st.vm.pc < ir.numSlots) = x → evalJcc64 .lt (.ofBitVec (r (.GPR 13#5) s)) (.ofBitVec (UInt64.ofNat ir.numSlots).toBitVec) = x := fun h => by rw [jcc_lt, e13, en]; exact h
  by_cases hlt : st.vm.pc < ir.numSlots
  · have hl := place.2 hlt
    obtain ⟨i, hi, hsti, hw, hmsb⟩ := Setting.leader X hcr hlt hl
    have go : OGo H g s (fun t => AtWord base (image ir plan) (blockWord ir plan i) t ∧ r .ERR t = .None ∧ (∀ rn, rn ∉ ([13#5, 14#5, 15#5, 16#5, 17#5] : List (BitVec 5)) → r (.GPR rn) t = r (.GPR rn) s) ∧
        ∀ a : BitVec 64, a.toNat < (r (.GPR 31#5) s).toNat - 64 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat → t.mem a = s.mem a) := by
      refine OGo.trans (on.mov (by decide) c1.1).lift fun u hu => OGo.trans (hu.run _ c2 ⟨trivial, trivial⟩).lift fun u1 hu1 => ?_
      refine OGo.trans (hu1.yes c3.1 (congrArg some (b (decide_eq_true hlt)))).lift fun u2 hu2 => ?_
      rw [c8.2.1] at hu2
      refine OGo.trans (hu2.run _ c9 ⟨al, trivial⟩).lift fun u3 hu3 => ?_
      have esp : r (.GPR 31#5) s + signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3 = r (.GPR 31#5) s - 16#64 := below16 _
      have n16 : (r (.GPR 31#5) s - 16#64).toNat = (r (.GPR 31#5) s).toNat - 16 := by rw [BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl]; have := (r (.GPR 31#5) s).isLt; omega
      have hm : u3.mem = Memory.write_bytes 16 (r (.GPR 31#5) s - 16#64) (two (r (.GPR 30#5) s) (r (.GPR 13#5) s)) s.mem := by
        refine hu3.mem.trans ?_
        show Memory.write_bytes 16 (r (.GPR 31#5) s + signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3) (two (r (.GPR 30#5) s) (r (.GPR 13#5) s)) s.mem = _
        rw [esp]
      have kept : ∀ a : BitVec 64, a.toNat < (r (.GPR 31#5) s).toNat - 16 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat → u3.mem a = s.mem a := fun a ha => by
        rw [hm]
        rcases ha with ha | ha
        · exact Memory.write_bytes_eq_of_le (by omega) (by omega)
        · exact Memory.write_bytes_eq_of_ge (by omega) (by have := (r (.GPR 31#5) s).isLt; omega)
      have hM : ImageIn env u3.mem := Arm64Call.ImageIn.scratch X.wf (MemInv.ready I) (lo := (r (.GPR 31#5) s).toNat - 64) (hi := (r (.GPR 31#5) s).toNat) (by omega) (by have := X.room; omega) (fun a ha => kept a (by omega))
      refine OGo.trans (look_run (Setting.look X hcr) hM c10.1 (hu3.weak (z' := ⟨hu3.sy.G, noF, u3.mem⟩) (fun _ => rfl) hu3.mem.symm (fun _ _ h => (by cases h))) (pc := st.vm.pc) (show r (.GPR 13#5) s = _ from h13) hlt).lift
        fun u4 ⟨G4, h4, s4, l⟩ => ?_
      have g31 : G4 31#5 = r (.GPR 31#5) s - 16#64 := (s4 _ (by decide)).trans esp
      refine OGo.trans (h4.run _ c11 ⟨by show Aligned (G4 31#5) 4; rw [g31]; exact (by
        rw [show (r (.GPR 31#5) s - 16#64 : BitVec 64) = r (.GPR 31#5) s + BitVec.ofInt 64 (16 * (-1)) from by rw [BitVec.sub_eq_add_neg]; rfl]
        exact aligned4_add_mul16 _ (-1) al), trivial⟩).lift fun u5 h5 => ?_
      have e13' := (l.resolve_right (fun h => by rw [hmsb] at h; cases h.1)).2.2
      refine (On.br (h5.cast (by simp only [List.length_cons, List.length_nil]; omega)) (d := 13#5) (by decide) c12.1 (j := blockWord ir plan i) ?_).mono fun u6 h6 => ⟨h6.at', h6.err, fun rn hrn => ?_, fun a ha => ?_⟩
      · show G4 13#5 = _
        exact e13'.trans (entry_addr hw)
      · rw [h6.gpr]
        show up (up G4 30#5 (extractLsb' 0 64 (Memory.read_bytes 16 (G4 31#5) u3.mem))) 31#5 (G4 31#5 + 16#64) rn = _
        by_cases h31 : rn = 31#5
        · subst h31; rw [up_self, g31, BitVec.sub_add_cancel]
        rw [up_ne _ _ h31]
        by_cases h30 : rn = 30#5
        · subst h30
          rw [up_self, g31, hm, read_same (by have := (r (.GPR 31#5) s).isLt; omega) (by decide), two_lo]
        rw [up_ne _ _ h30, s4 rn (by simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hrn ⊢; exact ⟨hrn.1, hrn.2.1, hrn.2.2.1, hrn.2.2.2.1, hrn.2.2.2.2, h30⟩)]
        show up (up (fun rn => r (.GPR rn) s) 14#5 _) 31#5 _ rn = _
        rw [up_ne _ _ h31, up_ne _ _ (fun e => hrn (by rw [e]; decide))]
      · have : u6.mem = u3.mem := h6.mem
        rw [this]; exact kept a (by omega)
    obtain ⟨k, t, run, hat', he, hr, hmem⟩ := go
    have key : ∀ k : Fin 11, sbpfGpr k.val ∉ ([13#5, 14#5, 15#5, 16#5, 17#5] : List (BitVec 5)) := by decide
    refine ⟨k, t, run, .inr (.inl ⟨i, hi, hsti.symm, ?_⟩)⟩
    exact ⟨⟨he, (hr _ (by decide)).trans hb.2.1, fun k => (hr _ (key k)).trans (hb.2.2 k)⟩, hat', ⟨arena, o, memInv_scratch I hmem (fun rn hrn => hr rn (by
        have key : ∀ rn ∈ ([0#5, 29#5, 30#5, 31#5, xCallDepth, xFrameTop] : List (BitVec 5)), rn ∉ ([13#5, 14#5, 15#5, 16#5, 17#5] : List (BitVec 5)) := by decide
        exact key rn hrn)), F⟩, Caller.congr C (fun x h1 _ => hmem x (.inr (by omega))), hz, hcold hlt⟩
  · have hpc : st.vm.pc = ir.numSlots := Nat.le_antisymm place.1 (Nat.le_of_not_lt hlt)
    have ctx : r (.GPR 0#5) s = env.ctx := I.inv.ctx.1.trans I.site.ctx
    have go : Go s (fun t => (¬ st.vm.cu ≤ 0 ∧ ∃ G, On base (image ir plan) (fidWord ir plan 6) ⟨G, noF, s.mem⟩ t ∧ Same [14#5] (here s).G G) ∨
        (st.vm.cu ≤ 0 ∧ Leaving env (r (.GPR 31#5) s) fb (r (.GPR 30#5) s) (r (.GPR xCallDepth) s) base (image ir plan) st.vm s.mem (fidWord ir plan 1) t)) := by
      refine Go.trans (on.mov (by decide) c1.1) fun u hu => Go.trans (hu.run _ c2 ⟨trivial, trivial⟩) fun u1 hu1 => ?_
      refine Go.trans (hu1.no c3.1 (congrArg some (b (decide_eq_false hlt)))) fun u2 hu2 => Go.trans (hu2.run _ c4 ⟨trivial, trivial⟩) fun u3 hu3 => ?_
      have b2 : evalJcc64 .sle (.ofBitVec (r (.GPR 12#5) s)) (.ofBitVec (zeroExtend 64 0#12)) = decide (st.vm.cu ≤ 0) := by
        rw [show r (.GPR 12#5) s = st.vm.cu.toBitVec from hb.2.1.trans (BitVec.sub_zero _)]; exact jcc_sle _
      by_cases hv : st.vm.cu ≤ 0
      · refine Go.trans (hu3.yes c5.1 (congrArg some (b2.trans (decide_eq_true hv)))) fun u4 hu4 => ?_
        rw [c6.2.1] at hu4
        refine Go.trans (hu4.run _ c7 ⟨trivial, trivial⟩) fun u5 hu5 => (hu5.b c8.1).mono fun u6 h6 => .inr ⟨hv, ?_⟩
        have hc := C.ctxHi
        have hm : u6.mem = Memory.write_bytes 8 (env.ctx + BitVec.ofNat 64 192) (BitVec.ofNat 64 st.vm.pc) s.mem := by
          refine h6.mem.trans ?_
          show Memory.write_bytes 8 (r (.GPR 0#5) s + zeroExtend 64 24#12 <<< 3) (r (.GPR 13#5) s) s.mem = _
          rw [ctx, h13]; rfl
        have Sd := Side.first (pc := st.vm.pc) (M := s.mem) hc
        rw [← hm] at Sd
        have key : ∀ k : Fin 11, sbpfGpr k.val ≠ 14#5 := by decide
        have old : ∀ rn, rn ≠ 14#5 → r (.GPR rn) u6 = r (.GPR rn) s := fun rn h => (h6.gpr rn).trans (up_ne _ _ h)
        refine ⟨h6.at', ⟨h6.err, (old _ (by decide)).trans hb.2.1, fun k => (old _ (key k)).trans (hb.2.2 k)⟩, (old _ (by decide)).trans ctx, (old _ (by decide)).trans I.inv.fp, old _ (by decide), Sd.halt, fun x h1 h2 h3 => Sd.out x ?_⟩
        have hs := X.wf.ctx_stack
        unfold HostSpan.disjoint HostEnv.ctxSpan at hs
        dsimp only at hs
        omega
      · refine Go.trans (hu3.no c5.1 (congrArg some (b2.trans (decide_eq_false hv)))) fun u4 hu4 => (hu4.b c6.1).mono fun u5 h5 => .inl ⟨hv, _, h5.forget, by same⟩
    obtain ⟨k, t, run, q⟩ := go
    rcases q with ⟨hv, G, h6, s6⟩ | ⟨hv, h1⟩
    · have key : ∀ k : Fin 11, sbpfGpr k.val ∉ ([14#5] : List (BitVec 5)) := by decide
      have old : ∀ rn, rn ∉ ([14#5] : List (BitVec 5)) → r (.GPR rn) t = r (.GPR rn) s := fun rn h => (h6.gpr rn).trans (s6 rn h)
      obtain ⟨code, vm, hs, k2, t2, hk, hh⟩ := overrun_at (sys := sys) (sp := sp) (ra := ra) X hpc ⟨h6.err, (old _ (by decide)).trans hb.2.1, fun k => (old _ (key k)).trans (hb.2.2 k)⟩ h6.at'
        ((old _ (by decide)).trans ctx) ((old _ (by decide)).trans I.inv.fp) (by rw [h6.mem]; exact C)
      have run2 := stepN_oracle H g hk
      exact ⟨k, t, stepN_oracle H g run, .inr (.inr ⟨code, vm, .now (.now hs), k2, (t2, g), steps_pos X C run2 (by show (r (.GPR 31#5) t).toNat ≤ _; rw [old _ (by decide)]; exact hsr.2) (.of_haltRel hh), run2, hO.failed (past_not_ok (Nat.le_of_eq hpc.symm) hs) (.of_haltRel hh)⟩)⟩
    · have g0 : Ground env (r (.GPR 31#5) s) fb := ⟨X.wf, al, by omega, hsr.2, X.room⟩
      obtain ⟨k2, t2, hk, ho⟩ := Setting.leave X X.cov.fits.epilogue.2.1 C g0 (k := 1) h1
      have run2 := stepN_oracle H g hk
      exact ⟨k, t, stepN_oracle H g run, .inr (.inr ⟨.outOfCompute, st.vm, .now (.now (stepPackedIr_cu_le_zero ir sys st hv)), k2, (t2, g), steps_pos X C run2 (by show (r (.GPR 31#5) t).toNat ≤ _; rw [h1.top]; exact hsr.2) ho, run2, hO.failed (by decide) ho⟩)⟩

/-- **A callee's return into the stepper.** -/
theorem resumed_stands (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) {s : ArmState} (h : Resumed ir plan env base sp ra fb st s) (g : HostSide) :
    ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ Stands O ir plan H base sp ra fb (fun st s => InText ir plan env base sp ra fb st s) st (t, g) := by
  have hcr := h.callx
  obtain ⟨kc, C⟩ := (Setting.mid X hcr).call
  have e19 := call_lab C
  rw [show callL (theMc ir plan) = (callA (theMc ir plan) ++ (callPushL (theMc ir plan).ver (theMc ir plan).cfg ++ [.w (encodeBlr 13#5)])) ++ (ws [popZ 30#5, pop' 30#5 13#5 2#7] ++ [.lab 19]) from by
    unfold callL callB; simp only [List.append_assoc]] at C e19
  obtain ⟨-, C⟩ := lat_append.mp C
  obtain ⟨c1, -⟩ := lat_append.mp C
  rw [len_append, show len (ws [popZ 30#5, pop' 30#5 13#5 2#7] ++ [L.lab 19]) = 2 from rfl] at e19
  have hat : AtWord base (image ir plan) (kc + len (callA (theMc ir plan) ++ (callPushL (theMc ir plan).ver (theMc ir plan).cfg ++ [.w (encodeBlr 13#5)]))) s := by
    refine ⟨h.code, h.at'.trans ?_⟩
    unfold stepAt
    congr 1
    show Tf ir plan (lid (coreN ir plan) 19) - 2 = _
    rw [show Tf ir plan (lid (coreN ir plan) 19) = _ from e19]; omega
  have al : Aligned (r (.GPR 31#5) s) 4 := by simpa only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq] using h.align
  have al' : Aligned (r (.GPR 31#5) s + 16#64) 4 := by
    rw [show (r (.GPR 31#5) s + 16#64 : BitVec 64) = r (.GPR 31#5) s + BitVec.ofInt 64 (16 * 1) from rfl]; exact aligned4_add_mul16 _ 1 al
  obtain ⟨k, u, run, hu⟩ := (On.start h.rel.1 hat).run _ c1 ⟨al, al', trivial⟩
  have hm : u.mem = s.mem := hu.mem
  have key : ∀ k : Fin 11, sbpfGpr k.val ∉ ([13#5, 30#5, 31#5] : List (BitVec 5)) := by decide
  have sm : Same [13#5, 30#5, 31#5] (here s).G hu.sy.G := by same
  have old : ∀ rn, rn ∉ ([13#5, 30#5, 31#5] : List (BitVec 5)) → r (.GPR rn) u = r (.GPR rn) s := fun rn h => (hu.gpr rn).trans (sm rn h)
  have e31 : r (.GPR 31#5) u = r (.GPR 31#5) s + 32#64 := by
    rw [hu.gpr]
    show r (.GPR 31#5) s + 16#64 + signExtend 64 2#7 <<< 3 = _
    rw [BitVec.add_assoc]; rfl
  have e30 : r (.GPR 30#5) u = read_mem_bytes 8 (r (.GPR 31#5) s + 16#64) s := by
    rw [hu.gpr, read_state]
    exact half_lo _ _
  have e13 : r (.GPR 13#5) u = BitVec.ofNat 64 st.vm.pc := by
    rw [hu.gpr]
    refine (half_hi (r (.GPR 31#5) s + 16#64) s.mem).trans ?_
    rw [← h.slot, read_state, BitVec.add_assoc]; rfl
  obtain ⟨arena, o, F, kept⟩ := h.kept
  have I := kept u hm e31 e30 (fun rn hrn => old rn (by
    have key : ∀ rn ∈ ([0#5, 29#5, xCallDepth, xFrameTop] : List (BitVec 5)), rn ∉ ([13#5, 30#5, 31#5] : List (BitVec 5)) := by decide
    exact key rn hrn))
  obtain ⟨k2, t, run2, S⟩ := disp_stands (H := H) X hO hcr (by rw [show Tf ir plan (lid (coreN ir plan) 19) = _ from e19]; exact hu.at')
    ⟨hu.err, (old _ (by decide)).trans h.rel.2.1, fun k => (old _ (key k)).trans (h.rel.2.2 k)⟩ I F (by rw [hm]; exact h.caller) h.size (fun _ => h.warm) e13 h.place g
  exact ⟨_, t, (stepN_oracle H g run).trans run2, S⟩

end

#trjitt_verify_axioms call_out
#trjitt_verify_axioms disp_stands
#trjitt_verify_axioms resumed_stands

end Trjitt.Backend.Arm64Cold
