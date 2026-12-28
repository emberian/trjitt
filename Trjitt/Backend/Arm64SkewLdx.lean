-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64LdxSlot
import Trjitt.Backend.SkewTable

/-! The relocated load slot, including a successful oracle path. x18 is
caller-saved and table bytes may have changed. Neither belongs in the
preservation claim for this path. -/
namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64CoreSpecs Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64OpSim Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64FrameHost
open Trjitt.Backend.Arm64HostOracle (GuestMapped EnvWf HostEnv HostCallContract oracleMachine stepN_oracle)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)

variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i : Nat} {s : ArmState}

def ReadTrap {P : HostLayout → GuestMem → Prop} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver env sys P) (L : HostLayout) (T : Nat) (base : BitVec 64) (ir : PackedIrProg)
    (st : PackedIrState) (s : ArmState) (g : HostSide) (w : MemWidth) (addr : UInt64) (F : Nat) : Prop :=
  stepPackedIr ir sys st = .halt .accessViolation
      (loadFaultVm ir.cfg { st.vm with cu := st.vm.cu - 1 } w addr) ∧
    ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ r .PC t = wordAddr base F ∧ StoreKept env T s t ∧
      r (.GPR xTmp3) t = addr.toBitVec ∧ ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧ HostMem ver env L' st.vm.mem T t P

structure AfterRead (ver : Version) (env : HostEnv) (P : HostLayout → GuestMem → Prop)
    (L : HostLayout) (m : GuestMem) (T : Nat) (dst : BitVec 5) (s t : ArmState) : Prop where
  mapped : ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧ L.Wider L' ∧ HostMem ver env L' m T t P
  kept : ∀ rn, rn ≠ dst → rn ≠ xTmp1 → rn ≠ xTmp2 → rn ≠ xTmp3 → rn ≠ 18#5 →
    r (.GPR rn) t = r (.GPR rn) s
  above : ∀ a : BitVec 64, (r (.GPR 31#5) s).toNat ≤ a.toNat → a.toNat < env.stack.base.toNat + env.stack.len →
    (a.toNat < T ∨ T + 160 ≤ a.toNat) → t.mem a = s.mem a

theorem ldx_slot_oracle {P : HostLayout → GuestMem → Prop}
    {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {emv : EmitEnv}
    {env : HostEnv} {L : HostLayout} {w : MemWidth} {dst src : Reg} {off : Int16} {n J F T : Nat}
    (H : HostCallContract ir.version env sys P) (g : HostSide)
    (hop : ir.getSlot st.vm.pc = .ldx w dst src off) (hd : dst.toNat < 10) (hs : src.toNat < 11)
    (hg : ir.cfg.enableStackFrameGaps = false)
    (hsize : 11 ≤ st.vm.regs.size) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (.ldx w dst src off)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s)
    -- the two relocated words: the call of the helper at word `J`, the branch to the stub at `F`
    (call : ∀ b3 : CodeBuf, b3.bytes.size = 4 * (i + measureSlowLoadWords src off - 4) →
      BranchSite b3 cb offs emv.helperLoadSlow (i + measureSlowLoadWords src off - 4) J 25)
    (trap : ∀ b5 : CodeBuf, b5.bytes.size = 4 * (i + measureSlowLoadWords src off - 2) →
      BranchSite b5 cb offs (emv.avLoadStubOf st.vm.pc) (i + measureSlowLoadWords src off - 2) F 18)
    (helper : HelperAt false base J s (lazyLoadHelperWords ir.version))
    (hm : HostMem ir.version env L st.vm.mem T s P) (hwf : EnvWf env)
    (hx : r (.GPR xCtx) s = env.ctx) (hT : (r (.GPR 29#5) s).toNat = T) (hsp : CheckSPAlignment s)
    (hlo : env.stack.base.toNat + 176 ≤ (r (.GPR 31#5) s).toNat)
    (hST : (r (.GPR 31#5) s).toNat ≤ T)
    (hhi : T + 160 ≤ env.stack.base.toNat + env.stack.len) :
    let addr := st.vm.getReg src + sextInt64 off.toInt
    (∃ x t k, stepPackedIr ir sys st = .cont (wrote st dst x (st.vm.pc + 1)) ∧
      StepN (oracleMachine H) k (s, g) (t, g) ∧
      Boundary t (wrote st dst x (st.vm.pc + 1)) n ∧
      AtWord base (applyArm64Fixups cb offs) (i + measureOpWords emv st.vm.pc (.ldx w dst src off)) t ∧
      AfterRead ir.version env P L st.vm.mem T (gprOf dst) s t) ∨
      ReadTrap H L T base ir st s g w addr F := by
  haveI := hm.mapped.policy_ok
  intro addr
  have hs31 : gprOf src ≠ 31#5 := sbpfGpr_ne_31 hs
  have hs13 : gprOf src ≠ xTmp1 := by
    have : ∀ j : Fin 11, sbpfGpr j.val ≠ xTmp1 := by decide
    exact this ⟨src.toNat, hs⟩
  have hd31 : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 (by omega)
  simp only [emitOpToBuf, measureOpWords] at ext ⊢
  unfold emitSlowLoadToBuf at ext
  dsimp only at ext
  -- the address, then the six words
  have m1 : measureSlowLoadWords src off = measureAddImm64DeltaWords xTmp1 (gprOf src) (Int32.ofInt off.toInt) + 6 := rfl
  generalize hA : measureAddImm64DeltaWords xTmp1 (gprOf src) (Int32.ofInt off.toInt) = A at m1
  have z1 : (emitAddImm64DeltaToBuf b xTmp1 (gprOf src) (Int32.ofInt off.toInt)).bytes.size = 4 * (i + A) := by
    rw [emitAddImm64DeltaToBuf_size, hA, hsz]; omega
  generalize hb1 : emitAddImm64DeltaToBuf b xTmp1 (gprOf src) (Int32.ofInt off.toInt) = b1 at ext z1
  have z2 : (b1.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2)).bytes.size = 4 * (i + A + 1) := by
    rw [emitArm64Word_size, z1]; omega
  generalize hb2 : b1.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2) = b2 at ext z2
  have z3 : (b2.emitArm64Word (encodeStp64Pre 30#5 xTmp1 31#5 (BitVec.ofInt 7 (-2)))).bytes.size = 4 * (i + A + 2) := by
    rw [emitArm64Word_size, z2]; omega
  generalize hb3 : b2.emitArm64Word (encodeStp64Pre 30#5 xTmp1 31#5 (BitVec.ofInt 7 (-2))) = b3 at ext z3
  have sc := call b3 (by rw [z3, m1]; omega)
  rw [m1, show i + (A + 6) - 4 = i + A + 2 by omega] at sc
  unfold emitBlToTarget at ext
  have z4 : (emitFixupWord b3 (encodeBl 0#26) emv.helperLoadSlow fixupBl26).bytes.size = 4 * (i + A + 3) := by
    rw [emitFixupWord_size, z3]; omega
  generalize hb4 : emitFixupWord b3 (encodeBl 0#26) emv.helperLoadSlow fixupBl26 = b4 at ext z4
  have z5 : (b4.emitArm64Word (encodeLdp64Post 30#5 xTmp3 31#5 2#7)).bytes.size = 4 * (i + A + 4) := by
    rw [emitArm64Word_size, z4]; omega
  generalize hb5 : b4.emitArm64Word (encodeLdp64Post 30#5 xTmp3 31#5 2#7) = b5 at ext z5
  have st5 := trap b5 (by rw [z5, m1]; omega)
  rw [m1, show i + (A + 6) - 2 = i + A + 4 by omega] at st5
  simp only [emitCbzToTarget, ↓reduceIte] at ext
  have z6 : (emitFixupWord b5 (encodeCbz64 xTmp1 0#19) (emv.avLoadStubOf st.vm.pc) fixupCbz64).bytes.size = 4 * (i + A + 5) := by
    rw [emitFixupWord_size, z5]; omega
  have x6 := (CodeBufExtends.emitArm64Word _ _).trans ext
  have x5 := (CodeBufExtends.emitFixupWord b5 (encodeCbz64 xTmp1 0#19) (emv.avLoadStubOf st.vm.pc) fixupCbz64 st5.fits).trans x6
  have x4 : CodeBufExtends b4 cb := (hb5 ▸ CodeBufExtends.emitArm64Word b4 _).trans x5
  have x3 : CodeBufExtends b3 cb := (hb4 ▸ CodeBufExtends.emitFixupWord b3 _ _ _ sc.fits).trans x4
  have x2 : CodeBufExtends b2 cb := (hb3 ▸ CodeBufExtends.emitArm64Word b2 _).trans x3
  have x1 : CodeBufExtends b1 cb := (hb2 ▸ CodeBufExtends.emitArm64Word b1 _).trans x2
  obtain ⟨s1, h1, v1⟩ := address_host hs31 hs13 ⟨hrel.1, hw, hsz, hat⟩ (hb1 ▸ x1)
  rw [hA, hb1] at h1
  have f1 := h1.frame
  have src1 : r (.GPR (gprOf src)) s = (st.vm.getReg src).toBitVec := boundaryReg hrel hs
  have v1' : r (.GPR xTmp1) s1 = addr.toBitVec := by rw [v1, src1, sext_off]; rfl
  have wf1 := h1.here.wf
  have wf2 : CodeBufFixupsWf b2 := hb2 ▸ wf1.emitArm64Word _
  have wf3 : CodeBufFixupsWf b3 := hb3 ▸ wf2.emitArm64Word _
  have wf4 : CodeBufFixupsWf b4 := hb4 ▸ wf3.emitFixupWord _ _ _ sc.fits
  have wf5 : CodeBufFixupsWf b5 := hb5 ▸ wf4.emitArm64Word _
  have wf6 := wf5.emitFixupWord (encodeCbz64 xTmp1 0#19) (emv.avLoadStubOf st.vm.pc) fixupCbz64 st5.fits
  have hl := h1.here.at'.1
  have mem1 : s1.mem = s.mem := f1.mem_eq_of_pure
  have hlp := helper.of_program f1.prog
  have hm1 : HostMem ir.version env L st.vm.mem T s1 P := hm.congr hwf mem1
  obtain ⟨k1, r1⟩ := h1.run
  have guestLoad : GuestMem.loadWithCfg ir.cfg st.vm.mem w addr = st.vm.mem.load w addr := by
    unfold GuestMem.loadWithCfg; simp only [hg, Bool.not_false, ↓reduceIte]
  cases hv : st.vm.mem.load w addr with
  | none =>
    obtain ⟨k, t, hk, pc, kp, a3, hhost⟩ := slowLoadLazy_miss H base (i + A) J F T w g
      h1.here.at'.2 f1.err (CheckSPAlignment_of_r_sp_eq f1.sp hsp)
      (fetch_emitted_word wf1 z1 (hb2 ▸ x2) hl) (fetch_emitted_word wf2 z2 (hb3 ▸ x3) hl)
      (fetch_fixup sc (hb4 ▸ x4) hl) (fetch_emitted_word wf4 z4 (hb5 ▸ x5) hl)
      (fetch_fixup st5 x6 hl) ⟨sc.lo, sc.hi⟩ ⟨st5.lo, st5.hi⟩ hlp hwf hm1
      ((f1.gpr _ (by decide)).trans hx)
      ((congrArg BitVec.toNat (f1.gpr _ (by decide))).trans hT)
      (by rw [f1.sp]; exact hlo) (by rw [f1.sp]; exact hST) hhi addr v1' hv
    have kp' : StoreKept env T s t :=
      ⟨kp.err, kp.program.trans f1.prog, fun rn n1 n2 n3 n4 =>
        (kp.gpr rn n1 n2 n3 n4).trans (f1.gpr rn (regBit_disj_of_ne (a := xTmp1) (b := rn) (Ne.symm n1))),
       fun a ha1 ha2 ha3 => (kp.above a (by rw [f1.sp]; exact ha1) ha2 ha3).trans (congrFun mem1 a)⟩
    refine .inr ⟨?_, _, t, (stepN_oracle H g r1).trans hk, pc, kp', a3, hhost⟩
    have hl' : GuestMem.loadWithCfg ir.cfg st.vm.mem w
        (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src + sextInt64 off.toInt) = none := guestLoad.trans hv
    rw [stepPackedIr_hot hcu hpc hcold hop]
    simp only [stepOpView, hl']
    rfl
  | some x =>
    obtain ⟨k, t, hk, pc, hval, err, prog, kept, above, L', flat, wide, host⟩ :=
      slowLoadLazy_served H base (i + A) J F T w (gprOf dst) hd31 g
      h1.here.at'.2 f1.err (CheckSPAlignment_of_r_sp_eq f1.sp hsp)
      (fetch_emitted_word wf1 z1 (hb2 ▸ x2) hl) (fetch_emitted_word wf2 z2 (hb3 ▸ x3) hl)
      (fetch_fixup sc (hb4 ▸ x4) hl) (fetch_emitted_word wf4 z4 (hb5 ▸ x5) hl)
      (fetch_fixup st5 x6 hl) (fetch_emitted_word wf6 z6 ext hl)
      ⟨sc.lo, sc.hi⟩ ⟨st5.lo, st5.hi⟩ hlp hwf hm1 ((f1.gpr _ (by decide)).trans hx)
      ((congrArg BitVec.toNat (f1.gpr _ (by decide))).trans hT)
      (by rw [f1.sp]; exact hlo) (by rw [f1.sp]; exact hST) hhi addr v1' hv
    have after : AfterRead ir.version env P L st.vm.mem T (gprOf dst) s t :=
      ⟨⟨L', flat, wide, host⟩, fun rn nd n1 n2 n3 n4 =>
        (kept rn nd n1 n2 n3 n4).trans (f1.gpr rn (regBit_disj_of_ne (a := xTmp1) (b := rn) (Ne.symm n1))),
        fun a h1 h2 h3 => (above a (by rw [f1.sp]; exact h1) h2 h3).trans (congrFun mem1 a)⟩
    have guest : stepPackedIr ir sys st = .cont (wrote st dst x (st.vm.pc + 1)) := by
      have hl' : GuestMem.loadWithCfg ir.cfg st.vm.mem w
          (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src + sextInt64 off.toInt) = some x := guestLoad.trans hv
      rw [stepPackedIr_hot hcu hpc hcold hop]
      simp only [stepOpView, hl', IrOpView.slotSpan, Bool.false_and]
      rfl
    refine .inl ⟨x, t, _, guest, (stepN_oracle H g r1).trans hk, ⟨err, ?_, ?_⟩,
      ⟨loadedArm64_of_program_eq hat.1 (prog.trans f1.prog), by rw [pc, m1]; congr 1⟩, after⟩
    · rw [after.kept _ (Ne.symm (sbpfGpr_ne_xCu (by omega))) (by decide) (by decide)
        (by decide) (by decide), hrel.2.1]
      exact cu_refund_step st.vm.cu n
    · intro j
      by_cases eq : j.val = dst.toNat
      · have rg : j.val.toUInt8 = dst := by
          apply UInt8.toBitVec_inj.mp
          apply BitVec.eq_of_toNat_eq
          show (UInt8.ofNat j.val).toNat = dst.toNat
          rw [UInt8.toNat_ofNat', eq]; exact Nat.mod_eq_of_lt (by omega)
        rw [show sbpfGpr j.val = gprOf dst by rw [eq]; rfl, hval, rg]
        change x.toBitVec = (VmState.getReg (VmState.setReg _ dst x) dst).toBitVec
        rw [vmState_getReg_setReg_self _ dst x (by change dst.toNat < st.vm.regs.size; omega)]
      · have ne : j.val.toUInt8 ≠ dst := by
          intro e
          apply eq
          simpa [Nat.toUInt8, Nat.mod_eq_of_lt (show j.val < 256 by omega)] using congrArg UInt8.toNat e
        have n18 : ∀ k : Fin 11, sbpfGpr k.val ≠ 18#5 := by decide
        rw [after.kept _ (sbpfGpr_ne_of_ne j.isLt (by omega) eq) (sbpfGpr_ne_xTmp1 j.isLt)
          (sbpfGpr_ne_xTmp2 j.isLt) (sbpfGpr_ne_xTmp3 j.isLt) (n18 j), hrel.2.2 j]
        change _ = (VmState.getReg (VmState.setReg _ dst x) j.val.toUInt8).toBitVec
        rw [vmState_getReg_setReg_ne _ dst j.val.toUInt8 x ne]
        rfl

#trjitt_verify_axioms ldx_slot_oracle
end Trjitt.Backend.Arm64SlowMem
