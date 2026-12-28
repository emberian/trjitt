-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.SkewNative

/-! Funded runs of relocated ARM64 loads. Each call starts with the layout
left by its predecessor. Even on success this need not be the input layout.
The failure case identifies the guest instruction, address and relocated
fault stub reached after the successful prefix. -/
namespace Trjitt.Backend.Arm64SlowMem.LoadRun

open Sbpf Ir Tactics.FrameSpec Tactics.LnsymSim
open Emit.Arm64BranchFrames Arm64IsaLemmas Arm64Emit TargetCfgSim
open Arm64MemCallProofs Arm64SliceSim Arm64HostOracle Arm64Relocation
open X64HostOracle (HostLayout HostSide ReadableTable)

/-- Code facts only. No execution is part of a Laid certificate. -/
def loads : Frag := fun _ _ _ op =>
  ∃ w dst src off, op = .ldx w dst src off ∧ dst.toNat < 10 ∧ src.toNat < 11

structure Frame (ver : Version) (env : HostEnv) (P : HostLayout → GuestMem → Prop)
    (L : HostLayout) (T : Nat) (m : GuestMem) (s : ArmState) : Prop where
  host : HostMem ver env L m T s P
  ctx : r (.GPR xCtx) s = env.ctx
  fp : (r (.GPR 29#5) s).toNat = T
  aligned : CheckSPAlignment s
  room : env.stack.base.toNat + 176 ≤ (r (.GPR 31#5) s).toNat
  below : (r (.GPR 31#5) s).toNat ≤ T
  high : T + 160 ≤ env.stack.base.toNat + env.stack.len

variable {ver : Version} {env : HostEnv} {P : HostLayout → GuestMem → Prop}
  {L : HostLayout} {T : Nat} {m : GuestMem} {s t : ArmState}

theorem Frame.next {dst : Reg} (hd : dst.toNat < 10)
    (h : Frame ver env P L T m s) (a : AfterRead ver env P L m T (gprOf dst) s t) :
    ∃ K : HostLayout, K.flatPtr = L.flatPtr ∧ Frame ver env P K T m t := by
  have ne : ∀ d : Fin 10, xCtx ≠ sbpfGpr d.val ∧ 29#5 ≠ sbpfGpr d.val ∧
      31#5 ≠ sbpfGpr d.val := by decide
  obtain ⟨cx, fp, sp⟩ := ne ⟨dst.toNat, hd⟩
  have same := a.kept 31#5 sp (by decide) (by decide) (by decide) (by decide)
  obtain ⟨K, ptr, _, host⟩ := a.mapped
  exact ⟨K, ptr, host, (a.kept _ cx (by decide) (by decide) (by decide) (by decide)).trans h.ctx,
    (congrArg BitVec.toNat (a.kept _ fp (by decide) (by decide) (by decide) (by decide))).trans h.fp,
    CheckSPAlignment_of_r_sp_eq same h.aligned, by rw [same]; exact h.room,
    by rw [same]; exact h.below, h.high⟩

variable {ir : PackedIrProg} {sys : SyscallHandler} {emv : EmitEnv} {cb : CodeBuf}
  {offs : Array UInt32} {base : BitVec 64} {pc i pcEnd iEnd len : Nat}

/-- Simulate a load slice, accepting exactly the table predicate of the
oracle. A funded access violation is the only way to leave the slice early. -/
theorem execute [ReadableTable P] (H : HostCallContract ir.version env sys P) (g : HostSide)
    (R : relocOk cb offs = true) (wf : EnvWf env) (gap : ir.cfg.enableStackFrameGaps = false)
    (helper : ∀ s, CodeBuf.LoadedArm64 s base (applyArm64Fixups cb offs) →
      HelperAt false base (wordOf offs emv.helperLoadSlow) s (lazyLoadHelperWords ir.version))
    (lay : Laid loads ir emv cb pc i pcEnd iEnd len) :
    ∀ (n : Nat) (st : PackedIrState) (s : ArmState) (L : HostLayout),
      st.vm.pc = pc → 11 ≤ st.vm.regs.size → st.coldMidBlock = false →
      ((n + len : Nat) : Int) ≤ st.vm.cu.toInt →
      Boundary s st (n + len) → AtWord base (applyArm64Fixups cb offs) i s →
      Frame ir.version env P L T st.vm.mem s →
      (∃ (u : PackedIrState) (t : ArmState) (k : Nat) (K : HostLayout), ContPath ir sys (fun _ => True) len st u ∧
        u.vm.pc = pcEnd ∧ u.vm.mem = st.vm.mem ∧ u.vm.cu.toInt = st.vm.cu.toInt - len ∧
        StepN (oracleMachine H) k (s,g) (t,g) ∧ Boundary t u n ∧
        AtWord base (applyArm64Fixups cb offs) iEnd t ∧
        K.flatPtr = L.flatPtr ∧ Frame ir.version env P K T u.vm.mem t) ∨
      ∃ (d : Nat) (u : PackedIrState) (t : ArmState) (k : Nat) (K : HostLayout)
        (w : MemWidth) (dst src : Reg) (off : Int16), d < len ∧ ContPath ir sys (fun _ => True) d st u ∧
        ir.getSlot u.vm.pc = .ldx w dst src off ∧
        stepPackedIr ir sys u = .halt .accessViolation
          (loadFaultVm ir.cfg { u.vm with cu := u.vm.cu - 1 } w (u.vm.getReg src + sextInt64 off.toInt)) ∧
        StepN (oracleMachine H) k (s,g) (t,g) ∧
        r .PC t = wordAddr base (wordOf offs (emv.avLoadStubOf u.vm.pc)) ∧
        r (.GPR xTmp3) t = (u.vm.getReg src + sextInt64 off.toInt).toBitVec ∧
        K.flatPtr = L.flatPtr ∧ HostMem ir.version env K u.vm.mem T t P := by
  induction lay with
  | nil pc i =>
    intro n st s L hp _ _ _ rel atS frame
    exact .inl ⟨st, s, 0, L, .refl _, hp, rfl, by simp, .zero _, rel, atS, rfl, frame⟩
  | @cons b pc i pcEnd iEnd len frag lt bw sz ext _ ih =>
    intro n st s L hp size cold fund rel atS frame
    subst pc
    obtain ⟨w, dst, src, off, hop, hd, hs⟩ := frag
    rw [hop] at ext ih
    have pos := cu_pos_of_funded (m := n + len) fund
    rcases ldx_slot_linked_oracle (emv := emv) (n := n + len) R H g hop hd hs gap size pos lt cold
        rel bw sz ext atS (helper s atS.1) frame.host wf frame.ctx frame.fp frame.aligned frame.room frame.below frame.high
      with ⟨x, t, k, step, run, rel', atT, after⟩ | ⟨step, k, t, run, target, _, addr, K, ptr, hm⟩
    · let u := wrote st dst x (st.vm.pc + 1)
      have cu : u.vm.cu.toInt = st.vm.cu.toInt - 1 := cu_pred_toInt (cu := st.vm.cu) (by omega)
      have large : 11 ≤ u.vm.regs.size := by
        simpa [u, wrote, PackedIrState.setReg, VmState.setReg] using size
      obtain ⟨K, ptr, next⟩ := frame.next hd after
      have hp' : u.vm.pc = st.vm.pc + (IrOpView.ldx w dst src off).slotSpan := rfl
      rcases ih n u t K hp' large rfl (by omega) rel' atT next with
        ⟨v, z, j, M, path, endPc, mem, units, more, last, atZ, ptr', final⟩ |
        ⟨d, v, z, j, M, w', dst', src', off', bound, path, op, fault, more, target, addr, ptr', final⟩
      · exact .inl ⟨v, z, k+j, M, .step trivial step path, endPc, mem, by omega,
          run.trans more, last, atZ, ptr'.trans ptr, final⟩
      · exact .inr ⟨d+1, v, z, k+j, M, w', dst', src', off', by omega, .step trivial step path,
          op, fault, run.trans more, target, addr, ptr'.trans ptr, final⟩
    · exact .inr ⟨0, st, t, k, K, w, dst, src, off, Nat.zero_lt_succ _, .refl _, hop, step,
        run, target, addr, ptr, hm⟩

#trjitt_verify_axioms Frame.next
#trjitt_verify_axioms execute
end Trjitt.Backend.Arm64SlowMem.LoadRun
