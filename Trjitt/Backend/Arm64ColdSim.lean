import Trjitt.Backend.Arm64ColdStep

/-!
# One word of the ARM64 cold stepper is one guest instruction

`insn_step`: from a decoded word the host reaches the step-to-next label in the invariant for the guest's next state, or a trap label
in the invariant for the guest's halt.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64FrameHost Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64Driver (ImageAt)
open Trjitt.Backend.Arm64MemCallProofs (AtWord)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdSim (ColdTok nopTok nop_view StreamAt runToks Straightened upd RefAt WordAt TokAt rhsOf regOf regOf_upd RegsIn aluEval AluFields tag64 tag32 endTag ldxTag stTag zero16 fields_alu64Imm fields_alu64Reg fields_alu32Imm
  fields_alu32Reg fields_lddw fields_endian fields_ldx fields_stx fields_stImm coldAddr)
open Trjitt.Backend.Arm64OpSimAlu (zext32_sext)
open Trjitt.Backend.Arm64ByteOrder (rev16_low rev32_eq rev64_eq)
open Trjitt.Backend.BitVecBridges

set_option maxHeartbeats 400000
set_option autoImplicit false

section
variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {H : HostCallContract ver env sys} {g : HostSide} {sp fb lr dep : BitVec 64} {HL : HostLayout} {m : GuestMem}
  {R : Nat → UInt64} {E : Memory} {s t : ArmState}
  {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat} {P : Par} {G G' : Regs} {pc : Nat} {md rf cu rd : BitVec 64} {k : Nat}

/-- **One word is one guest instruction.** -/
theorem insn_step (hs : ServesFaults H) (C : CoreAt base img T n P) (I : ImageAt env base img) (g0 : Ground env sp fb) (Hp : Helps ver base img (T P.tl) (T P.ts)) {prog : PackedIrProg}
    (hver : prog.version = ver) (hgap : prog.cfg.enableStackFrameGaps = false) {i : Insn} (hi : RegsIn i) {tok : Token} (he : encodeColdInsn ver i = some tok) {st : PackedIrState}
    (hsz : 11 ≤ st.vm.regs.size) (cold : Bool) {mc : BitVec 64} {q : Nat} (hT : TokAt img q tok)
    (A : AtOp ver env sp fb lr dep E base img HL st.vm.mem (regOf st.vm) st.vm.pc md rf mc rd q (unpackColdWord tok.1) (T (lid n 5) + 1) G t) :
    OGo H g t (fun u => SteppedAt ver env sp fb lr dep E base img T n HL md rf mc rd st (stepOpView prog sys (IrOpView.ofInsn i) st cold) u) := by
  subst hver
  obtain ⟨w, lit⟩ := tok
  have alu : ∀ {w32 imm : Bool} {op : AluOp} {d : UInt8} {y : UInt64}, AluFields prog.version w32 imm op d (unpackColdWord w) → d.toNat < 11 → rhsOf (regOf st.vm) (unpackColdWord w) = y →
      (imm = true → (unpackColdWord w).imm.toUInt64 = zext32 y) → ∀ (o : PackedStepOutcome),
      (∀ v, aluEval prog.version w32 op imm (regOf st.vm d.toNat) y = some v → ∃ st' : PackedIrState,
          o = .cont st' ∧ st'.vm.mem = st.vm.mem ∧ regOf st'.vm = upd (regOf st.vm) d.toNat v ∧ st'.vm.pc = st.vm.pc + 1 ∧ st'.vm.cu = st.vm.cu - 1) →
        (aluEval prog.version w32 op imm (regOf st.vm d.toNat) y = none → ∃ vm : VmState, o = .halt .divByZeroOrOverflow vm ∧
          vm.pc = st.vm.pc ∧ vm.cu = st.vm.cu - 1 ∧ vm.regs = st.vm.regs) →
      OGo H g t (fun u => SteppedAt prog.version env sp fb lr dep E base img T n HL md rf mc rd st o u) := by
    intro w32 imm op d y hf hd hy hz o hsome hnone
    refine (alu_word C g0 hf hd hy hz A).lift.mono fun s1 h1 => ?_
    cases hv : aluEval prog.version w32 op imm (regOf st.vm d.toNat) y with
    | some v =>
      rw [hv] at h1
      obtain ⟨st', rfl, e1, e2, e3, e4⟩ := hsome v hv
      exact ⟨e4, HL, rfl, by rw [e1, e2, e3]; exact h1⟩
    | none =>
      rw [hv] at h1
      obtain ⟨vm, rfl, e1, e2, e3⟩ := hnone hv
      obtain ⟨j, hj, hc⟩ := h1
      exact ⟨e3, e1, e2, HL, j, .inr ⟨rfl, hj⟩, hc⟩
  cases i with
  | alu64Imm op d im =>
    have hd : d.toNat < 11 := hi
    obtain ⟨hf, him⟩ := fields_alu64Imm (by omega) he
    refine alu hf hd (y := sext32To64 im) (by unfold rhsOf; rw [hf.form, ite_eq_left rfl, him]) (fun _ => by rw [him, zext32_sext]) _ (fun v hv => ?_) fun hv => ?_
    · refine ⟨_, by simp only [IrOpView.ofInsn, stepOpView]; rw [show evalAlu64 prog.version op true (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d) (sext32To64 im) = some v from hv], ?_⟩
      exact ⟨rfl, regOf_upd hd hsz v, rfl, rfl⟩
    · refine ⟨_, by simp only [IrOpView.ofInsn, stepOpView]; rw [show evalAlu64 prog.version op true (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d) (sext32To64 im) = none from hv], ?_⟩
      exact ⟨rfl, rfl, rfl⟩
  | alu32Imm op d im =>
    have hd : d.toNat < 11 := hi
    obtain ⟨hf, him⟩ := fields_alu32Imm (by omega) he
    refine alu hf hd (y := sext32To64 im) (by unfold rhsOf; rw [hf.form, ite_eq_left rfl, him]) (fun _ => by rw [him, zext32_sext]) _ (fun v hv => ?_) fun hv => ?_
    · refine ⟨_, by simp only [IrOpView.ofInsn, stepOpView]; rw [show evalAlu32 prog.version op true (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d) (sext32To64 im) = some v from hv], ?_⟩
      exact ⟨rfl, regOf_upd hd hsz v, rfl, rfl⟩
    · refine ⟨_, by simp only [IrOpView.ofInsn, stepOpView]; rw [show evalAlu32 prog.version op true (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d) (sext32To64 im) = none from hv], ?_⟩
      exact ⟨rfl, rfl, rfl⟩
  | alu64Reg op d x =>
    obtain ⟨hd, hr⟩ : d.toNat < 11 ∧ x.toNat < 11 := hi
    obtain ⟨hf, hsr⟩ := fields_alu64Reg (by omega) (by omega) he
    refine alu hf hd (y := regOf st.vm x.toNat) (by unfold rhsOf; rw [hf.form, ite_eq_right (by decide), hsr]) (fun h => by cases h) _ (fun v hv => ?_) fun hv => ?_
    · refine ⟨_, by simp only [IrOpView.ofInsn, stepOpView]; rw [show evalAlu64 prog.version op false (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d) (VmState.getReg { st.vm with cu := st.vm.cu - 1 } x) = some v from hv], ?_⟩
      exact ⟨rfl, regOf_upd hd hsz v, rfl, rfl⟩
    · refine ⟨_, by simp only [IrOpView.ofInsn, stepOpView]; rw [show evalAlu64 prog.version op false (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d) (VmState.getReg { st.vm with cu := st.vm.cu - 1 } x) = none from hv], ?_⟩
      exact ⟨rfl, rfl, rfl⟩
  | alu32Reg op d x =>
    obtain ⟨hd, hr⟩ : d.toNat < 11 ∧ x.toNat < 11 := hi
    obtain ⟨hf, hsr⟩ := fields_alu32Reg (by omega) (by omega) he
    refine alu hf hd (y := regOf st.vm x.toNat) (by unfold rhsOf; rw [hf.form, ite_eq_right (by decide), hsr]) (fun h => by cases h) _ (fun v hv => ?_) fun hv => ?_
    · refine ⟨_, by simp only [IrOpView.ofInsn, stepOpView]; rw [show evalAlu32 prog.version op false (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d) (VmState.getReg { st.vm with cu := st.vm.cu - 1 } x) = some v from hv], ?_⟩
      exact ⟨rfl, regOf_upd hd hsz v, rfl, rfl⟩
    · refine ⟨_, by simp only [IrOpView.ofInsn, stepOpView]; rw [show evalAlu32 prog.version op false (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d) (VmState.getReg { st.vm with cu := st.vm.cu - 1 } x) = none from hv], ?_⟩
      exact ⟨rfl, rfl, rfl⟩
  | lddw d v =>
    have hd : d.toNat < 11 := hi
    obtain ⟨hf, hl⟩ := fields_lddw (by omega) he
    subst hl
    refine (lddw_word C I g0 (v := v) hf hd (hT.lit v rfl) A).lift.mono fun s1 h1 => ⟨rfl, HL, rfl, ?_⟩
    have e : regOf (st.vm.setReg d v) = upd (regOf st.vm) d.toNat v := regOf_upd hd hsz v
    exact e ▸ h1
  | endian kd d =>
    have hd : d.toNat < 11 := hi
    refine (endian_word C g0 (fields_endian (by omega) he) hd A).lift.mono fun s1 h1 => ⟨rfl, HL, rfl, ?_⟩
    have e : regOf (st.vm.setReg d (evalEndian kd (regOf st.vm d.toNat))) = upd (regOf st.vm) d.toNat _ := regOf_upd hd hsz _
    exact e ▸ h1
  | ldx wd d x o =>
    obtain ⟨hd, hr⟩ : d.toNat < 11 ∧ x.toNat < 11 := hi
    have hld : st.vm.mem.loadWithCfg prog.cfg wd (coldAddr (regOf st.vm) x.toNat o) = st.vm.mem.load wd (coldAddr (regOf st.vm) x.toNat o) := by
      unfold GuestMem.loadWithCfg; simp [hgap]
    refine (ldx_word C g0 Hp (fields_ldx (by omega) (by omega) he) hd hr A).mono fun s1 ⟨HL', e, h1⟩ => ?_
    simp only [IrOpView.ofInsn, stepOpView]
    cases hv : st.vm.mem.load wd (coldAddr (regOf st.vm) x.toNat o) with
    | some v =>
      rw [hv] at h1 hld
      rw [show st.vm.mem.loadWithCfg prog.cfg wd (VmState.getReg { st.vm with cu := st.vm.cu - 1 } x + sextInt64 o.toInt) = some v from hld]
      have er : regOf (st.vm.setReg d v) = upd (regOf st.vm) d.toNat v := regOf_upd hd hsz v
      exact ⟨rfl, HL', e, er ▸ h1⟩
    | none =>
      rw [hv] at h1 hld
      rw [show st.vm.mem.loadWithCfg prog.cfg wd (VmState.getReg { st.vm with cu := st.vm.cu - 1 } x + sextInt64 o.toInt) = none from hld]
      exact ⟨rfl, rfl, rfl, HL', 14, .inl ⟨rfl, rfl⟩, h1⟩
  | stx wd d x o =>
    obtain ⟨hd, hr⟩ : d.toNat < 11 ∧ x.toNat < 11 := hi
    have hf := fields_stx (by omega) (by omega) he
    have ht : (stTag wd ||| coldFlagReg) &&& coldOpcMask = stTag wd ∧ (((stTag wd ||| coldFlagReg) &&& coldFlagReg) == 0) = false := by cases wd <;> decide
    refine (st_word hs C g0 Hp (w := wd) (b := d) (o := o) (x := regOf st.vm x.toNat) (by rw [hf]; exact ht.1) (by rw [hf]) (by rw [hf])
      (by rw [hf]; unfold rhsOf; dsimp only; rw [ht.2, ite_eq_right (by decide)]) hgap A).mono fun s1 ⟨HL', e, h1⟩ => ?_
    simp only [IrOpView.ofInsn, stepOpView]
    cases hv : st.vm.mem.storeWithCfg prog.cfg wd (coldAddr (regOf st.vm) d.toNat o) (regOf st.vm x.toNat) with
    | some m' =>
      rw [hv] at h1
      rw [show st.vm.mem.storeWithCfg prog.cfg wd (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d + sextInt64 o.toInt) (VmState.getReg { st.vm with cu := st.vm.cu - 1 } x) = some m' from hv]
      exact ⟨rfl, HL', e, h1⟩
    | none =>
      rw [hv] at h1
      rw [show st.vm.mem.storeWithCfg prog.cfg wd (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d + sextInt64 o.toInt) (VmState.getReg { st.vm with cu := st.vm.cu - 1 } x) = none from hv]
      exact ⟨rfl, rfl, rfl, HL', 14, .inl ⟨rfl, rfl⟩, h1⟩
  | stImm wd d o im =>
    have hd : d.toNat < 11 := hi
    have hf := fields_stImm (by omega) he
    have ht : stTag wd &&& coldOpcMask = stTag wd ∧ ((stTag wd &&& coldFlagReg) == 0) = true := by cases wd <;> decide
    refine (st_word hs C g0 Hp (w := wd) (b := d) (o := o) (x := sext32To64 im) (by rw [hf]; exact ht.1) (by rw [hf]) (by rw [hf])
      (by rw [hf]; unfold rhsOf; dsimp only; rw [ht.2, ite_eq_left rfl]) hgap A).mono fun s1 ⟨HL', e, h1⟩ => ?_
    simp only [IrOpView.ofInsn, stepOpView]
    cases hv : st.vm.mem.storeWithCfg prog.cfg wd (coldAddr (regOf st.vm) d.toNat o) (sext32To64 im) with
    | some m' =>
      rw [hv] at h1
      rw [show st.vm.mem.storeWithCfg prog.cfg wd (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d + sextInt64 o.toInt) (sext32To64 im) = some m' from hv]
      exact ⟨rfl, HL', e, h1⟩
    | none =>
      rw [hv] at h1
      rw [show st.vm.mem.storeWithCfg prog.cfg wd (VmState.getReg { st.vm with cu := st.vm.cu - 1 } d + sextInt64 o.toInt) (sext32To64 im) = none from hv]
      exact ⟨rfl, rfl, rfl, HL', 14, .inl ⟨rfl, rfl⟩, h1⟩
  | _ => exact absurd he (by simp [encodeColdInsn])

end

#trjitt_verify_axioms insn_step

end Trjitt.Backend.Arm64Cold
