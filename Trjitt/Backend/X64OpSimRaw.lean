import Trjitt.Backend.X64OpSimSlow

/-!
# `ldx`, `stx` and `stImm` at the bytes `emitX64Op` writes

`X64OpSimSlow` simulates one slow access inside the final image. This file adds what `emitX64Op`
puts around it, the refund of the block debit before a store, the re-debit after it and the reload
of a spilled window register, and locates everything through relaxation. The three theorems at the
end cover every raw memory slot the emitter writes, whichever way the guest access goes.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64OpSimRaw
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64OpSimTrap (FaultStubEntry FixedSpan)
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64StoreFault Trjitt.Backend.X64SlowSite
open Trjitt.Backend.X64OpSimMem Trjitt.Backend.X64SlowExec Trjitt.Backend.X64OpSimSlow
open Trjitt.Backend.X64Lazy (memLoadWidth memStoreWidth)
open Trjitt.Backend.Arm64SliceSim (wrote)

section Around

variable {a : X64Arch} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout}
  {L : X64Site} {top : Nat} {st : PackedIrState} {img : ByteArray}

/-- One instruction that writes only the register `r`, neither `rsp`, `rbp` nor a guest register,
    keeps the block invariant and the guest registers. -/
theorem reg_step {policy : HostLayout → GuestMem → Prop} {ms : X64Arch.MachineState} {off off' : Nat} {r : X64Reg} {v : BitVec 64}
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1 policy) (hsim : X64SimRel st.vm ms.1)
    (hat : X64At a.profile.feat env.code.base img off ms.1)
    (h1 : r ≠ rsp) (h2 : r ≠ rbp) (h3 : ∀ i : Fin 10, r ≠ hostReg i)
    (hrun : ∀ s' : State, Is ms.1.cpu.pkru ms.1.cpu.rflags.df s' ⟨Addr.add env.code.base off,
      ms.1.cpu.gpr, ms.1.proc.mm.mem, ms.1.cpu.vec, ms.1.cpu.rflags.cf, ms.1.cpu.rflags.zf⟩ →
      BytesAt a.profile.feat s' (Addr.add env.code.base off) [] →
      s' = ms.1 → ExecSteps a.profile 1 s' (fun t => ∃ cf zf, Is ms.1.cpu.pkru ms.1.cpu.rflags.df t
        ⟨Addr.add env.code.base off', ms.1.cpu.gpr.set r v, ms.1.proc.mm.mem, ms.1.cpu.vec, cf,
          zf⟩)) :
    ∃ mt : X64Arch.MachineState, StepN a.machine 1 ms mt ∧
      MemInv ver cfg a.profile.feat env HL L top st mt.1 policy ∧ X64SimRel st.vm mt.1 ∧
      X64At a.profile.feat env.code.base img off' mt.1 ∧ mt.1.cpu.gpr = ms.1.cpu.gpr.set r v ∧
      mt.1.cpu.vec = ms.1.cpu.vec := by
  have hp := hI.inv.proc
  have h0 := Is.of_state hsim.1 hp.ac hp.shstk
  rw [hat.1] at h0
  obtain ⟨mt, hs, cf, zf, ht⟩ := a.of_execSteps
    (hrun ms.1 h0 (fun i hi => absurd hi (Nat.not_lt_zero i)) rfl) ms.2
  refine ⟨mt, hs, hI.sameMem ht.mem ht.pkru (by rw [ht.gpr]; exact gprs_get_set_ne _ h1 _)
    (by rw [ht.gpr]; exact gprs_get_set_ne _ h2 _) ht.ac (ht.df.trans hI.df) ht.shstk rfl rfl rfl,
    ⟨ht.tf, hsim.2.1, fun i => ?_⟩, ⟨ht.rip, loadedX64_of_same_mem_pkru hat.2 ht.mem ht.pkru⟩,
    ht.gpr, ht.vec⟩
  rw [ht.gpr, gprs_get_set_ne _ (h3 i)]
  exact hsim.2.2 i

theorem int32_int {k : Int} (h : k.natAbs < 2 ^ 31) :
    (Int32.ofInt k).toBitVec.signExtend 64 = BitVec.ofInt 64 k := by
  have h32 : (Int32.ofInt k).toBitVec.toInt = k := by
    change (BitVec.ofInt 32 k).toInt = k
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [← BitVec.ofInt_toInt (x := (Int32.ofInt k).toBitVec.signExtend 64),
      BitVec.toInt_signExtend_of_le (by decide), h32]

theorem int32_nat {k : Nat} (h : k < 2 ^ 31) :
    (Int32.ofInt k).toBitVec.signExtend 64 = BitVec.ofNat 64 k :=
  int32_ofNat_lt31_sext64 k h

/-- `add r15, k` or `sub r15, k` when `k ≠ 0`, nothing otherwise. -/
def emitMeter (b : CodeBuf) (op : X64AluOp) (k : Int) : CodeBuf :=
  if k == 0 then b else emitAlu64ri32 b op x64Cu (Int32.ofInt k)

theorem meter_ext (b : CodeBuf) (op : X64AluOp) (k : Int) :
    X64Ext b (emitMeter b op k) ∧ (emitMeter b op k).fixups = b.fixups := by
  unfold emitMeter
  split
  · exact ⟨X64Ext.refl _, rfl⟩
  · exact ⟨X64Ext.of_pure (by rw [emitAlu64ri32_bytes]; exact CodeBuf.isPrefix_pushBytes _ _) rfl, rfl⟩

/-- The meter moves by `k` and nothing else changes. -/
theorem meter_run {b cb : CodeBuf} {offs : Array UInt32} {tid : UInt32} {op : X64AluOp} {k : Int}
    {ms : X64Arch.MachineState} (hop : op = .add ∨ op = .sub) (hk : k.natAbs < 2 ^ 31)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hsim : X64SimRel st.vm ms.1)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (ext : X64Ext (emitMeter b op k) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ (n : Nat) (mt : X64Arch.MachineState), StepN a.machine n ms mt ∧
      MemInv ver cfg a.profile.feat env HL L top st mt.1 ∧ X64SimRel st.vm mt.1 ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
        (x64RemapOff cb offs (emitMeter b op k).bytes.size) mt.1 ∧
      mt.1.cpu.gpr.get x64Cu = (if op = .add then ms.1.cpu.gpr.get x64Cu + BitVec.ofInt 64 k
        else ms.1.cpu.gpr.get x64Cu - BitVec.ofInt 64 k) ∧
      Keep [x64Cu] ms.1.cpu.gpr mt.1.cpu.gpr ∧ mt.1.cpu.vec = ms.1.cpu.vec := by
  by_cases h0 : (k == 0) = true
  · have hk0 : k = 0 := beq_iff_eq.mp h0
    have e : emitMeter b op k = b := by unfold emitMeter; rw [ite_eq_left h0]
    subst hk0
    refine ⟨0, ms, .zero _, hI, hsim, by rw [e]; exact hat, ?_, Keep.refl _ _, rfl⟩
    split <;> simp
  · have e : emitMeter b op k = emitAlu64ri32 b op x64Cu (Int32.ofInt k) := by
      unfold emitMeter; rw [ite_eq_right h0]
    rw [e] at ext ⊢
    obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw (b := b)
      (b' := emitAlu64ri32 b op x64Cu (Int32.ofInt k)) rfl
      (by rw [emitAlu64ri32_bytes, CodeBuf.pushBytes_size]; omega) ext wf
    obtain ⟨hc, hsz⟩ := hem.to_bytesAt hat.2 (emitAlu64ri32_bytes b op x64Cu (Int32.ofInt k))
    rw [hoff, hsz]
    have hcu : ∀ i : Fin 10, x64Cu ≠ hostReg i := fun i => (hostReg_ne_x64Cu i).symm
    rcases hop with rfl | rfl
    · obtain ⟨mt, g1, g2, g3, g4, g5, g6⟩ := reg_step (a := a) (r := x64Cu)
        (v := ms.1.cpu.gpr.get x64Cu + BitVec.ofInt 64 k) hI hsim hat (by decide) (by decide) hcu
        (fun s' hs _ he => by
          subst he
          refine (K.add64ri hs x64Cu (Int32.ofInt k) _ hc rfl).mono fun t ht => ?_
          rw [int32_int hk] at ht; exact ⟨_, _, ht⟩)
      exact ⟨1, mt, g1, g2, g3, g4, by rw [g5, gprs_get_set_self, ite_eq_left rfl],
        by rw [g5]; exact keep_set _ _ _, g6⟩
    · obtain ⟨mt, g1, g2, g3, g4, g5, g6⟩ := reg_step (a := a) (r := x64Cu)
        (v := ms.1.cpu.gpr.get x64Cu - BitVec.ofInt 64 k) hI hsim hat (by decide) (by decide) hcu
        (fun s' hs _ he => by
          subst he
          refine (K.sub64ri hs x64Cu (Int32.ofInt k) _ hc rfl).mono fun t ht => ?_
          rw [int32_int hk] at ht; exact ⟨_, _, ht⟩)
      exact ⟨1, mt, g1, g2, g3, g4, by rw [g5, gprs_get_set_self, ite_eq_right (by decide)],
        by rw [g5]; exact keep_set _ _ _, g6⟩

theorem reload_ext (b : CodeBuf) (w0 w1 : Bool) :
    X64Ext b (reloadWindows b false true w0 w1) ∧
      (reloadWindows b false true w0 w1).fixups = b.fixups := by
  cases w1
  · exact ⟨X64Ext.refl _, rfl⟩
  · refine ⟨X64Ext.of_pure ?_ rfl, rfl⟩
    show CodeBuf.IsPrefix b.bytes (emitMovqGprFromXmm b x64Win1 6).bytes
    rw [emitMovqGprFromXmm_bytes b x64Win1 6 (by decide)]
    exact CodeBuf.isPrefix_pushBytes _ _

/-- A spilled second window comes back from `xmm6`. -/
theorem reload_run {policy : HostLayout → GuestMem → Prop} {b cb : CodeBuf} {offs : Array UInt32} {tid : UInt32} {w0 w1 : Bool}
    {ms : X64Arch.MachineState}
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1 policy) (hsim : X64SimRel st.vm ms.1)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (reloadWindows b false true w0 w1) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ (n : Nat) (mt : X64Arch.MachineState), StepN a.machine n ms mt ∧
      MemInv ver cfg a.profile.feat env HL L top st mt.1 policy ∧ X64SimRel st.vm mt.1 ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
        (x64RemapOff cb offs (reloadWindows b false true w0 w1).bytes.size) mt.1 ∧
      (w1 = true → mt.1.cpu.gpr.get x64Win1 = xmmLo ms.1 6) ∧
      Keep [rcx] ms.1.cpu.gpr mt.1.cpu.gpr ∧ mt.1.cpu.vec = ms.1.cpu.vec := by
  cases w1
  · exact ⟨0, ms, .zero _, hI, hsim, hat, fun h => (by cases h), Keep.refl _ _, rfl⟩
  · change X64Ext (emitMovqGprFromXmm b x64Win1 6) cb at ext
    change ∃ (n : Nat) (mt : X64Arch.MachineState), _ ∧ _ ∧ _ ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
        (x64RemapOff cb offs (emitMovqGprFromXmm b x64Win1 6).bytes.size) mt.1 ∧ _
    obtain ⟨hem, hoff⟩ := emittedAt_final offs tid hw (b := b)
      (b' := emitMovqGprFromXmm b x64Win1 6) rfl
      (by rw [emitMovqGprFromXmm_bytes b x64Win1 6 (by decide), CodeBuf.pushBytes_size]; omega) ext wf
    obtain ⟨hc, hsz⟩ := hem.to_bytesAt hat.2 (emitMovqGprFromXmm_bytes b x64Win1 6 (by decide))
    rw [hoff, hsz]
    obtain ⟨mt, g1, g2, g3, g4, g5, g6⟩ := reg_step (a := a) (r := x64Win1) (v := xmmLo ms.1 6)
      hI hsim hat (by decide) (by decide) (by decide)
      (fun s' hs _ he => by
        subst he
        exact (K.movqGprFromXmm hs x64Win1 6 _ hc rfl).mono fun t ht => ⟨_, _, ht⟩)
    exact ⟨1, mt, g1, g2, g3, g4, fun _ => by rw [g5]; exact gprs_get_set_self _ _ _,
      by rw [g5]; exact keep_set _ _ _, g6⟩

end Around

/-! ## The slots -/

/-- The effect of a raw memory slot: `SlowEff`, and a spilled second window is back in its register. -/
def RawEff (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv) (L : X64Site)
    (top : Nat) (w1 : Bool) (rs : List X64Reg) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Effect := fun st s st' t =>
  SlowEff ver cfg feat env L top rs policy st s st' t ∧
  (w1 = true → t.cpu.gpr.get x64Win1 = xmmLo t 6)

/-- The effect of a raw load: `LoadEff`, and a spilled second window is back in its register. -/
def RawLoadEff (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv) (HL : HostLayout) (L : X64Site)
    (top : Nat) (w1 : Bool) (rs : List X64Reg) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Effect := fun st s st' t =>
  LoadEff ver cfg feat env HL L top rs policy st s st' t ∧
  (w1 = true → t.cpu.gpr.get x64Win1 = xmmLo t 6)

/-- The translation helper and the fault stub a raw slot refers to: both target ids are bound inside
    the final buffer, and the image is within the code span and `rel32` reach. -/
structure Targets (env : HostEnv) (cb : CodeBuf) (offs : Array UInt32) (tid tl av : UInt32) :
    Prop where
  tlLt : tl.toNat < offs.size
  tlB  : offs[tl.toNat]!.toNat ≤ cb.bytes.size
  avLt : av.toNat < offs.size
  avB  : offs[av.toNat]!.toNat ≤ cb.bytes.size
  len  : (finalizeX64CodeBuf cb offs tid).1.size ≤ env.code.len
  size : (finalizeX64CodeBuf cb offs tid).1.size < 2 ^ 31
  tlIn : x64RemapOff cb offs offs[tl.toNat]!.toNat < (finalizeX64CodeBuf cb offs tid).1.size
  avIn : x64RemapOff cb offs offs[av.toNat]!.toNat < (finalizeX64CodeBuf cb offs tid).1.size

section Slots

variable {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
  {H : HostCallContract ver a.profile env sys} {HL : HostLayout} {L : X64Site} {top : Nat} {n : Int}
  {st : PackedIrState} {ms : X64Arch.MachineState} {ir : PackedIrProg} {g : HostSide}
  {b cb : CodeBuf} {offs : Array UInt32} {tid tl av : UInt32} {w0 w1 : Bool}

theorem placed_of {w : MemWidth} {src : Sbpf.Reg} {disp : Int32} {tail : List Byte}
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (siteBuf b w src disp tail tl av) cb) (T : Targets env cb offs tid tl av) :
    Placed env (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size)
      (headBytes w src disp).length (x64RemapOff cb offs offs[tl.toNat]!.toNat)
      (x64RemapOff cb offs offs[av.toNat]!.toNat) w src disp tail ∧
    x64RemapOff cb offs b.bytes.size + (headBytes w src disp).length + 28 +
      (alu64ri32 .add rsp 8).length + tail.length =
        x64RemapOff cb offs (siteBuf b w src disp tail tl av).bytes.size ∧
    CodeBufFixupsWf (siteBuf b w src disp tail tl av) := by
  obtain ⟨S, he⟩ := site_final offs tid hw wf ext T.tlLt T.tlB T.avLt T.avB
  refine ⟨⟨S, T.len, T.size, T.tlIn, T.avIn⟩, ?_, (site_wf hw (by
    have := ext.bytes.1; have := wf.sizeLt; omega)).1⟩
  rw [he, hitBytes, List.length_append]
  omega

/-- A slot step followed by the reload of the second window. -/
theorem then_reload {rs : List X64Reg} {next : Nat} (hrs : rcx ∈ rs)
    (h : OSlotStep a H (SlowEff ver ir.cfg a.profile.feat env L top rs)
      (finalizeX64CodeBuf cb offs tid).1 ir st ms g n next (x64RemapOff cb offs b.bytes.size))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (reloadWindows b false true w0 w1) cb) :
    OSlotStep a H (RawEff ver ir.cfg a.profile.feat env L top w1 rs)
      (finalizeX64CodeBuf cb offs tid).1 ir st ms g n next
      (x64RemapOff cb offs (reloadWindows b false true w0 w1).bytes.size) := by
  obtain ⟨st', mt, k, e1, e2, e3, e4, e5, run, hrel, hat, ⟨HL', hI⟩, hk, x5, x6⟩ := h
  obtain ⟨k2, m2, run2, hI2, hsim2, hat2, hwin, hk2, hv2⟩ :=
    reload_run (w0 := w0) hI hrel.1 hw wf ext hat
  refine ⟨st', m2, k + k2, e1, e2, e3, e4, e5,
    run.trans (X64Arch.stepN_oracle_of_machine a H g run2), ⟨hsim2, ?_⟩, hat2,
    ⟨⟨HL', hI2⟩, hk.trans (hk2.mono (fun r hr => by rw [List.mem_singleton.mp hr]; exact hrs)),
      (xmmLo_of_vec hv2 5).trans x5, (xmmLo_of_vec hv2 6).trans x6⟩,
    fun h => (hwin h).trans (xmmLo_of_vec hv2 6).symm⟩
  rw [hk2 x64Cu (by decide)]; exact hrel.2

/-- A load followed by the reload of the second window. -/
theorem load_then_reload {rs : List X64Reg} {next : Nat} (hrs : rcx ∈ rs)
    (h : OSlotStep a H (LoadEff ver ir.cfg a.profile.feat env HL L top rs)
      (finalizeX64CodeBuf cb offs tid).1 ir st ms g n next (x64RemapOff cb offs b.bytes.size))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (reloadWindows b false true w0 w1) cb) :
    OSlotStep a H (RawLoadEff ver ir.cfg a.profile.feat env HL L top w1 rs)
      (finalizeX64CodeBuf cb offs tid).1 ir st ms g n next
      (x64RemapOff cb offs (reloadWindows b false true w0 w1).bytes.size) := by
  obtain ⟨st', mt, k, e1, e2, e3, e4, e5, run, hrel, hat, ⟨HL', hwid, hI⟩, hk, hv⟩ := h
  obtain ⟨k2, m2, run2, hI2, hsim2, hat2, hwin, hk2, hv2⟩ :=
    reload_run (w0 := w0) hI hrel.1 hw wf ext hat
  refine ⟨st', m2, k + k2, e1, e2, e3, e4, e5,
    run.trans (X64Arch.stepN_oracle_of_machine a H g run2), ⟨hsim2, ?_⟩, hat2,
    ⟨⟨HL', hwid, hI2⟩, hk.trans (hk2.mono (fun r hr => by rw [List.mem_singleton.mp hr]; exact hrs)),
      fun x => (xmmLo_of_vec hv2 x).trans (hv x)⟩,
    fun h => (hwin h).trans (xmmLo_of_vec hv2 6).symm⟩
  rw [hk2 x64Cu (by decide)]; exact hrel.2

/-- **A raw load**, for any slot whose guest step is the load of `w` bytes at `r[src] + off`. Either
    the host stands past the slot with the value in `dst`, or it stands at the fault stub. -/
theorem sim_load {w : MemWidth} {d : Fin 10} {src : Sbpf.Reg} {off : Int16} (hsrc : src.toNat < 11)
    (hI : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (reloadWindows (emitX64SlowLoad b w d.val.toUInt8 src off tl av) false true w0 w1) cb)
    (T : Targets env cb offs tid tl av)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hT : LoadsAt a H ir.cfg (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs offs[tl.toNat]!.toNat))
    (ok : ∀ v, st.vm.mem.loadWithCfg ir.cfg w (st.vm.getReg src + sextInt64 off.toInt) = some v →
      stepPackedIr ir sys st = .cont (wrote st d.val.toUInt8 v (st.vm.pc + 1)))
    {vmF : VmState} (hregs : vmF.regs = st.vm.regs) (hcuF : vmF.cu = st.vm.cu - 1)
    (bad : st.vm.mem.loadWithCfg ir.cfg w (st.vm.getReg src + sextInt64 off.toInt) = none →
      stepPackedIr ir sys st = .halt .accessViolation vmF) :
    OSlotStep a H (RawLoadEff ver ir.cfg a.profile.feat env HL L top w1 [rax, rcx, hostReg d])
        (finalizeX64CodeBuf cb offs tid).1 ir st ms g n (st.vm.pc + 1)
        (x64RemapOff cb offs (reloadWindows (emitX64SlowLoad b w d.val.toUInt8 src off tl av)
          false true w0 w1).bytes.size) ∨
    MemTrap a H ir.cfg L top (finalizeX64CodeBuf cb offs tid).1 ir st ms g vmF
      (st.vm.getReg src + sextInt64 off.toInt) n (x64RemapOff cb offs offs[av.toNat]!.toNat) := by
  rw [slowLoad_eq b w (fin10_lt10 d)] at ext ⊢
  have htail : loadTail w d.val.toUInt8 = memLoadWidth w (hostReg d) rax 0 := by
    unfold loadTail; rw [hostRegOf_fin10]
  rw [htail] at ext ⊢
  obtain ⟨P, he, hw2⟩ := placed_of hw wf ((reload_ext _ w0 w1).1.trans ext) T
  rw [← guestAddr_off] at ok bad ⊢
  have h := sim_slowLoad (H := H) (sys := sys) (g := g) (ir := ir) hsrc hI hrel hat P hT ok hregs
    hcuF bad
  rw [he] at h
  exact h.imp (fun h => load_then_reload (by simp) h hw2 wf ext) id

/-- **`ldx`** at the bytes the emitter writes. -/
theorem sim_ldx {w : MemWidth} {d : Fin 10} {src : Sbpf.Reg} {off : Int16}
    (hop : ir.getSlot st.vm.pc = .ldx w d.val.toUInt8 src off) (hsrc : src.toNat < 11)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hI : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (reloadWindows (emitX64SlowLoad b w d.val.toUInt8 src off tl av) false true w0 w1) cb)
    (T : Targets env cb offs tid tl av)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hT : LoadsAt a H ir.cfg (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs offs[tl.toNat]!.toNat)) :
    OSlotStep a H (RawLoadEff ver ir.cfg a.profile.feat env HL L top w1 [rax, rcx, hostReg d])
        (finalizeX64CodeBuf cb offs tid).1 ir st ms g n (st.vm.pc + 1)
        (x64RemapOff cb offs (reloadWindows (emitX64SlowLoad b w d.val.toUInt8 src off tl av)
          false true w0 w1).bytes.size) ∨
    MemTrap a H ir.cfg L top (finalizeX64CodeBuf cb offs tid).1 ir st ms g
      (loadFaultVm ir.cfg { st.vm with cu := st.vm.cu - 1 } w
        (st.vm.getReg src + sextInt64 off.toInt))
      (st.vm.getReg src + sextInt64 off.toInt) n (x64RemapOff cb offs offs[av.toNat]!.toNat) :=
  sim_load hsrc hI hrel hw wf ext T hat hT (fun _ hv => guest_ldx hcu hpc hcold hop hv) rfl rfl
    (fun hv => guest_ldx_fault hcu hpc hcold hop hv)

/-- What `emitX64Op` writes for a raw store around the access `siteBuf`: give back the debit of
    the rest of the block, the access, take the debit again, reload the second window. -/
def storeBuf (b : CodeBuf) (n : Int) (w : MemWidth) (dst : Sbpf.Reg) (disp : Int32)
    (tail : List Byte) (tl av : UInt32) (w0 w1 : Bool) : CodeBuf :=
  reloadWindows (emitMeter (siteBuf (emitMeter b .add n) w dst disp tail tl av) .sub n)
    false true w0 w1

/-- **A raw store**, for a tail that stores `v` through `rax`. -/
theorem sim_store {w : MemWidth} {dst : Sbpf.Reg} {disp : Int32} {tail : List Byte} {v : UInt64}
    {n β : Int} (hdst : dst.toNat < 11) (hn : n.natAbs < 2 ^ 31)
    (hI : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1)
    (hrel : X64Boundary ms.1 st (n + 1 + β)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (storeBuf b n w dst disp tail tl av w0 w1) cb)
    (T : Targets env cb offs tid tl av)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hT : StoresAt a H ir.cfg (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs offs[tl.toNat]!.toNat))
    (tailRun : ∀ (off2 : Nat) (HL' : HostLayout) (m' : GuestMem) (sp : HostSpan) (o : Nat)
      (m2 : X64Arch.MachineState), MemInv ver ir.cfg a.profile.feat env HL' L top st m2.1 →
      X64Boundary m2.1 st (β + 1) →
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 off2 m2.1 →
      X64BytesAt (finalizeX64CodeBuf cb offs tid).1 off2 (tail.map byteToU8) →
      m2.1.cpu.gpr.get rax = Addr.add sp.base o →
      StoreSite ver a.profile.feat env HL' st.vm.mem m' sp o w v m2.1 →
      stepPackedIr ir sys st = .cont (storedTo st m') →
      SlotStep a (MemEff ver ir.cfg a.profile.feat env HL' L top [rcx]) env.code.base
        (finalizeX64CodeBuf cb offs tid).1 ir sys st m2 β (st.vm.pc + 1) (off2 + tail.length))
    (ok : ∀ m', st.vm.mem.storeWithCfg ir.cfg w (guestAddr st dst disp) v = some m' →
      stepPackedIr ir sys st = .cont (storedTo st m'))
    {vmF : VmState} (hregs : vmF.regs = st.vm.regs) (hcuF : vmF.cu = st.vm.cu - 1)
    (bad : st.vm.mem.storeWithCfg ir.cfg w (guestAddr st dst disp) v = none →
      stepPackedIr ir sys st = .halt .accessViolation vmF) :
    OSlotStep a H (RawEff ver ir.cfg a.profile.feat env L top w1 [rax, rcx, x64Cu])
        (finalizeX64CodeBuf cb offs tid).1 ir st ms g (n + β) (st.vm.pc + 1)
        (x64RemapOff cb offs (storeBuf b n w dst disp tail tl av w0 w1).bytes.size) ∨
    MemTrap a H ir.cfg L top (finalizeX64CodeBuf cb offs tid).1 ir st ms g vmF
      (guestAddr st dst disp) β (x64RemapOff cb offs offs[av.toNat]!.toNat) ∨
    MemLost a H ir.cfg L top (finalizeX64CodeBuf cb offs tid).1 st ms g (β + 1)
      (x64RemapOff cb offs offs[av.toNat]!.toNat) := by
  unfold storeBuf at ext ⊢
  have e3 := (reload_ext (emitMeter (siteBuf (emitMeter b .add n) w dst disp tail tl av) .sub n)
    w0 w1).1.trans ext
  have e2 := (meter_ext (siteBuf (emitMeter b .add n) w dst disp tail tl av) .sub n).1.trans e3
  have hwA : CodeBufFixupsWf (emitMeter b .add n) :=
    X64BranchSites.wf_of_ext_count hw (meter_ext b .add n).1 (by rw [(meter_ext b .add n).2])
  -- the site extends the refunded cursor
  have e1 : X64Ext (emitMeter b .add n) cb := by
    refine X64Ext.trans ?_ e2
    exact site_ext _ _ _ _ _ _ _ (by have := e2.bytes.1; have := wf.sizeLt; omega)
  obtain ⟨P, he, hwS⟩ := placed_of hwA wf e2 T
  have hwM := X64BranchSites.wf_of_ext_count hwS
    (meter_ext (siteBuf (emitMeter b .add n) w dst disp tail tl av) .sub n).1
    (by rw [(meter_ext _ .sub n).2])
  -- refund
  obtain ⟨k1, m1, run1, hI1, hsim1, hat1, hcu1, hk1, hv1⟩ :=
    meter_run (tid := tid) (Or.inl rfl) hn hI hrel.1 hw wf e1 hat
  rw [ite_eq_left rfl, hrel.2] at hcu1
  have hrel1 : X64Boundary m1.1 st (β + 1) := by
    refine ⟨hsim1, hcu1.trans ?_⟩
    rw [show n + 1 + β = (β + 1) + n by omega, BitVec.ofInt_add, ← BitVec.sub_sub,
      BitVec.sub_add_cancel]
  have h := sim_slowStore (H := H) (g := g) (n := β) hdst hI1 hrel1 hat1 P hT
    (fun HL' m' sp o m2 i1 i2 i3 i4 i5 i6 => tailRun _ HL' m' sp o m2 i1 i2 i3
      (x64BytesAt_split P.site.hit).2 i4 i5 i6) ok hregs hcuF bad
  rw [he] at h
  rcases h with h | h | h
  · left
    refine then_reload (by simp) ?_ hwM wf ext
    obtain ⟨st', m2, k2, g1, g2, g3, g4, g5, run2, hrel2, hat2, ⟨HL', hI2⟩, hk2, x5, x6⟩ := h
    obtain ⟨k3, m3, run3, hI3, hsim3, hat3, hcu3, hk3, hv3⟩ :=
      meter_run (tid := tid) (Or.inr rfl) hn hI2 hrel2.1 hwS wf e3 hat2
    rw [ite_eq_right (by decide), hrel2.2] at hcu3
    refine ⟨st', m3, k1 + (k2 + k3), g1, g2, g3, g4, g5,
      (X64Arch.stepN_oracle_of_machine a H g run1).trans
        (run2.trans (X64Arch.stepN_oracle_of_machine a H g run3)),
      ⟨hsim3, hcu3.trans ?_⟩, hat3, ⟨HL', hI3⟩, ?_,
      (xmmLo_of_vec hv3 5).trans (x5.trans (xmmLo_of_vec hv1 5)),
      (xmmLo_of_vec hv3 6).trans (x6.trans (xmmLo_of_vec hv1 6))⟩
    · rw [BitVec.ofInt_add, BitVec.add_comm (BitVec.ofInt 64 n), ← BitVec.sub_sub]
    · exact (hk1.mono (by simp)).trans ((hk2.mono (by simp)).trans (hk3.mono (by simp)))
  · right; left
    obtain ⟨mt, k2, g1, run2, g3, g4, g5⟩ := h
    exact ⟨mt, k1 + k2, g1, (X64Arch.stepN_oracle_of_machine a H g run1).trans run2, g3, g4, g5⟩
  · right; right
    obtain ⟨mt, k2, run2, g2, g3, g4, g5⟩ := h
    exact ⟨mt, k1 + k2, (X64Arch.stepN_oracle_of_machine a H g run1).trans run2, g2, g3, g4, g5⟩

/-- The tail of a register store, from the landing with the pointer in `rax`. -/
theorem storeReg_tail {HL' : HostLayout} {img : ByteArray} {m' : GuestMem} {sp : HostSpan}
    {o off2 : Nat} {k : Int} {w : MemWidth} {src : Sbpf.Reg} {m2 : X64Arch.MachineState}
    (hsrc : src.toNat < 11) (hlen : img.size ≤ env.code.len)
    (hI : MemInv ver ir.cfg a.profile.feat env HL' L top st m2.1)
    (hrel : X64Boundary m2.1 st (k + 1))
    (hat : X64At a.profile.feat env.code.base img off2 m2.1)
    (hb : X64BytesAt img off2 ((storeRegTail w src).map byteToU8))
    (hrax : m2.1.cpu.gpr.get rax = Addr.add sp.base o)
    (S : StoreSite ver a.profile.feat env HL' st.vm.mem m' sp o w (st.vm.getReg src) m2.1)
    (guest : stepPackedIr ir sys st = .cont (storedTo st m')) :
    SlotStep a (MemEff ver ir.cfg a.profile.feat env HL' L top [rcx]) env.code.base img ir sys st m2 k
      (st.vm.pc + 1) (off2 + (storeRegTail w src).length) := by
  have hp := hI.inv.proc
  have h0 := Is.of_state hrel.1.1 hp.ac hp.shstk
  rw [hat.1] at h0
  have hea : m2.1.cpu.gpr.get rax + (0 : Int32).toBitVec.signExtend 64 = Addr.add sp.base o := by
    rw [hrax, sext_i32_0]; exact BitVec.add_zero _
  unfold storeRegTail at hb ⊢
  by_cases hlt : src.toNat < 10
  · simp only [hlt, ↓reduceIte] at hb ⊢
    have hr : m2.1.cpu.gpr.get (hostRegOf src) = (st.vm.getReg src).toBitVec := by
      unfold hostRegOf
      simp only [hlt, ↓reduceDIte]
      rw [boundaryReg hrel]
      exact congrArg (fun x => (st.vm.getReg x).toBitVec) (UInt8.toNat_inj.mp (by
        rw [fin10_toUInt8_toNat]))
    exact slot_storeAt hI hrel hlen hat ⟨0, _, _, _, .zero _, h0, Keep.refl _ _, hr⟩
      (Or.inr (Or.inl rfl)) (bytesAt_of_sliceAt_x64 hat.2 hb) S (by decide) hea guest
  · simp only [hlt, ↓reduceIte] at hb ⊢
    have h10 : src = 10 := UInt8.toNat_inj.mp (by show src.toNat = 10; omega)
    subst h10
    obtain ⟨b1, b2⟩ := x64BytesAt_split hb
    obtain ⟨hi, hr, _, hle, _⟩ := hI.rsp
    have htop := hI.topIn
    obtain ⟨m3, hrun, hs⟩ := a.of_execSteps (K.mov64rm h0 rcx rsp frameOffGuestR10 _ env.stack
      (hi + 32) (bytesAt_of_sliceAt_x64 hat.2 b1) hI.env_ok.stack_read (by omega)
      (ea_off hr sext_i32_32) rfl) m2.2
    rw [List.length_append, ← Nat.add_assoc]
    refine slot_storeAt hI hrel hlen hat ⟨1, _, _, _, hrun, hs, keep_set _ _ _, ?_⟩
      (Or.inr (Or.inl rfl)) (bytesAt_of_sliceAt_x64 hat.2 b2) S (by decide) hea guest
    rw [gprs_get_set_self, ← addr_add_add, ← hr]
    exact hI.inv.header.r10

/-- The tail of an immediate store. -/
theorem storeImm_tail {HL' : HostLayout} {img : ByteArray} {m' : GuestMem} {sp : HostSpan}
    {o off2 : Nat} {k : Int} {w : MemWidth} {imm : Int32} {m2 : X64Arch.MachineState}
    (hlen : img.size ≤ env.code.len)
    (hI : MemInv ver ir.cfg a.profile.feat env HL' L top st m2.1)
    (hrel : X64Boundary m2.1 st (k + 1))
    (hat : X64At a.profile.feat env.code.base img off2 m2.1)
    (hb : X64BytesAt img off2 ((storeImmTail w imm).map byteToU8))
    (hrax : m2.1.cpu.gpr.get rax = Addr.add sp.base o)
    (S : StoreSite ver a.profile.feat env HL' st.vm.mem m' sp o w (sext32To64 imm) m2.1)
    (guest : stepPackedIr ir sys st = .cont (storedTo st m')) :
    SlotStep a (MemEff ver ir.cfg a.profile.feat env HL' L top [rcx]) env.code.base img ir sys st m2 k
      (st.vm.pc + 1) (off2 + (storeImmTail w imm).length) := by
  have hp := hI.inv.proc
  have hea : m2.1.cpu.gpr.get rax + (0 : Int32).toBitVec.signExtend 64 = Addr.add sp.base o := by
    rw [hrax, sext_i32_0]; exact BitVec.add_zero _
  have gen : ∀ {w' : MemWidth},
      X64BytesAt img off2 ((sextInsn rcx imm ++ memStoreWidth w' rax 0 rcx).map byteToU8) →
      StoreSite ver a.profile.feat env HL' st.vm.mem m' sp o w' (sext32To64 imm) m2.1 →
      SlotStep a (MemEff ver ir.cfg a.profile.feat env HL' L top [rcx]) env.code.base img ir sys st m2
        k (st.vm.pc + 1) (off2 + (sextInsn rcx imm ++ memStoreWidth w' rax 0 rcx).length) := by
    intro w' hb' S'
    obtain ⟨b1, b2⟩ := x64BytesAt_split hb'
    have he := emitSext32Compact_eq ({} : CodeBuf) rcx imm
    have hsz : (emitSext32Compact ({} : CodeBuf) rcx imm).bytes.size - ({} : CodeBuf).bytes.size =
        (sextInsn rcx imm).length := by
      rw [he]
      show (CodeBuf.pushBytes _ _).size - _ = _
      rw [CodeBuf.pushBytes_size, List.length_map]; omega
    have hem : EmittedAt ({} : CodeBuf) (emitSext32Compact {} rcx imm) img off2 := by
      refine ⟨(pure_sext32 _ _ _).2, by rw [hsz]; have := b1.1; rwa [List.length_map] at this,
        fun i hi => ?_⟩
      rw [hsz] at hi
      have hi' : i < ((sextInsn rcx imm).map byteToU8).length := by rw [List.length_map]; exact hi
      rw [b1.2 i hi', he]
      exact ((CodeBuf.sliceAt_pushBytes ({} : CodeBuf).bytes ((sextInsn rcx imm).map byteToU8)).2 i
        hi').symm
    obtain ⟨m3, hrun, hf, hrip, _, hval⟩ := a.of_execSteps
      ((x64Spec_emitSext32Compact a.profile defaultZoneMap {} _ env.code.base _ rcx imm hem).sound
        m2.1 hrel.1.1 hat) m2.2
    rw [hsz] at hrip
    rw [List.length_append, ← Nat.add_assoc]
    refine slot_storeAt hI hrel hlen hat ⟨1, m3.1.cpu.gpr, m3.1.cpu.rflags.cf, m3.1.cpu.rflags.zf,
      hrun, ⟨hrip, rfl, by rw [hf.proc_eq], hf.vec (by decide), rfl, rfl, hf.tf, hf.ac_false hp.ac,
        hf.df, hf.pkru, hf.shstk_none hp.shstk⟩, fun r hr => ?_, hval⟩
      (Or.inr (Or.inl rfl)) (bytesAt_of_sliceAt_x64 hat.2 b2) S' (by decide) hea guest
    refine hf.gpr r ?_
    have hr' : r ≠ rcx := fun h => hr (by rw [h]; exact List.mem_singleton.mpr rfl)
    revert hr'; revert r; decide
  cases w
  · exact gen hb S
  · exact gen hb S
  · have h0 := Is.of_state hrel.1.1 hp.ac hp.shstk
    rw [hat.1] at h0
    obtain ⟨mt, hrun, ht⟩ := a.of_execSteps (step_mov32mi h0 rax 0 imm.toUInt32 _ 0
      (bytesAt_of_sliceAt_x64 hat.2 hb) S.perm (Nat.le_of_eq (Nat.zero_add _))
      (by rw [addr_add_zero]; exact hea)) m2.2
    have ev : toBytesLE imm.toUInt32.toBitVec 4 = toBytesLE (sext32To64 imm).toBitVec 4 := by
      have h := storeBytes_eq .b4 (sext32To64 imm)
      change toBytesLE _ 4 = toBytesLE _ 4 at h
      rw [← h, sext32To64_toBitVec]
      exact congrArg (fun x => toBytesLE x 4) (sext_low32 imm.toBitVec).symm
    rw [ev, addr_add_add, addr_add_zero] at ht
    exact slot_stored (w := .b4) hI hrel hlen hat S (Keep.refl _ _)
      (fun r hr => Or.inr (Or.inl (List.mem_singleton.mp hr))) hrun ht guest
  · exact gen hb S

/-- **`stx`** at the bytes the emitter writes, the copy-on-write callback included. -/
theorem sim_stx {w : MemWidth} {dst src : Sbpf.Reg} {off : Int16} {n β : Int}
    (hop : ir.getSlot st.vm.pc = .stx w dst src off) (hdst : dst.toNat < 11) (hsrc : src.toNat < 11)
    (hn : n.natAbs < 2 ^ 31)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hI : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1)
    (hrel : X64Boundary ms.1 st (n + 1 + β)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (storeBuf b n w dst (Int32.ofInt off.toInt) (storeRegTail w src) tl av w0 w1) cb)
    (T : Targets env cb offs tid tl av)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hT : StoresAt a H ir.cfg (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs offs[tl.toNat]!.toNat)) :
    OSlotStep a H (RawEff ver ir.cfg a.profile.feat env L top w1 [rax, rcx, x64Cu])
        (finalizeX64CodeBuf cb offs tid).1 ir st ms g (n + β) (st.vm.pc + 1)
        (x64RemapOff cb offs (storeBuf b n w dst (Int32.ofInt off.toInt) (storeRegTail w src) tl av
          w0 w1).bytes.size) ∨
    MemTrap a H ir.cfg L top (finalizeX64CodeBuf cb offs tid).1 ir st ms g
      (storeFaultVm ir.cfg { st.vm with cu := st.vm.cu - 1 } w
        (st.vm.getReg dst + sextInt64 off.toInt))
      (st.vm.getReg dst + sextInt64 off.toInt) β (x64RemapOff cb offs offs[av.toNat]!.toNat) ∨
    MemLost a H ir.cfg L top (finalizeX64CodeBuf cb offs tid).1 st ms g (β + 1)
      (x64RemapOff cb offs offs[av.toNat]!.toNat) := by
  have h := sim_store (H := H) (sys := sys) (g := g) (w0 := w0) (w1 := w1) (v := st.vm.getReg src)
    hdst hn hI hrel hw wf ext T hat hT
    (fun off2 HL' m' sp o m2 i1 i2 i3 i4 i5 i6 i7 => storeReg_tail hsrc T.len i1 i2 i3 i4 i5 i6 i7)
    (fun m' hm => guest_stx hcu hpc hcold hop (by rw [← guestAddr_off]; exact hm))
    (vmF := storeFaultVm ir.cfg { st.vm with cu := st.vm.cu - 1 } w
      (st.vm.getReg dst + sextInt64 off.toInt)) rfl rfl
    (fun hm => guest_stx_fault hcu hpc hcold hop (by rw [← guestAddr_off]; exact hm))
  rwa [guestAddr_off] at h

/-- **`stImm`** at the bytes the emitter writes. -/
theorem sim_stImm {w : MemWidth} {dst : Sbpf.Reg} {off : Int16} {imm : Int32} {n β : Int}
    (hop : ir.getSlot st.vm.pc = .stImm w dst off imm) (hdst : dst.toNat < 11) (hn : n.natAbs < 2 ^ 31)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hI : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1)
    (hrel : X64Boundary ms.1 st (n + 1 + β)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (storeBuf b n w dst (Int32.ofInt off.toInt) (storeImmTail w imm) tl av w0 w1) cb)
    (T : Targets env cb offs tid tl av)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hT : StoresAt a H ir.cfg (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs offs[tl.toNat]!.toNat)) :
    OSlotStep a H (RawEff ver ir.cfg a.profile.feat env L top w1 [rax, rcx, x64Cu])
        (finalizeX64CodeBuf cb offs tid).1 ir st ms g (n + β) (st.vm.pc + 1)
        (x64RemapOff cb offs (storeBuf b n w dst (Int32.ofInt off.toInt) (storeImmTail w imm) tl av
          w0 w1).bytes.size) ∨
    MemTrap a H ir.cfg L top (finalizeX64CodeBuf cb offs tid).1 ir st ms g
      (storeFaultVm ir.cfg { st.vm with cu := st.vm.cu - 1 } w
        (st.vm.getReg dst + sextInt64 off.toInt))
      (st.vm.getReg dst + sextInt64 off.toInt) β (x64RemapOff cb offs offs[av.toNat]!.toNat) ∨
    MemLost a H ir.cfg L top (finalizeX64CodeBuf cb offs tid).1 st ms g (β + 1)
      (x64RemapOff cb offs offs[av.toNat]!.toNat) := by
  have h := sim_store (H := H) (sys := sys) (g := g) (w0 := w0) (w1 := w1) (v := sext32To64 imm)
    hdst hn hI hrel hw wf ext T hat hT
    (fun off2 HL' m' sp o m2 i1 i2 i3 i4 i5 i6 i7 => storeImm_tail T.len i1 i2 i3 i4 i5 i6 i7)
    (fun m' hm => guest_stImm hcu hpc hcold hop (by rw [← guestAddr_off]; exact hm))
    (vmF := storeFaultVm ir.cfg { st.vm with cu := st.vm.cu - 1 } w
      (st.vm.getReg dst + sextInt64 off.toInt)) rfl rfl
    (fun hm => guest_stImm_fault hcu hpc hcold hop (by rw [← guestAddr_off]; exact hm))
  rwa [guestAddr_off] at h

end Slots

/-! ## What `emitX64Op` writes for the raw slots -/

section Emitted

variable {ir : PackedIrProg} {plan : MachPlan} {tk : EmitTasks} {b : CodeBuf} {pc : Nat} {paid : Int} {cuB : Nat}
  {w0 w1 slow : Bool} {redirect : Option (UInt32 × Bool)}

/-- The debit of the rest of the block at a raw slot. -/
abbrev restCu (paid : Int) (cuB : Nat) : Int := paid - (cuB + 1)

theorem emitX64Op_ldx {w : MemWidth} {dst src : Sbpf.Reg} {off : Int16} :
    emitX64Op ir plan ⟨tk, b⟩ pc (.ldx w dst src off) paid cuB w0 w1 slow redirect =
      let s := (EmitState.mk tk b).allocFaultStub pc.toUInt32 (restCu paid cuB) .accessViolation
        w.bytes.toUInt8 faultKindLoadAv
      ⟨s.1.toEmitTasks, reloadWindows (emitX64SlowLoad b w dst src off tk.targets.translateLoad s.2)
        false true w0 w1⟩ := rfl

theorem emitX64Op_stx {w : MemWidth} {dst src : Sbpf.Reg} {off : Int16} :
    emitX64Op ir plan ⟨tk, b⟩ pc (.stx w dst src off) paid cuB w0 w1 slow redirect =
      let s := (EmitState.mk tk b).allocFaultStub pc.toUInt32 0 .accessViolation w.bytes.toUInt8
        faultKindStoreAv
      ⟨s.1.toEmitTasks, storeBuf b (restCu paid cuB) w dst (Int32.ofInt off.toInt)
        (storeRegTail w src) tk.targets.translateStore s.2 w0 w1⟩ := by
  unfold storeBuf
  dsimp only
  rw [← slowStoreReg_eq]
  rfl

theorem emitX64Op_stImm {w : MemWidth} {dst : Sbpf.Reg} {off : Int16} {imm : Int32} :
    emitX64Op ir plan ⟨tk, b⟩ pc (.stImm w dst off imm) paid cuB w0 w1 slow redirect =
      let s := (EmitState.mk tk b).allocFaultStub pc.toUInt32 0 .accessViolation w.bytes.toUInt8
        faultKindStoreAv
      ⟨s.1.toEmitTasks, storeBuf b (restCu paid cuB) w dst (Int32.ofInt off.toInt)
        (storeImmTail w imm) tk.targets.translateStore s.2 w0 w1⟩ := by
  unfold storeBuf
  dsimp only
  rw [← slowStoreImm_eq]
  rfl

end Emitted

#trjitt_verify_axioms sim_load
#trjitt_verify_axioms sim_ldx
#trjitt_verify_axioms sim_stx
#trjitt_verify_axioms sim_stImm
#trjitt_verify_axioms emitX64Op_ldx
#trjitt_verify_axioms emitX64Op_stx
#trjitt_verify_axioms emitX64Op_stImm

#trjitt_verify_axioms reg_step
#trjitt_verify_axioms int32_nat
#trjitt_verify_axioms meter_ext
#trjitt_verify_axioms meter_run
#trjitt_verify_axioms reload_ext
#trjitt_verify_axioms reload_run
#trjitt_verify_axioms placed_of
#trjitt_verify_axioms then_reload
#trjitt_verify_axioms sim_store
#trjitt_verify_axioms storeReg_tail
#trjitt_verify_axioms storeImm_tail

end Trjitt.Backend.X64OpSimRaw
