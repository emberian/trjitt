-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64OpSimWinMacroSlow
import Trjitt.Backend.X64SkewLdx

/-! A slow load pair with a funded native block. Both loads can call the
host and the second starts under the first load's returned layout. -/
namespace Trjitt.Backend.X64OpSimWinMacro

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64OpSimTrap (FaultStubEntry)
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64SlowSite
open Trjitt.Backend.X64OpSimMem Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimRaw
open Trjitt.Backend.Arm64SliceSim (wrote stepPackedIr_hot)

/-! ## Outcomes of a span on the oracle machine -/


namespace LazyRead
def OSpanStep (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler} {policy : HostLayout → GuestMem → Prop}
    (H : HostCallContract ver a.profile env sys policy) (E : Effect) (img : ByteArray) (ir : PackedIrProg)
    (st : PackedIrState) (ms : X64Arch.MachineState) (g : HostSide) (c : Nat) (n : Int) (next off' : Nat) : Prop :=
  ∃ (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat) (short : Nat → VmState),
    stepPackedIr ir sys st = .contSpan (c - 1) st' short ∧ 1 < c ∧ st'.vm.pc = next ∧
    st'.vm.cu = st.vm.cu - Int64.ofInt (c : Int) ∧ st'.vm.regs.size = st.vm.regs.size ∧
    st'.coldMidBlock = false ∧ StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
    X64Boundary mt.1 st' n ∧ X64At a.profile.feat env.code.base img off' mt.1 ∧ E st ms.1 st' mt.1

/-- `MemTrap` at the second access of a pair: one slot ran before the fault. -/
def SpanTrap (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler} {policy : HostLayout → GuestMem → Prop}
    (H : HostCallContract ver a.profile env sys policy) (cfg : AgaveConfig) (L : X64Site) (top : Nat)
    (img : ByteArray) (ir : PackedIrProg) (st : PackedIrState) (ms : X64Arch.MachineState)
    (g : HostSide) (vm' : VmState) (addr : UInt64) (refund : Int) (F : Nat) : Prop :=
  ∃ (mt : X64Arch.MachineState) (k : Nat) (short : Nat → VmState) (st1 : PackedIrState),
    stepPackedIr ir sys st = .haltSpan 1 .accessViolation vm' short ∧
    StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
    FaultStubEntry a.profile.feat env.code.base img F refund vm' mt.1 ∧
    st1.vm.mem = vm'.mem ∧ (∃ HL', MemInv ver cfg a.profile.feat env HL' L top st1 mt.1 policy) ∧
    env.faultVaddr mt.1.proc.mm.mem = addr.toBitVec

variable {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
  {policy : HostLayout → GuestMem → Prop} {H : HostCallContract ver a.profile env sys policy} {HL : HostLayout} {L : X64Site} {top : Nat} {n : Int}
  {st : PackedIrState} {ms : X64Arch.MachineState} {ir : PackedIrProg} {g : HostSide}
  {b cb : CodeBuf} {offs : Array UInt32} {tid tl av1 av2 : UInt32}

private theorem funded {cfg : AgaveConfig} {n : Int} {F : Nat} {img : ByteArray}
    (bd : X64Boundary ms.1 st n) (nonneg : 0 ≤ (ms.1.cpu.gpr.get x64Cu).toInt) :
    ¬ MemLost a H cfg L top img st ms g n F := by
  rintro ⟨t, _, _, rel, low, _⟩
  rw [rel.2, ← bd.2] at low
  omega

theorem sim_slowLoadPair {ws ws' cuT cuA r3 t : UInt8} {d1 d2 : Fin 10} {a0 a1 : UInt32}
    {off1 off2 : Int16} {dt : UInt16} {wf : WinFact}
    (hop : ir.getSlot st.vm.pc = .macroOp .winLoadPair64 2 cuT cuA ws d1.val.toUInt8 d2.val.toUInt8
      r3 a0 a1)
    (hin : ir.getSlot (st.vm.pc + 1) = .fastWinLoad ws' .b8 t wf.baseReg off2 dt)
    (hg : ir.cfg.enableStackFrameGaps = false) (hV : PackedIrStateValid st)
    (hE : WinExpectHolds st ws (.exact wf)) (hoff1 : off2.toInt = off1.toInt + 8)
    (hoff : wf.minOff.toInt + (a0.toNat : Int) = off1.toInt)
    (hspan : a0.toNat + 16 ≤ wf.span.toNat)
    (hbase : wf.baseReg.toNat < 11) (hne : d1.val.toUInt8 ≠ wf.baseReg)
    (hI : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1 policy)
    (nonneg : 0 ≤ (ms.1.cpu.gpr.get x64Cu).toInt)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hfund : (2 : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + 2)) (hw : CodeBufFixupsWf b) (wf' : X64RelaxFixupsWf cb)
    (ext : X64Ext (slowLoadPairBuf b d1.val.toUInt8 d2.val.toUInt8 wf.baseReg off1 off2 tl av1 av2) cb)
    (T1 : Targets env cb offs tid tl av1) (T2 : Targets env cb offs tid tl av2)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hT : LoadsAt a H ir.cfg (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs offs[tl.toNat]!.toNat)) :
    OSpanStep a H (ReadEffect policy ver ir.cfg a.profile.feat env L top [rax, rcx, hostReg d1, hostReg d2])
        (finalizeX64CodeBuf cb offs tid).1 ir st ms g 2 n (st.vm.pc + 2)
        (x64RemapOff cb offs (slowLoadPairBuf b d1.val.toUInt8 d2.val.toUInt8 wf.baseReg off1 off2 tl
          av1 av2).bytes.size) ∨
    MemTrap a H ir.cfg L top (finalizeX64CodeBuf cb offs tid).1 ir st ms g
      (loadFaultVm ir.cfg { st.vm with cu := st.vm.cu - 1 } .b8
        (st.vm.getReg wf.baseReg + sextInt64 off1.toInt))
      (st.vm.getReg wf.baseReg + sextInt64 off1.toInt) (n + 1)
      (x64RemapOff cb offs offs[av1.toNat]!.toNat) ∨
    ∃ v1, SpanTrap a H ir.cfg L top (finalizeX64CodeBuf cb offs tid).1 ir st ms g
      (loadFaultVm ir.cfg { st.vm.setReg d1.val.toUInt8 v1 with
          cu := st.vm.cu - 2
          pc := st.vm.pc + 1 } .b8
        (st.vm.getReg wf.baseReg + sextInt64 off2.toInt))
      (st.vm.getReg wf.baseReg + sextInt64 off2.toInt) n
      (x64RemapOff cb offs offs[av2.toNat]!.toNat) := by
  have e1 : off2.toInt - 8 = off1.toInt := by omega
  -- the first buffer
  have hsz := ext.bytes.1
  have hcb := wf'.sizeLt
  obtain ⟨x12, hw1⟩ : X64Ext (emitX64SlowLoad b .b8 d1.val.toUInt8 wf.baseReg off1 tl av1)
      (slowLoadPairBuf b d1.val.toUInt8 d2.val.toUInt8 wf.baseReg off1 off2 tl av1 av2) ∧
      CodeBufFixupsWf (emitX64SlowLoad b .b8 d1.val.toUInt8 wf.baseReg off1 tl av1) := by
    have g2 := X64DriverWalk.grew_emitX64SlowLoad
      (b₀ := emitX64SlowLoad b .b8 d1.val.toUInt8 wf.baseReg off1 tl av1)
      (emitX64SlowLoad b .b8 d1.val.toUInt8 wf.baseReg off1 tl av1) .b8 d2.val.toUInt8 wf.baseReg off2
      tl av2
    have g1 := X64DriverWalk.grew_emitX64SlowLoad (b₀ := b) b .b8 d1.val.toUInt8 wf.baseReg off1 tl av1
    have hlt : (slowLoadPairBuf b d1.val.toUInt8 d2.val.toUInt8 wf.baseReg off1 off2 tl av1
      av2).bytes.size < 2 ^ 32 := by omega
    have h1 := (g1.ext (Nat.lt_of_le_of_lt g2.le hlt) hw).2
    exact ⟨(g2.ext hlt h1).1, h1⟩
  -- the first load
  let op1 : IrOpView := .ldx .b8 d1.val.toUInt8 wf.baseReg off1
  have hs1 : (oneSlot ir.cfg st.vm.pc op1).getSlot st.vm.pc = op1 := oneSlot_get _ _ trivial
  have first := sim_ldx_oracle (H := H) (g := g) (n := n + 1) (w0 := false) (w1 := false)
    (ir := oneSlot ir.cfg st.vm.pc op1) hs1 hbase hcu (Nat.lt_succ_self _) hcold hI (by rwa [show n + 1 + 1 = n + 2 by omega]) hw wf'
    (x12.trans ext) T1 hat hT
  have first := first.imp_right fun h => h.resolve_right (funded
    (by rwa [show n + 1 + 1 = n + 2 by omega]) nonneg)
  cases h1 : st.vm.mem.loadWithCfg ir.cfg .b8 (st.vm.getReg wf.baseReg + sextInt64 off1.toInt) with
  | none =>
    right; left
    have hwn : st.getWin ws = none := by
      cases hw' : st.getWin ws with
      | none => rfl
      | some lw =>
        have := hit_loads hE hV hg hoff (by omega) lw hw'
        rw [h1] at this
        cases this
    rcases first with ⟨st', _, _, e, _⟩ | ⟨mt, k, -, run, stub, inv, fv⟩
    · rw [guest_ldx_fault hcu (Nat.lt_succ_self _) hcold hs1 h1] at e
      cases e
    · refine ⟨mt, k, ?_, run, stub, inv, fv⟩
      have h := guest_loadPair_fault1 (sys := sys) hcu hpc hcold hop hin hg hwn (by rw [e1]; exact h1)
      rw [e1] at h
      exact h
  | some v1 =>
    have ok1 := guest_ldx (sys := sys) hcu (Nat.lt_succ_self _) hcold hs1 h1
    rcases first with ⟨st', m1, k1, e, -, -, -, -, run1, bd1, at1, ⟨⟨HL1, hI1⟩, hk1, x1⟩, -⟩ |
      ⟨_, _, e, _⟩
    rotate_left
    · rw [ok1] at e
      cases e
    rw [ok1] at e
    cases e
    -- the second load
    have hreg : (wrote st d1.val.toUInt8 v1 (st.vm.pc + 1)).vm.getReg wf.baseReg =
        st.vm.getReg wf.baseReg := vmState_getReg_setReg_ne _ _ _ v1 hne.symm
    have hcu1 : ¬ (wrote st d1.val.toUInt8 v1 (st.vm.pc + 1)).vm.cu ≤ 0 := by
      have h := int64_sub_nat_toInt_exact st.vm.cu 1 (by omega)
      intro hle
      have h1 : (st.vm.cu - Int64.ofInt ((1 : Nat) : Int)).toInt ≤ 0 := Int64.le_iff_toInt_le.mp hle
      omega
    let op2 : IrOpView := .ldx .b8 d2.val.toUInt8 wf.baseReg off2
    have hs2 : (oneSlot ir.cfg (st.vm.pc + 1) op2).getSlot (st.vm.pc + 1) = op2 :=
      oneSlot_get _ _ trivial
    have second := sim_ldx_oracle (H := H) (g := g) (n := n) (w0 := false) (w1 := false)
      (st := wrote st d1.val.toUInt8 v1 (st.vm.pc + 1))
      (ir := oneSlot ir.cfg (st.vm.pc + 1) op2) hs2 hbase hcu1 (Nat.lt_succ_self _) rfl hI1 bd1 hw1
      wf' ext T2 at1 hT
    have nonneg' : 0 ≤ (m1.1.cpu.gpr.get x64Cu).toInt := by
      rw [hk1 x64Cu (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨by decide, by decide, Ne.symm (hostReg_ne_x64Cu d1)⟩)]
      exact nonneg
    have second := second.imp_right fun h => h.resolve_right (funded bd1 nonneg')
    cases h2 : st.vm.mem.loadWithCfg ir.cfg .b8 (st.vm.getReg wf.baseReg + sextInt64 off2.toInt) with
    | none =>
      right; right
      have hwn : st.getWin ws = none := by
        cases hw' : st.getWin ws with
        | none => rfl
        | some lw =>
          have := hit_loads hE hV hg (k := a0.toNat + 8) (off := off2.toInt) (by omega) (by omega)
            lw hw'
          rw [h2] at this
          cases this
      have h2' : (wrote st d1.val.toUInt8 v1 (st.vm.pc + 1)).vm.mem.loadWithCfg ir.cfg .b8
          ((wrote st d1.val.toUInt8 v1 (st.vm.pc + 1)).vm.getReg wf.baseReg + sextInt64 off2.toInt) =
          none := by rw [hreg]; exact h2
      obtain ⟨short, guest⟩ := guest_loadPair_fault2 (sys := sys) hcu hpc hcold hop hin hg hwn hfund
        (by rw [e1]; exact h1) h2
      rcases second with ⟨st', _, _, e, _⟩ | ⟨mt, k, -, run, stub, inv, fv⟩
      · rw [guest_ldx_fault hcu1 (Nat.lt_succ_self _) rfl hs2 h2'] at e
        cases e
      · rw [hreg] at stub fv
        refine ⟨v1, mt, k1 + k, short, wrote st d1.val.toUInt8 v1 (st.vm.pc + 1), guest,
          run1.trans run, ?_, rfl, inv, fv⟩
        rw [← cu_two]
        exact stub
    | some v2 =>
      left
      have h2' : (wrote st d1.val.toUInt8 v1 (st.vm.pc + 1)).vm.mem.loadWithCfg ir.cfg .b8
          ((wrote st d1.val.toUInt8 v1 (st.vm.pc + 1)).vm.getReg wf.baseReg + sextInt64 off2.toInt) =
          some v2 := by rw [hreg]; exact h2
      have ok2 := guest_ldx (sys := sys) hcu1 (Nat.lt_succ_self _) rfl hs2 h2'
      obtain ⟨short, guest⟩ := guest_winLoadPair (sys := sys) hcu hpc hcold hop hin hg hfund
        (by rw [e1]; exact h1) h2
        (fun lw hlw => Option.some.inj ((hit_loads hE hV hg hoff (by omega) lw hlw).symm.trans h1))
        (fun lw hlw => Option.some.inj ((hit_loads hE hV hg (k := a0.toNat + 8) (off := off2.toInt)
          (by omega) (by omega) lw hlw).symm.trans h2))
      rcases second with ⟨st', m2, k2, e, -, -, -, -, run2, bd2, at2, ⟨⟨HL2, hI2⟩, hk2, x2⟩, -⟩ |
        ⟨_, _, e, _⟩
      rotate_left
      · rw [ok2] at e
        cases e
      rw [ok2] at e
      cases e
      have w2 := wrote_two st d1.val.toUInt8 d2.val.toUInt8 v1 v2
      rw [← w2] at guest
      refine ⟨_, m2, k1 + k2, short, guest, by decide, rfl, cu_two _, ?_, rfl, run1.trans run2, bd2,
        at2, ⟨_, hI2⟩, (hk1.mono ?_).trans (hk2.mono ?_), fun x => (x2 x).trans (x1 x)⟩
      · simp [wrote, PackedIrState.setReg, VmState.setReg]
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h <;> simp [h]
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h <;> simp [h]

#trjitt_verify_axioms sim_slowLoadPair
end LazyRead
end Trjitt.Backend.X64OpSimWinMacro
