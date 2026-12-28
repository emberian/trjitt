import Trjitt.Backend.X64OpSimWinMacro
import Trjitt.Backend.X64OpSimRaw

/-!
# The pair macros outside a guarded slice

When a window guard misses, the slice runs again through the translation helpers. There
`winLoadPair64` and `winStorePair64` are two raw accesses, each with its own fault stub. The guest
has three outcomes: both accesses, a fault at the first, or the first access and a fault at the
second, one unit and one slot later. The first load may not write the base register, which the
second address is computed from.
-/

namespace Trjitt.Backend.X64OpSimWinMacro
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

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

/-- `SpanStep` for a span that may call the host. -/
def OSpanStep (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver a.profile env sys) (E : Effect) (img : ByteArray) (ir : PackedIrProg)
    (st : PackedIrState) (ms : X64Arch.MachineState) (g : HostSide) (c : Nat) (n : Int) (next off' : Nat) : Prop :=
  ∃ (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat) (short : Nat → VmState),
    stepPackedIr ir sys st = .contSpan (c - 1) st' short ∧ 1 < c ∧ st'.vm.pc = next ∧
    st'.vm.cu = st.vm.cu - Int64.ofInt (c : Int) ∧ st'.vm.regs.size = st.vm.regs.size ∧
    st'.coldMidBlock = false ∧ StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
    X64Boundary mt.1 st' n ∧ X64At a.profile.feat env.code.base img off' mt.1 ∧ E st ms.1 st' mt.1

/-- `MemTrap` at the second access of a pair: one slot ran before the fault. -/
def SpanTrap (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver a.profile env sys) (cfg : AgaveConfig) (L : X64Site) (top : Nat)
    (img : ByteArray) (ir : PackedIrProg) (st : PackedIrState) (ms : X64Arch.MachineState)
    (g : HostSide) (vm' : VmState) (addr : UInt64) (refund : Int) (F : Nat) : Prop :=
  ∃ (mt : X64Arch.MachineState) (k : Nat) (short : Nat → VmState) (st1 : PackedIrState),
    stepPackedIr ir sys st = .haltSpan 1 .accessViolation vm' short ∧
    StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
    FaultStubEntry a.profile.feat env.code.base img F refund vm' mt.1 ∧
    st1.vm.mem = vm'.mem ∧ (∃ HL', MemInv ver cfg a.profile.feat env HL' L top st1 mt.1) ∧
    env.faultVaddr mt.1.proc.mm.mem = addr.toBitVec

/-! ## Guest steps -/

section Guest

variable {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {wf : WinFact}
  {ws ws' cuT cuA r1 r2 r3 t : UInt8} {a0 a1 : UInt32} {off1 off2 : Int16} {d2 : UInt16}

/-- With a cached window both loads of the pair succeed. -/
theorem hit_loads (hE : WinExpectHolds st ws (.exact wf)) (hV : PackedIrStateValid st)
    (hg : ir.cfg.enableStackFrameGaps = false) {k : Nat} {off : Int}
    (ho : wf.minOff.toInt + (k : Int) = off) (hk : k + 8 ≤ wf.span.toNat) :
    ∀ lw, st.getWin ws = some lw →
      st.vm.mem.loadWithCfg ir.cfg .b8 (st.vm.getReg wf.baseReg + sextInt64 off) =
        some (readRegionBytes (getRegion st.vm.mem lw.region) .b8 (lw.hostOff + k)) := by
  intro lw hlw
  have hm := hE lw hlw
  exact (winFact_load_eq_loadWithCfg (cfg := ir.cfg) hg (getWin_valid hV hlw)
    ⟨hm.1, hm.2.1, hm.2.2.1⟩ k off ho (by rw [hm.2.2.1]; exact hk)).symm

theorem guest_loadPair_fault1
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .winLoadPair64 2 cuT cuA ws r1 r2 r3 a0 a1)
    (hin : ir.getSlot (st.vm.pc + 1) = .fastWinLoad ws' .b8 t wf.baseReg off2 d2)
    (hg : ir.cfg.enableStackFrameGaps = false) (hw : st.getWin ws = none)
    (h1 : st.vm.mem.loadWithCfg ir.cfg .b8
      (st.vm.getReg wf.baseReg + sextInt64 (off2.toInt - 8)) = none) :
    stepPackedIr ir sys st = .halt .accessViolation (loadFaultVm ir.cfg
      { st.vm with cu := st.vm.cu - 1 } .b8 (st.vm.getReg wf.baseReg + sextInt64 (off2.toInt - 8))) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  show stepMacroOp ir { st with coldMidBlock := false } .winLoadPair64 2 cuT cuA ws r1 r2 r3 a0 a1 = _
  have hgw : PackedIrState.getWin { st with coldMidBlock := false } ws = none := hw
  unfold stepMacroOp
  simp only [hg, Bool.false_eq_true, ↓reduceIte, hgw, hin, h1]

theorem guest_loadPair_fault2 {v1 : UInt64}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .winLoadPair64 2 cuT cuA ws r1 r2 r3 a0 a1)
    (hin : ir.getSlot (st.vm.pc + 1) = .fastWinLoad ws' .b8 t wf.baseReg off2 d2)
    (hg : ir.cfg.enableStackFrameGaps = false) (hw : st.getWin ws = none)
    (hfund : (2 : Int) ≤ st.vm.cu.toInt)
    (h1 : st.vm.mem.loadWithCfg ir.cfg .b8
      (st.vm.getReg wf.baseReg + sextInt64 (off2.toInt - 8)) = some v1)
    (h2 : st.vm.mem.loadWithCfg ir.cfg .b8
      (st.vm.getReg wf.baseReg + sextInt64 off2.toInt) = none) :
    ∃ short, stepPackedIr ir sys st = .haltSpan 1 .accessViolation (loadFaultVm ir.cfg
      { st.vm.setReg r1 v1 with cu := st.vm.cu - 2, pc := st.vm.pc + 1 } .b8
      (st.vm.getReg wf.baseReg + sextInt64 off2.toInt)) short := by
  have hf : ¬ st.vm.cu.toInt < 2 := by omega
  have hf' : ¬ st.vm.cu.toInt < ((1 + 1 : Nat) : Int) := by omega
  rw [stepPackedIr_hot hcu hpc hcold hop]
  show ∃ short, stepMacroOp ir { st with coldMidBlock := false } .winLoadPair64 2 cuT cuA ws r1 r2 r3
    a0 a1 = _
  have hgw : PackedIrState.getWin { st with coldMidBlock := false } ws = none := hw
  unfold stepMacroOp
  simp only [hg, Bool.false_eq_true, ↓reduceIte, hgw, hin, h1, h2, hf]
  unfold stepMacroFaultAt
  simp only [hf', ↓reduceIte]
  exact ⟨_, rfl⟩

/-- With a writable cached window a store of the pair succeeds. -/
theorem hit_store (hE : WinExpectHolds st ws (.exact wf)) (hV : PackedIrStateValid st)
    (hg : ir.cfg.enableStackFrameGaps = false) (hwr : wf.writable = true) {k : Nat} {off : Int}
    (ho : wf.minOff.toInt + (k : Int) = off) (hk : k + 8 ≤ wf.span.toNat) (v : UInt64) :
    ∀ lw, st.getWin ws = some lw →
      st.vm.mem.storeWithCfg ir.cfg .b8 (st.vm.getReg wf.baseReg + sextInt64 off) v =
        some (writeRegionBytes st.vm.mem lw.region (lw.hostOff + k) .b8 v) := by
  intro lw hlw
  have hm := hE lw hlw
  exact (winFact_store_eq_storeWithCfg (cfg := ir.cfg) hg (getWin_valid hV hlw)
    ⟨hm.1, hm.2.1, hm.2.2.1⟩ (hm.2.2.2.trans hwr) k off v ho (by rw [hm.2.2.1]; exact hk)).symm

theorem guest_storePair_fault1
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .winStorePair64 2 cuT cuA ws r1 r2 r3 a0 a1)
    (hin : ir.getSlot (st.vm.pc + 1) = .fastWinStoreReg ws' .b8 wf.baseReg t off2 d2)
    (hg : ir.cfg.enableStackFrameGaps = false) (hw : st.getWin ws = none)
    (h1 : st.vm.mem.storeWithCfg ir.cfg .b8
      (st.vm.getReg wf.baseReg + sextInt64 (off2.toInt - 8)) (st.vm.getReg r1) = none) :
    stepPackedIr ir sys st = .halt .accessViolation (storeFaultVm ir.cfg
      { st.vm with cu := st.vm.cu - 1 } .b8 (st.vm.getReg wf.baseReg + sextInt64 (off2.toInt - 8))) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  show stepMacroOp ir { st with coldMidBlock := false } .winStorePair64 2 cuT cuA ws r1 r2 r3 a0 a1 = _
  have hgw : PackedIrState.getWin { st with coldMidBlock := false } ws = none := hw
  unfold stepMacroOp
  simp only [hg, Bool.false_eq_true, ↓reduceIte, hgw]
  unfold stepWinStorePairCold
  simp only [hin, h1]

theorem guest_storePair_fault2 {m1 : GuestMem}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .macroOp .winStorePair64 2 cuT cuA ws r1 r2 r3 a0 a1)
    (hin : ir.getSlot (st.vm.pc + 1) = .fastWinStoreReg ws' .b8 wf.baseReg t off2 d2)
    (hg : ir.cfg.enableStackFrameGaps = false) (hw : st.getWin ws = none)
    (hfund : (2 : Int) ≤ st.vm.cu.toInt)
    (h1 : st.vm.mem.storeWithCfg ir.cfg .b8
      (st.vm.getReg wf.baseReg + sextInt64 (off2.toInt - 8)) (st.vm.getReg r1) = some m1)
    (h2 : m1.storeWithCfg ir.cfg .b8
      (st.vm.getReg wf.baseReg + sextInt64 off2.toInt) (st.vm.getReg r2) = none) :
    ∃ short, stepPackedIr ir sys st = .haltSpan 1 .accessViolation (storeFaultVm ir.cfg
      { st.vm with cu := st.vm.cu - 2, pc := st.vm.pc + 1, mem := m1 } .b8
      (st.vm.getReg wf.baseReg + sextInt64 off2.toInt)) short := by
  have hf : ¬ st.vm.cu.toInt < 2 := by omega
  have hf' : ¬ st.vm.cu.toInt < ((1 + 1 : Nat) : Int) := by omega
  rw [stepPackedIr_hot hcu hpc hcold hop]
  show ∃ short, stepMacroOp ir { st with coldMidBlock := false } .winStorePair64 2 cuT cuA ws r1 r2 r3
    a0 a1 = _
  have hgw : PackedIrState.getWin { st with coldMidBlock := false } ws = none := hw
  unfold stepMacroOp
  simp only [hg, Bool.false_eq_true, ↓reduceIte, hgw]
  unfold stepWinStorePairCold
  simp only [hin, h1, h2, hf, ↓reduceIte]
  unfold stepMacroFaultAt
  simp only [hf', ↓reduceIte]
  exact ⟨_, rfl⟩

end Guest

/-! ## `winLoadPair64` -/

section Slots

variable {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
  {H : HostCallContract ver a.profile env sys} {HL : HostLayout} {L : X64Site} {top : Nat} {n : Int}
  {st : PackedIrState} {ms : X64Arch.MachineState} {ir : PackedIrProg} {g : HostSide}
  {b cb : CodeBuf} {offs : Array UInt32} {tid tl av1 av2 : UInt32}

/-- The two raw loads, as emitted. -/
def slowLoadPairBuf (b : CodeBuf) (r1 r2 base : Sbpf.Reg) (off1 off2 : Int16) (tl av1 av2 : UInt32) :
    CodeBuf :=
  emitX64SlowLoad (emitX64SlowLoad b .b8 r1 base off1 tl av1) .b8 r2 base off2 tl av2

theorem noReload (b : CodeBuf) : reloadWindows b false true false false = b := rfl

theorem wrote_two (st : PackedIrState) (r1 r2 : Sbpf.Reg) (v1 v2 : UInt64) :
    wrote (wrote st r1 v1 (st.vm.pc + 1)) r2 v2 (st.vm.pc + 1 + 1) =
      pairLoaded st r1 r2 v1 v2 (st.vm.pc + 2) := by
  unfold pairLoaded
  rw [← cu_two]
  rfl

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
    (hI : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hfund : (2 : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + 2)) (hw : CodeBufFixupsWf b) (wf' : X64RelaxFixupsWf cb)
    (ext : X64Ext (slowLoadPairBuf b d1.val.toUInt8 d2.val.toUInt8 wf.baseReg off1 off2 tl av1 av2) cb)
    (T1 : Targets env cb offs tid tl av1) (T2 : Targets env cb offs tid tl av2)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hT : LoadsAt a H ir.cfg (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs offs[tl.toNat]!.toNat)) :
    OSpanStep a H (SlowEff ver ir.cfg a.profile.feat env L top [rax, rcx, hostReg d1, hostReg d2])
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
  have first := sim_ldx (H := H) (g := g) (n := n + 1) (w0 := false) (w1 := false)
    (ir := oneSlot ir.cfg st.vm.pc op1) hs1 hbase hcu (Nat.lt_succ_self _) hcold hI (by rwa [show n + 1 + 1 = n + 2 by omega]) hw wf'
    (x12.trans ext) T1 hat hT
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
    rcases first with ⟨st', m1, k1, e, -, -, -, -, run1, bd1, at1, ⟨⟨HL1, _, hI1⟩, hk1, x1⟩, -⟩ |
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
    have second := sim_ldx (H := H) (g := g) (n := n) (w0 := false) (w1 := false)
      (st := wrote st d1.val.toUInt8 v1 (st.vm.pc + 1))
      (ir := oneSlot ir.cfg (st.vm.pc + 1) op2) hs2 hbase hcu1 (Nat.lt_succ_self _) rfl hI1 bd1 hw1
      wf' ext T2 at1 hT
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
      rcases second with ⟨st', m2, k2, e, -, -, -, -, run2, bd2, at2, ⟨⟨HL2, _, hI2⟩, hk2, x2⟩, -⟩ |
        ⟨_, _, e, _⟩
      rotate_left
      · rw [ok2] at e
        cases e
      rw [ok2] at e
      cases e
      have w2 := wrote_two st d1.val.toUInt8 d2.val.toUInt8 v1 v2
      rw [← w2] at guest
      refine ⟨_, m2, k1 + k2, short, guest, by decide, rfl, cu_two _, ?_, rfl, run1.trans run2, bd2,
        at2, ⟨HL2, hI2⟩, (hk1.mono ?_).trans (hk2.mono ?_), (x2 5).trans (x1 5), (x2 6).trans (x1 6)⟩
      · simp [wrote, PackedIrState.setReg, VmState.setReg]
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h <;> simp [h]
      · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h <;> simp [h]

/-- What `emitX64Op` appends for `winLoadPair64` outside a guarded slice. -/
theorem emit_slowLoadPair {plan : MachPlan} {tk : EmitTasks} {pc : Nat} {paid : Int} {cuB : Nat} {w0 w1 : Bool}
    {redirect : Option (UInt32 × Bool)} {span cuT cuA ws ws' r1 r2 r3 t : UInt8} {a0 a1 : UInt32}
    {off1 off2 : Int16} {dt : UInt16} {base : Sbpf.Reg}
    (hin : ir.getSlot (pc + 1) = .fastWinLoad ws' .b8 t base off2 dt)
    (hoff1 : off2.toInt = off1.toInt + 8) :
    let s1 := (EmitState.mk tk b).allocFaultStub pc.toUInt32 (paid - (cuB + 1))
      .accessViolation 8 faultKindLoadAv
    let s2 := s1.1.allocFaultStub (pc + 1).toUInt32 (paid - (cuB + 2)) .accessViolation 8
      faultKindLoadAv
    (emitX64Op ir plan ⟨tk, b⟩ pc (.macroOp .winLoadPair64 span cuT cuA ws r1 r2 r3 a0 a1) paid cuB
      w0 w1 true redirect).cb =
      slowLoadPairBuf b r1 r2 base off1 off2 tk.targets.translateLoad s1.2 s2.2 := by
  have e : Int16.ofInt (off2.toInt - 8) = off1 := by
    rw [show off2.toInt - 8 = off1.toInt by omega]
    exact Int16.ofInt_toInt off1
  dsimp only
  unfold emitX64Op
  simp only [hin, e]
  rfl

/-! ## `winStorePair64` -/

/-- One raw store of the pair, as emitted: the debit of the rest of the block given back around the
    access. -/
def slowStoreBuf (b : CodeBuf) (n : Int) (base r : Sbpf.Reg) (off : Int16) (tl av : UInt32) :
    CodeBuf :=
  let cb := if n == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt n)
  let cb := emitX64SlowStoreReg cb .b8 base r off tl av
  if n == 0 then cb else emitAlu64ri32 cb .sub x64Cu (Int32.ofInt n)

theorem slowStoreBuf_eq (b : CodeBuf) (n : Int) (base r : Sbpf.Reg) (off : Int16) (tl av : UInt32) :
    slowStoreBuf b n base r off tl av =
      storeBuf b n .b8 base (Int32.ofInt off.toInt) (storeRegTail .b8 r) tl av false false := by
  unfold slowStoreBuf storeBuf
  dsimp only
  rw [slowStoreReg_eq]
  rfl

instance grew_slowStoreBuf {b₀ : CodeBuf} (b : CodeBuf) (n : Int) (base r : Sbpf.Reg) (off : Int16)
    (tl av : UInt32) [X64DriverWalk.Grew b₀ b] :
    X64DriverWalk.Grew b₀ (slowStoreBuf b n base r off tl av) := by
  unfold slowStoreBuf
  dsimp only
  infer_instance

/-- What `emitX64Op` appends for `winStorePair64` outside a guarded slice. -/
theorem emit_slowStorePair {plan : MachPlan} {tk : EmitTasks} {pc : Nat} {paid : Int} {cuB : Nat} {w0 w1 : Bool}
    {redirect : Option (UInt32 × Bool)} {span cuT cuA ws ws' r1 r2 r3 t : UInt8} {a0 a1 : UInt32}
    {off1 off2 : Int16} {dt : UInt16} {base : Sbpf.Reg}
    (hin : ir.getSlot (pc + 1) = .fastWinStoreReg ws' .b8 base t off2 dt)
    (hoff1 : off2.toInt = off1.toInt + 8) :
    let s1 := (EmitState.mk tk b).allocFaultStub pc.toUInt32 0 .accessViolation 8 faultKindStoreAv
    let s2 := s1.1.allocFaultStub (pc + 1).toUInt32 0 .accessViolation 8 faultKindStoreAv
    (emitX64Op ir plan ⟨tk, b⟩ pc (.macroOp .winStorePair64 span cuT cuA ws r1 r2 r3 a0 a1) paid cuB
      w0 w1 true redirect).cb =
      slowStoreBuf (slowStoreBuf b (paid - (cuB + 1)) base r1 off1
        tk.targets.translateStore s1.2) (paid - (cuB + 2)) base r2 off2
        tk.targets.translateStore s2.2 := by
  have e : Int16.ofInt (off2.toInt - 8) = off1 := by
    rw [show off2.toInt - 8 = off1.toInt by omega]
    exact Int16.ofInt_toInt off1
  dsimp only
  unfold emitX64Op
  simp only [hin, e]
  rfl

theorem stored_two (st : PackedIrState) (m1 m2 : GuestMem) :
    storedTo (storedTo st m1) m2 = pairStored st m2 (st.vm.pc + 2) := by
  unfold pairStored
  rw [← cu_two]
  rfl

theorem sim_slowStorePair {ws ws' cuT cuA r1 r2 r3 t : UInt8} {a0 a1 : UInt32}
    {off1 off2 : Int16} {dt : UInt16} {wf : WinFact} {n β : Int}
    (hop : ir.getSlot st.vm.pc = .macroOp .winStorePair64 2 cuT cuA ws r1 r2 r3 a0 a1)
    (hin : ir.getSlot (st.vm.pc + 1) = .fastWinStoreReg ws' .b8 wf.baseReg t off2 dt)
    (hg : ir.cfg.enableStackFrameGaps = false) (hV : PackedIrStateValid st)
    (hE : WinExpectHolds st ws (.exact wf)) (hwr : wf.writable = true)
    (hoff1 : off2.toInt = off1.toInt + 8)
    (hoff : wf.minOff.toInt + (a0.toNat : Int) = off1.toInt)
    (hspan : a0.toNat + 16 ≤ wf.span.toNat)
    (hbase : wf.baseReg.toNat < 11) (hr1 : r1.toNat < 11) (hr2 : r2.toNat < 11)
    (hI : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hfund : (2 : Int) ≤ st.vm.cu.toInt) (hn1 : (n + 1).natAbs < 2 ^ 31) (hn : n.natAbs < 2 ^ 31)
    (hrel : X64Boundary ms.1 st (n + 2 + β)) (hw : CodeBufFixupsWf b) (wf' : X64RelaxFixupsWf cb)
    (ext : X64Ext (slowStoreBuf (slowStoreBuf b (n + 1) wf.baseReg r1 off1 tl av1) n wf.baseReg r2
      off2 tl av2) cb)
    (T1 : Targets env cb offs tid tl av1) (T2 : Targets env cb offs tid tl av2)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hT : StoresAt a H ir.cfg (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs offs[tl.toNat]!.toNat)) :
    OSpanStep a H (SlowEff ver ir.cfg a.profile.feat env L top [rax, rcx, x64Cu])
        (finalizeX64CodeBuf cb offs tid).1 ir st ms g 2 (n + β) (st.vm.pc + 2)
        (x64RemapOff cb offs (slowStoreBuf (slowStoreBuf b (n + 1) wf.baseReg r1 off1 tl av1) n
          wf.baseReg r2 off2 tl av2).bytes.size) ∨
    MemTrap a H ir.cfg L top (finalizeX64CodeBuf cb offs tid).1 ir st ms g
      (storeFaultVm ir.cfg { st.vm with cu := st.vm.cu - 1 } .b8
        (st.vm.getReg wf.baseReg + sextInt64 off1.toInt))
      (st.vm.getReg wf.baseReg + sextInt64 off1.toInt) β
      (x64RemapOff cb offs offs[av1.toNat]!.toNat) ∨
    (∃ m1, SpanTrap a H ir.cfg L top (finalizeX64CodeBuf cb offs tid).1 ir st ms g
      (storeFaultVm ir.cfg { st.vm with cu := st.vm.cu - 2, pc := st.vm.pc + 1, mem := m1 } .b8
        (st.vm.getReg wf.baseReg + sextInt64 off2.toInt))
      (st.vm.getReg wf.baseReg + sextInt64 off2.toInt) β
      (x64RemapOff cb offs offs[av2.toNat]!.toNat)) ∨
    MemLost a H ir.cfg L top (finalizeX64CodeBuf cb offs tid).1 st ms g (β + 1)
      (x64RemapOff cb offs offs[av1.toNat]!.toNat) ∨
    (∃ m1, st.vm.mem.storeWithCfg ir.cfg .b8 (st.vm.getReg wf.baseReg + sextInt64 off1.toInt) (st.vm.getReg r1) = some m1 ∧
      MemLost a H ir.cfg L top (finalizeX64CodeBuf cb offs tid).1 (storedTo st m1) ms g (β + 1)
      (x64RemapOff cb offs offs[av2.toNat]!.toNat)) := by
  have e1 : off2.toInt - 8 = off1.toInt := by omega
  have hsz := ext.bytes.1
  have hcb := wf'.sizeLt
  have hlt : (slowStoreBuf (slowStoreBuf b (n + 1) wf.baseReg r1 off1 tl av1) n wf.baseReg r2 off2 tl
    av2).bytes.size < 2 ^ 32 := by omega
  have g1 := grew_slowStoreBuf (b₀ := b) b (n + 1) wf.baseReg r1 off1 tl av1
  have g2 := grew_slowStoreBuf (b₀ := slowStoreBuf b (n + 1) wf.baseReg r1 off1 tl av1)
    (slowStoreBuf b (n + 1) wf.baseReg r1 off1 tl av1) n wf.baseReg r2 off2 tl av2
  have hw1 := (g1.ext (Nat.lt_of_le_of_lt g2.le hlt) hw).2
  have x1 := (g2.ext hlt hw1).1.trans ext
  -- the first store
  let op1 : IrOpView := .stx .b8 wf.baseReg r1 off1
  have hs1 : (oneSlot ir.cfg st.vm.pc op1).getSlot st.vm.pc = op1 := oneSlot_get _ _ trivial
  have hrel1 : X64Boundary ms.1 st ((n + 1) + 1 + β) := by
    rwa [show (n + 1) + 1 + β = n + 2 + β by omega]
  have first := sim_stx (H := H) (g := g) (n := n + 1) (β := β) (w0 := false) (w1 := false)
    (ir := oneSlot ir.cfg st.vm.pc op1) hs1 hbase hr1 hn1 hcu (Nat.lt_succ_self _) hcold hI hrel1 hw wf'
    (by rw [← slowStoreBuf_eq]; exact x1) T1 hat hT
  rw [← slowStoreBuf_eq] at first
  rcases first with first | first | lost1
  case inr.inr => exact .inr (.inr (.inr (.inl lost1)))
  · obtain ⟨st', mA, k1, e, -, -, -, -, run1, bd1, at1, ⟨⟨HL1, hI1⟩, hk1, x51, x61⟩, -⟩ := first
    cases h1 : st.vm.mem.storeWithCfg ir.cfg .b8 (st.vm.getReg wf.baseReg + sextInt64 off1.toInt)
        (st.vm.getReg r1) with
    | none =>
      rw [guest_stx_fault hcu (Nat.lt_succ_self _) hcold hs1 h1] at e
      cases e
    | some m1 =>
      have ok1 := guest_stx (sys := sys) hcu (Nat.lt_succ_self _) hcold hs1 h1
      have hV1 : PackedIrStateValid (storedTo st m1) := (stepPackedIr_preserves_valid _ sys hV).1 ok1
      have hE1 : WinExpectHolds (storedTo st m1) ws (.exact wf) := hE
      rw [ok1] at e
      cases e
      have hcu1 : ¬ (storedTo st m1).vm.cu ≤ 0 := by
        have h := int64_sub_nat_toInt_exact st.vm.cu 1 (by omega)
        intro hle
        have h1 : (st.vm.cu - Int64.ofInt ((1 : Nat) : Int)).toInt ≤ 0 := Int64.le_iff_toInt_le.mp hle
        omega
      -- the second store
      let op2 : IrOpView := .stx .b8 wf.baseReg r2 off2
      have hs2 : (oneSlot ir.cfg (st.vm.pc + 1) op2).getSlot (st.vm.pc + 1) = op2 :=
        oneSlot_get _ _ trivial
      have bd1' : X64Boundary mA.1 (storedTo st m1) (n + 1 + β) := by
        rwa [show n + 1 + β = n + 1 + β from rfl] at bd1
      have second := sim_stx (H := H) (g := g) (n := n) (β := β) (w0 := false) (w1 := false)
        (st := storedTo st m1) (ir := oneSlot ir.cfg (st.vm.pc + 1) op2) hs2 hbase hr2 hn hcu1
        (Nat.lt_succ_self _) rfl hI1 bd1' hw1 wf' (by rw [← slowStoreBuf_eq]; exact ext) T2 at1 hT
      rw [← slowStoreBuf_eq] at second
      rcases second with second | second | lost2
      case inr.inr =>
        obtain ⟨mt, k2, r2, b2, l2, a2, i2⟩ := lost2
        exact .inr (.inr (.inr (.inr ⟨m1, rfl, mt, k1 + k2, run1.trans r2, b2, l2, a2, i2⟩)))
      · obtain ⟨st'', mB, k2, e2, -, -, -, -, run2, bd2, at2, ⟨inv2, hk2, x52, x62⟩, -⟩ := second
        cases h2 : m1.storeWithCfg ir.cfg .b8 (st.vm.getReg wf.baseReg + sextInt64 off2.toInt)
            (st.vm.getReg r2) with
        | none =>
          rw [guest_stx_fault hcu1 (Nat.lt_succ_self _) rfl hs2 h2] at e2
          cases e2
        | some m2 =>
          left
          have ok2 := guest_stx (sys := sys) (st := storedTo st m1) hcu1 (Nat.lt_succ_self _) rfl hs2 h2
          obtain ⟨short, guest⟩ := guest_winStorePair (sys := sys) hcu hpc hcold hop hin hg hfund
            (by rw [e1]; exact h1) h2
            (fun lw hlw => Option.some.inj
              ((hit_store hE hV hg hwr hoff (by omega) (st.vm.getReg r1) lw hlw).symm.trans h1))
            (fun lw hlw => Option.some.inj ((hit_store hE1 hV1 hg hwr (k := a0.toNat + 8)
              (off := off2.toInt) (by omega) (by omega) (st.vm.getReg r2) lw hlw).symm.trans h2))
          rw [ok2] at e2
          cases e2
          rw [← stored_two st m1 m2] at guest
          exact ⟨_, mB, k1 + k2, short, guest, by decide, rfl, cu_two _, rfl, rfl, run1.trans run2, bd2,
            at2, inv2, hk1.trans hk2, x52.trans x51, x62.trans x61⟩
      · obtain ⟨mt, k2, e2, run2, stub, inv, fv⟩ := second
        cases h2 : m1.storeWithCfg ir.cfg .b8 (st.vm.getReg wf.baseReg + sextInt64 off2.toInt)
            (st.vm.getReg r2) with
        | some m2 =>
          rw [guest_stx hcu1 (Nat.lt_succ_self _) rfl hs2 h2] at e2
          cases e2
        | none =>
          right; right; left
          have hwn : st.getWin ws = none := by
            cases hw' : st.getWin ws with
            | none => rfl
            | some lw =>
              have := hit_store hE1 hV1 hg hwr (k := a0.toNat + 8) (off := off2.toInt) (by omega)
                (by omega) (st.vm.getReg r2) lw hw'
              have h2'' : (storedTo st m1).vm.mem.storeWithCfg ir.cfg .b8
                ((storedTo st m1).vm.getReg wf.baseReg + sextInt64 off2.toInt) (st.vm.getReg r2) = none := h2
              rw [h2''] at this
              cases this
          obtain ⟨short, guest⟩ := guest_storePair_fault2 (sys := sys) hcu hpc hcold hop hin hg hwn hfund
            (by rw [e1]; exact h1) h2
          refine ⟨m1, mt, k1 + k2, short, storedTo st m1, guest, run1.trans run2, ?_, rfl, inv, fv⟩
          rw [← cu_two]
          exact stub
  · obtain ⟨mt, k, e, run, stub, inv, fv⟩ := first
    cases h1 : st.vm.mem.storeWithCfg ir.cfg .b8 (st.vm.getReg wf.baseReg + sextInt64 off1.toInt)
        (st.vm.getReg r1) with
    | some m1 =>
      rw [guest_stx hcu (Nat.lt_succ_self _) hcold hs1 h1] at e
      cases e
    | none =>
      right; left
      have hwn : st.getWin ws = none := by
        cases hw' : st.getWin ws with
        | none => rfl
        | some lw =>
          have := hit_store hE hV hg hwr hoff (by omega) (st.vm.getReg r1) lw hw'
          rw [h1] at this
          cases this
      refine ⟨mt, k, ?_, run, stub, inv, fv⟩
      have h := guest_storePair_fault1 (sys := sys) hcu hpc hcold hop hin hg hwn
        (by rw [e1]; exact h1)
      rw [e1] at h
      exact h

end Slots

#trjitt_verify_axioms emit_slowLoadPair
#trjitt_verify_axioms emit_slowStorePair
#trjitt_verify_axioms sim_slowLoadPair
#trjitt_verify_axioms sim_slowStorePair

end Trjitt.Backend.X64OpSimWinMacro
