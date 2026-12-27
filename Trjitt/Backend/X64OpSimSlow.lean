import Trjitt.Backend.X64SlowExec
import Trjitt.Backend.X64LoadHelperProofs

/-!
# `ldx`, `stx` and `stImm` as slots

A slow access calls `translateLoad` or `translateStore`. `LoadsAt` and `StoresAt` state what the
code at such a label does, for every entry state; the helper theorems establish them for the
production image. `sim_slowLoad` and `sim_slowStore` are the whole slot over them: either the
guest accepts the access and the slot is a step to the next block-interior boundary, or the guest
faults and the host stands at the slot's fault stub with the same registers and memory, the
faulting address in `ctx.fault_vaddr`.

Stores run on the oracle machine, since a copy-on-write store calls the host. A host callback may
move ext regions, so the layout after a store is existential.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64OpSimSlow

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64OpSimTrap (FaultStubEntry)
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64StoreFault Trjitt.Backend.X64SlowSite
open Trjitt.Backend.X64OpSimMem Trjitt.Backend.X64SlowExec
open Trjitt.Backend.X64Lazy (memLoadWidth memStoreWidth)
open Trjitt.Backend.Arm64SliceSim (wrote stepPackedIr_hot)

/-- Runs of the oracle machine from `s` that keep the host side, whatever it is. -/
abbrev Reach (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {tables : HostLayout → GuestMem → Prop}
    (H : HostCallContract ver a.profile env sys tables) := X64Arch.OReach a H

theorem oreach_of_exec {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {tables : HostLayout → GuestMem → Prop}
    {H : HostCallContract ver a.profile env sys tables} {s : State} {P : State → Prop}
    (h : ExecReach a.profile s P) : Reach a H s P := by
  intro g pos
  obtain ⟨k, t, hs, hp⟩ := X64Adequacy.X64Arch.of_execReach a h pos
  exact ⟨k, (t, g), X64Arch.stepN_oracle_of_machine a H g hs, hp, rfl⟩

/-- The leading probe can return directly on any covering physical row. -/
def FastLoadHit (L : HostLayout) (addr : UInt64) (width : Nat) : Prop :=
  ∃ i, i < L.count ∧ (L.ext i).vmAddr.toNat ≤ addr.toNat ∧
    addr.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat

/-- `hit` is the eager specialization. For a lazy miss past the leading probe,
    `resolve` records one FAULT_LOAD_AV callback even below zero,
    with a retry only on success. All paths preserve the low halves of all sixteen XMM registers. -/
structure LoadsAt (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {tables : HostLayout → GuestMem → Prop}
    (H : HostCallContract ver a.profile env sys tables) (cfg : AgaveConfig) (img : ByteArray) (T : Nat) :
    Prop where
  gaps : cfg.enableStackFrameGaps = false
  hit :
    ∀ (HL : HostLayout) (m : GuestMem) (s : State) (hi top : Nat) (w : MemWidth) (addr v : UInt64),
      m.loadWithCfg cfg w addr = some v →
      Entry a.profile.feat env s hi w.bytes.toNat → hi + 8 ≤ top →
      s.cpu.rip = Addr.add env.code.base T → s.cpu.gpr.get rax = addr.toBitVec →
      CodeBuf.LoadedX64 a.profile.feat s env.code.base img →
      GuestMapped ver a.profile.feat env HL m s →
      ExecReach a.profile s (fun s' => ∃ res, Returned a.profile.feat env hi top s res s' ∧
        s'.cpu.vec = s.cpu.vec ∧
        (∀ (feat : Features) (pk : BitVec 32) (acc : Access) (x : Addr),
          s'.proc.mm.mem.check feat pk acc x = s.proc.mm.mem.check feat pk acc x) ∧
        LoadTranslated ver a.profile.feat cfg env HL m w addr res s')
  resolve :
    ∀ (HL : HostLayout) (m : GuestMem) (s : State) (hi top width : Nat) (addr : UInt64),
      232 ≤ hi →
      Entry a.profile.feat env s hi width → CallbackReady a.profile.feat env hi top s →
      s.cpu.rip = Addr.add env.code.base T → s.cpu.gpr.get rax = addr.toBitVec →
      CodeBuf.LoadedX64 a.profile.feat s env.code.base img →
      GuestMapped ver a.profile.feat env HL m s tables → HL.Servable a.profile.feat env m s →
      HelperRun a H s False (FastLoadHit HL addr width) (LoadNeedsHost HL m addr width)
        (fun u => LoadFaultEntry ver a.profile.feat env HL m addr width (s.cpu.gpr.get r15) u tables)
        (fun r => r.cpu.rip = Addr.add env.code.base (T + (extFastBytes false).length) ∧ r.cpu.gpr = s.cpu.gpr ∧
          TablesHold ver cfg env top r.proc.mm.mem ∧
          ∃ J, GuestMapped ver a.profile.feat env J m r tables ∧ J.LoadHit m addr width)
        (fun s' => ∃ HL' res, Returned a.profile.feat env hi top s res s' ∧
        (∀ x : Fin 16, xmmLo s' x = xmmLo s x) ∧
        HL'.flatPtr = HL.flatPtr ∧ HL'.Servable a.profile.feat env m s' ∧
        GuestMapped ver a.profile.feat env HL' m s' tables ∧
        (TablesHold ver cfg env top s.proc.mm.mem → TablesHold ver cfg env top s'.proc.mm.mem) ∧
        (LoadOut HL' m addr width res ∧
          ∀ w : MemWidth, width = w.bytes.toNat → LoadTranslated ver a.profile.feat cfg env HL' m w addr res s' tables))

section LoadResults
variable {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
  {tables : HostLayout → GuestMem → Prop} {H : HostCallContract ver a.profile env sys tables}
  {cfg : AgaveConfig} {img : ByteArray} {T : Nat}

/-- At the compiled label the fast lookup can win before the lazy search.
    A lazy miss invokes the host even when the block has prepaid its suffix. -/
theorem LoadsAt.miss (h : LoadsAt a H cfg img T)
    {HL : HostLayout} {m : GuestMem} {s : State} {hi top width : Nat} {addr : UInt64}
    (room : 232 ≤ hi) (E : Entry a.profile.feat env s hi width)
    (C : CallbackReady a.profile.feat env hi top s)
    (rip : s.cpu.rip = Addr.add env.code.base T) (ax : s.cpu.gpr.get rax = addr.toBitVec)
    (code : CodeBuf.LoadedX64 a.profile.feat s env.code.base img)
    (hm : GuestMapped ver a.profile.feat env HL m s tables) (sv : HL.Servable a.profile.feat env m s)
    (fast : ¬ FastLoadHit HL addr width) (need : LoadNeedsHost HL m addr width) :
    ExecReach a.profile s
      (OneFault a H (fun u => LoadFaultEntry ver a.profile.feat env HL m addr width (s.cpu.gpr.get r15) u tables)
        (fun r => r.cpu.rip = Addr.add env.code.base (T + (extFastBytes false).length) ∧ r.cpu.gpr = s.cpu.gpr ∧
          TablesHold ver cfg env top r.proc.mm.mem ∧
          ∃ J, GuestMapped ver a.profile.feat env J m r tables ∧ J.LoadHit m addr width)
        (fun t => ∃ res, Returned a.profile.feat env hi top s res t)) := by
  have run := h.resolve HL m s hi top width addr room E C rip ax code hm sv
  refine (run.single fast need id).mono ?_
  rintro u ⟨req, atCall, call⟩
  refine ⟨req, atCall, fun g => ?_⟩
  obtain ⟨t, step, tail⟩ := call g
  refine ⟨t, step, ?_⟩
  rcases tail with ⟨ok, served⟩ | ⟨err, failed⟩
  · exact .inl ⟨ok, served.mono fun _ h => ⟨h.1, h.2.mono fun _ ⟨_, res, ret, _⟩ => ⟨res, ret⟩⟩⟩
  · exact .inr ⟨err, failed.mono fun _ ⟨zero, _, res, ret, _⟩ => ⟨zero, res, ret⟩⟩

open X64HostOracle.LazyWitness in
/-- The checked deferred byte has no fast escape. A length update makes
    the same address a fast hit and rules out another host request. -/
theorem lazy_miss_example :
    let L := byteLayout
    let J := L.openRow (fun _ => 1) 0
    ¬ FastLoadHit L 0x400001000 1 ∧ LoadNeedsHost L byteMem 0x400001000 1 ∧
    FastLoadHit J 0x400001000 1 ∧ ¬ LoadNeedsHost J byteMem 0x400001000 1 := by
  obtain ⟨T, ok, cand, shut, flat⟩ := byte_ready
  obtain ⟨need, _, _, _, _, hit, _⟩ := openLazyEntry_loadHit T ok (by decide) flat cand shut
  refine ⟨?_, need, ⟨0, by decide, by decide, by decide⟩, not_loadNeedsHost_of_loadHit hit⟩
  rintro ⟨i, hi, _, fits⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  exact absurd fits (by decide)

#trjitt_verify_axioms LoadsAt.miss
#trjitt_verify_axioms lazy_miss_example

/-- Bulk probes only need the returned window, and can fall back on a miss. -/
theorem LoadsAt.run (h : LoadsAt a H cfg img T) :
    ∀ (HL : HostLayout) (m : GuestMem) (s : State) (hi top width : Nat) (addr : UInt64),
      232 ≤ hi →
      Entry a.profile.feat env s hi width → CallbackReady a.profile.feat env hi top s →
      s.cpu.rip = Addr.add env.code.base T → s.cpu.gpr.get rax = addr.toBitVec →
      CodeBuf.LoadedX64 a.profile.feat s env.code.base img →
      GuestMapped ver a.profile.feat env HL m s tables → HL.Servable a.profile.feat env m s →
      Reach a H s (fun s' => ∃ HL' res, Returned a.profile.feat env hi top s res s' ∧
        (∀ x : Fin 16, xmmLo s' x = xmmLo s x) ∧
        HL'.flatPtr = HL.flatPtr ∧ HL'.Servable a.profile.feat env m s' ∧
        GuestMapped ver a.profile.feat env HL' m s' tables ∧
        (TablesHold ver cfg env top s.proc.mm.mem → TablesHold ver cfg env top s'.proc.mm.mem) ∧
        (LoadOut HL' m addr width res ∨ (res = 0 ∧ (s.cpu.gpr.get r15).toInt < 0))) := by
  intro HL m s hi top width addr room E C rip ax code hm sv
  refine X64Arch.OReach.mono (h.resolve HL m s hi top width addr room E C rip ax code hm sv).reach ?_
  rintro u ⟨L, res, ret, xmm, flat, srv, mapped, tbl, out⟩
  exact ⟨L, res, ret, xmm, flat, srv, mapped, tbl, .inl out.1⟩

/-- The block debit includes a possibly unexecuted suffix. No sign
assumption on the saved meter is needed to translate a scalar load. -/
theorem LoadsAt.translated (h : LoadsAt a H cfg img T) :
    ∀ (HL : HostLayout) (m : GuestMem) (s : State) (hi top : Nat) (w : MemWidth) (addr : UInt64),
      232 ≤ hi →
      Entry a.profile.feat env s hi w.bytes.toNat → CallbackReady a.profile.feat env hi top s →
      s.cpu.rip = Addr.add env.code.base T → s.cpu.gpr.get rax = addr.toBitVec →
      CodeBuf.LoadedX64 a.profile.feat s env.code.base img →
      GuestMapped ver a.profile.feat env HL m s tables → HL.Servable a.profile.feat env m s →
      Reach a H s (fun s' => ∃ HL' res, Returned a.profile.feat env hi top s res s' ∧
        (∀ x : Fin 16, xmmLo s' x = xmmLo s x) ∧
        HL'.flatPtr = HL.flatPtr ∧ HL'.Servable a.profile.feat env m s' ∧
        GuestMapped ver a.profile.feat env HL' m s' tables ∧
        (TablesHold ver cfg env top s.proc.mm.mem → TablesHold ver cfg env top s'.proc.mm.mem) ∧
        LoadTranslated ver a.profile.feat cfg env HL' m w addr res s' tables) := by
  intro HL m s hi top w addr room E C rip ax code hm sv
  refine X64Arch.OReach.mono (h.resolve HL m s hi top _ addr room E C rip ax code hm sv).reach ?_
  rintro u ⟨L, res, ret, xmm, flat, srv, mapped, tbl, out⟩
  exact ⟨L, res, ret, xmm, flat, srv, mapped, tbl, out.2 w rfl⟩

#trjitt_verify_axioms LoadsAt.translated

/-- Compatibility with callers that allow a low-meter exit. -/
theorem LoadsAt.scalar (h : LoadsAt a H cfg img T) :
    ∀ (HL : HostLayout) (m : GuestMem) (s : State) (hi top : Nat) (w : MemWidth) (addr : UInt64),
      232 ≤ hi →
      Entry a.profile.feat env s hi w.bytes.toNat → CallbackReady a.profile.feat env hi top s →
      s.cpu.rip = Addr.add env.code.base T → s.cpu.gpr.get rax = addr.toBitVec →
      CodeBuf.LoadedX64 a.profile.feat s env.code.base img →
      GuestMapped ver a.profile.feat env HL m s tables → HL.Servable a.profile.feat env m s →
      Reach a H s (fun s' => ∃ HL' res, Returned a.profile.feat env hi top s res s' ∧
        (∀ x : Fin 16, xmmLo s' x = xmmLo s x) ∧
        HL'.flatPtr = HL.flatPtr ∧ HL'.Servable a.profile.feat env m s' ∧
        GuestMapped ver a.profile.feat env HL' m s' tables ∧
        (TablesHold ver cfg env top s.proc.mm.mem → TablesHold ver cfg env top s'.proc.mm.mem) ∧
        (LoadTranslated ver a.profile.feat cfg env HL' m w addr res s' tables ∨
          (res = 0 ∧ (s.cpu.gpr.get r15).toInt < 0))) := by
  intro HL m s hi top w addr room E C rip ax code hm sv
  refine X64Arch.OReach.mono (h.resolve HL m s hi top _ addr room E C rip ax code hm sv).reach ?_
  rintro u ⟨L, res, ret, xmm, flat, srv, mapped, tbl, out⟩
  exact ⟨L, res, ret, xmm, flat, srv, mapped, tbl, .inl (out.2 w rfl)⟩

#trjitt_verify_axioms LoadsAt.scalar
end LoadResults

/-- The code at image offset `T` translates store addresses, calling the host when it must. With the meter below 0 it
    may refuse instead. -/
def StoresAt (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver a.profile env sys) (cfg : AgaveConfig) (img : ByteArray) (T : Nat) :
    Prop :=
  ∀ (HL : HostLayout) (m : GuestMem) (s : State) (hi top : Nat) (w : MemWidth) (addr v : UInt64),
    Entry a.profile.feat env s hi w.bytes.toNat → CallbackReady a.profile.feat env hi top s →
    s.cpu.rip = Addr.add env.code.base T → s.cpu.gpr.get rax = addr.toBitVec →
    CodeBuf.LoadedX64 a.profile.feat s env.code.base img →
    GuestMapped ver a.profile.feat env HL m s → HL.Servable a.profile.feat env m s →
    TablesHold ver cfg env top s.proc.mm.mem →
    Reach a H s (fun s' => ∃ HL' res, Returned a.profile.feat env hi top s res s' ∧
      (StoreTranslated ver a.profile.feat cfg env HL HL' m w addr v res s s' ∨
        StoreRefused ver a.profile.feat env HL HL' m res s s') ∧
      TablesHold ver cfg env top s'.proc.mm.mem)

/-- One guest step from `st` matched on the oracle machine with host side `g`: `SlotStep` for a slot
    that may call the host. A store-fault callback keeps the host side. -/
def OSlotStep (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler} {policy : HostLayout → GuestMem → Prop}
    (H : HostCallContract ver a.profile env sys policy) (E : Effect) (img : ByteArray) (ir : PackedIrProg)
    (st : PackedIrState) (ms : X64Arch.MachineState) (g : HostSide) (n : Int) (next off' : Nat) : Prop :=
  ∃ (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat),
    stepPackedIr ir sys st = .cont st' ∧ st'.vm.pc = next ∧ st'.vm.cu = st.vm.cu - 1 ∧
    st'.vm.regs.size = st.vm.regs.size ∧ st'.coldMidBlock = false ∧
    StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧ X64Boundary mt.1 st' n ∧
    X64At a.profile.feat env.code.base img off' mt.1 ∧ E st ms.1 st' mt.1

/-- A slot that never calls the host is one on the oracle machine. -/
theorem OSlotStep.of_slotStep {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {H : HostCallContract ver a.profile env sys} {E : Effect} {img : ByteArray} {ir : PackedIrProg}
    {st : PackedIrState} {ms : X64Arch.MachineState} {g : HostSide}
    {n : Int} {next off' : Nat} (h : SlotStep a E env.code.base img ir sys st ms n next off') :
    OSlotStep a H E img ir st ms g n next off' := by
  obtain ⟨st', mt, k, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨st', mt, k, h1, h2, h3, h4, h5, X64Arch.stepN_oracle_of_machine a H g h6, h7⟩

/-- The effect of a slow access: the invariant under the layout then in force, every register
    outside `rs`, and the low halves of `xmm5` and `xmm6`, where slices spill their windows. -/
def SlowEff (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv) (L : X64Site)
    (top : Nat) (rs : List X64Reg) : Effect := fun _ s st' t =>
  (∃ HL', MemInv ver cfg feat env HL' L top st' t) ∧ Keep rs s.cpu.gpr t.cpu.gpr ∧
  xmmLo t 5 = xmmLo s 5 ∧ xmmLo t 6 = xmmLo s 6

/-- The effect of a slow load, which calls no host: the layout and every vector register stay. -/
def LoadEff (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv) (HL : HostLayout) (L : X64Site)
    (top : Nat) (rs : List X64Reg) : Effect := fun _ s st' t =>
  MemInv ver cfg feat env HL L top st' t ∧ Keep rs s.cpu.gpr t.cpu.gpr ∧ t.cpu.vec = s.cpu.vec

/-- **A faulting access.** The guest halts with an access violation and the host reaches the
    slot's fault stub at image offset `F` in at least one step, with the invariant intact, `refund`
    units of the block debit outstanding and the faulting address in `ctx.fault_vaddr`. -/
def MemTrap (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler} {policy : HostLayout → GuestMem → Prop}
    (H : HostCallContract ver a.profile env sys policy) (cfg : AgaveConfig) (L : X64Site) (top : Nat)
    (img : ByteArray) (ir : PackedIrProg) (st : PackedIrState) (ms : X64Arch.MachineState)
    (g : HostSide) (vm' : VmState) (addr : UInt64) (refund : Int) (F : Nat) : Prop :=
  ∃ (mt : X64Arch.MachineState) (k : Nat),
    stepPackedIr ir sys st = .halt .accessViolation vm' ∧ StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
    FaultStubEntry a.profile.feat env.code.base img F refund vm' mt.1 ∧
    (∃ HL', MemInv ver cfg a.profile.feat env HL' L top st mt.1 policy) ∧
    env.faultVaddr mt.1.proc.mm.mem = addr.toBitVec

/-- **A refused store.** The helper saw the meter below 0 and returned `0`, so the host jumped to
    the slot's fault stub with the meter still below 0 and the state before the slot intact. -/
def MemLost (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler} {policy : HostLayout → GuestMem → Prop}
    (H : HostCallContract ver a.profile env sys policy) (cfg : AgaveConfig) (L : X64Site) (top : Nat)
    (img : ByteArray) (st : PackedIrState) (ms : X64Arch.MachineState)
    (g : HostSide) (d : Int) (F : Nat) : Prop :=
  ∃ (mt : X64Arch.MachineState) (k : Nat),
    StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
    X64Boundary mt.1 st d ∧ (mt.1.cpu.gpr.get x64Cu).toInt < 0 ∧
    X64At a.profile.feat env.code.base img F mt.1 ∧
    (∃ HL', MemInv ver cfg a.profile.feat env HL' L top st mt.1 policy)

section Guest

variable {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}

theorem sext_off (off : Int16) : sext32To64 (Int32.ofInt off.toInt) = sextInt64 off.toInt := by
  apply UInt64.toBitVec_inj.mp
  rw [sext32To64_toBitVec, int32_ofInt16_sext64]
  rfl

theorem guestAddr_off (st : PackedIrState) (src : Sbpf.Reg) (off : Int16) :
    guestAddr st src (Int32.ofInt off.toInt) = st.vm.getReg src + sextInt64 off.toInt := by
  unfold guestAddr; rw [sext_off]

theorem guest_ldx {w : MemWidth} {dst src : Sbpf.Reg} {off : Int16} {v : UInt64}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .ldx w dst src off)
    (h : st.vm.mem.loadWithCfg ir.cfg w (st.vm.getReg src + sextInt64 off.toInt) = some v) :
    stepPackedIr ir sys st = .cont (wrote st dst v (st.vm.pc + 1)) := by
  have h' : GuestMem.loadWithCfg ir.cfg st.vm.mem w
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src + sextInt64 off.toInt) = some v := h
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, h', IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_ldx_fault {w : MemWidth} {dst src : Sbpf.Reg} {off : Int16}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .ldx w dst src off)
    (h : st.vm.mem.loadWithCfg ir.cfg w (st.vm.getReg src + sextInt64 off.toInt) = none) :
    stepPackedIr ir sys st = .halt .accessViolation (loadFaultVm ir.cfg
      { st.vm with cu := st.vm.cu - 1 } w (st.vm.getReg src + sextInt64 off.toInt)) := by
  have h' : GuestMem.loadWithCfg ir.cfg st.vm.mem w
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src + sextInt64 off.toInt) = none := h
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, h']
  rfl

theorem guest_stx {w : MemWidth} {dst src : Sbpf.Reg} {off : Int16} {m' : GuestMem}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .stx w dst src off)
    (h : st.vm.mem.storeWithCfg ir.cfg w (st.vm.getReg dst + sextInt64 off.toInt)
      (st.vm.getReg src) = some m') :
    stepPackedIr ir sys st = .cont (storedTo st m') := by
  have h' : GuestMem.storeWithCfg ir.cfg st.vm.mem w
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst + sextInt64 off.toInt)
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src) = some m' := h
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, h', IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_stx_fault {w : MemWidth} {dst src : Sbpf.Reg} {off : Int16}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .stx w dst src off)
    (h : st.vm.mem.storeWithCfg ir.cfg w (st.vm.getReg dst + sextInt64 off.toInt)
      (st.vm.getReg src) = none) :
    stepPackedIr ir sys st = .halt .accessViolation (storeFaultVm ir.cfg
      { st.vm with cu := st.vm.cu - 1 } w (st.vm.getReg dst + sextInt64 off.toInt)) := by
  have h' : GuestMem.storeWithCfg ir.cfg st.vm.mem w
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst + sextInt64 off.toInt)
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src) = none := h
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, h']
  rfl

theorem guest_stImm {w : MemWidth} {dst : Sbpf.Reg} {off : Int16} {imm : Int32} {m' : GuestMem}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .stImm w dst off imm)
    (h : st.vm.mem.storeWithCfg ir.cfg w (st.vm.getReg dst + sextInt64 off.toInt)
      (sext32To64 imm) = some m') :
    stepPackedIr ir sys st = .cont (storedTo st m') := by
  have h' : GuestMem.storeWithCfg ir.cfg st.vm.mem w
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst + sextInt64 off.toInt)
      (sext32To64 imm) = some m' := h
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, h', IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_stImm_fault {w : MemWidth} {dst : Sbpf.Reg} {off : Int16} {imm : Int32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .stImm w dst off imm)
    (h : st.vm.mem.storeWithCfg ir.cfg w (st.vm.getReg dst + sextInt64 off.toInt)
      (sext32To64 imm) = none) :
    stepPackedIr ir sys st = .halt .accessViolation (storeFaultVm ir.cfg
      { st.vm with cu := st.vm.cu - 1 } w (st.vm.getReg dst + sextInt64 off.toInt)) := by
  have h' : GuestMem.storeWithCfg ir.cfg st.vm.mem w
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst + sextInt64 off.toInt)
      (sext32To64 imm) = none := h
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, h']
  rfl

end Guest

/-! ## The access, over whatever the helper does -/

section Access

variable {a : X64Arch} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {sys : SyscallHandler}
  {H : HostCallContract ver a.profile env sys} {HL : HostLayout} {L : X64Site} {top : Nat}
  {st : PackedIrState} {ms : X64Arch.MachineState} {img : ByteArray} {ir : PackedIrProg}
  {g : HostSide}

/-- What the emission of one slow access gives in the final image, with its call resolved to the
    helper at `T` and its fault jump to the stub at `F`. -/
structure Placed (env : HostEnv) (img : ByteArray) (off Hd T F : Nat) (w : MemWidth)
    (src : Sbpf.Reg) (disp : Int32) (tail : List Byte) : Prop where
  site : SiteAt img off Hd T F (headBytes w src disp) tail
  len  : img.size ≤ env.code.len
  size : img.size < 2 ^ 31
  tIn  : T < img.size
  fIn  : F < img.size

theorem xmmLo_of_vec {s t : State} (h : t.cpu.vec = s.cpu.vec) (x : Fin 16) :
    xmmLo t x = xmmLo s x := by unfold xmmLo; rw [h]

theorem keep_mem {rs rs' : List X64Reg} {g g' : Gprs} (h : Keep rs g g') (hs : ∀ r ∈ rs, r ∈ rs') :
    Keep rs' g g' := h.mono hs

/-- `Returned` for a table range outside the native stack is `Returned` for every table range. -/
theorem returned_anyTop {feat : Features} {hi top' : Nat} {s s' : State} {res : BitVec 64}
    (h : Returned feat env hi env.stack.len s res s') : Returned feat env hi top' s res s' :=
  { h with frames := fun a h1 h2 _ => h.frames a h1 h2 (by unfold TableBytes; omega) }

/-- **Load, to the return of the helper**, on a load accepted by the guest. -/
theorem load_back {w : MemWidth} {src : Sbpf.Reg} {disp : Int32} {tail : List Byte}
    {off Hd T F : Nat} {n : Int} {hi : Nat} {v : UInt64} (hsrc : src.toNat < 11)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st n)
    (hhi : ms.1.cpu.gpr.get rsp = Addr.add env.stack.base hi) (hroom : helperRoom ≤ hi)
    (hle : hi ≤ top) (hat : X64At a.profile.feat env.code.base img off ms.1)
    (P : Placed env img off Hd T F w src disp tail) (hT : LoadsAt a H cfg img T)
    (hl : st.vm.mem.loadWithCfg cfg w (guestAddr st src disp) = some v) :
    ExecReach a.profile ms.1 (fun s' => ∃ res,
      Back a.profile.feat ver cfg env HL L top hi (off + Hd + 5) st img (guestAddr st src disp) res
        ms.1 s' ∧
      LoadTranslated ver a.profile.feat cfg env HL st.vm.mem w (guestAddr st src disp) res s' ∧
      s'.cpu.vec = ms.1.cpu.vec) := by
  have hroom' := hroom
  unfold helperRoom at hroom'
  have htop := hI.topIn
  refine ExecReach.trans (site_call (st := st) hsrc hI hrel hhi hroom hle hat.1 hat.2 P.len
    P.size P.tIn P.site) fun s1 A => ?_
  refine ExecReach.mono (hT.hit HL st.vm.mem s1 (hi - 16) env.stack.len w _ v hl A.entry (by omega)
    A.rip A.raxV A.loaded A.mapped) ?_
  rintro s' ⟨res, R, hvec, hchk, LT⟩
  have htab : TablesHold ver cfg env top s'.proc.mm.mem :=
    TablesHold.of_bytes hI.env_ok hI.topIn hI.mapped LT.mapped rfl rfl (fun x hx => by
      unfold TableBytes at hx
      exact (R.frames x (by omega) (by omega) (by unfold TableBytes; omega)).trans
        (A.frame.read x (by unfold StackBelow; omega))) hI.tables
  exact ⟨res, back_of_returned hI hroom hle P.len A (returned_anyTop R) rfl ((hI.serv.frame
    A.pkru A.frame.check (fun _ => rfl) rfl).frame R.pkru hchk (fun _ => rfl) rfl) LT.mapped htab,
    LT, hvec.trans A.vec⟩

/-- What the callback path asks of the entry state, from the block invariant. -/
theorem callbackReady_of {policy : HostLayout → GuestMem → Prop} {hi T ret : Nat} {w : MemWidth} {va : UInt64} {s1 : State}
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1 policy)
    (hhi : ms.1.cpu.gpr.get rsp = Addr.add env.stack.base hi) (hroom : helperRoom ≤ hi)
    (hle : hi ≤ top) (hal : (env.stack.base.toNat + hi) % 16 = 0)
    (A : AtHelper a.profile.feat ver env HL st.vm.mem hi T ret w va img ms.1 s1 policy) :
    CallbackReady a.profile.feat env (hi - 16) top s1 := by
  have henv := hI.env_ok
  have htop := hI.topIn
  unfold helperRoom at hroom
  have e : rd64 s1.proc.mm.mem (Addr.add env.stack.base (hi - 16 + 64)) =
      Addr.add env.stack.base top := by
    rw [show hi - 16 + 64 = hi + 48 by omega,
      A.frame.rd64 (stackBelow_above henv (by omega) (by omega)), ← addr_add_add, ← hhi, ← hI.entry]
    exact hI.inv.header.entry
  exact
    { align := by omega
      below := by omega
      room := htop
      entryRsp := e
      tramp := TrampOk.of_eq (A.frame.rd64 fun i hi' => by
        exact stackBelow_other henv (sp := env.ctxSpan) henv.ctx_canon henv.ctx_stack
          (hi := hi) (o := 0xB0) (n := 8) (by omega) (by show 0xB0 + 8 ≤ 0x918; omega) i hi') hI.tramp }

/-- **Load miss, to the return of the helper**, whether or not the host was called. -/
theorem load_back_miss {w : MemWidth} {src : Sbpf.Reg} {disp : Int32} {tail : List Byte}
    {off Hd T F : Nat} {n : Int} {hi : Nat} (hsrc : src.toNat < 11)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st n)
    (hhi : ms.1.cpu.gpr.get rsp = Addr.add env.stack.base hi) (hroom : helperRoom ≤ hi)
    (hle : hi ≤ top) (hal : (env.stack.base.toNat + hi) % 16 = 0)
    (hat : X64At a.profile.feat env.code.base img off ms.1)
    (P : Placed env img off Hd T F w src disp tail) (hT : LoadsAt a H cfg img T)
    (hl : st.vm.mem.loadWithCfg cfg w (guestAddr st src disp) = none) :
    Reach a H ms.1 (fun s' => ∃ HL', HL'.flatPtr = HL.flatPtr ∧
      Back a.profile.feat ver cfg env HL' L top hi (off + Hd + 5) st img
        (guestAddr st src disp) 0 ms.1 s') := by
  refine X64Arch.OReach.trans (oreach_of_exec (site_call (st := st) hsrc hI hrel hhi hroom hle hat.1
    hat.2 P.len P.size P.tIn P.site)) fun s1 A => ?_
  have tab1 : TablesHold ver cfg env top s1.proc.mm.mem :=
    TablesHold.of_bytes hI.env_ok hI.topIn hI.mapped A.mapped rfl rfl (fun x hx => by
      unfold TableBytes at hx
      exact A.frame.read x (by unfold StackBelow; omega)) hI.tables
  have h232 : 232 ≤ hi - 16 := by unfold helperRoom at hroom; omega
  refine X64Arch.OReach.mono (hT.run HL st.vm.mem s1 (hi - 16) top w.bytes.toNat _ h232 A.entry
    (callbackReady_of hI hhi hroom hle hal A) A.rip A.raxV A.loaded A.mapped
    (hI.serv.frame A.pkru A.frame.check (fun _ => rfl) rfl)) ?_
  rintro s' ⟨HL', res, R, -, hflat, hserv', hm', htab, hout⟩
  have h0 : res = 0 := by
    rcases hout with hout | ⟨h0, -⟩
    · exact (loadTranslated_of_out hm' hT.gaps hout).fault hl
    · exact h0
  subst h0
  exact ⟨HL', hflat, back_of_returned hI hroom hle P.len A R hflat hserv' hm' (htab tab1)⟩

/-- **Store, to the return of the helper**, whether or not the host was called. -/
theorem store_back {w : MemWidth} {src : Sbpf.Reg} {disp : Int32} {tail : List Byte}
    {off Hd T F : Nat} {n : Int} {hi : Nat} (hsrc : src.toNat < 11)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st n)
    (hhi : ms.1.cpu.gpr.get rsp = Addr.add env.stack.base hi) (hroom : helperRoom ≤ hi)
    (hle : hi ≤ top) (hal : (env.stack.base.toNat + hi) % 16 = 0)
    (hat : X64At a.profile.feat env.code.base img off ms.1)
    (P : Placed env img off Hd T F w src disp tail) (hT : StoresAt a H cfg img T) (v : UInt64) :
    Reach a H ms.1 (fun s' => ∃ HL' res,
      Back a.profile.feat ver cfg env HL' L top hi (off + Hd + 5) st img (guestAddr st src disp) res
        ms.1 s' ∧
      (Translated ver a.profile.feat cfg env HL' st.vm.mem w (guestAddr st src disp) v res s' ∨
        (res = 0 ∧ (ms.1.cpu.gpr.get x64Cu).toInt < 0)) ∧
      xmmLo s' 5 = xmmLo ms.1 5 ∧ xmmLo s' 6 = xmmLo ms.1 6) := by
  refine X64Arch.OReach.trans (oreach_of_exec (site_call (st := st) hsrc hI hrel hhi hroom hle hat.1
    hat.2 P.len P.size P.tIn P.site)) fun s1 A => ?_
  have tab1 : TablesHold ver cfg env top s1.proc.mm.mem :=
    TablesHold.of_bytes hI.env_ok hI.topIn hI.mapped A.mapped rfl rfl (fun x hx => by
      unfold TableBytes at hx
      exact A.frame.read x (by unfold StackBelow; omega)) hI.tables
  refine X64Arch.OReach.mono (hT HL st.vm.mem s1 (hi - 16) top w _ v A.entry
    (callbackReady_of hI hhi hroom hle hal A) A.rip A.raxV A.loaded A.mapped
    (hI.serv.frame A.pkru A.frame.check (fun _ => rfl) rfl) tab1) ?_
  rintro s' ⟨HL', res, R, ST | SR, htab⟩
  · exact ⟨HL', res, back_of_returned hI hroom hle P.len A R ST.flat (ST.serv (hI.serv.frame A.pkru
      A.frame.check (fun _ => rfl) rfl))
      ST.trans.mapped htab, .inl ST.trans, R.xmm5.trans (xmmLo_of_vec A.vec 5),
      R.xmm6.trans (xmmLo_of_vec A.vec 6)⟩
  · have hcu1 : s1.cpu.gpr.get x64Cu = ms.1.cpu.gpr.get x64Cu := A.keep x64Cu (by decide)
    have hlow : (ms.1.cpu.gpr.get x64Cu).toInt < 0 := by
      have := SR.low; rwa [show Trjitt.Emit.X64Encoder.r15 = x64Cu from rfl, hcu1] at this
    rcases SR with ⟨_, h0, rfl, hserv, hm⟩
    exact ⟨HL', res, back_of_returned hI hroom hle P.len A R rfl
      (hserv (hI.serv.frame A.pkru A.frame.check (fun _ => rfl) rfl)) hm htab,
      .inr ⟨h0, hlow⟩, R.xmm5.trans (xmmLo_of_vec A.vec 5), R.xmm6.trans (xmmLo_of_vec A.vec 6)⟩

/-- **A slow load.** Either the guest load yields `v` and the slot writes it, or the guest faults and
    the host stands at the fault stub. -/
theorem sim_slowLoad {w : MemWidth} {d : Fin 10} {src : Sbpf.Reg} {disp : Int32}
    {off Hd T F : Nat} {n : Int} (hsrc : src.toNat < 11)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st (n + 1))
    (hat : X64At a.profile.feat env.code.base img off ms.1)
    (P : Placed env img off Hd T F w src disp (memLoadWidth w (hostReg d) rax 0))
    (hT : LoadsAt a H cfg img T)
    (ok : ∀ v, st.vm.mem.loadWithCfg cfg w (guestAddr st src disp) = some v →
      stepPackedIr ir sys st = .cont (wrote st d.val.toUInt8 v (st.vm.pc + 1)))
    {vmF : VmState} (hregs : vmF.regs = st.vm.regs) (hcuF : vmF.cu = st.vm.cu - 1)
    (bad : st.vm.mem.loadWithCfg cfg w (guestAddr st src disp) = none →
      stepPackedIr ir sys st = .halt .accessViolation vmF) :
    OSlotStep a H (LoadEff ver cfg a.profile.feat env HL L top [rax, rcx, hostReg d]) img ir st ms g n
        (st.vm.pc + 1) (off + Hd + 28 + (alu64ri32 .add rsp 8).length +
          (memLoadWidth w (hostReg d) rax 0).length) ∨
    MemTrap a H cfg L top img ir st ms g vmF (guestAddr st src disp) n F := by
  obtain ⟨hi, hhi, hroom, hle, hal⟩ := hI.rsp
  cases hl : st.vm.mem.loadWithCfg cfg w (guestAddr st src disp) with
  | some v =>
    left
    obtain ⟨k1, m1, run1, res, B, LT, hvec⟩ := X64Adequacy.X64Arch.of_execReach a
      (load_back (H := H) hsrc hI hrel hhi hroom hle hat P hT hl) ms.2
    obtain ⟨hne, hperm, hval⟩ := LT.hit v hl
    obtain ⟨k2, m2, run2, hI2, hrel2, hat2, hrax, hmem, hpk, hv2, hk2⟩ :=
      X64Adequacy.X64Arch.of_execReach a (site_hit hI hrel hhi hroom hle P.site B hne) m1.2
    have hc := bytesAt_of_sliceAt_x64 hat2.2 (x64BytesAt_split P.site.hit).2
    have h := slot_load (sys := sys) (ir := ir) (n := n) (ms := m2) (o := 0) (disp := 0) hI2 hrel2 hat2 hc
      (spanPerm_frame hpk (fun _ _ _ _ => by rw [hmem]) hperm) (Nat.le_of_eq (Nat.zero_add _))
      (by rw [hrax, addr_add_zero, sext_i32_0]; exact BitVec.add_zero _)
      (by rw [addr_add_zero, hmem]; exact hval) (ok v hl)
    obtain ⟨st', mt, k3, g1, g2, g3, g4, g5, run3, g7, g8, e1, e2, e3⟩ := h
    refine ⟨st', mt, k1 + (k2 + k3), g1, g2, g3, g4, g5,
      X64Arch.stepN_oracle_of_machine a H g (run1.trans (run2.trans run3)), g7, g8, e1,
      (keep_mem hk2 (by simp)).trans (keep_mem e2 (by simp)), e3.trans (hv2.trans hvec)⟩
  | none =>
    right
    obtain ⟨k1, ⟨m1, g'⟩, run1, ⟨HL', -, B⟩, hg⟩ :=
      load_back_miss (H := H) hsrc hI hrel hhi hroom hle hal hat P hT hl g ms.2
    subst hg
    obtain ⟨k2, m2, run2, hI2, hrel2, hat2, hfv, -, -⟩ :=
      X64Adequacy.X64Arch.of_execReach a (site_miss hI hrel hhi hroom hle P.len P.size P.fIn P.site B)
        m1.2
    refine ⟨m2, k1 + k2, bad hl, run1.trans (X64Arch.stepN_oracle_of_machine a H g' run2),
      ⟨hat2, x64SimRel_of_regs hrel2.1 hregs, ?_⟩, ⟨HL', hI2⟩, hfv⟩
    rw [hrel2.2, hcuF]
    exact cu_debit_step st.vm.cu n

/-- **A slow store**, for any way the tail stores `v` through the pointer in `rax`: `tailRun` says
    that from the landing, with the pointer at a store site, the tail is the store slot. -/
theorem sim_slowStore {w : MemWidth} {src : Sbpf.Reg} {disp : Int32} {tail : List Byte}
    {off Hd T F : Nat} {n : Int} {v : UInt64} (hsrc : src.toNat < 11)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st (n + 1))
    (hat : X64At a.profile.feat env.code.base img off ms.1)
    (P : Placed env img off Hd T F w src disp tail) (hT : StoresAt a H cfg img T)
    (tailRun : ∀ (HL' : HostLayout) (m' : GuestMem) (sp : HostSpan) (o : Nat)
      (m2 : X64Arch.MachineState), MemInv ver cfg a.profile.feat env HL' L top st m2.1 →
      X64Boundary m2.1 st (n + 1) →
      X64At a.profile.feat env.code.base img (off + Hd + 28 + (alu64ri32 .add rsp 8).length) m2.1 →
      m2.1.cpu.gpr.get rax = Addr.add sp.base o →
      StoreSite ver a.profile.feat env HL' st.vm.mem m' sp o w v m2.1 →
      stepPackedIr ir sys st = .cont (storedTo st m') →
      SlotStep a (MemEff ver cfg a.profile.feat env HL' L top [rcx]) env.code.base img ir sys st m2 n
        (st.vm.pc + 1) (off + Hd + 28 + (alu64ri32 .add rsp 8).length + tail.length))
    (ok : ∀ m', st.vm.mem.storeWithCfg cfg w (guestAddr st src disp) v = some m' →
      stepPackedIr ir sys st = .cont (storedTo st m'))
    {vmF : VmState} (hregs : vmF.regs = st.vm.regs) (hcuF : vmF.cu = st.vm.cu - 1)
    (bad : st.vm.mem.storeWithCfg cfg w (guestAddr st src disp) v = none →
      stepPackedIr ir sys st = .halt .accessViolation vmF) :
    OSlotStep a H (SlowEff ver cfg a.profile.feat env L top [rax, rcx]) img ir st ms g n
        (st.vm.pc + 1) (off + Hd + 28 + (alu64ri32 .add rsp 8).length + tail.length) ∨
    MemTrap a H cfg L top img ir st ms g vmF (guestAddr st src disp) n F ∨
    MemLost a H cfg L top img st ms g (n + 1) F := by
  obtain ⟨hi, hhi, hroom, hle, hal⟩ := hI.rsp
  obtain ⟨k1, ⟨m1, g'⟩, run1, ⟨HL', res, B, hTR, hx5, hx6⟩, hg⟩ :=
    store_back (H := H) hsrc hI hrel hhi hroom hle hal hat P hT v g ms.2
  subst hg
  rcases hTR with TR | ⟨h0, hlow⟩
  · cases hl : st.vm.mem.storeWithCfg cfg w (guestAddr st src disp) v with
    | some m' =>
      left
      have hne := (TR.hit m' hl).1
      obtain ⟨sp, o, hres, S⟩ := StoreSite.of_translated TR hl
      obtain ⟨k2, m2, run2, hI2, hrel2, hat2, hrax, hmem, hpk, hv2, hk2⟩ :=
        X64Adequacy.X64Arch.of_execReach a (site_hit hI hrel hhi hroom hle P.site B hne) m1.2
      have S2 : StoreSite ver a.profile.feat env HL' st.vm.mem m' sp o w v m2.1 :=
        { S with
          perm := spanPerm_frame hpk (fun _ _ _ _ => by rw [hmem]) S.perm
          done := fun s'' h1 h2 => S.done s'' (by rw [← hmem]; exact h1) (h2.trans hpk) }
      obtain ⟨st', mt, k3, g1, g2, g3, g4, g5, run3, g7, g8, e1, e2, e3⟩ :=
        tailRun HL' m' sp o m2 hI2 hrel2 hat2 (hrax.trans hres) S2 (ok m' hl)
      refine ⟨st', mt, k1 + (k2 + k3), g1, g2, g3, g4, g5,
        run1.trans (X64Arch.stepN_oracle_of_machine a H g' (run2.trans run3)), g7, g8, ⟨HL', e1⟩, ?_, ?_, ?_⟩
      · exact hk2.trans (keep_mem e2 (by simp))
      · exact (xmmLo_of_vec (e3.trans hv2) 5).trans hx5
      · exact (xmmLo_of_vec (e3.trans hv2) 6).trans hx6
    | none =>
      right; left
      have h0 := TR.fault hl
      subst h0
      obtain ⟨k2, m2, run2, hI2, hrel2, hat2, hfv, -, -⟩ :=
        X64Adequacy.X64Arch.of_execReach a (site_miss hI hrel hhi hroom hle P.len P.size P.fIn P.site B)
          m1.2
      refine ⟨m2, k1 + k2, bad hl, run1.trans (X64Arch.stepN_oracle_of_machine a H g' run2),
        ⟨hat2, x64SimRel_of_regs hrel2.1 hregs, ?_⟩, ⟨HL', hI2⟩, hfv⟩
      rw [hrel2.2, hcuF]
      exact cu_debit_step st.vm.cu n
  · right; right
    subst h0
    obtain ⟨k2, m2, run2, hI2, hrel2, hat2, -, -, -⟩ :=
      X64Adequacy.X64Arch.of_execReach a (site_miss hI hrel hhi hroom hle P.len P.size P.fIn P.site B)
        m1.2
    refine ⟨m2, k1 + k2, run1.trans (X64Arch.stepN_oracle_of_machine a H g' run2), hrel2, ?_, hat2, ⟨HL', hI2⟩⟩
    rw [hrel2.2, ← hrel.2]
    exact hlow

end Access

#trjitt_verify_axioms sim_slowLoad
#trjitt_verify_axioms sim_slowStore

#trjitt_verify_axioms oreach_of_exec
#trjitt_verify_axioms OSlotStep.of_slotStep
#trjitt_verify_axioms sext_off
#trjitt_verify_axioms guestAddr_off
#trjitt_verify_axioms guest_ldx
#trjitt_verify_axioms guest_ldx_fault
#trjitt_verify_axioms guest_stx
#trjitt_verify_axioms guest_stx_fault
#trjitt_verify_axioms guest_stImm
#trjitt_verify_axioms guest_stImm_fault
#trjitt_verify_axioms xmmLo_of_vec
#trjitt_verify_axioms keep_mem
#trjitt_verify_axioms returned_anyTop
#trjitt_verify_axioms load_back
#trjitt_verify_axioms callbackReady_of
#trjitt_verify_axioms store_back

end Trjitt.Backend.X64OpSimSlow
