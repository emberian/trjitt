import Trjitt.Backend.X64SyscallIn
import Trjitt.Backend.X64SyscallHost
import Trjitt.Backend.X64CallHalt
import Trjitt.Backend.X64ExtFastProofs

/-!
# The guest side of a syscall, and the state the callback finds
-/

namespace Trjitt.Backend.X64OpSimCall

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle (rd64 rd32 span_add_toNat HostLayout GuestMapped EnvOk CallAbi
  SyscallEntry SyscallResult SysVReturn CtxHolds HostCallContract HostSide TrampOk AtCallback)
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64CallKit
open Trjitt.Backend.Arm64OpSim (cu_refund_step)
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)

/-! ## `callSyscall`, assembled over the oracle machine -/

/-- The guest state a syscall handler is given. -/
def syscallVm (st : PackedIrState) : VmState :=
  { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 }

theorem guest_syscall_cont {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {hash : UInt32} {vm' : VmState}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .callSyscall hash) (hs : sys hash (syscallVm st) = .cont vm') :
    stepPackedIr ir sys st = .cont (PackedIrState.clearWins vm') := by
  have hs' : sys hash { ({ st.vm with cu := st.vm.cu - 1 } : VmState) with
      pc := st.vm.pc + (IrOpView.callSyscall hash).slotSpan } = .cont vm' := hs
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hs', Bool.false_and]

theorem guest_syscall_halt {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {hash : UInt32} {vm' : VmState} {ec : ExitCode}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .callSyscall hash)
    (hs : sys hash (syscallVm st) = .halt ec vm') :
    stepPackedIr ir sys st = .halt ec { vm' with pc := st.vm.pc } := by
  have hs' : sys hash { ({ st.vm with cu := st.vm.cu - 1 } : VmState) with
      pc := st.vm.pc + (IrOpView.callSyscall hash).slotSpan } = .halt ec vm' := hs
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hs']

/-- What a syscall handler leaves alone in the guest: the register file's size, the call stack,
    the frame pointer and the rodata address, and the pc the compiled site resumes at. -/
structure SyscallKeeps (sys : SyscallHandler) : Prop where
  cont : ∀ {hash vm vm'}, RegsWf vm → sys hash vm = .cont vm' →
    11 ≤ vm'.regs.size ∧ vm'.pc = vm.pc ∧ vm'.frames = vm.frames ∧ vm'.getReg 10 = vm.getReg 10 ∧
      vm'.mem.rodata.vaddr = vm.mem.rodata.vaddr
  halt : ∀ {hash vm ec vm'}, RegsWf vm → sys hash vm = .halt ec vm' →
    vm'.getReg 10 = vm.getReg 10

section

variable {arch : X64Arch} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig}
  {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
  {st : PackedIrState} {off : UInt32 → Nat} {sys : SyscallHandler}

theorem oreach_of_execReach (H : HostCallContract ver arch.profile (oracleEnv a) sys) {s : State}
    {P : State → Prop} (h : ExecReach arch.profile s P) : arch.OReach H s P := by
  intro g pos
  obtain ⟨n, t, ht, hp⟩ := of_execReach arch h pos
  exact ⟨n, (t, g), arch.stepN_oracle_of_machine H g ht, hp, rfl⟩

/-- Where a system call writes before the host is called: the native stack below the call site, the
    scratch fields of the context and the guess table. -/
def SysW (a : X64Abi) (q : Nat) (x : Addr) : Prop :=
  Zone a 0 (q + 24) true x ∨ (a.ctx.toNat + 0x118 ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 0x918)

/-- At image offset `k` on the way to the host, `s0` being the call site. -/
structure SysAt (prof : Profile) (a : X64Abi) (img : ByteArray) (q : Nat) (s0 : State) (k : Nat) (g : Gprs) (F : List Fact)
    (s : State) : Prop where
  env   : HostEnv prof a img s
  wrote : Wrote (SysW a q) s0 s
  gpr   : s.cpu.gpr = g
  rip   : s.cpu.rip = a.codeBase.add k
  df    : s.cpu.rflags.df = s0.cpu.rflags.df
  held  : Held a s.proc.mm.mem F

theorem zone_sysW {q : Nat} {x : Addr} (h : Zone a q (q + 24) true x) : SysW a q x :=
  .inl (h.imp (fun h => ⟨by omega, h.2⟩) id)

theorem SysAt.of_cs {q k : Nat} {s0 s : State} {g : Gprs} {F : List Fact} (z : RunIn arch.profile a img (q + 24) s0)
    (h : CS a q (q + 24) true s0 k g F s) : SysAt arch.profile a img q s0 k g F s :=
  ⟨h.env z, h.wrote.mono fun _ => zone_sysW, h.gpr, h.rip, h.df, h.held⟩

/-- **What the callback finds** satisfies the contract's syscall entry, at the callback. -/
theorem sysEntry_of_in {q kR kH refund : Nat} {s0 s : State} {hash : UInt32} {T X : BitVec 64}
    {pcv : BitVec 64} {HL : HostLayout} {k : Nat} {g' : Gprs}
    (hwf : AbiWf a) (himg : img.size ≤ a.codeLen)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk k st (refund + 1) s0)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add (q + 24)) (hP : q + 24 + 264 ≤ a.stackDepth)
    (hal : (a.stackBase.toNat + (q + 24)) % 16 = 0)
    (hrefund : refund < 2 ^ 31)
    (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL st.vm.mem s0)
    (hsv : HL.Servable arch.profile.feat (oracleEnv a) st.vm.mem s0)
    (htr : TrampOk arch.profile.feat (oracleEnv a) s0.proc.mm.mem)
    (hT : T = load64 s0.proc.mm.mem (a.ctx.add 0xB0))
    (hc : SysAt arch.profile a img q s0 (T - a.codeBase).toNat g'
      (callbackFacts a s0.cpu.gpr q kH kR pcv (st.vm.getReg 10).toBitVec
        (BitVec.ofNat 64 st.vm.frames.size) a.frameBase
        (s0.cpu.gpr.r15 + (Int32.ofInt refund).toBitVec.signExtend 64) T X hash) s)
    (hrdi : g'.rdi = a.ctx) (hrsp : g'.rsp = a.stackBase.add q) :
    SyscallEntry ver arch.profile.feat (oracleEnv a) HL (syscallVm st) hash s ∧
      AtCallback (oracleEnv a) s := by
  have henv := h.env himg
  have he := hc.env
  have hst := hwf.stack_lt
  have fact : ∀ f ∈ callbackFacts a s0.cpu.gpr q kH kR pcv (st.vm.getReg 10).toBitVec
      (BitVec.ofNat 64 st.vm.frames.size) a.frameBase
      (s0.cpu.gpr.r15 + (Int32.ofInt refund).toBitVec.signExtend 64) T X hash,
      f.Holds a s.proc.mm.mem := fun f hf => (hc.held f hf).2
  unfold callbackFacts at fact
  have hq : (a.stackBase.add q).toNat = a.stackBase.toNat + q := addr_add_toNat _ _ (by omega)
  have hr := h.rel.1.1.2.2
  have hrsp' : s.cpu.gpr.rsp = a.stackBase.add q := by rw [hc.gpr]; exact hrsp
  have hw := hc.wrote
  have hTr : a.codeBase.add (T - a.codeBase).toNat = T := by
    show a.codeBase + BitVec.ofNat 64 (T - a.codeBase).toNat = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hTs : (oracleEnv a).tramp s.proc.mm.mem = T := fact (.w64 (.ctx 0xB0) T) (by kmem)
  refine ⟨{
    abi := {
      rdi := by rw [hc.gpr]; exact hrdi
      align := by rw [hrsp', hq]; omega
      ret_slot := by
        rw [hrsp', hq]
        exact ⟨show a.stackBase.toNat ≤ _ by omega,
          show _ ≤ a.stackBase.toNat + (a.stackDepth + 8) by omega⟩
      df := hc.df.trans h.df }
    env_ok := envOk_of_hostEnv hwf he
    kind := fact (.w32 (.ctx 0x104) 0#32) (by kmem)
    id := fact (.w32 (.ctx 0x64) hash.toBitVec) (by kmem)
    exit0 := fact (.w32 (.ctx 0x60) 0#32) (by kmem)
    regs := h.rel.1.1.2.1
    holds := ⟨fun i hi => ?_, ?_⟩
    room := hsv.frame hw.pkru hw.frame.check (fun _ => rfl) rfl
    mapped := hgm.frame (envOk_of_hostEnv hwf henv) hw.pkru hw.frame.check fun x hx => ?_ }, ?_, ?_, ?_⟩
  · have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by
      omega
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (fact (.w64 (.ctx 0) s0.cpu.gpr.rbx) (by kmem)).trans
        ((get_rbx _).symm.trans (hr ⟨0, by decide⟩))
    · exact (fact (.w64 (.ctx 8) s0.cpu.gpr.rdi) (by kmem)).trans
        ((get_rdi _).symm.trans (hr ⟨1, by decide⟩))
    · exact (fact (.w64 (.ctx 16) s0.cpu.gpr.rsi) (by kmem)).trans
        ((get_rsi _).symm.trans (hr ⟨2, by decide⟩))
    · exact (fact (.w64 (.ctx 24) s0.cpu.gpr.r8) (by kmem)).trans
        ((get_r8 _).symm.trans (hr ⟨3, by decide⟩))
    · exact (fact (.w64 (.ctx 32) s0.cpu.gpr.r9) (by kmem)).trans
        ((get_r9 _).symm.trans (hr ⟨4, by decide⟩))
    · exact (fact (.w64 (.ctx 40) s0.cpu.gpr.r10) (by kmem)).trans
        ((get_r10 _).symm.trans (hr ⟨5, by decide⟩))
    · exact (fact (.w64 (.ctx 48) s0.cpu.gpr.r11) (by kmem)).trans
        ((get_r11 _).symm.trans (hr ⟨6, by decide⟩))
    · exact (fact (.w64 (.ctx 56) s0.cpu.gpr.r12) (by kmem)).trans
        ((get_r12 _).symm.trans (hr ⟨7, by decide⟩))
    · exact (fact (.w64 (.ctx 64) s0.cpu.gpr.r13) (by kmem)).trans
        ((get_r13 _).symm.trans (hr ⟨8, by decide⟩))
    · exact (fact (.w64 (.ctx 72) s0.cpu.gpr.r14) (by kmem)).trans
        ((get_r14 _).symm.trans (hr ⟨9, by decide⟩))
    · exact fact (.w64 (.ctx 80) (st.vm.getReg 10).toBitVec) (by kmem)
  · refine (fact (.w64 (.ctx 0x58) _) (by kmem)).trans ?_
    have hcu : s0.cpu.gpr.r15 = st.vm.cu.toBitVec - BitVec.ofNat 64 (refund + 1) := h.rel.1.2
    rw [hcu, sext_ofInt_nat refund hrefund, cu_refund_step st.vm.cu refund, BitVec.sub_add_cancel]
    rfl
  · obtain ⟨n1, n2, n3⟩ := X64HostOracle.mappedBytes_not_scratch hgm (envOk_of_hostEnv hwf henv) hx
    refine hw.frame.read x fun hz => ?_
    have n1' : ¬ (a.ctx.toNat ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 0x68) := n1
    have n2' : ¬ (a.ctx.toNat + 0xF8 ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 0x108) := n2
    have n3' : ¬ (a.stackBase.toNat ≤ x.toNat ∧ x.toNat < a.stackBase.toNat + (a.stackDepth + 8)) := n3
    rcases hz with hz | hz
    · unfold Zone at hz
      omega
    · exact X64StoreFault.mappedBytes_not_guess hgm (envOk_of_hostEnv hwf henv) hx hz
  · rw [hc.gpr]; exact hrdi
  · rw [hc.rip, hTr, hTs]
  · rw [hc.rip, hTr]
    have := htr.out
    have e : (oracleEnv a).tramp s0.proc.mm.mem = T := hT.symm
    rw [e] at this
    exact this

end

#trjitt_verify_axioms guest_syscall_cont
#trjitt_verify_axioms guest_syscall_halt
#trjitt_verify_axioms oreach_of_execReach
#trjitt_verify_axioms sysEntry_of_in

end Trjitt.Backend.X64OpSimCall
