import Trjitt.Backend.X64CallIndirect
import Trjitt.Backend.X64MemServe
import Trjitt.Backend.X64OpEmitArms

/-!
# Calls, returns and syscalls of the x86-64 backend, at every call depth

The four slot kinds that leave a block's straight line, guest step and host run together.
`Between` is the state each theorem starts from and ends in: the block-boundary relation, whose
`FramesMapped` is the host call stack, with the loaded image, the C caller's saved registers, the
window tables and a bound on the call depth. `between_of_entry` puts a run there after the prologue.

* `exit_slot`: total over every call depth.
* `callImm_slot`: a direct call, or the exhausted call depth.
* `callx_called`, `callx_fault`: an indirect call to a leader or to the shared cold entry, and its
  two faults.
* `callSyscall_slot`: the whole cycle over the oracle machine, one contract step inside.
* `faultStub_haltRel`, `trapStep_haltRel`: any trap, from its stub to the C caller.

The theorems read code as item lists in the image. `callImm_emits`, `callReg_emits`,
`callSyscall_emits`, `exit_emits` and `trampoline_emits` show that `emitX64Op` and the shared
helpers write exactly those lists, and `Emits.link` puts them in the relaxed image.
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

/-! ## Entry -/

/-- The image is readable as data in the entry state. -/
theorem abiEntry_codeR (feat : Features) (a : X64Abi) (img : ByteArray) (entryOff : Nat)
    (vm : VmState) (hwf : AbiWf a) :
    X86SpanPerm feat (abiEntry a img entryOff vm) a.codeSpan .read := by
  intro i hi
  have hc : a.codeSpan.canonicalLa48 := hwf.placed.canon 0
  have hmap := entryMem_map a img vm a.codeSpan (List.mem_cons_self ..) hc i hi
  have he : inPages (a.codeBase.toNat / 4096) (a.codeLen / 4096)
      (pageOf (Addr.add a.codeSpan.base i)) = true :=
    inPages_code a hwf.codeAligned hwf.codePages hc i hi
  rw [he] at hmap
  exact ⟨HostSpan.canonicalLa48_implies_x86_canonical hc feat.la57 hi,
    entryMem_check feat a img vm _ true _ .read hmap (fun _ => rfl) (fun h => by cases h)⟩

theorem abiEntry_df (a : X64Abi) (img : ByteArray) (entryOff : Nat) (vm : VmState) :
    (abiEntry a img entryOff vm).cpu.rflags.df = false := rfl

/-- **The prologue ends between slots.** What `prologue_enters` leaves is `Between` at the entry
    block, for the entry guest state, with nothing of a debit outstanding. -/
theorem between_of_entry {prof : Profile} {a : X64Abi} {img : ByteArray} {ver : Version}
    {cfg : AgaveConfig} {vm : VmState} {bias entry : Nat} {ret : Nat → Addr → Prop}
    {thunk : CallKind → Addr → Prop} {s0 s : State}
    (hfr : vm.frames = #[])
    (h : X64Rel.X64Rel prof.feat (a.site vm bias ret thunk) s { vm := vm } 0 ∧ X64ProcInv s ∧
      (s.cpu.rip = a.codeBase.add entry ∧ CodeBuf.LoadedX64 prof.feat s a.codeBase img) ∧
      FrameReady prof a img vm bias entry s ∧ WinTables a ver cfg s.proc.mm.mem ∧
      Wrote (stkW a) s0 s ∧ s.cpu.rflags.df = s0.cpu.rflags.df)
    (hdf : s0.cpu.rflags.df = false) (hR : X86SpanPerm prof.feat s0 a.codeSpan .read) :
    Between prof a img ver cfg vm bias ret thunk entry { vm := vm } 0 s := by
  obtain ⟨h1, -, ⟨h2, h3⟩, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4.saved, h5, by show vm.frames.size ≤ _; rw [hfr]; exact Nat.zero_le _,
    h7.trans hdf, h6.perm hR, rfl⟩

/-! ## The four slot kinds, guest and host together -/

section

variable {arch : X64Arch} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig}
  {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
  {ir : PackedIrProg} {st : PackedIrState} {off : UInt32 → Nat} {sys : SyscallHandler}

/-- **`exit`, total over every call depth.** With an empty call stack the guest halts with `ok`
    and the host returns to the C caller; with a caller the guest pops it and the host stands at
    a return address of the popped record, one frame shallower. -/
theorem exit_slot {n kX refund : Nat} {last : Bool} {s0 : State} {pc32 exitTop epi : UInt32} {bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (hpl : Placed a (.ofMem vmE.mem))
    (himg : img.size ≤ a.codeLen) (hrefund : refund < 2 ^ 31)
    (hfs : (if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize else cfg.stackFrameSize) < 2 ^ 31)
    (hsites : RetSites a img off ret thunk) (hlast : last = false → st.vm.frames.size > 0)
    (hleft : st.vm.frames.size > 0 → LeftAlone thunk (callFrameBump ver cfg) st.vm n)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .exit) (hpc32 : st.vm.pc = pc32.toNat)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kX st (refund + 1) s0)
    (hcode : ItemsAt img off kX (exitItems last n (x64CallFrameStep ver cfg) refund exitTop))
    (hstub : last = true → ItemsAt img off (off exitTop) (exitTopItems pc32 refund epi))
    (htop : last = true → off exitTop < img.size) (hepi : off epi < img.size)
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    (st.vm.frames.size = 0 ∧
      stepPackedIr ir sys st = .halt .ok { st.vm with cu := st.vm.cu - 1 } ∧
      ExecReach arch.profile s0 (fun t => HaltRel a .ok { st.vm with cu := st.vm.cu - 1 } t ∧ EndKept a s0 t)) ∨
    (st.vm.frames.size > 0 ∧
      stepPackedIr ir sys st = .cont (PackedIrState.clearWins (returnedVm st st.vm.frames.back!)) ∧
      ExecReach arch.profile s0 (fun s => ∃ kR,
        Back a ret thunk st.vm.frames.back!.returnPc kR s ∧
        Between arch.profile a img ver cfg vmE bias ret thunk kR
          { vm := returnedVm st st.vm.frames.back! } 0 s ∧ Wrote (Zone a 0 0 false) s0 s)) := by
  rcases Nat.eq_zero_or_pos st.vm.frames.size with h0 | h0
  · cases last with
    | false => exact absurd (hlast rfl) (by omega)
    | true => exact Or.inl ⟨h0, guest_exit_top hcu hpc hcold hop h0, exit_top_haltRel hwf hroom himg hrefund hpc32
        h h0 hcode (hstub rfl) (htop rfl) hepi hemE⟩
  · refine Or.inr ⟨h0, guest_exit_nested hcu hpc hcold hop h0, ?_⟩
    cases last with
    | false => exact exitInner_returns hwf hroom hpl himg hrefund hsites h h0 (fun _ => callStep_sext ver cfg hfs) (hleft h0) hcode
    | true => exact exit_returns hwf hroom hpl himg hrefund hsites h h0 (fun _ => callStep_sext ver cfg hfs) (hleft h0) hcode (htop rfl)

/-- **`callImm` to a valid target, total over every call depth.** -/
theorem callImm_slot {n kS refund : Nat} {s0 : State} {t pc32 stub fault epi : UInt32}
    {bE : CodeBuf} (hwf : AbiWf a) (hroom : StackRoom a cfg) (hpl : Placed a (.ofMem vmE.mem))
    (himg : img.size ≤ a.codeLen) (hcfg : ir.cfg = cfg) (hver : ir.version = ver)
    (hmax : cfg.maxCallDepth < 2 ^ 31) (hfs : (if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize else cfg.stackFrameSize) < 2 ^ 31)
    (hrefund : refund < 2 ^ 31)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .callImm t) (hpc32 : st.vm.pc = pc32.toNat)
    (htgt : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = false)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hsite : ItemsAt img off kS (callSiteItems pc32 refund stub))
    (hpro : ItemsAt img off (off stub) (proItems n
      (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ver cfg) fault))
    (hpad : ItemsAt img off (off fault) (depthFaultItems epi))
    (hstub : off stub < img.size) (hfault : off fault < img.size)
    (hepi : off epi < img.size)
    (hret : ret (st.vm.pc + 1)
      (a.codeBase.add (kS + itemsLen (callSiteItems pc32 refund stub))))
    (hth : thunk (.direct n (st.vm.pc + 1))
      (a.codeBase.add (kS + itemsLen (callSiteItems pc32 refund stub))))
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    (st.vm.frames.size + 1 ≥ cfg.maxCallDepth ∧
      stepPackedIr ir sys st = .halt .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } ∧
      ExecReach arch.profile s0
        (HaltRel a .callDepthExceeded { st.vm with cu := st.vm.cu - 1 })) ∨
    (¬ st.vm.frames.size + 1 ≥ cfg.maxCallDepth ∧
      stepPackedIr ir sys st = .cont (PackedIrState.clearWins (calledVm ir st t.toNat)) ∧
      ExecReach arch.profile s0 (fun s =>
        Between arch.profile a img ver cfg vmE bias ret thunk (off stub + itemsLen (proItems n
          (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ver cfg) fault))
          { vm := calledVm ir st t.toNat } 0 s ∧
        ∃ p, s0.cpu.gpr.get rsp = a.stackBase.add p ∧ p + 264 ≤ a.stackDepth ∧ Wrote (Zone a 0 p false) s0 s)) := by
  by_cases hd : st.vm.frames.size + 1 ≥ cfg.maxCallDepth
  · exact Or.inl ⟨hd, guest_callImm_depth hcu hpc hcold hop htgt (by rw [hcfg]; exact hd),
      callImm_depth_haltRel hwf hroom himg hmax hrefund hpc32 h hd hsite hpro hpad hstub hfault hepi
        hemE⟩
  · exact Or.inr ⟨hd, guest_callImm hcu hpc hcold hop htgt (by rw [hcfg]; exact hd),
      callImm_called hwf hroom hpl himg hcfg hver hmax hfs hrefund h hd hsite hpro hstub hfault
        hret hth⟩

/-- **`callImm` to an invalid target**: the guest halts `invalidCallTarget`, and one jump puts the
    host at the exit site of the slot's fault stub, where `faultStub_haltRel` starts. -/
theorem callImm_invalid_slot {kS refund : Nat} {s0 : State} {t inv : UInt32}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .callImm t)
    (hbad : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = true)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hcode : ItemsAt img off kS [.rel [0xE9#8] inv]) (hinv : off inv < img.size) :
    stepPackedIr ir sys st = .halt .invalidCallTarget
      { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN } ∧
    ExecReach arch.profile s0 (fun s => ∃ p, 264 ≤ p ∧ p + 264 ≤ a.stackDepth ∧
      ExitSite arch.profile a img
        { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN } refund p s ∧
      s.cpu.rip = a.codeBase.add (off inv) ∧ Wrote (Zone a 0 0 false) s0 s) := by
  constructor
  · rw [stepPackedIr_hot hcu hpc hcold hop]
    simp only [stepOpView, hbad, ↓reduceIte]
  · obtain ⟨p, hp1, hp2, x⟩ := h.exitSite hwf hroom himg
    have z : RunIn arch.profile a img 0 s0 := ⟨hwf, h.env himg, by omega⟩
    have h0 := CS.start (lo := 0) (c := false) (F := []) z h.rip (fun _ hf => nomatch hf)
    refine ExecReach.step (h0.jmp z (off inv) hinv hcode.1) fun s1 h1 => ExecReach.refl ?_
    exact ⟨p, hp1, hp2, exitSite_congr (exitSite_of_run hwf x (Nat.zero_le _) h1 (fun _ => rfl) rfl rfl)
      rfl rfl, h1.rip, h1.wrote⟩

/-- **`callSyscall`**: the guest step is the handler's answer, and the host run ends in
    `SyscallDone` for that answer. -/
theorem callSyscall_slot {H : HostCallContract ver arch.profile (oracleEnv a) sys}
    {HL : HostLayout} {kS refund : Nat} {s0 : State} {hash pc32 tramp refresh epi l s : UInt32}
    {bR bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hrefund : refund < 2 ^ 31) (hbias : bias < 2 ^ 31)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .callSyscall hash) (hpc32 : st.vm.pc = pc32.toNat)
    (hkeeps : SyscallKeeps sys) (hgap : cfg.enableStackFrameGaps = false) (hmem : a.answers = true → AnswersMem sys cfg)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hHL : LayoutOf a HL)
    (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL st.vm.mem s0)
    (hsv : HL.Servable arch.profile.feat (oracleEnv a) st.vm.mem s0)
    (htr : TrampOk arch.profile.feat (oracleEnv a) s0.proc.mm.mem)
    (hsite : ItemsAt img off kS (sysSiteItems hash pc32 refund tramp))
    {tl : UInt32} (FR : FrontAt arch H cfg img off (off tramp) bias refresh epi l s tl)
    (hkR : kS + itemsLen (sysSiteItems hash pc32 refund tramp) < img.size)
    (hrf : off refresh < img.size) (hepi : off epi < img.size)
    (hemR : EmittedAt bR (emitRet (emitX64InitRegionTables ver cfg bR rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img (off refresh))
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    stepPackedIr ir sys st = (match sys hash (syscallVm st) with
      | .cont vm' => .cont (PackedIrState.clearWins vm')
      | .halt ec vm' => .halt ec { vm' with pc := st.vm.pc }) ∧
    arch.OReachSide H s0 (.of st.vm)
      (SyscallDone arch a img ver cfg bias ret thunk HL st
        (kS + itemsLen (sysSiteItems hash pc32 refund tramp)) (sys hash (syscallVm st)) s0) := by
  refine ⟨?_, callSyscall_done hwf hroom himg hrefund hbias hpc32 hkeeps hgap hmem hcu h hHL hgm hsv htr hsite
    FR hkR hrf hepi hemR hemE⟩
  cases hs : sys hash (syscallVm st) with
  | cont vm' => exact guest_syscall_cont hcu hpc hcold hop hs
  | halt ec vm' => exact guest_syscall_halt hcu hpc hcold hop hs

end

#trjitt_verify_axioms abiEntry_codeR
#trjitt_verify_axioms between_of_entry
#trjitt_verify_axioms exit_slot
#trjitt_verify_axioms callImm_slot
#trjitt_verify_axioms callImm_invalid_slot
#trjitt_verify_axioms callSyscall_slot

end Trjitt.Backend.X64OpSimCall
