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
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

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

/-- With `β` more outstanding than the block's own refund and this slot's unit, a guest with `β` fewer units stands here. -/
theorem Between.fewer {k : Nat} {refund β : Int} {s : State}
    (h : Between arch.profile a img ver cfg vmE bias ret thunk k st (refund + β + 1) s) :
    Between arch.profile a img ver cfg vmE bias ret thunk k { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt β } } (refund + 1) s :=
  h.recu (by
    have e : BitVec.ofInt 64 (refund + β + 1) = BitVec.ofInt 64 (refund + 1) + BitVec.ofInt 64 β := by
      rw [← BitVec.ofInt_add]; congr 1; omega
    rw [e, Int64.toBitVec_sub, BitVec.sub_sub, BitVec.add_comm]; rfl)

/-- The other way round, at the end of a slot. -/
theorem Between.more {k : Nat} {β : Int} {vm : VmState} {s : State}
    (h : Between arch.profile a img ver cfg vmE bias ret thunk k { vm := { vm with cu := vm.cu - Int64.ofInt β } } 0 s) :
    Between arch.profile a img ver cfg vmE bias ret thunk k { vm := vm } β s :=
  h.recu (cu' := vm.cu) (n' := β) (by
    show _ = (vm.cu - Int64.ofInt β).toBitVec - BitVec.ofInt 64 0
    rw [Int64.toBitVec_sub, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.sub_zero]; rfl)

theorem cu_swap (cu : Int64) (β : Int) : cu - 1 - Int64.ofInt β = cu - Int64.ofInt β - 1 := by
  rw [Int64.sub_sub, Int64.add_comm, ← Int64.sub_sub]

theorem calledVm_recu (tgt : Nat) (β : Int) : ({ calledVm ir st tgt with cu := (calledVm ir st tgt).cu - Int64.ofInt β } : VmState) =
    calledVm ir { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt β } } tgt := by
  show ({ calledVm ir st tgt with cu := st.vm.cu - 1 - Int64.ofInt β } : VmState) = _
  rw [cu_swap]; rfl

/-- **`exit`, total over every call depth.** With an empty call stack the guest halts with `ok`
    and the host returns to the C caller; with a caller the guest pops it and the host stands at
    a return address of the popped record, one frame shallower. The guest may have `β` units more than the meter; if it has none left
    without them, the caller is told so. -/
theorem exit_slot {n kX : Nat} {refund β : Int} {last : Bool} {s0 : State} {pc32 exitTop tested ooc epi : UInt32} {bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (hpl : Placed a (.ofMem vmE.mem))
    (himg : img.size ≤ a.codeLen) (hrefund : refund.natAbs < 2 ^ 31)
    (hfs : (if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize else cfg.stackFrameSize) < 2 ^ 31)
    (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62) (hcu2 : st.vm.cu.toInt < 2 ^ 62)
    (hsites : RetSites a img off ret thunk) (hlast : last = false → st.vm.frames.size > 0)
    (hleft : st.vm.frames.size > 0 → LeftAlone thunk (callFrameBump ver cfg) st.vm n)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .exit) (hpc32 : st.vm.pc = pc32.toNat)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kX st (refund + β + 1) s0)
    (hcode : ItemsAt img off kX (exitItems last n (x64CallFrameStep ver cfg) refund exitTop))
    (hstub : last = true → ItemsAt img off (off exitTop) (exitTopItems pc32 refund tested))
    (htop : last = true → off exitTop < img.size) (hT : TestedEpiAt img off tested ooc epi bE) :
    (st.vm.frames.size = 0 ∧
      stepPackedIr ir sys st = .halt .ok { st.vm with cu := st.vm.cu - 1 } ∧
      ExecReach arch.profile s0 (if 0 ≤ st.vm.cu.toInt - 1 - β
        then (fun t => HaltRel a .ok { st.vm with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) } t ∧ EndKept a s0 t)
        else HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 })) ∨
    (st.vm.frames.size > 0 ∧
      stepPackedIr ir sys st = .cont (PackedIrState.clearWins (returnedVm st st.vm.frames.back!)) ∧
      ExecReach arch.profile s0 (fun s => ∃ kR,
        Back a ret thunk st.vm.frames.back!.returnPc kR s ∧
        Between arch.profile a img ver cfg vmE bias ret thunk kR
          { vm := returnedVm st st.vm.frames.back! } β s ∧ Wrote (Zone a 0 0 false) s0 s)) := by
  have hcu0 : 0 < st.vm.cu.toInt := Int64.lt_iff_toInt_lt.mp (Int64.not_le.mp hcu)
  rcases Nat.eq_zero_or_pos st.vm.frames.size with h0 | h0
  · cases last with
    | false => exact absurd (hlast rfl) (by omega)
    | true => exact Or.inl ⟨h0, guest_exit_top hcu hpc hcold hop h0, exit_top_tested_haltRel hwf hroom himg hrefund hv
        (by omega) hpc32 h h0 hcode (hstub rfl) (htop rfl) hT⟩
  · refine Or.inr ⟨h0, guest_exit_nested hcu hpc hcold hop h0, ExecReach.mono ?_ ?_ (P := fun s => ∃ kR, Back a ret thunk st.vm.frames.back!.returnPc kR s ∧
      Between arch.profile a img ver cfg vmE bias ret thunk kR
        { vm := returnedVm { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt β } } st.vm.frames.back! } 0 s ∧ Wrote (Zone a 0 0 false) s0 s)⟩
    · have hl : LeftAlone thunk (callFrameBump ver cfg) { st.vm with cu := st.vm.cu - Int64.ofInt β } n := ⟨(hleft h0).1, (hleft h0).2⟩
      cases last with
      | false => exact exitInner_returns hwf hroom hpl himg hrefund hsites (Between.fewer h) h0 (fun _ => callStep_sext ver cfg hfs) hl hcode
      | true => exact exit_returns hwf hroom hpl himg hrefund hsites (Between.fewer h) h0 (fun _ => callStep_sext ver cfg hfs) hl hcode (htop rfl)
    rintro s ⟨kR, r1, r2, r3⟩
    refine ⟨kR, r1, Between.more (vm := returnedVm st st.vm.frames.back!) ?_, r3⟩
    have e : ({ returnedVm st st.vm.frames.back! with cu := (returnedVm st st.vm.frames.back!).cu - Int64.ofInt β } : VmState) =
        returnedVm { st with vm := { st.vm with cu := st.vm.cu - Int64.ofInt β } } st.vm.frames.back! := by
      show ({ returnedVm st st.vm.frames.back! with cu := st.vm.cu - 1 - Int64.ofInt β } : VmState) = _
      rw [cu_swap]; rfl
    rw [e]; exact r2

/-- **`callImm` to a valid target, total over every call depth.** -/
theorem callImm_slot {n kS : Nat} {refund β : Int} {s0 : State} {t pc32 stub fault tested ooc epi : UInt32}
    {bE : CodeBuf} (hwf : AbiWf a) (hroom : StackRoom a cfg) (hpl : Placed a (.ofMem vmE.mem))
    (himg : img.size ≤ a.codeLen) (hcfg : ir.cfg = cfg) (hver : ir.version = ver)
    (hmax : cfg.maxCallDepth < 2 ^ 31) (hfs : (if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize else cfg.stackFrameSize) < 2 ^ 31)
    (hrefund : refund.natAbs < 2 ^ 31)
    (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62) (hcu2 : st.vm.cu.toInt < 2 ^ 62)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .callImm t) (hpc32 : st.vm.pc = pc32.toNat)
    (htgt : (decide (t.toNat ≥ ir.numSlots) || ir.getSlot t.toNat == .empty) = false)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st (refund + β + 1) s0)
    (hsite : ItemsAt img off kS (callSiteItems pc32 refund stub))
    (hpro : ItemsAt img off (off stub) (proItems n
      (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ver cfg) fault))
    (hpad : ItemsAt img off (off fault) (depthFaultItems tested))
    (hstub : off stub < img.size) (hfault : off fault < img.size)
    (hret : ret (st.vm.pc + 1)
      (a.codeBase.add (kS + itemsLen (callSiteItems pc32 refund stub))))
    (hth : thunk (.direct n (st.vm.pc + 1))
      (a.codeBase.add (kS + itemsLen (callSiteItems pc32 refund stub))))
    (hT : TestedEpiAt img off tested ooc epi bE) :
    (st.vm.frames.size + 1 ≥ cfg.maxCallDepth ∧
      stepPackedIr ir sys st = .halt .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } ∧
      ExecReach arch.profile s0 (if 0 ≤ st.vm.cu.toInt - 1 - β
        then HaltRel a .callDepthExceeded { st.vm with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) }
        else HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 })) ∨
    (¬ st.vm.frames.size + 1 ≥ cfg.maxCallDepth ∧
      stepPackedIr ir sys st = .cont (PackedIrState.clearWins (calledVm ir st t.toNat)) ∧
      ExecReach arch.profile s0 (fun s =>
        Between arch.profile a img ver cfg vmE bias ret thunk (off stub + itemsLen (proItems n
          (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ver cfg) fault))
          { vm := calledVm ir st t.toNat } β s ∧
        ∃ p, s0.cpu.gpr.get rsp = a.stackBase.add p ∧ p + 264 ≤ a.stackDepth ∧ Wrote (Zone a 0 p false) s0 s)) := by
  have hcu0 : 0 < st.vm.cu.toInt := Int64.lt_iff_toInt_lt.mp (Int64.not_le.mp hcu)
  by_cases hd : st.vm.frames.size + 1 ≥ cfg.maxCallDepth
  · exact Or.inl ⟨hd, guest_callImm_depth hcu hpc hcold hop htgt (by rw [hcfg]; exact hd),
      callImm_depth_tested_haltRel hwf hroom himg hmax hrefund hv (by omega) hpc32 h hd hsite hpro hpad hstub hfault hT⟩
  · refine Or.inr ⟨hd, guest_callImm hcu hpc hcold hop htgt (by rw [hcfg]; exact hd),
      (callImm_called (tgt := t.toNat) hwf hroom hpl himg hcfg hver hmax hfs hrefund (Between.fewer h) hd hsite hpro hstub hfault
        hret hth).mono ?_⟩
    rintro s ⟨r2, r3⟩
    exact ⟨Between.more (vm := calledVm ir st t.toNat) (by rw [calledVm_recu]; exact r2), r3⟩

/-- **`callImm` to an invalid target**: the guest halts `invalidCallTarget`, and one jump puts the
    host at the exit site of the slot's fault stub, where `faultStub_haltRel` starts. -/
theorem callImm_invalid_slot {kS : Nat} {refund : Int} {s0 : State} {t inv : UInt32}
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
  · obtain ⟨p, hp1, hp2, x⟩ := h.exitSite hroom himg
    have z : RunIn arch.profile a img 0 s0 := ⟨hwf, h.env himg, by omega⟩
    have h0 := CS.start (lo := 0) (c := false) (F := []) z h.rip (fun _ hf => nomatch hf)
    refine ExecReach.step (h0.jmp z (off inv) hinv hcode.1) fun s1 h1 => ExecReach.refl ?_
    exact ⟨p, hp1, hp2, exitSite_congr (exitSite_of_run hwf x (Nat.zero_le _) h1 (fun _ => rfl) rfl rfl)
      rfl rfl, h1.rip, h1.wrote⟩

/-- **`callSyscall`**: the guest step is the handler's answer, and the host run ends in
    `SyscallDone` for that answer. -/
theorem callSyscall_slot {H : HostCallContract ver arch.profile (oracleEnv a) sys}
    {HL : HostLayout} {kS : Nat} {refund : Int} {s0 : State} {hash pc32 tramp ooc refresh epi l s : UInt32}
    {bR bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hrefund : refund.natAbs < 2 ^ 31) (hbias : bias < 2 ^ 31)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .callSyscall hash) (hpc32 : st.vm.pc = pc32.toNat)
    (hkeeps : SyscallKeeps sys) (hgap : cfg.enableStackFrameGaps = false) (hmem : a.answers = true → AnswersMem sys cfg)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hHL : LayoutOf a HL)
    (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL st.vm.mem s0)
    (hsv : HL.Servable arch.profile.feat (oracleEnv a) st.vm.mem s0)
    (htr : TrampOk arch.profile.feat (oracleEnv a) s0.proc.mm.mem)
    (hsite : ItemsAt img off kS (sysSiteItems hash pc32 refund tramp))
    {tl : UInt32} (LK : LookAt img off (off tramp) ooc) (FR : FrontAt arch H cfg img off (off tramp + 5) bias refresh epi l s tl)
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
    LK FR hkR hrf hepi hemR hemE⟩
  cases hs : sys hash (syscallVm st) with
  | cont vm' => exact guest_syscall_cont hcu hpc hcold hop hs
  | halt ec vm' => exact guest_syscall_halt hcu hpc hcold hop hs

/-- **`callSyscall` without the units for it**: no host call is made, and the C caller is told that the guest is out of units. The guest
    `st` may have `β` units more than the meter, which stands below 0 here. -/
theorem callSyscall_lost {kS : Nat} {refund β : Int} {s0 : State} {hash pc32 tramp tested ooc epi : UInt32} {bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen) (hrefund : refund.natAbs < 2 ^ 31)
    (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 0)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st (refund + β + 1) s0)
    (hsite : ItemsAt img off kS (sysSiteItems hash pc32 refund tramp))
    (LK : LookAt img off (off tramp) ooc) (hT : TestedEpiAt img off tested ooc epi bE) :
    ExecReach arch.profile s0 (HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 }) := by
  obtain ⟨p, hp1, hp2, x⟩ := h.exitSite hroom himg
  have hst := hwf.stack_lt
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 8 := ⟨p - 8, by omega⟩
  have z : RunIn arch.profile a img (q + 8) s0 := ⟨hwf, h.env himg, by omega⟩
  have hsp' : s0.cpu.gpr.rsp = a.stackBase.add (q + 8) := x.sp
  have h0 := CS.start (lo := q) (c := false) (F := []) z h.rip (fun _ hf => nomatch hf)
  obtain ⟨c1, c2⟩ := itemsAt_append.mp hsite
  obtain ⟨c2, c3, c4, -⟩ := c2
  obtain ⟨t1, t2, -⟩ := LK.test
  obtain ⟨o1, o2, -⟩ := LK.out
  have hroomT := LK.room
  have e3 : (test64rr x64Cu x64Cu).length = 3 := rfl
  have hin : off tramp < img.size := by
    have := t1.1; rw [List.length_map, e3] at this; omega
  kruns h0.optAdd z _ x64Cu _ (optRefund_zero refund) c1 => s1 h1
  krun h1.mov32ri z rax hash c2 => s2 h2
  krun h2.mov32ri z rcx pc32 c3 => s3 h3
  krun h3.call z (off tramp) q hsp' (by omega) (by omega) (by kclear) hin c4 => s4 h4
  have hcu : s0.cpu.gpr.r15 + (Int32.ofInt refund).toBitVec.signExtend 64 = BitVec.ofInt 64 (st.vm.cu.toInt - 1 - β) := by
    rw [show s0.cpu.gpr.r15 = _ from h.rel.1.2, sext_ofInt refund hrefund, show st.vm.cu.toInt - 1 - β = st.vm.cu.toInt - (1 + β) by omega,
      ← meter_back st.vm.cu refund (1 + β), show refund + (1 + β) = refund + β + 1 by omega]
  have hmsb : (s0.cpu.gpr.r15 + (Int32.ofInt refund).toBitVec.signExtend 64).msb = true := by
    rw [hcu, BitVec.msb_eq_toInt, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
    exact decide_eq_true (by omega)
  kruns ExecReach.of_steps (h4.testJs8_back z x64Cu 14 (by decide) (by rw [e3]; omega) (by rw [e3]; omega) t1 t2) => s5 h5
  replace h5 := h5.cast (k' := off tramp - 9) ((ite_eq_left hmsb).trans (by rw [e3]; omega)) rfl fun _ hf => hf
  krun h5.addri z rsp 8 o1 => s6 h6
  krun h6.jmp z (off ooc) hT.oocIn o2 => s7 h7
  refine oocExit_haltRel (vm := { st.vm with cu := st.vm.cu - 1 }) hwf x (Nat.le_refl _) h7 (fun i => ?_) ?_ hT
  · match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  · show a.stackBase.add q + (8 : Int32).toBitVec.signExtend 64 = s0.cpu.gpr.rsp
    have e8 : (8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 8 := by decide +kernel
    rw [e8, hsp']; exact addr_add_add _ _ _

end

#trjitt_verify_axioms abiEntry_codeR
#trjitt_verify_axioms between_of_entry
#trjitt_verify_axioms exit_slot
#trjitt_verify_axioms callImm_slot
#trjitt_verify_axioms callImm_invalid_slot
#trjitt_verify_axioms callSyscall_slot
#trjitt_verify_axioms callSyscall_lost

end Trjitt.Backend.X64OpSimCall
