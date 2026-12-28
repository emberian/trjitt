import Trjitt.Backend.X64SyscallOut
import Trjitt.Backend.X64SyscallEntry

/-!
# The far side of a syscall

The state after the callback's return, and what the resumed code makes of it: between slots
again, or at the epilogue.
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

/-! ## The far side of a syscall -/

section

variable {arch : X64Arch} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig}
  {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
  {st : PackedIrState} {off : UInt32 → Nat} {sys : SyscallHandler}

/-- The machine after the callback's `ret`: still inside the activation, at the return address,
    with every host stack byte above it as before. -/
theorem afterCall {q kH : Nat} {s t : State} (hwf : AbiWf a) (hq : q + 8 ≤ a.stackDepth)
    (he : HostEnv arch.profile a img s) (hrsp : s.cpu.gpr.rsp = a.stackBase.add q)
    (hret : load64 s.proc.mm.mem (a.stackBase.add q) = a.codeBase.add kH)
    (hR : X86SpanPerm arch.profile.feat s a.codeSpan .read)
    (hv : SysVReturn arch.profile.feat (oracleEnv a) s t) :
    HostEnv arch.profile a img t ∧ t.cpu.rip = a.codeBase.add kH ∧
      t.cpu.gpr.get rsp = a.stackBase.add (q + 8) ∧
      X86SpanPerm arch.profile.feat t a.codeSpan .read ∧
      ∀ x : Addr, a.stackBase.toNat + (q + 8) ≤ x.toNat →
        x.toNat < a.stackBase.toNat + (a.stackDepth + 8) →
        t.proc.mm.mem.readByte x = s.proc.mm.mem.readByte x := by
  have hst := hwf.stack_lt
  have hok := hv.env_ok (envOk_of_hostEnv hwf he)
  have hqn : (a.stackBase.add q).toNat = a.stackBase.toNat + q := addr_add_toNat _ _ (by omega)
  refine ⟨{
    imgFits := he.imgFits
    loaded := fun i hi => ?_
    noAlias := hok.noalias
    ctxR := hok.ctx_read
    ctxW := hok.ctx_write
    stackR := hok.stack_read
    stackW := hok.stack_write
    tf := hv.tf
    ac := hv.ac
    shstk := hv.shstk.trans he.shstk }, ?_, ?_, fun i hi => ?_, fun x h1 h2 => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := he.loaded i hi
    have hk := hv.code i (show i < a.codeLen by have := he.imgFits; omega)
    refine ⟨h1, ?_, ?_⟩
    · rw [hv.pkru]
      exact (congrArg Option.isNone (hk.2 _ _ _)).trans h2
    · exact hk.1.trans h3
  · rw [hv.rip, hrsp]; exact hret
  · show t.cpu.gpr.rsp = _
    rw [hv.rsp, hrsp]
    exact addr_add_add _ _ _
  · obtain ⟨h1, h2⟩ := hR i hi
    exact ⟨h1, by rw [hv.pkru]; exact ((hv.code i hi).2 _ _ _).trans h2⟩
  · refine hv.frames x ?_ h2
    rw [hrsp, hqn]; omega

/-- What the assembled syscall ends in, by the answer of the handler. A continuing syscall
    stands between slots at the call site's return address, for the placement with the regions
    where the host put them, and the host can still serve every store fault if it could before
    (`s0`); the first words of the caller's frame are kept; a halting one has returned to the C caller. -/
def SyscallDone (arch : X64Arch) (a : X64Abi) (img : ByteArray) (ver : Version) (cfg : AgaveConfig)
    (bias : Nat) (ret : Nat → Addr → Prop) (thunk : CallKind → Addr → Prop) (HL : HostLayout)
    (st : PackedIrState) (kR : Nat) (o : StepOutcome) (s0 s : State) (g : HostSide) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  match o with
  | .cont vm' => g = .of vm' ∧ ∃ HL' : HostLayout,
      Between arch.profile (movedAbi a HL') img ver cfg vm' bias ret thunk kR { vm := vm' } 0 s ∧
      AbiWf (movedAbi a HL') ∧ Placed (movedAbi a HL') (.ofMem vm'.mem) ∧
      GuestMapped ver arch.profile.feat (oracleEnv a) HL' vm'.mem s ∧
      (HL.Servable arch.profile.feat (oracleEnv a) st.vm.mem s0 →
        HL'.Servable arch.profile.feat (oracleEnv a) vm'.mem s) ∧ HL'.flatPtr .stack = a.stackPtr ∧
      TrampOk arch.profile.feat (oracleEnv a) s.proc.mm.mem ∧
      ∀ d, d + 8 ≤ 56 → load64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get rsp) d) =
        load64 s0.proc.mm.mem (Addr.add (s0.cpu.gpr.get rsp) d)
  | .halt ec vm' => ec ≠ .ok ∧ HaltRel a ec { vm' with pc := st.vm.pc } s

/-- What holds at the resume block's exit, on the way to either end. `t` is the state after the
    callback. -/
structure FarSide (arch : X64Arch) (a : X64Abi) (img : ByteArray) (ver : Version)
    (HL' : HostLayout) (vmN : VmState) (q : Nat) (t s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  env    : HostEnv arch.profile a img s
  mapped : GuestMapped ver arch.profile.feat (oracleEnv a) HL' vmN.mem s
  keep   : ∀ x : Addr, a.stackBase.toNat + (q + 24) ≤ x.toNat →
    x.toNat < a.stackBase.toNat + (a.stackDepth + 8) → ¬ tblW a x →
    s.proc.mm.mem.readByte x = t.proc.mm.mem.readByte x
  codeR  : X86SpanPerm arch.profile.feat s a.codeSpan .read
  df     : s.cpu.rflags.df = t.cpu.rflags.df
  tramp  : TrampOk arch.profile.feat (oracleEnv a) s.proc.mm.mem
  serve  : HL'.Servable arch.profile.feat (oracleEnv a) vmN.mem t →
    HL'.Servable arch.profile.feat (oracleEnv a) vmN.mem s

theorem outZone_not_mapped (hwf : AbiWf a) {HL' : HostLayout} {m : GuestMem} {t : State} {q : Nat}
    (hq : q + 24 ≤ a.stackDepth + 8) (henv : HostEnv arch.profile a img t)
    (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL' m t) {x : Addr}
    (hx : X64HostOracle.MappedBytes (oracleEnv a) HL' m x) : ¬ OutZone a q x := by
  obtain ⟨n1, n2, n3⟩ :=
    X64HostOracle.mappedBytes_not_scratch hgm (envOk_of_hostEnv hwf henv) hx
  have n1' : ¬ (a.ctx.toNat ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 0x68) := n1
  have n2' : ¬ (a.ctx.toNat + 0xF8 ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 0x108) := n2
  have n3' : ¬ (a.stackBase.toNat ≤ x.toNat ∧ x.toNat < a.stackBase.toNat + (a.stackDepth + 8)) := n3
  rintro (hz | hz)
  · unfold Zone at hz; omega
  · have := tblW_inStack hwf x hz; omega

theorem farSide_of_wrote (hwf : AbiWf a) {HL' : HostLayout} {vmN : VmState} {q : Nat} {t s : State}
    (hq : q + 24 + 264 ≤ a.stackDepth) (henv : HostEnv arch.profile a img t)
    (he : HostEnv arch.profile a img s)
    (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL' vmN.mem t)
    (hR : X86SpanPerm arch.profile.feat t a.codeSpan .read)
    (htr : TrampOk arch.profile.feat (oracleEnv a) t.proc.mm.mem)
    (hw : Wrote (OutZone a q) t s) (hdf : s.cpu.rflags.df = t.cpu.rflags.df) :
    FarSide arch a img ver HL' vmN q t s := by
  have hst := hwf.stack_lt
  have hct := hwf.ctx_lt
  have hcs := hwf.ctx_stack_nat
  have hT : (oracleEnv a).tramp s.proc.mm.mem = (oracleEnv a).tramp t.proc.mm.mem := by
    refine hw.load64 (x := a.ctx.add 0xB0) fun i hi hx => ?_
    have e : ((a.ctx.add 0xB0).add i).toNat = a.ctx.toNat + (0xB0 + i) := by
      rw [addr_add_add, addr_add_toNat _ _ (by omega)]
    rcases hx with hx | hx
    · unfold Zone at hx; rw [e] at hx; omega
    · have := tblW_inStack hwf _ hx; rw [e] at this; omega
  exact {
    env := he
    mapped := hgm.frame (envOk_of_hostEnv hwf henv) hw.pkru hw.frame.check fun x hx =>
      hw.frame.read x (outZone_not_mapped hwf (by omega) henv hgm hx)
    keep := fun x h1 h2 h3 => hw.frame.read x (by
      rintro (hz | hz)
      · unfold Zone at hz; omega
      · exact h3 hz)
    codeR := hw.perm hR
    df := hdf
    tramp := ⟨by rw [hT]; exact htr.ne, by rw [hT]; exact htr.canon, by rw [hT]; exact htr.out⟩
    serve := fun hs => hs.frame hw.pkru hw.frame.check (fun _ => rfl) rfl }

theorem resumeGprs_regs {v : Nat → BitVec 64} {x1 x2 x3 x4 x5 x6 : BitVec 64} {vm : VmState}
    (hv : ∀ i, i < 10 → v i = (vm.getReg i.toUInt8).toBitVec) (i : Fin 10) :
    ({ rax := x1, rcx := x2, rdx := x3, rbx := v 0, rsp := x4, rbp := x5, rsi := v 2, rdi := v 1,
       r8 := v 3, r9 := v 4, r10 := v 5, r11 := v 6, r12 := v 7, r13 := v 8, r14 := v 9,
       r15 := x6 } : Gprs).get (hostReg i) = (vm.getReg i.val.toUInt8).toBitVec := by
  match i with
  | ⟨0, h⟩ => exact hv 0 h
  | ⟨1, h⟩ => exact hv 1 h
  | ⟨2, h⟩ => exact hv 2 h
  | ⟨3, h⟩ => exact hv 3 h
  | ⟨4, h⟩ => exact hv 4 h
  | ⟨5, h⟩ => exact hv 5 h
  | ⟨6, h⟩ => exact hv 6 h
  | ⟨7, h⟩ => exact hv 7 h
  | ⟨8, h⟩ => exact hv 8 h
  | ⟨9, h⟩ => exact hv 9 h

/-- Stack words above the caller's `rsp` and outside the window tables, across the whole
    syscall. -/
theorem keep_word (hwf : AbiWf a) {q : Nat} {s0 s : State}
    (hk : ∀ x : Addr, a.stackBase.toNat + (q + 24) ≤ x.toNat →
      x.toNat < a.stackBase.toNat + (a.stackDepth + 8) → ¬ tblW a x →
      s.proc.mm.mem.readByte x = s0.proc.mm.mem.readByte x) (o : Nat) (h1 : q + 24 ≤ o)
    (h2 : o + 8 ≤ a.stackDepth + 8) (h3 : o + 8 + 208 ≤ a.stackDepth ∨ a.stackDepth ≤ o + 48) :
    load64 s.proc.mm.mem (a.stackBase.add o) = load64 s0.proc.mm.mem (a.stackBase.add o) := by
  have hst := hwf.stack_lt
  have hD := hwf.stackRoom
  have hfb := X64Abi.frameBase_toNat hwf
  refine load64_congr fun i hi => ?_
  have e : ((a.stackBase.add o).add i).toNat = a.stackBase.toNat + (o + i) := by
    rw [addr_add_add, addr_add_toNat _ _ (by omega)]
  refine hk _ (by rw [e]; omega) (by rw [e]; omega) fun ht => ?_
  unfold tblW at ht
  rw [e, hfb] at ht
  omega

/-- **A continuing syscall is between slots again**, with the regions where the host put them. -/
theorem between_of_farSide {q kS kR : Nat} {refund : Int} {s0 t s : State} {HL' : HostLayout}
    {vm' : VmState} (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add (q + 24)) (hP : q + 24 + 264 ≤ a.stackDepth)
    (hfar : FarSide arch a img ver HL' vm' q t s)
    (hkeep : ∀ x : Addr, a.stackBase.toNat + (q + 24) ≤ x.toNat →
      x.toNat < a.stackBase.toNat + (a.stackDepth + 8) → ¬ tblW a x →
      s.proc.mm.mem.readByte x = s0.proc.mm.mem.readByte x)
    (hstk : HL'.flatPtr .stack = a.stackPtr)
    (hk : 11 ≤ vm'.regs.size ∧ vm'.frames = st.vm.frames ∧ vm'.getReg 10 = st.vm.getReg 10)
    (hrip : s.cpu.rip = a.codeBase.add kR)
    (hregs : ∀ i : Fin 10, s.cpu.gpr.get (hostReg i) = (vm'.getReg i.val.toUInt8).toBitVec)
    (hcu : s.cpu.gpr.get x64Cu = vm'.cu.toBitVec)
    (hrbp : s.cpu.gpr.get x64FrameTop = 0xFFFFFFFE00000000#64 + (st.vm.getReg 10).toBitVec +
      HL'.flatPtr .stack - BitVec.ofNat 64 bias)
    (hrsp : s.cpu.gpr.get rsp = a.stackBase.add (q + 24))
    (hdf : t.cpu.rflags.df = false)
    (htab : WinTables a ver cfg s.proc.mm.mem) :
    Between arch.profile (movedAbi a HL') img ver cfg vm' bias ret thunk kR { vm := vm' } 0 s := by
  have hi : X64HostInv arch.profile.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames
    (st.vm.getReg 10) s0 := h.rel.2
  have he' : HostEnv arch.profile (movedAbi a HL') img s :=
    { imgFits := hfar.env.imgFits, loaded := hfar.env.loaded, noAlias := hfar.env.noAlias
      ctxR := hfar.env.ctxR, ctxW := hfar.env.ctxW, stackR := hfar.env.stackR
      stackW := hfar.env.stackW, tf := hfar.env.tf, ac := hfar.env.ac, shstk := hfar.env.shstk }
  have hgm' : GuestMapped ver arch.profile.feat (oracleEnv (movedAbi a HL')) HL' vm'.mem s :=
    hfar.mapped
  obtain ⟨p1, p2, p3⟩ := hostParts_of_mapped (layoutOf_moved a HL') he' hgm'
  have hst := hwf.stack_lt
  have hD := hwf.stackRoom
  have hfb := X64Abi.frameBase_toNat hwf
  have hd0 := h.depth
  have hroom' := hroom
  unfold StackRoom at hroom'
  have hm : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ hd0
  have kw := keep_word hwf hkeep
  have hs := h.saved
  obtain ⟨k1, k2, k3⟩ := hk
  have hsv : SavedFrame a s.proc.mm.mem :=
    ⟨(kw _ (by omega) (by omega) (by omega)).trans hs.r15,
      (kw _ (by omega) (by omega) (by omega)).trans hs.r14,
      (kw _ (by omega) (by omega) (by omega)).trans hs.r13,
      (kw _ (by omega) (by omega) (by omega)).trans hs.r12,
      (kw _ (by omega) (by omega) (by omega)).trans hs.rbp,
      (kw _ (by omega) (by omega) (by omega)).trans hs.rbx,
      (kw _ (by omega) (by omega) (by omega)).trans hs.ret⟩
  refine ⟨⟨⟨⟨hfar.env.tf, k1, hregs⟩, by rw [hcu]; simp⟩, ?_⟩, hrip, hfar.env.loaded, ?_, htab, ?_,
    hfar.df.trans hdf, hfar.codeR, rfl⟩
  · show X64HostInv arch.profile.feat ((movedAbi a HL').site vm' bias ret thunk) vm'.mem vm'.frames
      (vm'.getReg 10) s
    rw [k2, k3]
    refine ⟨?_, ?_, p1, p2, p3, hfar.env.ac, hfar.env.shstk, hfar.env.noAlias⟩
    · rw [hrbp]
      unfold x64HostFrameTop
      rw [stackOff_eq]
      exact congrArg (· - BitVec.ofNat 64 bias) (BitVec.add_comm _ _)
    · rw [hrsp]
      have hf := hi.frames
      rw [hsp] at hf
      have hf' : FramesMapped (a.site vmE bias ret thunk) s.proc.mm.mem st.vm.frames
          (a.stackBase.add (q + 24)) (st.vm.getReg 10) := by
        refine hf.congr (show 112 * st.vm.frames.size ≤ a.frameBase.toNat by omega)
          (show a.frameBase.toNat + 56 ≤ 2 ^ 64 by omega) fun x h1 h2 => ?_
        rw [addr_add_toNat _ _ (by omega)] at h1
        have h2' : x.toNat < a.frameBase.toNat + 56 := h2
        refine hkeep x h1 (by omega) fun ht => ?_
        unfold tblW at ht
        omega
      exact hf'.rearena (A := (movedAbi a HL').arena vm'.mem) rfl hstk
  · exact ⟨hsv.r15, hsv.r14, hsv.r13, hsv.r12, hsv.rbp, hsv.rbx, hsv.ret⟩
  · show vm'.frames.size ≤ _
    rw [k2]; exact hd0

/-- **A halting syscall stands at the epilogue** with the handler's final guest state. -/
theorem epilogueEntry_of_farSide {q kS : Nat} {refund : Int} {s0 t s : State} {HL' : HostLayout}
    {vm' : VmState} {ec : ExitCode} {w : BitVec 32} (hwf : AbiWf a)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add (q + 24)) (hP : q + 24 + 264 ≤ a.stackDepth)
    (hfar : FarSide arch a img ver HL' vm' q t s)
    (hkeep : ∀ x : Addr, a.stackBase.toNat + (q + 24) ≤ x.toNat →
      x.toNat < a.stackBase.toNat + (a.stackDepth + 8) → ¬ tblW a x →
      s.proc.mm.mem.readByte x = s0.proc.mm.mem.readByte x)
    (h10 : vm'.getReg 10 = st.vm.getReg 10)
    (hregs : ∀ i : Fin 10, s.cpu.gpr.get (hostReg i) = (vm'.getReg i.val.toUInt8).toBitVec)
    (hcu : s.cpu.gpr.get x64Cu = vm'.cu.toBitVec)
    (hrsp : s.cpu.gpr.get rsp = a.stackBase.add (q + 24))
    (hrax : s.cpu.gpr.get rax = w.setWidth 64)
    (hw0 : w ≠ 0#32) (hwc : ec ≠ .syscallAbort → w = ec.toUInt32.toBitVec)
    (hrcx : s.cpu.gpr.get rcx = BitVec.ofNat 64 st.vm.pc) :
    EpilogueEntry arch.profile a img ec { vm' with pc := st.vm.pc } (q + 24) s := by
  have hi : X64HostInv arch.profile.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames
    (st.vm.getReg 10) s0 := h.rel.2
  have hh := hi.header
  rw [hsp] at hh
  have hD := hwf.stackRoom
  have hs := h.saved
  have kw := keep_word hwf hkeep
  have hd : ∀ (d : Nat) (v : BitVec 64), d ≤ 48 →
      load64 s0.proc.mm.mem ((a.stackBase.add (q + 24)).add d) = v →
      load64 s.proc.mm.mem (a.stackBase.add (q + 24 + d)) = v := by
    intro d v hd hv
    rw [kw _ (by omega) (by omega) (by omega), ← hv]
    exact congrArg _ (addr_add_add _ _ _).symm
  exact {
    env := hfar.env
    regs := hregs
    cu := hcu
    exit := by
      rw [hrax, setWidth_64_32]
      exact ⟨hwc, fun _ => hw0⟩
    haltPc := hrcx
    sp := hrsp
    spFits := by omega
    slotCtx := hd 8 _ (by omega) hh.ctx
    slotR10 := (hd 32 _ (by omega) hh.r10).trans (congrArg UInt64.toBitVec h10.symm)
    slotEntry := hd 48 _ (by omega) hh.entry
    saved := ⟨(kw _ (by omega) (by omega) (by omega)).trans hs.r15,
      (kw _ (by omega) (by omega) (by omega)).trans hs.r14,
      (kw _ (by omega) (by omega) (by omega)).trans hs.r13,
      (kw _ (by omega) (by omega) (by omega)).trans hs.r12,
      (kw _ (by omega) (by omega) (by omega)).trans hs.rbp,
      (kw _ (by omega) (by omega) (by omega)).trans hs.rbx,
      (kw _ (by omega) (by omega) (by omega)).trans hs.ret⟩ }

end

#trjitt_verify_axioms afterCall
#trjitt_verify_axioms farSide_of_wrote
#trjitt_verify_axioms between_of_farSide
#trjitt_verify_axioms epilogueEntry_of_farSide

end Trjitt.Backend.X64OpSimCall
