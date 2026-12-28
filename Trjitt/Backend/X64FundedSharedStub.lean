-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedMulti3Sim
import Trjitt.Backend.X64MemCallSim

/-!
# Shared entry to a funded multiply

A call starts with the ordinary caller PC in ECX. The one word pushed by
CALL stays there across the tests and the multiply. Failure transfers to
the normal prologue, which owns that word. Success consumes it with RET.
-/
set_option autoImplicit false
namespace Trjitt.Backend.X64FundedSharedStub
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86 Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64StoreFault (Is Keep)
open Trjitt.Backend.X64ColdStepper (x64CallFrameStep)
open Trjitt.Backend.X64OpSimMem (FramePos)
open Trjitt.Backend.X64FundedMulti3 Trjitt.Backend.X64FundedMulti3.Native

variable {arch : X64Arch} {p : Profile} {a : X64Abi} {img : ByteArray} {ir : PackedIrProg}
  {vmE vm0 : VmState} {st : PackedIrState} {bias k kR i : Nat} {β : Int}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {sys : SyscallHandler}
  {s t : State} {shape : X64FundedMulti3.Shape} {d : Int32} {f : UInt32} {off : UInt32 → Nat}

/-- The caller view is a proof device. The actual RSP is not advanced until RET. -/
theorem caller_view {kS q : Nat} {g : Gprs} {F : List Fact}
    (hwf : AbiWf a) (hroom : StackRoom a ir.cfg) (himg : img.size ≤ a.codeLen)
    (hL : Live p a img ir.version ir.cfg vmE bias ret thunk kS st β s)
    (hsp : s.cpu.gpr.get rsp = a.stackBase.add (q + 112)) (hq : q + 112 + 264 ≤ a.stackDepth)
    (h : CS a q (q+112) false s k g F t)
    (hg : ∀ r : X64Reg, r ≠ rcx → r ≠ rsp → g.get r = s.cpu.gpr.get r) :
    Live p a img ir.version ir.cfg vmE bias ret thunk k st β (frameView (a.stackBase.add (q+112)) t) := by
  have hB := hL.between hwf
  let sp := a.stackBase.add (q+112)
  have C : CS a 0 (q+112) false s k (g.set rsp sp) F (frameView sp t) := by
    obtain ⟨m,v,c,z,hx,fr,held⟩ := h
    refine ⟨m,v,c,z,⟨hx.rip,?_,hx.mem,hx.vec,hx.cf,hx.zf,hx.tf,hx.ac,hx.df,hx.pkru,hx.shstk⟩,
      fr.mono ?_,held⟩
    · dsimp only [frameView]; rw [hx.gpr]
    · intro x hx
      exact hx.imp_left fun ⟨h1,h2⟩ => ⟨by omega,h2⟩
  have G (r : X64Reg) (hr : r ≠ rcx) : (g.set rsp sp).get r = s.cpu.gpr.get r := by
    by_cases e : r = rsp
    · subst r; rw [gprs_get_set_self]; exact hsp.symm
    · rw [gprs_get_set_ne _ (Ne.symm e)]; exact hg r hr e
  exact Live.of_wrote hwf hroom himg hL
    (hB.below hwf hroom (hL.placed hwf) himg hsp hq (Nat.le_refl _) C
      (fun r _ hr _ _ => G r hr) ((G _ (by decide)).trans hB.rel.1.2)) rfl (by omega) C.wrote

theorem return_run
    (h : Live p a img ir.version ir.cfg vmE bias ret thunk k st β (frameView (a.stackBase.add (i+8)) s))
    (hc : CodeBuf.SliceAt img k (Trjitt.Emit.X64Encoder.ret.map byteToU8))
    (hsp : s.cpu.gpr.get rsp = a.stackBase.add i) (hi : i+8 ≤ a.stackSpan.len)
    (hm : load64 s.proc.mm.mem (a.stackBase.add i) = a.codeBase.add kR) (hk : kR < img.size) :
    ExecReach p s (Live p a img ir.version ir.cfg vmE bias ret thunk kR st β) := by
  obtain ⟨b,atS,L,I⟩ := h
  have hs : X86SpanPerm p.feat s a.stackSpan .read := I.env_ok.stack_read
  have cl : CodeBuf.LoadedX64 p.feat s a.codeBase img := atS.2
  have ip : s.cpu.rip = a.codeBase.add k := atS.1
  have run := step_ret p s a.stackSpan i b.1.1 I.inv.proc.ac I.inv.proc.shstk hs hi hsp
    (by change Addr.canonical _ (load64 _ (a.stackBase.add i)) = _; rw [hm]; exact (cl _ hk).1)
    (by rw [ip]; exact bytesAt_of_sliceAt_x64 cl hc)
  refine (ExecReach.of_steps run).mono ?_
  intro u hu
  change StateAt s u (load64 s.proc.mm.mem (a.stackBase.add i))
    (s.cpu.gpr.set rsp (a.stackBase.add (i+8))) at hu
  rw [hm] at hu
  apply scratch_live (ir := ir) (s := frameView (a.stackBase.add (i+8)) s) ⟨b,atS,L,I⟩
  exact ⟨s.cpu.gpr.rax,hu.proc_eq,hu.pkru_eq,hu.rip_eq,hu.tf_false,hu.gprs_eq,hu.vec_eq,hu.thread_eq,hu.acdf_eq⟩

set_option maxHeartbeats 1200000 in
/-- The stub alone. In the failure case even RCX and the return word are preserved. -/
theorem stub_run {pro : UInt32}
    (ha : AbiWf a) (hr : StackRoom a ir.cfg)
    (hop : ir.getSlot st.vm.pc = .callImm f)
    (hok : (decide (f.toNat ≥ ir.numSlots) || ir.getSlot f.toNat == .empty) = false)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hfund : β = 0 ∨ 1024 ≤ st.vm.cu.toInt)
    (hwf : OperandWf ir) (himg : img.size ≤ a.codeLen)
    (hcov : ir.version.manualStackFrameBump = false →
      StackCovers ir.version ir.cfg FrameGuest.stackBase.toNat vm0.mem.stack.data.size (vm0.getReg 10))
    (hFInv : ir.version.manualStackFrameBump = false → FrameInv ir.version ir.cfg (vm0.getReg 10) st.vm)
    (hstk : st.vm.mem.stack.data.size = vm0.mem.stack.data.size)
    (hFpos : ir.version.manualStackFrameBump = false → FramePos ir.cfg.stackFrameSize st)
    (cert : packedCert ir f.toNat shape = true) (hel : eligible ir shape bias d = true)
    (hsmall : img.size < 2^31) (hk : kR < img.size) (hp : off pro < img.size)
    (hc : ItemsAt img off k [.ins (stubBytes shape (Int32.ofInt bias) d), .rel [0xe9#8] pro])
    (hsp : s.cpu.gpr.get rsp = a.stackBase.add i) (hi : i+56 ≤ a.stackSpan.len)
    (hm : load64 s.proc.mm.mem (a.stackBase.add i) = a.codeBase.add kR)
    (h : Live p a img ir.version ir.cfg vmE bias ret thunk k st (β+1) (frameView (a.stackBase.add (i+8)) s)) :
    ExecReach p s fun u => Scratch s u (a.codeBase.add (off pro)) ∨
      Returned p a img ir vmE bias ret thunk sys st β kR u := by
  let body := bodyBytes shape (Int32.ofInt bias) d
  let hot := watermark true ++ (body ++ Trjitt.Emit.X64Encoder.ret)
  let gs := guardsAt true shape d hot.length
  let cold := k + (gs ++ hot).length
  obtain ⟨piece,jump,-⟩ := hc
  change CodeBuf.SliceAt img k ((gs ++ hot).map byteToU8) at piece
  change CodeBuf.SliceAt img cold ((jmpRel32 (rel32Disp (cold+5) (off pro))).map byteToU8) at jump
  have hj : cold + 5 ≤ img.size := jump.1
  have hat := h.2.1
  obtain ⟨L,I⟩ := h.2.2
  have ip : s.cpu.rip = a.codeBase.add k := hat.1
  have cl : CodeBuf.LoadedX64 p.feat s a.codeBase img := hat.2
  have hd : ir.cfg.maxCallDepth = 64 := by
    simp only [eligible,Bool.and_eq_true,beq_iff_eq] at hel; exact hel.1.2
  have hdn : st.vm.frames.size < 2^64 := by have := I.calls; omega
  have h10 : load64 s.proc.mm.mem ((a.stackBase.add (i+8)).add 32) = (st.vm.getReg 10).toBitVec :=
    I.inv.header.r10
  have dep : load64 s.proc.mm.mem ((a.stackBase.add (i+8)).add 40) = BitVec.ofNat 64 st.vm.frames.size :=
    I.inv.header.depth
  rw [addr_add_add] at h10 dep
  have guard := guards_exec (p := p) (s := s) (pushed := true) (fp := st.vm.getReg 10) (q := shape) (d := d) (hot := hot)
    (endIp := a.codeBase.add cold) h.1.1.1 I.inv.proc.ac (sp := a.stackSpan) I.env_ok.stack_read
    (o := i) hi hsp (by rw [hsp,addr_add_add]; exact h10)
    (by rw [hsp,addr_add_add]; exact dep) hdn
    (by rw [ip]; exact bytesAt_of_sliceAt_x64 cl piece)
    (by rw [ip,addr_add_add]) (cl cold (by omega)).1
    (by change (gs ++ hot).length < _; unfold cold at hj; omega)
  refine guard.trans ?_
  rintro t (⟨x,hx⟩ | ⟨pass,x,hx⟩)
  · have dst : t.cpu.rip.add 5 + (rel32Disp (cold+5) (off pro)).toBitVec.signExtend 64 =
        a.codeBase.add (off pro) := by
      rw [hx.rip_eq,addr_add_add]
      exact rel32_target_exact _ _ _ (by omega) (by omega)
    refine (ExecReach.of_steps (step_jmpRel32 p t _ hx.tf_false
      (by rw [dst]; exact (cl _ hp).1)
      (by rw [hx.rip_eq]; exact hx.bytesAt (bytesAt_of_sliceAt_x64 cl jump)))).mono ?_
    intro u hu
    rw [dst,hx.gprs_eq] at hu
    exact .inl ⟨x,hx.trans hu⟩
  · rw [ip,addr_add_add] at hx
    let sp := a.stackBase.add (i+8)
    have hv : Scratch (frameView sp s) (frameView sp t) (a.codeBase.add (k+gs.length)) := by
      refine ⟨x,hx.proc_eq,hx.pkru_eq,hx.rip_eq,hx.tf_false,?_,hx.vec_eq,hx.thread_eq,hx.acdf_eq⟩
      dsimp only [frameView]; rw [hx.gprs_eq]; rfl
    have live := scratch_live (ir := ir) h hv
    have pass' : Passed shape t.cpu.gpr st.vm.frames.size (st.vm.getReg 10) d := by
      rw [hx.gprs_eq]; exact pass
    rw [List.map_append] at piece
    have tail := piece.append_right
    rw [List.length_map] at tail
    change CodeBuf.SliceAt img (k+gs.length) ((watermark true ++ (body ++ Trjitt.Emit.X64Encoder.ret)).map byteToU8) at tail
    rw [List.map_append] at tail
    obtain ⟨o, ho, hup, hlo, _⟩ := (live.between ha).sp hr
    have eqo : o = i + 8 := by
      have hst := ha.stack_lt
      have hsp' : a.stackBase.add (i + 8) = a.stackBase.add o := ho
      have h1 := congrArg BitVec.toNat hsp'
      change i + 56 ≤ a.stackDepth + 8 at hi
      rw [addr_add_toNat _ _ (by omega), addr_add_toNat _ _ (by omega)] at h1
      omega
    subst eqo
    have hlo112 : 112 ≤ i + 8 := by
      have := pass'.2.1
      unfold StackRoom at hr
      omega
    refine (watermark_run (ir := ir) (s := t) (pushed := true) ha hr himg hlo112 hup
      (by rw [hx.gprs_eq]; exact hsp.trans (by simp)) tail.append_left live).trans ?_
    rintro v ⟨hv',eqg,_,word⟩
    rw [Nat.add_sub_cancel] at word
    have pv : Passed shape v.cpu.gpr st.vm.frames.size (st.vm.getReg 10) d := by rw [eqg]; exact pass'
    have code := tail.append_right
    rw [List.length_map,List.map_append] at code
    have r := code.append_right
    rw [List.length_map] at r
    refine (body_run (sys := sys) (s := v) (sp := sp) hop hok hcu hpc hcold hfund hwf himg
      hcov hFInv hstk hFpos cert hel pv code.append_left hv').trans ?_
    rintro u ⟨⟨n,vm,hn,hg,pc,fr,side,sz,wr,cu,hu⟩,esp,keep⟩
    have word : load64 u.proc.mm.mem (a.stackBase.add i) = a.codeBase.add kR := by
      refine Eq.trans ?_ (word.trans (by rw [hx.proc_eq]; exact hm))
      refine load64_congr fun j hj => ?_
      rw [addr_add_add,keep _ (by omega)]
    have usp : u.cpu.gpr.get rsp = a.stackBase.add i := by rw [esp,eqg,hx.gprs_eq]; exact hsp
    refine (return_run (ir := ir) (i := i) hu r usp (by omega) word hk).mono ?_
    exact fun _ ht => .inr ⟨n,vm,hn,hg,pc,fr,side,sz,wr,cu,ht⟩

#trjitt_verify_axioms stub_run

/-- Fixed-length code followed by one link to the already allocated prologue. -/
theorem emits (b : CodeBuf) (bs : List Byte) (pro : UInt32) :
    Emits b (emitJmpFixup (emitX64List b bs) pro) [.ins bs, .rel [0xe9#8] pro] :=
  Emits.rel (bo := (emitX64List b bs).emitU8 0xe9)
    (Emits.ins (Emits.refl b) (emitX64List_bytes b bs) rfl) rfl rfl

/-- What a miss may change: RAX, RDX and the flags. The callee's prologue reads neither. -/
def Touched (s t : State) (ip : Addr) : Prop := ∃ x y, StateAt s t ip ((s.cpu.gpr.set rax x).set rdx y)

theorem Touched.of_scratch {s t : State} {ip : Addr} (h : Scratch s t ip) : Touched s t ip :=
  let ⟨x, h⟩ := h; ⟨x, s.cpu.gpr.rdx, h⟩

set_option maxHeartbeats 1400000 in
/-- A call through any shared stub that either comes back with nothing changed but RAX or has done
    the callee's work (`run`): the three outcomes of the live direct-call arm. A failed guard reuses the
    existing prologue and the *same* return address. -/
theorem call_run_of {kS n : Nat} {s0 : State}
    {pc32 stub pro fault tested ooc epi : UInt32} {bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a ir.cfg) (himg : img.size ≤ a.codeLen)
    (hop : ir.getSlot st.vm.pc = .callImm f)
    (htgt : (decide (f.toNat ≥ ir.numSlots) || ir.getSlot f.toNat == .empty) = false)
    (hgap : ir.cfg.enableStackFrameGaps = false) (hfs : ir.cfg.stackFrameSize = 4096) (hmax : ir.cfg.maxCallDepth = 64)
    (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62)
    (hcu : ¬ st.vm.cu ≤ 0)
    (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (hpc32 : st.vm.pc = pc32.toNat)
    (hL : Live arch.profile a img ir.version ir.cfg vmE bias ret thunk kS st (β + 1) s0)
    (hsite : ItemsAt img off kS (callSiteItems pc32 0 stub))
    (hstub : off stub < img.size)
    (run : ∀ {i : Nat} {s : State}, s.cpu.gpr.get rsp = a.stackBase.add i → i+56 ≤ a.stackSpan.len →
      load64 s.proc.mm.mem (a.stackBase.add i) = a.codeBase.add (kS + itemsLen (callSiteItems pc32 0 stub)) →
      Live arch.profile a img ir.version ir.cfg vmE bias ret thunk (off stub) st (β+1) (frameView (a.stackBase.add (i+8)) s) →
      ExecReach arch.profile s fun u => Touched s u (a.codeBase.add (off pro)) ∨
        Returned arch.profile a img ir vmE bias ret thunk sys st β (kS + itemsLen (callSiteItems pc32 0 stub)) u)
    (hproI : ItemsAt img off (off pro) (proItems n
      (Int32.ofInt ((ir.cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ir.version ir.cfg) fault))
    (hpad : ItemsAt img off (off fault) (depthFaultItems tested))
    (hfault : off fault < img.size)
    (hret : ret (st.vm.pc + 1) (a.codeBase.add (kS + itemsLen (callSiteItems pc32 0 stub))))
    (hth : thunk (.direct n (st.vm.pc + 1)) (a.codeBase.add (kS + itemsLen (callSiteItems pc32 0 stub))))
    (hT : TestedEpiAt img off tested ooc epi bE) :
    ExecReach arch.profile s0 fun s' =>
      (stepPackedIr ir sys st = .halt .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } ∧
        if 0 ≤ st.vm.cu.toInt - 1 - β then HaltRel a .callDepthExceeded { st.vm with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) } s'
        else HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 } s') ∨
      (stepPackedIr ir sys st = .cont (PackedIrState.clearWins (calledVm ir st f.toNat)) ∧
        Live arch.profile a img ir.version ir.cfg vmE bias ret thunk
          (off pro + itemsLen (proItems n (Int32.ofInt ((ir.cfg.maxCallDepth - 1 : Nat) : Int))
            (x64CallFrameStep ir.version ir.cfg) fault)) { vm := calledVm ir st f.toNat } β s') ∨
      Returned arch.profile a img ir vmE bias ret thunk sys st β
        (kS + itemsLen (callSiteItems pc32 0 stub)) s' := by
  have hB := hL.between hwf
  obtain ⟨p, hsp, hp1, hp2, hH0⟩ := hB.sp hroom
  have hst := hwf.stack_lt; have hct := hwf.ctx_lt; have hcs := hwf.ctx_stack_nat; have hD := hwf.stackRoom
  have hroom' := hroom; unfold StackRoom at hroom'
  have hm_dep : 112 * st.vm.frames.size ≤ 112 * ir.cfg.maxCallDepth := Nat.mul_le_mul_left _ hB.depth
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 112 := ⟨p - 112, by omega⟩
  have henv := hB.env himg
  have z0 : RunIn arch.profile a img (q + 112) s0 := ⟨hwf, henv, by omega⟩
  -- Step 1: Execute `callSiteItems pc32 0 stub` (`mov rcx, pc32; call stub`)
  let kR := kS + itemsLen (callSiteItems pc32 0 stub)
  have hkR_eq : kR = kS + (mov32ri rcx pc32).length + 5 := by
    dsimp only [kR]; unfold callSiteItems optIns; simp [itemsLen, Item.len, Nat.add_assoc]
  unfold callerHeader at hH0
  have hcs0 := CS.start (lo := q) (c := false) z0 hB.rip hH0
  simp only [callSiteItems, optIns, beq_self_eq_true, ↓reduceIte, List.nil_append, ItemsAt] at hsite
  obtain ⟨cs1, cs2, -⟩ := hsite
  krun hcs0.mov32ri z0 rcx pc32 cs1 => s1 h1
  krun h1.call z0 (off stub) (q + 104) hsp (by omega) (by omega) (by kclear) hstub cs2 => sT hS
  have hwT : Wrote (Zone a q (q + 112) false) s0 sT := hS.wrote
  have hdfT : sT.cpu.rflags.df = s0.cpu.rflags.df := hS.df
  have hgT : sT.cpu.gpr = (s0.cpu.gpr.set rcx (pc32.toBitVec.setWidth 64)).set rsp (a.stackBase.add (q + 104)) := hS.gpr
  have heT := hS.env z0
  have hHT : Held a sT.proc.mm.mem (.w64 (.stk (q + 104)) (a.codeBase.add kR) ::
      callerHeader (q + 112) a.ctx (BitVec.ofNat 64 st.vm.frames.size) (st.vm.getReg 10).toBitVec a.frameBase) := by
    have hT_held := hS.held
    rw [← hkR_eq] at hT_held
    exact fun f hf => hT_held f (by unfold callerHeader at hf; exact hf)
  have view := caller_view (ir := ir) hwf hroom himg hL hsp hp1 hS (by
    intro r h1 h2
    change ((s0.cpu.gpr.set rcx (pc32.toBitVec.setWidth 64)).set rsp (a.stackBase.add (q+104))).get r = _
    rw [gprs_get_set_ne _ (Ne.symm h2),gprs_get_set_ne _ (Ne.symm h1)])
  have hmem : load64 sT.proc.mm.mem (a.stackBase.add (q+104)) = a.codeBase.add kR :=
    (hHT _ (List.mem_cons_self ..)).2
  refine (run (i := q+104) (by rw [hgT,gprs_get_set_self])
    (by show q+104+56 ≤ a.stackDepth+8; omega) hmem view).trans ?_
  rintro u (⟨x,y,hx⟩ | done)
  · let g := (sT.cpu.gpr.set rax x).set rdx y
    have isP : Is sT.cpu.pkru sT.cpu.rflags.df u
        ⟨Addr.add (oracleEnv a).code.base (off pro),g,sT.proc.mm.mem,u.cpu.vec,u.cpu.rflags.cf,u.cpu.rflags.zf⟩ :=
      ⟨hx.rip_eq,hx.gprs_eq,by rw [hx.proc_eq],rfl,rfl,rfl,hx.tf_false,
        hx.ac_eq.trans heT.ac,hx.df_eq,hx.pkru_eq,by rw [hx.thread_eq]; exact heT.shstk⟩
    have kg : Keep [rax,rcx,rdx] sT.cpu.gpr g := by
      intro r hr
      exact (gprs_get_set_ne _ (by intro he; subst r; simp at hr) _).trans (gprs_get_set_ne _ (by intro he; subst r; simp at hr) _)
    by_cases hdep : st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth
    · refine (X64MemCall.refused_depth_halt hwf hroom himg (by omega) hpc32 hv hB hdep hsp hp1 hwT
        hgT hHT hproI hpad hfault hT isP (.refl heT.noAlias) kg rfl).mono fun _ ht =>
        .inl ⟨guest_callImm_depth hcu hpc hcold hop htgt hdep, ?_⟩
      split at ht <;> rename_i he <;> simp only [he,↓reduceIte] <;> exact ht
    · refine (X64MemCall.refused_call_live (ir := ir) (t := f) hwf hroom himg rfl rfl
        (by omega) (by rw [hgap,hfs]; decide) hL hdep hsp hp1 hwT hdfT hgT hHT hproI hfault
        hret hth isP (.refl heT.noAlias) kg).mono ?_
      exact fun _ ht => .inr (.inl ⟨guest_callImm hcu hpc hcold hop htgt hdep,ht⟩)
  · exact .refl (.inr (.inr done))

/-- The same three outcomes as the live direct-call arm. A failed guard
    reuses the existing prologue and the *same* return address. -/
theorem call_run {kS n first : Nat} {s0 : State}
    {pc32 stub pro fault tested ooc epi : UInt32} {bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a ir.cfg) (himg : img.size ≤ a.codeLen)
    (hsmall : img.size < 2^31) (hir : OperandWf ir)
    (hcov : ir.version.manualStackFrameBump = false →
      StackCovers ir.version ir.cfg FrameGuest.stackBase.toNat vm0.mem.stack.data.size (vm0.getReg 10))
    (hFInv : ir.version.manualStackFrameBump = false → FrameInv ir.version ir.cfg (vm0.getReg 10) st.vm)
    (hstk : st.vm.mem.stack.data.size = vm0.mem.stack.data.size)
    (hFpos : ir.version.manualStackFrameBump = false → FramePos ir.cfg.stackFrameSize st)
    (hop : ir.getSlot st.vm.pc = .callImm f)
    (htgt : (decide (f.toNat ≥ ir.numSlots) || ir.getSlot f.toNat == .empty) = false)
    (hs : site ir (targets ir) bias (some first) st.vm.pc f.toNat = some (shape,d))
    (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62)
    (hfund : β = 0 ∨ 1024 ≤ st.vm.cu.toInt) (hcu : ¬ st.vm.cu ≤ 0)
    (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (hpc32 : st.vm.pc = pc32.toNat)
    (hL : Live arch.profile a img ir.version ir.cfg vmE bias ret thunk kS st (β + 1) s0)
    (hsite : ItemsAt img off kS (callSiteItems pc32 0 stub))
    (hstub : off stub < img.size)
    (hI : ItemsAt img off (off stub) [.ins (stubBytes shape (Int32.ofInt bias) d), .rel [0xe9#8] pro])
    (hproI : ItemsAt img off (off pro) (proItems n
      (Int32.ofInt ((ir.cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ir.version ir.cfg) fault))
    (hpad : ItemsAt img off (off fault) (depthFaultItems tested))
    (hpro : off pro < img.size) (hfault : off fault < img.size)
    (hkR : kS + itemsLen (callSiteItems pc32 0 stub) < img.size)
    (hret : ret (st.vm.pc + 1) (a.codeBase.add (kS + itemsLen (callSiteItems pc32 0 stub))))
    (hth : thunk (.direct n (st.vm.pc + 1)) (a.codeBase.add (kS + itemsLen (callSiteItems pc32 0 stub))))
    (hT : TestedEpiAt img off tested ooc epi bE) :
    ExecReach arch.profile s0 fun s' =>
      (stepPackedIr ir sys st = .halt .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } ∧
        if 0 ≤ st.vm.cu.toInt - 1 - β then HaltRel a .callDepthExceeded { st.vm with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) } s'
        else HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 } s') ∨
      (stepPackedIr ir sys st = .cont (PackedIrState.clearWins (calledVm ir st f.toNat)) ∧
        Live arch.profile a img ir.version ir.cfg vmE bias ret thunk
          (off pro + itemsLen (proItems n (Int32.ofInt ((ir.cfg.maxCallDepth - 1 : Nat) : Int))
            (x64CallFrameStep ir.version ir.cfg) fault)) { vm := calledVm ir st f.toNat } β s') ∨
      Returned arch.profile a img ir vmE bias ret thunk sys st β
        (kS + itemsLen (callSiteItems pc32 0 stub)) s' := by
  obtain ⟨cert,hel⟩ := site_ok hs
  have ⟨hgap,hfs,hmax⟩ : ir.cfg.enableStackFrameGaps = false ∧ ir.cfg.stackFrameSize = 4096 ∧
      ir.cfg.maxCallDepth = 64 := by
    simp only [eligible,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hel
    exact ⟨hel.1.1.1.2,hel.1.1.2,hel.1.2⟩
  exact call_run_of hwf hroom himg hop htgt hgap hfs hmax hv hcu hpc hcold hpc32 hL hsite hstub
    (fun h1 h2 h3 h4 => (stub_run (sys := sys) hwf hroom hop htgt hcu hpc hcold hfund hir himg hcov hFInv hstk hFpos
      cert hel hsmall hkR hpro hI h1 h2 h3 h4).mono fun _ o => o.imp Touched.of_scratch id) hproI hpad hfault hret hth hT

#trjitt_verify_axioms emits
#trjitt_verify_axioms call_run_of
#trjitt_verify_axioms call_run
end Trjitt.Backend.X64FundedSharedStub
