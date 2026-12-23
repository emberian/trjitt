import Trjitt.Backend.X64SyscallFar

/-!
# `callSyscall` over the oracle machine

`callSyscall_done`: site, trampoline, one contract step, trampoline, and back.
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

/-! ## The whole cycle -/

section

variable {arch : X64Arch} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig}
  {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
  {st : PackedIrState} {off : UInt32 → Nat} {sys : SyscallHandler}

/-- What `SyscallResult` says of either answer: the guest state in the context, a layout that maps
    its memory, and the exit code. -/
theorem syscallResult_common {HL : HostLayout} {vm : VmState} {hash : UInt32} {s t : State}
    (h : SyscallResult ver arch.profile.feat (oracleEnv a) sys HL vm hash s t) :
    ∃ vmN HL', CtxHolds (oracleEnv a) vmN t.proc.mm.mem ∧
      GuestMapped ver arch.profile.feat (oracleEnv a) HL' vmN.mem t ∧
      match sys hash vm with
      | .cont vm' => vm' = vmN ∧ (oracleEnv a).exitCode t.proc.mm.mem = 0 ∧
          (HL.Servable arch.profile.feat (oracleEnv a) vm.mem s →
            HL'.Servable arch.profile.feat (oracleEnv a) vm'.mem t) ∧ HL'.flatPtr .stack = HL.flatPtr .stack ∧
          ((oracleEnv a).faultKind t.proc.mm.mem = 0x80000000 →
            HL'.flatPtr = HL.flatPtr ∧
            ∀ rid, (getRegion vm'.mem rid).data.size = (getRegion vm.mem rid).data.size ∧
              (getRegion vm'.mem rid).writable = (getRegion vm.mem rid).writable)
      | .halt ec vm' => vm' = vmN ∧ (oracleEnv a).exitCode t.proc.mm.mem ≠ 0 ∧
          (ec ≠ .syscallAbort → (oracleEnv a).exitCode t.proc.mm.mem = ec.toUInt32.toBitVec) := by
  unfold SyscallResult at h
  cases hs : sys hash vm with
  | cont vm' =>
    rw [hs] at h
    obtain ⟨h1, h2, -, HL', h4, h5, h6, h7⟩ := h
    exact ⟨vm', HL', h2, h4, rfl, h1, h5, h6, h7⟩
  | halt ec vm' =>
    rw [hs] at h
    obtain ⟨h1, h2, h3, HL', h4⟩ := h
    exact ⟨vm', HL', h3, h4, rfl, h1, h2⟩

/-- Facts name stack and context places only, so moving the regions keeps them. -/
theorem held_moved {L : HostLayout} {m : ZellicX86.Memory} {F : List Fact} (h : Held a m F) :
    Held (movedAbi a L) m F := by
  intro f hf
  obtain ⟨h1, h2⟩ := h f hf
  cases f with
  | w64 l v => cases l <;> exact ⟨h1, h2⟩
  | w32 l v => cases l <;> exact ⟨h1, h2⟩

/-- **A syscall's cycle over the oracle machine**, for any site that reaches the callback (`hin`) with the trampoline's words in the
    frame and the return address `kR`. The site and the trampoline sync the guest into the context and reach the callback
    with the block's debit refunded; one contract step answers as the handler `sys` does; the
    trampoline refills the window tables when regions may have moved, reloads the guest and
    either returns to the call site, between slots again, or unwinds to the C caller with the
    handler's exit code. -/
theorem syscall_cycle {H : HostCallContract ver arch.profile (oracleEnv a) sys}
    {HL : HostLayout} {kS kR refund : Nat} {s0 : State} {hash pc32 tramp refresh epi : UInt32}
    {bR bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hrefund : refund < 2 ^ 31) (hbias : bias < 2 ^ 31) (hpc : st.vm.pc = pc32.toNat)
    (hkeeps : SyscallKeeps sys)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hHL : LayoutOf a HL)
    (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL st.vm.mem s0)
    (hsv : HL.Servable arch.profile.feat (oracleEnv a) st.vm.mem s0)
    (htr : TrampOk arch.profile.feat (oracleEnv a) s0.proc.mm.mem)
    (hin : ∀ {q : Nat} {T X : BitVec 64}, RunIn arch.profile a img (q + 24) s0 → s0.cpu.gpr.get rsp = a.stackBase.add (q + 24) →
      Held a s0.proc.mm.mem (callerHeader (q + 24) a.ctx (BitVec.ofNat 64 st.vm.frames.size) (st.vm.getReg 10).toBitVec a.frameBase ++
        [.w64 (.ctx 0xB0) T, .w64 (.ctx 0x108) X]) → ¬ T = 0#64 → Addr.canonical arch.profile.feat.la57 T = true →
      X ≠ BitVec.allOnes 64 → ∃ g', g'.rdi = a.ctx ∧ g'.rsp = a.stackBase.add q ∧
        ExecReach arch.profile s0 (CS a q (q + 24) true s0 (T - a.codeBase).toNat g'
          (callbackFacts a s0.cpu.gpr q (oHint (off tramp)) kR (pc32.toBitVec.setWidth 64) (st.vm.getReg 10).toBitVec
            (BitVec.ofNat 64 st.vm.frames.size) a.frameBase
            (s0.cpu.gpr.r15 + (Int32.ofInt refund).toBitVec.signExtend 64) T X hash)))
    (htramp : TrampAt img off (off tramp) bias refresh epi)
    (hkR : kR < img.size)
    (hrf : off refresh < img.size) (hepi : off epi < img.size)
    (hemR : EmittedAt bR (emitRet (emitX64InitRegionTables ver cfg bR rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img (off refresh))
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    arch.OReachSide H s0 (.of st.vm)
      (SyscallDone arch a img ver cfg bias ret thunk HL st
        kR (sys hash (syscallVm st)) s0) := by
  obtain ⟨P, hsp, hp1, hp2, hH⟩ := h.sp hwf hroom
  have hi : X64HostInv arch.profile.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames
    (st.vm.getReg 10) s0 := h.rel.2
  have hroom' := hroom
  unfold StackRoom at hroom'
  have hm : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ h.depth
  obtain ⟨q, rfl⟩ : ∃ q, P = q + 24 := ⟨P - 24, by omega⟩
  have hst := hwf.stack_lt
  have hD := hwf.stackRoom
  have hfb := X64Abi.frameBase_toNat hwf
  have hal : (a.stackBase.toNat + (q + 24)) % 16 = 0 := by
    have h1 := framesMapped_aligned hi.frames (show 112 * st.vm.frames.size ≤ a.frameBase.toNat by omega)
    have h2 : (a.site vmE bias ret thunk).entryRsp.toNat = a.frameBase.toNat := rfl
    rw [hsp, h2, hfb, addr_add_toNat _ _ (by omega)] at h1
    have := hwf.stackAligned
    omega
  have henv := h.env himg
  have z : RunIn arch.profile a img (q + 24) s0 := ⟨hwf, henv, by omega⟩
  have hTload : (oracleEnv a).tramp s0.proc.mm.mem = load64 s0.proc.mm.mem (a.ctx.add 0xB0) := rfl
  have hne := htr.ne
  have hcan := htr.canon
  rw [hTload] at hne hcan
  -- the table pointer is a canonical address, so the native leaf is not taken
  have hX : load64 s0.proc.mm.mem (a.ctx.add 0x108) ≠ BitVec.allOnes 64 := by
    intro hx
    have hp : load64 s0.proc.mm.mem (a.ctx.add 0x108) = HL.extPtr := hgm.ext_ptr
    have hc := hgm.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    dsimp only at hc
    rw [← hp, hx] at hc
    have : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
    omega
  have hH' : Held a s0.proc.mm.mem (callerHeader (q + 24) a.ctx
      (BitVec.ofNat 64 st.vm.frames.size) (st.vm.getReg 10).toBitVec a.frameBase ++
      [.w64 (.ctx 0xB0) (load64 s0.proc.mm.mem (a.ctx.add 0xB0)),
       .w64 (.ctx 0x108) (load64 s0.proc.mm.mem (a.ctx.add 0x108))]) := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hH f hf
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact ⟨show 0xB0 + 8 ≤ 2328 by decide, rfl⟩
      · exact ⟨show 0x108 + 8 ≤ 2328 by decide, rfl⟩
  obtain ⟨gC, gC1, gC2, hrun⟩ := hin z hsp hH' hne hcan hX
  refine X64Arch.OReachSide.trans ((oreach_of_execReach H hrun) _) ?_
  rintro s1 _ ⟨h1, rfl⟩
  obtain ⟨hent, hat⟩ := sysEntry_of_in hwf himg h hsp hp1 hal hrefund hgm hsv htr rfl h1 gC1 gC2
  obtain ⟨t, g', hcall⟩ := H.returns (s := s1) (g := .of (syscallVm st))
    (Or.inr ⟨HL, syscallVm st, hash, hent, rfl⟩)
  refine X64Arch.OReachSide.trans (X64Arch.OReachSide.call hat hcall) ?_
  rintro u gu ⟨hu, hgu⟩
  rw [hu, hgu]
  clear hu hgu u gu
  have hsysv := H.sysv hcall
  obtain ⟨hres, hside⟩ := H.sys_sound hcall hent
  -- the state after the callback
  have he1 := h1.env z
  have w1 := h1.wrote
  have fact1 := fun f hf => (h1.held f hf).2
  unfold callbackFacts at fact1
  obtain ⟨he2, hrip2, hrsp2, hR2, hstack2⟩ := afterCall hwf (by omega) he1
    (by rw [h1.gpr]; exact gC2) (fact1 (.w64 (.stk q) _) (by kmem)) (w1.perm h.codeR) hsysv
  have htr1 : TrampOk arch.profile.feat (oracleEnv a) s1.proc.mm.mem := by
    have e : (oracleEnv a).tramp s1.proc.mm.mem = (oracleEnv a).tramp s0.proc.mm.mem :=
      fact1 (.w64 (.ctx 0xB0) _) (by kmem)
    exact ⟨by rw [e]; exact htr.ne, by rw [e]; exact htr.canon, by rw [e]; exact htr.out⟩
  have htr2 := hsysv.tramp htr1
  obtain ⟨vmN, HL', hhold, hgmN, hcase⟩ := syscallResult_common hres
  have hwf' := movedAbi_wf hwf hgmN
  have he2' : HostEnv arch.profile (movedAbi a HL') img t :=
    { imgFits := he2.imgFits, loaded := he2.loaded, noAlias := he2.noAlias
      ctxR := he2.ctxR, ctxW := he2.ctxW, stackR := he2.stackR
      stackW := he2.stackW, tf := he2.tf, ac := he2.ac, shstk := he2.shstk }
  have word2 : ∀ (o : Nat) (v : BitVec 64), q + 8 ≤ o → o + 8 ≤ a.stackDepth + 8 →
      load64 s1.proc.mm.mem (a.stackBase.add o) = v → load64 t.proc.mm.mem (a.stackBase.add o) = v := by
    intro o v h3 h4 hv
    rw [← hv]
    refine load64_congr fun i hi' => hstack2 _ ?_ ?_ <;>
      (rw [addr_add_add, addr_add_toNat _ _ (by omega)]; omega)
  have hF2 : Held a t.proc.mm.mem (.w32 (.ctx 0x104) ((oracleEnv a).faultKind t.proc.mm.mem) ::
      .w64 (.stk (q + 32)) a.ctx :: .w64 (.stk (q + 72)) a.frameBase ::
      resumeFacts a q kR
        (fun i => (vmN.getReg i.toUInt8).toBitVec) (pc32.toBitVec.setWidth 64)
        (st.vm.getReg 10).toBitVec vmN.cu.toBitVec (HL'.flatPtr .stack)
        ((oracleEnv a).exitCode t.proc.mm.mem)) := by
    have sw : ∀ (o : Nat) (v : BitVec 64), q + 8 ≤ o → o + 8 ≤ a.stackDepth + 8 →
        load64 s1.proc.mm.mem (a.stackBase.add o) = v →
        (Fact.w64 (.stk o) v).loc.Fits a (Fact.w64 (.stk o) v).len ∧
          (Fact.w64 (.stk o) v).Holds a t.proc.mm.mem :=
      fun o v h3 h4 hv => ⟨h4, word2 o v h3 h4 hv⟩
    have cw : ∀ (i : Nat), i < 11 → load64 t.proc.mm.mem (a.ctx.add (8 * i)) =
        (vmN.regs[i]!).toBitVec := hhold.1
    intro f hf
    unfold resumeFacts at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact ⟨show 0x104 + 4 ≤ 2328 by decide, rfl⟩
    · exact sw _ _ (by omega) (by omega) (fact1 (.w64 (.stk (q + 24 + 8)) _) (by kmem))
    · exact sw _ _ (by omega) (by omega) (fact1 (.w64 (.stk (q + 24 + 48)) _) (by kmem))
    · exact sw _ _ (by omega) (by omega) (fact1 (.w64 (.stk (q + 8)) _) (by kmem))
    · exact sw _ _ (by omega) (by omega) (fact1 (.w64 (.stk (q + 16)) _) (by kmem))
    · exact sw _ _ (by omega) (by omega) (fact1 (.w64 (.stk (q + 24 + 32)) _) (by kmem))
    · exact ⟨show 0 + 8 ≤ 2328 by decide, cw 0 (by decide)⟩
    · exact ⟨show 8 + 8 ≤ 2328 by decide, cw 1 (by decide)⟩
    · exact ⟨show 16 + 8 ≤ 2328 by decide, cw 2 (by decide)⟩
    · exact ⟨show 24 + 8 ≤ 2328 by decide, cw 3 (by decide)⟩
    · exact ⟨show 32 + 8 ≤ 2328 by decide, cw 4 (by decide)⟩
    · exact ⟨show 40 + 8 ≤ 2328 by decide, cw 5 (by decide)⟩
    · exact ⟨show 48 + 8 ≤ 2328 by decide, cw 6 (by decide)⟩
    · exact ⟨show 56 + 8 ≤ 2328 by decide, cw 7 (by decide)⟩
    · exact ⟨show 64 + 8 ≤ 2328 by decide, cw 8 (by decide)⟩
    · exact ⟨show 72 + 8 ≤ 2328 by decide, cw 9 (by decide)⟩
    · exact ⟨show 0x58 + 8 ≤ 2328 by decide, hhold.2⟩
    · exact ⟨show 0x78 + 8 ≤ 2328 by decide, hgmN.flat_ptr .stack⟩
    · exact ⟨show 0x60 + 4 ≤ 2328 by decide, rfl⟩
  refine X64Arch.OReachSide.trans ((oreach_of_execReach H (sysBack_run (a := movedAbi a HL')
    (ver := ver) (cfg := cfg) (kR := kR)
    (v := fun i => (vmN.getReg i.toUInt8).toBitVec) (pcv := pc32.toBitVec.setWidth 64)
    (r10v := (st.vm.getReg 10).toBitVec) (cu := vmN.cu.toBitVec) (spv := HL'.flatPtr .stack)
    (ec := (oracleEnv a).exitCode t.proc.mm.mem) (fk := (oracleEnv a).faultKind t.proc.mm.mem) hwf' he2' hp1 hrip2 hrsp2 (held_moved hF2) (regionCtx_of_mapped hgmN) htramp hrf
    hemR)) _) ?_
  rintro s3 _ ⟨⟨e3, r3, i3, p3, F3, w3, d3, t3, n3⟩, rfl⟩
  have z3 : RunIn arch.profile (movedAbi a HL') img (q + 24) s3 :=
    ⟨hwf', e3, by show q + 24 ≤ a.stackDepth + 8; omega⟩
  refine X64Arch.OReachSide.trans ((oreach_of_execReach H (sysResume_run (a := movedAbi a HL') z3 r3
    i3 p3 F3 htramp hbias hkR hepi)) _) ?_
  rintro s4 _ ⟨h4, rfl⟩
  -- facts common to both ends, once the run `s3 → s4` is known to stay in its zone
  have far : ∀ {k : Nat} {g : Gprs}, CS (movedAbi a HL') q (q + 24) true s3 k g [] s4 →
      FarSide arch a img ver HL' vmN q t s4 := by
    intro k g hc
    have he4 := hc.env z3
    have w4 : Wrote (OutZone a q) t s4 := Wrote.trans w3 (hc.wrote.mono fun _ => Or.inl)
    exact farSide_of_wrote hwf hp1 he2
      { imgFits := he4.imgFits, loaded := he4.loaded, noAlias := he4.noAlias
        ctxR := he4.ctxR, ctxW := he4.ctxW, stackR := he4.stackR
        stackW := he4.stackW, tf := he4.tf, ac := he4.ac, shstk := he4.shstk }
      hgmN hR2 htr2 w4 (hc.df.trans d3)
  have keep0 : FarSide arch a img ver HL' vmN q t s4 → ∀ x : Addr,
      a.stackBase.toNat + (q + 24) ≤ x.toNat →
      x.toNat < a.stackBase.toNat + (a.stackDepth + 8) → ¬ tblW a x →
      s4.proc.mm.mem.readByte x = s0.proc.mm.mem.readByte x := by
    intro hf x h5 h6 h7
    refine (hf.keep x h5 h6 h7).trans ((hstack2 x (by omega) h6).trans (w1.frame.read x ?_))
    have h8 := hwf.ctx_stack_nat
    unfold Zone
    omega
  have hbandpc : pc32.toBitVec.setWidth 64 = BitVec.ofNat 64 st.vm.pc := by
    rw [hpc]
    apply BitVec.eq_of_toNat_eq
    have : pc32.toBitVec.toNat < 2 ^ 32 := pc32.toBitVec.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rfl
  have hwfR : RegsWf (syscallVm st) := h.rel.1.1.2.1
  have hdf2 : t.cpu.rflags.df = false := hsysv.df
  cases hs : sys hash (syscallVm st) with
  | cont vm' =>
    rw [hs] at hcase
    obtain ⟨rfl, hec, hfix, hstk, hhint⟩ := hcase
    obtain ⟨k1, -, k3, k4, k5⟩ := hkeeps.cont hwfR hs
    replace h4 := (ite_eq_left (show (oracleEnv a).exitCode t.proc.mm.mem = 0#32 from hec)).mp h4
    have hf := far h4
    have hstk' : HL'.flatPtr .stack = a.stackPtr := hstk.trans hHL.2.1
    refine X64Arch.OReachSide.refl ⟨hside _ hs, HL', between_of_farSide hwf hroom h hsp hp1 hf (keep0 hf) hstk'
      ⟨k1, k3, k4⟩ h4.rip (fun i => ?_) (by rw [h4.gpr]; rfl) (by rw [h4.gpr]; rfl)
      (by rw [h4.gpr]; rfl) hdf2 ?_, hwf', placed_of_mapped hwf hgmN, hf.mapped,
      fun hsv => hf.serve (hfix (hsv.frame w1.pkru w1.frame.check (fun _ => rfl) rfl)), hstk',
      hf.tramp, fun d hd => ?_⟩
    rotate_left 2
    · -- the caller's frame, below the tables
      have hr4 : s4.cpu.gpr.get rsp = a.stackBase.add (q + 24) := by rw [h4.gpr]; rfl
      rw [hr4, hsp]
      refine load64_congr fun i hi' => keep0 hf _ ?_ ?_ fun ht => ?_
      · rw [addr_add_add, addr_add_add, addr_add_toNat _ _ (by omega)]; omega
      · rw [addr_add_add, addr_add_add, addr_add_toNat _ _ (by omega)]; omega
      · unfold tblW at ht
        rw [addr_add_add, addr_add_add, addr_add_toNat _ _ (by omega), hfb] at ht
        omega
    · rw [h4.gpr]
      exact resumeGprs_regs (v := fun i => (vm'.getReg i.toUInt8).toBitVec) (fun _ _ => rfl) i
    · -- the window tables: refilled, or the old ones when the host promised nothing moved
      have hz34 : Wrote (Zone (movedAbi a HL') q (q + 24) true) s3 s4 := h4.wrote
      have tz : ∀ {u u' : State}, Wrote (Zone a q (q + 24) true) u u' → ∀ o, 56 ≤ o → o + 8 ≤ 216 →
          load64 u'.proc.mm.mem (a.frameBase.add o) = load64 u.proc.mm.mem (a.frameBase.add o) := by
        intro u u' hw o h5 h6
        have e : a.frameBase.add o = a.stackBase.add (a.stackDepth - 264 + o) := addr_add_add _ _ _
        rw [e]
        exact zone_stack hwf hw (by omega) (by omega)
      have move : ∀ {b : X64Abi} {vmX : VmState} {m m' : ZellicX86.Memory},
          b.frameBase = a.frameBase →
          (∀ o, 56 ≤ o → o + 8 ≤ 216 → load64 m' (a.frameBase.add o) = load64 m (a.frameBase.add o)) →
          WinTables b ver cfg vmX m → WinTables b ver cfg vmX m' := by
        intro b vmX m m' hb hx ht
        refine ⟨fun tag hlt => ?_, fun tag hlt => ?_⟩
        · rw [hb, hx _ (by omega) (by omega), hx _ (by omega) (by omega), ← hb]; exact ht.ro tag hlt
        · rw [hb, hx _ (by omega) (by omega), hx _ (by omega) (by omega), ← hb]; exact ht.wr tag hlt
      by_cases hk : (oracleEnv a).faultKind t.proc.mm.mem = 0x80000000#32
      · obtain ⟨hflat, hsz⟩ := hhint hk
        have h02 : ∀ o, 56 ≤ o → o + 8 ≤ 216 → load64 t.proc.mm.mem (a.frameBase.add o) =
            load64 s0.proc.mm.mem (a.frameBase.add o) := by
          intro o h5 h6
          refine Eq.trans ?_ (tz w1 o h5 h6)
          have e : a.frameBase.add o = a.stackBase.add (a.stackDepth - 264 + o) := addr_add_add _ _ _
          rw [e]
          exact word2 _ _ (by omega) (by omega) rfl
        have h04 := move (b := a) rfl (fun o h5 h6 =>
          (tz hz34 o h5 h6).trans ((tz (n3 hk) o h5 h6).trans (h02 o h5 h6))) h.tables
        obtain ⟨g1, -, -, g4, g5, -, g7, g8, -, g10, g11, -⟩ := hi.gmem
        refine winTables_congr h04 ⟨rfl, rfl⟩ ?_ (fun rid => ?_) (Or.inr (k5.trans h.rodata))
        · exact ⟨(congrFun hflat .rodata).trans hHL.1, (congrFun hflat .stack).trans hHL.2.1,
            (congrFun hflat .heap).trans hHL.2.2.1, (congrFun hflat .input).trans hHL.2.2.2⟩
        · obtain ⟨y1, y2⟩ := hsz rid
          refine ⟨y1.trans ?_, fun hr => y2.trans ?_⟩
          · cases rid
            · exact g4
            · exact g10
            · exact g7
            · exact g1
          · cases rid
            · exact g5
            · exact g11
            · exact g8
            · exact absurd rfl hr
      · have ht3 := move (b := movedAbi a HL') rfl (tz hz34) (t3 hk hec)
        refine winTables_congr ht3 ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
          (fun rid => ⟨by cases rid <;> rfl, fun _ => by cases rid <;> rfl⟩) ?_
        have hrv := hgmN.rodata_vaddr
        by_cases hl : ver.lowerRodataVaddr = true
        · exact Or.inl hl
        · right
          rw [ite_eq_right hl] at hrv
          show vm'.mem.rodata.vaddr = UInt64.ofBitVec (load64 t.proc.mm.mem (a.ctx.add (8 * 21)))
          have hrv' : load64 t.proc.mm.mem (a.ctx.add (8 * 21)) = vm'.mem.rodata.vaddr.toBitVec := hrv
          rw [hrv']
  | halt ec vm' =>
    rw [hs] at hcase
    obtain ⟨rfl, hec, hcode⟩ := hcase
    replace h4 := (ite_eq_right (show ¬ (oracleEnv a).exitCode t.proc.mm.mem = 0#32 from hec)).mp h4
    have hf := far h4
    have hent4 := epilogueEntry_of_farSide (ec := ec) (w := (oracleEnv a).exitCode t.proc.mm.mem) hwf
      hroom himg h hsp hp1 hf (keep0 hf) (hkeeps.halt (vm := syscallVm st) hwfR hs) (fun i => by
        rw [h4.gpr]
        exact resumeGprs_regs (v := fun i => (vm'.getReg i.toUInt8).toBitVec) (fun _ _ => rfl) i)
      (by rw [h4.gpr]; rfl) (by rw [h4.gpr]; rfl) (by rw [h4.gpr]; rfl) hec hcode
      (by rw [h4.gpr]; exact hbandpc)
    exact X64Arch.OReachSide.mono (oreach_of_execReach H (ExecReach.of_steps
      (epilogue_haltRel arch.profile a img bE (off epi) ec _ _ s4 hwf hemE h4.rip hent4)) _)
      fun _ _ hx => ⟨fun e => hec ((hcode (by rw [e]; decide)).trans (by rw [e]; rfl)), hx.1⟩


/-- **`callSyscall`, the whole cycle over the oracle machine.** From between slots at a syscall
    site, the site and the trampoline sync the guest into the context and reach the callback
    with the block's debit refunded; one contract step answers as the handler `sys` does; the
    trampoline refills the window tables when regions may have moved, reloads the guest and
    either returns to the call site, between slots again, or unwinds to the C caller with the
    handler's exit code. -/
theorem callSyscall_done {H : HostCallContract ver arch.profile (oracleEnv a) sys}
    {HL : HostLayout} {kS refund : Nat} {s0 : State} {hash pc32 tramp refresh epi : UInt32}
    {bR bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hrefund : refund < 2 ^ 31) (hbias : bias < 2 ^ 31) (hpc : st.vm.pc = pc32.toNat)
    (hkeeps : SyscallKeeps sys)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hHL : LayoutOf a HL)
    (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL st.vm.mem s0)
    (hsv : HL.Servable arch.profile.feat (oracleEnv a) st.vm.mem s0)
    (htr : TrampOk arch.profile.feat (oracleEnv a) s0.proc.mm.mem)
    (hsite : ItemsAt img off kS (sysSiteItems hash pc32 refund tramp))
    (htramp : TrampAt img off (off tramp) bias refresh epi)
    (hkR : kS + itemsLen (sysSiteItems hash pc32 refund tramp) < img.size)
    (hrf : off refresh < img.size) (hepi : off epi < img.size)
    (hemR : EmittedAt bR (emitRet (emitX64InitRegionTables ver cfg bR rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img (off refresh))
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    arch.OReachSide H s0 (.of st.vm)
      (SyscallDone arch a img ver cfg bias ret thunk HL st
        (kS + itemsLen (sysSiteItems hash pc32 refund tramp)) (sys hash (syscallVm st)) s0) :=
  syscall_cycle (kS := kS) hwf hroom himg hrefund hbias hpc hkeeps h hHL hgm hsv htr
    (fun z hsp hH hne hcan hX => ⟨_, rfl, rfl, sysIn_run z h.rip hsp hH hsite htramp hne hcan hX⟩) htramp hkR hrf hepi hemR hemE

end

#trjitt_verify_axioms syscall_cycle
#trjitt_verify_axioms callSyscall_done

end Trjitt.Backend.X64OpSimCall
