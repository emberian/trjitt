import Trjitt.Backend.X64StoreCallback
import Trjitt.Backend.X64SyscallFar

/-!
# `callSyscall` over the oracle machine

`syscall_host_call` starts at the callback entry. It exhibits a contract
transition and a native suffix for either handler outcome. `syscall_host`
composes them into an oracle run. The call site is handled in `X64MemServe`.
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
            HL'.flatPtr = HL.flatPtr ∧ HL'.opened = HL.opened ∧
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

/-- At the supplied callback state, the syscall entry contract holds.
    One host transition followed by pure native execution reaches the endpoint
    for the handler's answer. -/
theorem syscall_host_call {H : HostCallContract ver arch.profile (oracleEnv a) sys}
    {HL : HostLayout} {q K kS kR : Nat} {refund : Int} {s0 s1 : State} {gC : Gprs} {T X : BitVec 64} {hash pc32 refresh epi : UInt32}
    {bR bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hrefund : refund.natAbs < 2 ^ 31) (hbias : bias < 2 ^ 31) (hpc : st.vm.pc = pc32.toNat)
    (hkeeps : SyscallKeeps sys)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hHL : LayoutOf a HL)
    (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL st.vm.mem s0)
    (hsv : HL.Servable arch.profile.feat (oracleEnv a) st.vm.mem s0)
    (htr : TrampOk arch.profile.feat (oracleEnv a) s0.proc.mm.mem)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add (q + 24)) (hp1 : q + 24 + 264 ≤ a.stackDepth)
    (hT : T = load64 s0.proc.mm.mem (a.ctx.add 0xB0))
    (h1 : SysAt arch.profile a img q s0 (T - a.codeBase).toNat gC
      (callbackFacts a s0.cpu.gpr q (oHint K) kR (pc32.toBitVec.setWidth 64) (st.vm.getReg 10).toBitVec
        (BitVec.ofNat 64 st.vm.frames.size) a.frameBase
        (s0.cpu.gpr.r15 + (Int32.ofInt refund).toBitVec.signExtend 64) T X hash) s1)
    (gC1 : gC.rdi = a.ctx) (gC2 : gC.rsp = a.stackBase.add q)
    (htramp : TrampAt img off K bias refresh epi)
    (hkR : kR < img.size)
    (hrf : off refresh < img.size) (hepi : off epi < img.size)
    (hemR : EmittedAt bR (emitRet (emitX64InitRegionTables ver cfg bR rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img (off refresh))
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    SyscallEntry ver arch.profile.feat (oracleEnv a) HL (syscallVm st) hash s1 ∧
    AtCallback (oracleEnv a) s1 ∧
    ∃ t g', H.call s1 (.of st.vm) t g' ∧
      ExecReach arch.profile t (fun u =>
        SyscallDone arch a img ver cfg bias ret thunk HL st kR (sys hash (syscallVm st)) s0 u g') := by
  have hi : X64HostInv arch.profile.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames
    (st.vm.getReg 10) s0 := h.rel.2
  have hst := hwf.stack_lt
  have hD := hwf.stackRoom
  have hfb := X64Abi.frameBase_toNat hwf
  have hal : (a.stackBase.toNat + (q + 24)) % 16 = 0 := by
    have hroom' := hroom
    unfold StackRoom at hroom'
    have hm : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ h.depth
    have h1 := framesMapped_aligned hi.frames (show 112 * st.vm.frames.size ≤ a.frameBase.toNat by omega)
    have h2 : (a.site vmE bias ret thunk).entryRsp.toNat = a.frameBase.toNat := rfl
    rw [hsp, h2, hfb, addr_add_toNat _ _ (by omega)] at h1
    have := hwf.stackAligned
    omega
  have henv := h.env himg
  obtain ⟨hent, hat⟩ := sysEntry_of_in hwf himg h hp1 hal hrefund hgm hsv htr hT h1 gC1 gC2
  obtain ⟨t, g', hcall⟩ := H.returns (s := s1) (g := .of (syscallVm st))
    (Or.inr ⟨HL, syscallVm st, hash, hent, rfl⟩)
  refine ⟨hent, hat, t, g', hcall, ?_⟩
  have hsysv := H.sysv hcall
  obtain ⟨hres, hside⟩ := H.sys_sound hcall hent
  -- the state after the callback
  have he1 := h1.env
  have w1 := h1.wrote
  have fact1 := fun f hf => (h1.held f hf).2
  unfold callbackFacts at fact1
  obtain ⟨he2, hrip2, hrsp2, hR2, hstack2⟩ := afterCall hwf (by omega) he1
    (by rw [h1.gpr]; exact gC2) (fact1 (.w64 (.stk q) _) (by kmem)) (w1.perm h.codeR) hsysv
  have htr1 : TrampOk arch.profile.feat (oracleEnv a) s1.proc.mm.mem := by
    have e : (oracleEnv a).tramp s1.proc.mm.mem = (oracleEnv a).tramp s0.proc.mm.mem :=
      (fact1 (.w64 (.ctx 0xB0) T) (by kmem)).trans hT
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
  refine ExecReach.trans (sysBack_run (a := movedAbi a HL')
    (ver := ver) (cfg := cfg) (kR := kR)
    (v := fun i => (vmN.getReg i.toUInt8).toBitVec) (pcv := pc32.toBitVec.setWidth 64)
    (r10v := (st.vm.getReg 10).toBitVec) (cu := vmN.cu.toBitVec) (spv := HL'.flatPtr .stack)
    (ec := (oracleEnv a).exitCode t.proc.mm.mem) (fk := (oracleEnv a).faultKind t.proc.mm.mem) hwf' he2' hp1 hrip2 hrsp2 (held_moved hF2) htramp hrf
    hemR) ?_
  rintro s3 ⟨e3, r3, i3, p3, F3, w3, d3, t3, n3⟩
  have z3 : RunIn arch.profile (movedAbi a HL') img (q + 24) s3 :=
    ⟨hwf', e3, by show q + 24 ≤ a.stackDepth + 8; omega⟩
  refine ExecReach.trans (sysResume_run (a := movedAbi a HL') z3 r3
    i3 p3 F3 htramp hbias hkR hepi) ?_
  intro s4 h4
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
    unfold SysW Zone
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
    refine ExecReach.refl ⟨hside _ hs, HL', between_of_farSide hwf hroom h hsp hp1 hf (keep0 hf) hstk'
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
      by_cases hk : (oracleEnv a).faultKind t.proc.mm.mem = 0x80000000#32
      · obtain ⟨hflat, hopen, hsz⟩ := hhint hk
        have ht : WinTables a ver cfg t.proc.mm.mem := fun j hj => by
          have h02 : load64 t.proc.mm.mem (tblWord a j) = load64 s0.proc.mm.mem (tblWord a j) := by
            unfold tblWord
            refine Eq.trans ?_ (w1.load64 fun i hi' hx => ?_ : load64 s1.proc.mm.mem (a.stackBase.add (a.stackDepth - 264 + (56 + 8 * j))) = _)
            rotate_left
            · have h8 := hwf.ctx_stack_nat
              have h9 := hwf.ctx_lt
              unfold SysW Zone at hx
              rw [addr_add_add, addr_add_toNat _ _ (by omega)] at hx
              omega
            exact word2 _ _ (by omega) (by omega) rfl
          exact h02.trans ((h.tables j hj).trans (congrFun (X64StoreFault.tblWords_mapped hgm hgmN hflat hopen (fun rid => (hsz rid).1) k5) j).symm)
        exact winTables_of_zone (a := a) hwf (by omega) hz34 (winTables_of_zone hwf (by omega) (n3 hk) ht)
      · exact winTables_of_zone (a := a) hwf (by omega) hz34 (t3 hk hec)
  | halt ec vm' =>
    rw [hs] at hcase
    obtain ⟨rfl, hec, hcode⟩ := hcase
    replace h4 := (ite_eq_right (show ¬ (oracleEnv a).exitCode t.proc.mm.mem = 0#32 from hec)).mp h4
    have hf := far h4
    have hent4 := epilogueEntry_of_farSide (ec := ec) (w := (oracleEnv a).exitCode t.proc.mm.mem) hwf
      h hsp hp1 hf (keep0 hf) (hkeeps.halt (vm := syscallVm st) hwfR hs) (fun i => by
        rw [h4.gpr]
        exact resumeGprs_regs (v := fun i => (vm'.getReg i.toUInt8).toBitVec) (fun _ _ => rfl) i)
      (by rw [h4.gpr]; rfl) (by rw [h4.gpr]; rfl) (by rw [h4.gpr]; rfl) hec hcode
      (by rw [h4.gpr]; exact hbandpc)
    exact ExecReach.mono (ExecReach.of_steps
      (epilogue_haltRel arch.profile a img bE (off epi) ec _ _ s4 hwf hemE h4.rip hent4))
      fun _ hx => ⟨fun e => hec ((hcode (by rw [e]; decide)).trans (by rw [e]; rfl)), hx⟩

/-- The oracle run from callback entry reaches `SyscallDone`. The separate
    host transition and native suffix are available in `syscall_host_call`. -/
theorem syscall_host {H : HostCallContract ver arch.profile (oracleEnv a) sys}
    {HL : HostLayout} {q K kS kR : Nat} {refund : Int} {s0 s1 : State} {gC : Gprs} {T X : BitVec 64} {hash pc32 refresh epi : UInt32}
    {bR bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hrefund : refund.natAbs < 2 ^ 31) (hbias : bias < 2 ^ 31) (hpc : st.vm.pc = pc32.toNat)
    (hkeeps : SyscallKeeps sys)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hHL : LayoutOf a HL)
    (hgm : GuestMapped ver arch.profile.feat (oracleEnv a) HL st.vm.mem s0)
    (hsv : HL.Servable arch.profile.feat (oracleEnv a) st.vm.mem s0)
    (htr : TrampOk arch.profile.feat (oracleEnv a) s0.proc.mm.mem)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add (q + 24)) (hp1 : q + 24 + 264 ≤ a.stackDepth)
    (hT : T = load64 s0.proc.mm.mem (a.ctx.add 0xB0))
    (h1 : SysAt arch.profile a img q s0 (T - a.codeBase).toNat gC
      (callbackFacts a s0.cpu.gpr q (oHint K) kR (pc32.toBitVec.setWidth 64) (st.vm.getReg 10).toBitVec
        (BitVec.ofNat 64 st.vm.frames.size) a.frameBase
        (s0.cpu.gpr.r15 + (Int32.ofInt refund).toBitVec.signExtend 64) T X hash) s1)
    (gC1 : gC.rdi = a.ctx) (gC2 : gC.rsp = a.stackBase.add q)
    (htramp : TrampAt img off K bias refresh epi)
    (hkR : kR < img.size)
    (hrf : off refresh < img.size) (hepi : off epi < img.size)
    (hemR : EmittedAt bR (emitRet (emitX64InitRegionTables ver cfg bR rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img (off refresh))
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    arch.OReachSide H s1 (.of st.vm)
      (SyscallDone arch a img ver cfg bias ret thunk HL st
        kR (sys hash (syscallVm st)) s0) := by
  obtain ⟨-, hat, t, g', call, suffix⟩ :=
    syscall_host_call (H := H) hwf hroom himg hrefund hbias hpc hkeeps h hHL hgm hsv htr
      hsp hp1 hT h1 gC1 gC2 htramp hkR hrf hepi hemR hemE
  refine X64Arch.OReachSide.trans (X64Arch.OReachSide.call hat call) ?_
  rintro u gu ⟨hu, hgu⟩
  rw [hu, hgu]
  exact X64Arch.OReachSide.mono (oreach_of_execReach H suffix g')
    fun _ _ ⟨done, same⟩ => same.symm ▸ done


end

#trjitt_verify_axioms syscall_host_call
#trjitt_verify_axioms syscall_host

end Trjitt.Backend.X64OpSimCall
