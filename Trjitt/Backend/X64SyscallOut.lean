import Trjitt.Backend.X64SyscallIn

/-!
# From the host callback back to compiled code

`sysBack_run` consumes the host's hint or refills the window tables; `sysResume_run` reloads the
guest and returns to the call site, or unwinds to the epilogue when the call failed.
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
open Trjitt.Backend.X64HostOracle (rd64 rd32 span_add_toNat)
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64CallKit
open Trjitt.Backend.Arm64OpSim (cu_refund_step)
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)

/-! ## From the callback's return to the call site or the epilogue -/

section

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {off : UInt32 → Nat}

/-- Facts at places a run did not write still hold. -/
theorem held_of_wrote {W : Addr → Prop} {s s' : State} {F : List Fact} (hw : Wrote W s s')
    (hF : Held a s.proc.mm.mem F)
    (hout : ∀ f ∈ F, ∀ i, i < f.len → ¬ W ((f.loc.addr a).add i)) : Held a s'.proc.mm.mem F := by
  intro f hf
  obtain ⟨h1, h2⟩ := hF f hf
  refine ⟨h1, ?_⟩
  cases f with
  | w64 l v => exact (hw.frame.rd64 fun i hi => hout _ hf i hi).trans h2
  | w32 l v => exact (hw.frame.rd32 fun i hi => hout _ hf i hi).trans h2

/-- The window tables hold none of the facts of a frame below them, nor of the context. -/
theorem held_of_tables (hwf : AbiWf a) {s s' : State} {F : List Fact} (hw : Wrote (tblW a) s s')
    (hF : Held a s.proc.mm.mem F)
    (hlow : ∀ f ∈ F, ∀ o, f.loc = .stk o → o + 8 + 208 ≤ a.stackDepth) :
    Held a s'.proc.mm.mem F := by
  have hD := hwf.stackRoom
  have hs := hwf.stack_lt
  have hc := hwf.ctx_lt
  have hd := hwf.ctx_stack_nat
  refine held_of_wrote hw hF fun f hf i hi hx => ?_
  have h1 := (hF f hf).1
  have h2 := hlow f hf
  have hl : f.len ≤ 8 := by
    cases f
    · exact Nat.le_refl 8
    · exact (by decide : 4 ≤ 8)
  unfold tblW at hx
  rw [X64Abi.frameBase_toNat hwf] at hx
  cases hloc : f.loc with
  | stk o =>
    rw [hloc] at hx
    have h2' : o + 8 + 208 ≤ a.stackDepth := h2 o hloc
    have e : ((Loc.stk o).addr a).add i = a.stackBase.add (o + i) := addr_add_add _ _ _
    rw [e, addr_add_toNat _ _ (by omega)] at hx
    omega
  | ctx o =>
    rw [hloc] at h1 hx
    have h1' : o + f.len ≤ 2328 := h1
    have e : ((Loc.ctx o).addr a).add i = a.ctx.add (o + i) := addr_add_add _ _ _
    rw [e, addr_add_toNat _ _ (by omega)] at hx
    omega

/-- `rbp := rbp + rcx - bias`. -/
theorem pinFrame_step {lo hi k bias : Nat} {c : Bool} {s0 s : State} {g : Gprs} {F : List Fact}
    (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (hbias : bias < 2 ^ 31)
    (hc : CodeBuf.SliceAt img k ((pinFrameInsn bias).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (pinFrameInsn bias).length)
      (g.set rbp (g.get rbp + g.get rcx - BitVec.ofNat 64 bias)) F) := by
  by_cases hb : bias = 0
  · have hi' : pinFrameInsn bias = alu64rr .add rbp rcx := by simp [pinFrameInsn, hb]
    rw [hi'] at hc ⊢
    refine (h.addrr z rbp rcx hc).mono fun s' h' => h'.cast rfl ?_ (fun _ hf => hf)
    rw [hb]; simp
  · have hi' : pinFrameInsn bias =
        Trjitt.Emit.X64Encoder.lea64Sib rbp rbp rcx 0 (Int32.ofInt (-(bias : Int))) := by
      simp [pinFrameInsn, hb]
    rw [hi'] at hc ⊢
    refine (h.leaSib z rbp rbp rcx 0 _ (by decide) hc).mono fun s' h' =>
      h'.cast rfl ?_ (fun _ hf => hf)
    rw [sext_neg_bias bias hbias]; simp [BitVec.sub_eq_add_neg]

/-- What the resume block reads: the call pc and return address below the caller's frame, guest
    `r10` in that frame, and the guest registers, meter, stack pointer and exit code the host left
    in the context. -/
def resumeFacts (a : X64Abi) (q kR : Nat) (v : Nat → BitVec 64) (pcv r10v cu spv : BitVec 64)
    (ec : BitVec 32) : List Fact :=
  [.w64 (.stk (q + 8)) pcv, .w64 (.stk (q + 16)) (a.codeBase.add kR), .w64 (.stk (q + 56)) r10v,
   .w64 (.ctx 0) (v 0), .w64 (.ctx 8) (v 1), .w64 (.ctx 16) (v 2), .w64 (.ctx 24) (v 3), .w64 (.ctx 32) (v 4),
   .w64 (.ctx 40) (v 5), .w64 (.ctx 48) (v 6), .w64 (.ctx 56) (v 7), .w64 (.ctx 64) (v 8), .w64 (.ctx 72) (v 9),
   .w64 (.ctx 0x58) cu, .w64 (.ctx 0x78) spv, .w32 (.ctx 0x60) ec]

theorem resumeFacts_low {q kR : Nat} {v : Nat → BitVec 64} {pcv r10v cu spv : BitVec 64}
    {ec : BitVec 32} : ∀ f ∈ resumeFacts a q kR v pcv r10v cu spv ec, ∀ o, f.loc = .stk o →
      o ≤ q + 56 := by
  intro f hf o ho
  simp only [resumeFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fact.loc, Loc.stk.injEq, reduceCtorEq] at ho <;> omega

/-- **The resume block**: guest registers and meter from the context, `rbp` pinned again, then
    the return to the call site, or the abort pad and the epilogue when the exit code is set. -/
theorem sysResume_run {q K bias kR : Nat} {s0 : State} {refresh epi : UInt32} {v : Nat → BitVec 64}
    {pcv r10v cu spv : BitVec 64} {ec : BitVec 32}
    (z : RunIn prof a img (q + 24) s0) (hrip : s0.cpu.rip = a.codeBase.add (oResume K))
    (hrdi : s0.cpu.gpr.get rdi = a.ctx) (hsp : s0.cpu.gpr.get rsp = a.stackBase.add (q + 8))
    (hF : Held a s0.proc.mm.mem (resumeFacts a q kR v pcv r10v cu spv ec))
    (htr : TrampAt img off K bias refresh epi) (hbias : bias < 2 ^ 31)
    (hkR : kR < img.size) (hepi : off epi < img.size) :
    ExecReach prof s0 (fun s => if ec = 0#32 then
      CS a q (q + 24) true s0 kR
        { rax := ec.setWidth 64, rcx := spv, rdx := a.ctx, rbx := v 0, rsp := a.stackBase.add (q + 24),
          rbp := 0xFFFFFFFE00000000#64 + r10v + spv - BitVec.ofNat 64 bias, rsi := v 2, rdi := v 1,
          r8 := v 3, r9 := v 4, r10 := v 5, r11 := v 6, r12 := v 7, r13 := v 8, r14 := v 9, r15 := cu } [] s
      else CS a q (q + 24) true s0 (off epi)
        { rax := ec.setWidth 64, rcx := pcv, rdx := a.ctx, rbx := v 0, rsp := a.stackBase.add (q + 24),
          rbp := 0xFFFFFFFE00000000#64 + r10v + spv - BitVec.ofNat 64 bias, rsi := v 2, rdi := v 1,
          r8 := v 3, r9 := v 4, r10 := v 5, r11 := v 6, r12 := v 7, r13 := v 8, r14 := v 9, r15 := cu } [] s) := by
  have hbnd := htr.bound
  have hre := htr.resume
  have hab := htr.abortJ
  have h0 := CS.start (lo := q) (c := true) z hrip hF
  rcases hg : s0.cpu.gpr with ⟨g_rax, g_rcx, g_rdx, g_rbx, g_rsp, g_rbp, g_rsi, g_rdi, g_r8, g_r9, g_r10, g_r11, g_r12,
    g_r13, g_r14, g_r15⟩
  rw [hg] at h0 hrdi hsp
  change g_rdi = a.ctx at hrdi
  change g_rsp = a.stackBase.add (q + 8) at hsp
  subst hrdi hsp
  unfold resumeFacts at h0
  simp only [trResume, ItemsAt] at hre
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f14', f15, f16, f17, f18, -⟩ := hre
  krun h0.mov64rr z rdx rdi f1 => s1 h1
  krun h1.load z rbx rdx 0 (.ctx 0) (v 0) (by kmem) (ea_ctxt rfl (by decide +kernel)) f2 => s2 h2
  krun h2.load z rdi rdx 8 (.ctx 8) (v 1) (by kmem) (ea_ctxt rfl (by decide +kernel)) f3 => s3 h3
  krun h3.load z rsi rdx 16 (.ctx 16) (v 2) (by kmem) (ea_ctxt rfl (by decide +kernel)) f4 => s4 h4
  krun h4.load z r8 rdx 24 (.ctx 24) (v 3) (by kmem) (ea_ctxt rfl (by decide +kernel)) f5 => s5 h5
  krun h5.load z r9 rdx 32 (.ctx 32) (v 4) (by kmem) (ea_ctxt rfl (by decide +kernel)) f6 => s6 h6
  krun h6.load z r10 rdx 40 (.ctx 40) (v 5) (by kmem) (ea_ctxt rfl (by decide +kernel)) f7 => s7 h7
  krun h7.load z r11 rdx 48 (.ctx 48) (v 6) (by kmem) (ea_ctxt rfl (by decide +kernel)) f8 => s8 h8
  krun h8.load z r12 rdx 56 (.ctx 56) (v 7) (by kmem) (ea_ctxt rfl (by decide +kernel)) f9 => s9 h9
  krun h9.load z r13 rdx 64 (.ctx 64) (v 8) (by kmem) (ea_ctxt rfl (by decide +kernel)) f10 => s10 h10
  krun h10.load z r14 rdx 72 (.ctx 72) (v 9) (by kmem) (ea_ctxt rfl (by decide +kernel)) f11 => s11 h11
  krun h11.load z r15 rdx 0x58 (.ctx 0x58) cu (by kmem) (ea_ctxt rfl (by decide +kernel)) f12 => s12 h12
  krun h12.load z rax rsp 48 (.stk (q + 56)) r10v (by kmem) (eas 48) f13 => s13 h13
  krun h13.movabs z rbp _ f14 => s14' h14'
  krun h14'.addrr z rbp rax f14' => s14 h14
  krun h14.load z rcx rdx 0x78 (.ctx 0x78) spv (by kmem) (ea_ctxt rfl (by decide +kernel)) f15 => s15 h15
  krun pinFrame_step z h15 hbias f16 => s16 h16
  krun h16.loadW z rax rdx 0x60 (.ctx 0x60) ec (by kmem) (ea_ctxt rfl (by decide +kernel)) f17 => s17 h17
  have ej : oResume K + (itemsLen (trResume bias) - (test32rr rax rax).length) +
      (test32rr rax rax).length = jAbort K bias := by
    have hl : (test32rr rax rax).length ≤ itemsLen (trResume bias) := by unfold trResume; klen
    unfold jAbort; omega
  replace h17 := h17.cast
    (k' := oResume K + (itemsLen (trResume bias) - (test32rr rax rax).length))
    (by unfold trResume; klen) rfl (fun _ hf => hf)
  have f18' : CodeBuf.SliceAt img
      (oResume K + (itemsLen (trResume bias) - (test32rr rax rax).length))
      ((test32rr rax rax).map byteToU8) := by
    refine Eq.mp (congrArg (fun o => CodeBuf.SliceAt img o ((test32rr rax rax).map byteToU8)) ?_) f18
    unfold trResume; klen
  rw [← ej] at hab
  have hjj := h17.testJne32 z rax (oAbort K bias refresh) hbnd f18' hab
  refine ExecReach.trans (ExecReach.of_steps hjj) fun s18 h18 => ?_
  have hv : (ec.setWidth 64).setWidth 32 = ec := setWidth_64_32 ec
  have e8 : (8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 8 := by decide +kernel
  by_cases h00 : ec = 0#32
  · replace h18 := h18.cast (ite_eq_left (show (ec.setWidth 64).setWidth 32 = 0#32 by
      rw [hv]; exact h00)) rfl (fun _ hf => hf)
    have hrt := htr.ret
    simp only [trReturn, ItemsAt] at hrt
    obtain ⟨r1, r2, -⟩ := hrt
    replace h18 := h18.cast (k' := oReturn K bias) (by rw [ej]; rfl) rfl (fun _ hf => hf)
    krun h18.addri z rsp 8 r1 => s19 h19
    have esp : a.stackBase.add (q + 8) + (8 : Int32).toBitVec.signExtend 64 =
        a.stackBase.add (q + 16) := by rw [e8]; exact addr_add_add _ _ _
    rw [esp] at h19
    krun h19.ret z (q + 16) kR (by kmem) rfl hkR r2 => s20 h20
    refine ExecReach.refl ?_
    rw [ite_eq_left h00]
    exact h20.cast rfl rfl (fun _ hf => nomatch hf)
  · replace h18 := h18.cast (ite_eq_right (show ¬ (ec.setWidth 64).setWidth 32 = 0#32 by
      rw [hv]; exact h00)) rfl (fun _ hf => hf)
    have hrt := htr.abort
    simp only [trAbort, ItemsAt] at hrt
    obtain ⟨r1, r2, r3, -⟩ := hrt
    krun h18.pop z rcx (q + 8) pcv (by kmem) rfl r1 => s19 h19
    krun h19.addri z rsp 8 r2 => s20 h20
    have esp : a.stackBase.add (q + 8 + 8) + (8 : Int32).toBitVec.signExtend 64 =
        a.stackBase.add (q + 24) := by rw [e8]; exact addr_add_add _ _ _
    rw [esp] at h20
    krun h20.jmp z (off epi) hepi r3 => s21 h21
    refine ExecReach.refl ?_
    rw [ite_eq_right h00]
    exact h21.cast rfl rfl (fun _ hf => nomatch hf)

/-- What the way from the callback to the resume block may write: the trampoline's stack window,
    the context's scratch fields, and the window tables. -/
def OutZone (a : X64Abi) (q : Nat) : Addr → Prop := fun x => Zone a q (q + 24) true x ∨ tblW a x

/-- The refill: `rsi := frameBase`, the window-table helper, and back to the resume block. -/
theorem sysRefill_run {q K bias kR : Nat} {s0 s5 : State} {refresh epi : UInt32}
    {v : Nat → BitVec 64} {pcv r10v cu spv : BitVec 64} {ec : BitVec 32} {vm : VmState}
    {ver : Version} {cfg : AgaveConfig} {bR : CodeBuf} {g : Gprs} {F : List Fact} (hwf : AbiWf a)
    (z : RunIn prof a img (q + 24) s0) (hP : q + 24 + 264 ≤ a.stackDepth)
    (h5 : CS a q (q + 24) true s0 (oRefill K bias) g F s5)
    (hreg : RegionCtx a vm s0.proc.mm.mem)
    (htr : TrampAt img off K bias refresh epi) (hrf : off refresh < img.size)
    (hemR : EmittedAt bR (emitRet (emitX64InitRegionTables ver cfg bR rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img (off refresh))
    (hrdi : g.rdi = a.ctx) (hrsp : g.rsp = a.stackBase.add (q + 8))
    (hent : Fact.w64 (.stk (q + 72)) a.frameBase ∈ F) (hclear : Clear 8 (.stk q) F)
    (hsub : ∀ f ∈ resumeFacts a q kR v pcv r10v cu spv ec, f ∈ F) :
    ExecReach prof s5 (fun s => HostEnv prof a img s ∧ s.cpu.rip = a.codeBase.add (oResume K) ∧
      s.cpu.gpr.get rdi = a.ctx ∧ s.cpu.gpr.get rsp = a.stackBase.add (q + 8) ∧
      Held a s.proc.mm.mem (resumeFacts a q kR v pcv r10v cu spv ec) ∧
      Wrote (OutZone a q) s0 s ∧ s.cpu.rflags.df = s0.cpu.rflags.df ∧
      WinTables a ver cfg vm s.proc.mm.mem) := by
  have hbnd := htr.bound
  have or : oResume K < img.size := Nat.lt_of_le_of_lt (by
    unfold oAbort oNull jBack oRefill jFailed oRefresh oReturn jAbort; omega) hbnd
  have hrl := htr.refill
  simp only [trRefill, ItemsAt] at hrl
  obtain ⟨l1, l2, -⟩ := hrl
  krun h5.load z rsi rsp 64 (.stk (q + 72)) a.frameBase hent
    (ea_stk (d := 64) hrsp (by decide +kernel) (by omega)) l1 => s6 h6
  krun h6.call z (off refresh) q hrsp (by omega) (by omega) hclear hrf l2 => s7 h7
  have kb : oRefill K bias + (mov64rm rsi rsp 64).length + 5 = jBack K bias refresh := by
    unfold jBack trRefill; klen
  have hw7 := h7.wrote
  have ojb : jBack K bias refresh < img.size := Nat.lt_of_le_of_lt (by
    unfold oAbort oNull; omega) hbnd
  have hreg7 : RegionCtx a vm s7.proc.mm.mem := by
    refine ⟨fun k hk => ?_⟩
    have hk' := hk
    have hc := hwf.ctx_lt
    have hs := hwf.stack_lt
    have hd := hwf.ctx_stack_nat
    unfold RegionWord at hk'
    refine (hw7.load64 fun i hi hx => ?_).trans (hreg.word k hk)
    unfold Zone at hx
    rw [addr_add_add, addr_add_toNat _ _ (by omega)] at hx
    omega
  have hret7 := (h7.held (.w64 (.stk q) _) (by kmem)).2
  refine ExecReach.trans (refreshHelper_call prof a img vm bR ver cfg (off refresh) q hwf hemR
    _ s7 h7.rip (h7.env z) (by rw [h7.gpr]; exact hrdi) (by rw [h7.gpr]; rfl) (by rw [h7.gpr]; rfl)
    (by omega) hret7 (by rw [kb]; exact code_canon z ojb) hreg7) ?_
  rintro s8 ⟨e8, r8', p8, k8, w8, t8, d8⟩
  have hF8 : Held a s8.proc.mm.mem (resumeFacts a q kR v pcv r10v cu spv ec) := by
    exact held_of_tables hwf w8 (h7.held.sub fun f hf => List.mem_cons_of_mem _ (hsub f hf))
      fun f hf o ho => by have := resumeFacts_low f hf o ho; omega
  have z8 : RunIn prof a img (q + 24) s8 := ⟨hwf, e8, by omega⟩
  have h80 := CS.start (lo := q) (c := true) z8 (r8'.trans (by rw [kb])) hF8
  refine ExecReach.step (h80.jmp z8 (oResume K) or htr.back) fun s9 h9 => ExecReach.refl ?_
  have w9 : Wrote (Zone a q (q + 24) true) s8 s9 := h9.wrote
  have m9 : s9.proc.mm.mem = s8.proc.mm.mem → WinTables a ver cfg vm s9.proc.mm.mem :=
    fun e => by rw [e]; exact t8
  refine ⟨h9.env z8, h9.rip, ?_, ?_, h9.held, ?_, h9.df.trans (d8.trans h7.df), ?_⟩
  · rw [h9.gpr, k8 rdi (by decide) (by decide) (by decide) (by decide), h7.gpr]; exact hrdi
  · rw [h9.gpr]; exact p8
  · exact ((hw7.mono fun _ => Or.inl).trans (w8.mono fun _ => Or.inr)).trans
      (w9.mono fun _ => Or.inl)
  · have hs := hwf.stack_lt
    have hc := hwf.ctx_lt
    have hd := hwf.ctx_stack_nat
    have hfb := X64Abi.frameBase_toNat hwf
    have t : ∀ o, 56 ≤ o → o + 8 ≤ 216 → load64 s9.proc.mm.mem (a.frameBase.add o) =
        load64 s8.proc.mm.mem (a.frameBase.add o) := by
      intro o h3' h4'
      refine w9.load64 fun i hi hx => ?_
      unfold Zone at hx
      rw [addr_add_add, addr_add_toNat _ _ (by omega), hfb] at hx
      omega
    refine ⟨fun tag ht => ?_, fun tag ht => ?_⟩
    · rw [t _ (by omega) (by omega), t _ (by omega) (by omega)]; exact t8.ro tag ht
    · rw [t _ (by omega) (by omega), t _ (by omega) (by omega)]; exact t8.wr tag ht

/-- **After the callback**: consume the host's hint, or refill the window tables from the
    context unless the call failed, and reach the resume block. -/
theorem sysBack_run {q K bias kR : Nat} {s0 : State} {refresh epi : UInt32} {v : Nat → BitVec 64}
    {pcv r10v cu spv : BitVec 64} {ec fk : BitVec 32} {vm : VmState} {ver : Version}
    {cfg : AgaveConfig} {bR : CodeBuf} (hwf : AbiWf a)
    (henv : HostEnv prof a img s0) (hP : q + 24 + 264 ≤ a.stackDepth)
    (hrip : s0.cpu.rip = a.codeBase.add (oHint K))
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add (q + 8))
    (hF : Held a s0.proc.mm.mem (.w32 (.ctx 0x104) fk :: .w64 (.stk (q + 32)) a.ctx ::
      .w64 (.stk (q + 72)) a.frameBase :: resumeFacts a q kR v pcv r10v cu spv ec))
    (hreg : RegionCtx a vm s0.proc.mm.mem)
    (htr : TrampAt img off K bias refresh epi) (hrf : off refresh < img.size)
    (hemR : EmittedAt bR (emitRet (emitX64InitRegionTables ver cfg bR rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img (off refresh)) :
    ExecReach prof s0 (fun s => HostEnv prof a img s ∧ s.cpu.rip = a.codeBase.add (oResume K) ∧
      s.cpu.gpr.get rdi = a.ctx ∧ s.cpu.gpr.get rsp = a.stackBase.add (q + 8) ∧
      Held a s.proc.mm.mem (resumeFacts a q kR v pcv r10v cu spv ec) ∧
      Wrote (OutZone a q) s0 s ∧ s.cpu.rflags.df = s0.cpu.rflags.df ∧
      (fk ≠ 0x80000000#32 → ec = 0#32 → WinTables a ver cfg vm s.proc.mm.mem) ∧
      (fk = 0x80000000#32 → Wrote (Zone a q (q + 24) true) s0 s)) := by
  have hbnd := htr.bound
  have z : RunIn prof a img (q + 24) s0 := ⟨hwf, henv, by omega⟩
  have hhi := htr.hint
  have hmv := htr.moved
  have h0 := CS.start (lo := q) (c := true) z hrip hF
  rcases hg : s0.cpu.gpr with ⟨g_rax, g_rcx, g_rdx, g_rbx, g_rsp, g_rbp, g_rsi, g_rdi, g_r8, g_r9, g_r10, g_r11, g_r12,
    g_r13, g_r14, g_r15⟩
  rw [hg] at h0 hsp
  change g_rsp = a.stackBase.add (q + 8) at hsp
  subst hsp
  have hR := h0
  unfold resumeFacts at h0
  simp only [trHint, ItemsAt] at hhi
  obtain ⟨c1, c2, c3, -⟩ := hhi
  krun h0.load z rdi rsp 24 (.stk (q + 32)) a.ctx (by kmem) (eas 24) c1 => s1 h1
  krun h1.loadW z rax rdi 0x104 (.ctx 0x104) fk (by kmem) (ea_ctxt rfl (by decide +kernel)) c2
    => s2 h2
  have em : oHint K + (mov64rm rdi rsp 24).length + (mov32rm rax rdi 0x104).length +
      (alu32ri32 .cmp rax (Int32.ofInt (-2147483648))).length = jMoved K := by
    unfold jMoved trHint; klen
  rw [← em] at hmv
  have oo : oRefresh K bias < img.size := Nat.lt_of_le_of_lt (by
    unfold oAbort oNull jBack oRefill jFailed; omega) hbnd
  have or : oResume K < img.size := Nat.lt_of_le_of_lt (by
    unfold oAbort oNull jBack oRefill jFailed oRefresh oReturn jAbort; omega) hbnd
  refine ExecReach.trans (ExecReach.of_steps (h2.cmpJne32 z rax _ (oRefresh K bias) oo c3 hmv))
    fun s3 h3 => ?_
  have hfk : (fk.setWidth 64).setWidth 32 = fk := setWidth_64_32 fk
  have himm : (Int32.ofInt (-2147483648)).toBitVec = 0x80000000#32 := by decide
  -- how a run that stayed in the trampoline's zone ends at the resume block
  have fin : ∀ {g : Gprs} {F : List Fact} {s' : State},
      CS a q (q + 24) true s0 (oResume K) g F s' → g.get rdi = a.ctx →
      g.get rsp = a.stackBase.add (q + 8) →
      (∀ f ∈ resumeFacts a q kR v pcv r10v cu spv ec, f ∈ F) →
      HostEnv prof a img s' ∧ s'.cpu.rip = a.codeBase.add (oResume K) ∧
        s'.cpu.gpr.get rdi = a.ctx ∧ s'.cpu.gpr.get rsp = a.stackBase.add (q + 8) ∧
        Held a s'.proc.mm.mem (resumeFacts a q kR v pcv r10v cu spv ec) ∧
        Wrote (Zone a q (q + 24) true) s0 s' ∧ s'.cpu.rflags.df = s0.cpu.rflags.df := by
    intro g F s' h e1 e2 hs
    exact ⟨h.env z, h.rip, by rw [h.gpr]; exact e1, by rw [h.gpr]; exact e2, h.held.sub hs, h.wrote,
      h.df⟩
  by_cases hh : fk = 0x80000000#32
  · replace h3 := h3.cast (k' := oConsume K) (Eq.trans (ite_eq_left (show
      (fk.setWidth 64).setWidth 32 = _ by rw [hfk, himm]; exact hh)) (by rw [em]; rfl)) rfl
      (fun f hf => List.mem_cons_of_mem _ hf)
    have hco := htr.consume
    simp only [trConsume, ItemsAt] at hco
    krun h3.storeI z rdi 0x104 0 (.ctx 0x104) (show 0x104 + 4 ≤ 2328 by decide)
      ⟨rfl, Or.inr (by decide)⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) hco.1 => s4 h4
    replace h4 := h4.cast (k' := oResume K) (by unfold oResume trConsume; klen) rfl (fun _ hf => hf)
    obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := fin h4 rfl rfl (fun f hf => by
      unfold resumeFacts at hf
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)))
    exact ExecReach.refl ⟨x1, x2, x3, x4, x5, x6.mono fun _ => Or.inl, x7, fun hx => absurd hh hx,
      fun _ => x6⟩
  · replace h3 := h3.cast (ite_eq_right (show ¬ (fk.setWidth 64).setWidth 32 = _ by
      rw [hfk, himm]; exact hh)) rfl (fun _ hf => hf)
    have hrb := htr.refreshB
    have hfa := htr.failed
    simp only [trRefresh, ItemsAt] at hrb
    obtain ⟨d1, d2, -⟩ := hrb
    krun h3.loadW z rax rdi 0x60 (.ctx 0x60) ec (by kmem) (ea_ctxt rfl (by decide +kernel)) d1
      => s4 h4
    have ef : oRefresh K bias + (mov32rm rax rdi 0x60).length + (test32rr rax rax).length =
        jFailed K bias := by unfold jFailed trRefresh; klen
    rw [← ef] at hfa
    refine ExecReach.trans (ExecReach.of_steps (h4.testJne32 z rax (oResume K) or d2 hfa))
      fun s5 h5 => ?_
    have hec : (ec.setWidth 64).setWidth 32 = ec := setWidth_64_32 ec
    have sub3 : ∀ f ∈ resumeFacts a q kR v pcv r10v cu spv ec, f ∈ _ := fun f hf => by
      unfold resumeFacts at hf
      exact List.mem_cons_of_mem (.w32 (.ctx 0x104) fk) (List.mem_cons_of_mem (.w64 (.stk (q + 32))
        a.ctx) (List.mem_cons_of_mem (.w64 (.stk (q + 72)) a.frameBase) hf))
    by_cases h00 : ec = 0#32
    · replace h5 := h5.cast (k' := oRefill K bias) (Eq.trans (ite_eq_left (show
        (ec.setWidth 64).setWidth 32 = 0#32 by rw [hec]; exact h00)) (by rw [ef]; rfl)) rfl
        (fun _ hf => hf)
      exact (sysRefill_run hwf z hP h5 hreg htr hrf hemR rfl rfl (by kmem) (by kclear) sub3).mono
        fun s ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ => ⟨x1, x2, x3, x4, x5, x6, x7, fun _ _ => x8,
          fun hx => absurd hx hh⟩
    · replace h5 := h5.cast (ite_eq_right (show ¬ (ec.setWidth 64).setWidth 32 = 0#32 by
        rw [hec]; exact h00)) rfl (fun _ hf => hf)
      obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := fin h5 rfl rfl sub3
      exact ExecReach.refl ⟨x1, x2, x3, x4, x5, x6.mono fun _ => Or.inl, x7,
        fun _ hx => absurd hx h00, fun hx => absurd hx hh⟩

end

#trjitt_verify_axioms sysResume_run
#trjitt_verify_axioms sysBack_run

end Trjitt.Backend.X64OpSimCall
