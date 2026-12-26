import Trjitt.Backend.X64CallReturn

/-!
# From a halting slot to the C caller, at any call depth

`faultStub_haltRel` runs a fault stub, the whole shared dispatcher and the epilogue.
`trapStep_haltRel` applies it to a slot's `TrapStep`. `callImm_depth_haltRel` is a direct call
with the call depth used up, `exit_top_haltRel` is `exit` at depth 0.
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

/-! ## Halting: from a slot to the C caller, at any call depth -/

section

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig}
  {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
  {k n : Nat} {st : PackedIrState} {s : State}

/-- `ExitSite` reads the registers, the program counter and the meter of its guest state. -/
theorem exitSite_congr {vm vm' : VmState} {refund p : Nat} (h : ExitSite prof a img vm refund p s)
    (hr : vm'.regs = vm.regs) (hcu : vm'.cu = vm.cu) : ExitSite prof a img vm' refund p s := by
  have hg : ∀ r, vm'.getReg r = vm.getReg r := fun r => by unfold VmState.getReg; rw [hr]
  exact { h with
    regs := fun i => by rw [hg]; exact h.regs i
    cu := by rw [hcu]; exact h.cu
    slotR10 := by rw [hg]; exact h.slotR10 }

/-- Between two slots at any call depth, the frame the epilogue unwinds from is in place, for the
    guest state after this slot's unit charge. -/
theorem Between.exitSite {refund : Nat} (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (himg : img.size ≤ a.codeLen)
    (h : Between prof a img ver cfg vmE bias ret thunk k st (refund + 1) s) :
    ∃ p, 264 ≤ p ∧ p + 264 ≤ a.stackDepth ∧
      ExitSite prof a img { st.vm with cu := st.vm.cu - 1 } refund p s := by
  obtain ⟨p, hsp, hp1, hp2, hH⟩ := h.sp hwf hroom
  have hd := h.depth
  unfold StackRoom at hroom
  have hm : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ hd
  unfold callerHeader at hH
  exact ⟨p, by omega, hp1, {
    env := h.env himg
    regs := h.rel.1.1.2.2
    cu := h.rel.1.2.trans (cu_refund_step st.vm.cu refund)
    sp := hsp
    spFits := by omega
    slotCtx := (hH (.w64 (.stk (p + 8)) _) (by kmem)).2
    slotR10 := (hH (.w64 (.stk (p + 32)) _) (by kmem)).2
    slotEntry := (hH (.w64 (.stk (p + 48)) _) (by kmem)).2
    saved := h.saved }⟩

/-- A run that wrote only below the current frame (and possibly the context) keeps every stack
    word at or above it. -/
theorem zone_stack {lo hi o : Nat} {c : Bool} {s0 : State} (hwf : AbiWf a)
    (hw : Wrote (Zone a lo hi c) s0 s) (h1 : hi ≤ o) (h2 : o + 8 ≤ a.stackDepth + 8) :
    load64 s.proc.mm.mem (a.stackBase.add o) = load64 s0.proc.mm.mem (a.stackBase.add o) := by
  have h3 := hwf.stack_lt
  have h4 := hwf.ctx_lt
  have hd := hwf.ctx_stack_nat
  refine hw.load64 fun i hi' hx => ?_
  unfold Zone at hx
  rw [addr_add_add, addr_add_toNat _ _ (by omega)] at hx
  omega

/-- **At the epilogue.** A run from an exit site that kept `rsp` and guest `r0..r9`, returned the
    refund, and put the exit code in `eax` and the halt pc in `rcx`. -/
theorem epilogueEntry_of_run {vm : VmState} {ec : ExitCode} {refund p lo hi kE : Nat} {c : Bool}
    {s0 : State} {g : Gprs} {F : List Fact} (hwf : AbiWf a)
    (h0 : ExitSite prof a img vm refund p s0) (hhi : hi ≤ p)
    (hc : CS a lo hi c s0 kE g F s)
    (hregs : ∀ i : Fin 10, g.get (hostReg i) = s0.cpu.gpr.get (hostReg i))
    (hcu : g.r15 = s0.cpu.gpr.r15 + BitVec.ofNat 64 refund)
    (hsp : g.rsp = s0.cpu.gpr.rsp)
    (hrax : ExitWord ec (g.rax.setWidth 32)) (hrcx : g.rcx = BitVec.ofNat 64 vm.pc) :
    EpilogueEntry prof a img ec vm p s := by
  have hfit := h0.spFits
  have z : RunIn prof a img hi s0 := ⟨hwf, h0.env, by omega⟩
  have hw := hc.wrote
  have hg := hc.gpr
  have w : ∀ o, p ≤ o → o + 8 ≤ a.stackDepth + 8 → _ := fun o h1 h2 =>
    zone_stack (o := o) hwf hw (by omega) h2
  have hD := hwf.stackRoom
  have hs := h0.saved
  have hc15 : s0.cpu.gpr.r15 = vm.cu.toBitVec - BitVec.ofNat 64 refund := h0.cu
  exact {
    env := hc.env z
    regs := fun i => by rw [hg, hregs i]; exact h0.regs i
    cu := by
      rw [hg]
      show g.r15 = _
      rw [hcu, hc15, BitVec.sub_add_cancel]
    exit := by rw [hg]; exact hrax
    haltPc := by rw [hg]; exact hrcx
    sp := by rw [hg]; exact hsp.trans h0.sp
    spFits := hfit
    slotCtx := (w _ (by omega) (by omega)).trans h0.slotCtx
    slotR10 := (w _ (by omega) (by omega)).trans h0.slotR10
    slotEntry := (w _ (by omega) (by omega)).trans h0.slotEntry
    saved := ⟨(w _ (by omega) (by omega)).trans hs.r15, (w _ (by omega) (by omega)).trans hs.r14,
      (w _ (by omega) (by omega)).trans hs.r13, (w _ (by omega) (by omega)).trans hs.r12,
      (w _ (by omega) (by omega)).trans hs.rbp, (w _ (by omega) (by omega)).trans hs.rbx,
      (w _ (by omega) (by omega)).trans hs.ret⟩ }

/-! ### The shared fault dispatcher -/

/-- The bytes of a fault descriptor. -/
def descBytes (haltPc : UInt32) (cuRefund : UInt16) (exitCode aux : UInt8) : List Byte :=
  toBytesLE haltPc.toBitVec 4 ++ toBytesLE cuRefund.toBitVec 2 ++ [exitCode.toBitVec, aux.toBitVec]

/-- A fault stub: the refund past 16 bits, the descriptor index, the jump to the dispatcher. -/
def faultStubItems (refundHigh idx : UInt32) (shared : UInt32) : List Item :=
  optIns (refundHigh == 0) (alu64ri32 .add x64Cu (Int32.ofUInt32 refundHigh)) ++
    [.ins (mov32ri rax idx), .rel [0xE9#8] shared]

/-- The dispatcher `emitX64FaultShared`. -/
def faultSharedItems (table epi : UInt32) : List Item :=
  [.rel [0x48#8, 0x8D#8, 0x15#8] table, .ins (lea64Sib rdx rdx rax ⟨3, by decide⟩ 0),
   .ins (mov32rm rcx rdx 0), .ins (movzx16rm rax rdx 4), .ins (alu64rr .add r15 rax),
   .ins (movzx8rm rax rdx 7), .ins (Trjitt.Emit.X64Encoder.push64 rdx), .ins (mov64rm rdx rsp 16),
   .ins (Trjitt.Emit.X64Encoder.push64 rax), .ins (alu32ri32 .and rax 0x0F),
   .ins (mov32mr rdx 0x100 rax), .ins (Trjitt.Emit.X64Encoder.pop64 rax),
   .ins (shift32imm .shr rax 4), .ins (mov32mr rdx 0x104 rax),
   .ins (Trjitt.Emit.X64Encoder.pop64 rdx), .ins (movzx8rm rax rdx 6), .rel [0xE9#8] epi]

theorem refund_sum {hi32 : UInt32} {lo16 : UInt16} {refund : Nat} (hr : refund < 2 ^ 31)
    (h : lo16.toNat + hi32.toNat = refund) :
    (Int32.ofUInt32 hi32).toBitVec.signExtend 64 + lo16.toBitVec.setWidth 64 =
      BitVec.ofNat 64 refund := by
  have h1 : (Int32.ofUInt32 hi32).toBitVec.signExtend 64 = BitVec.ofNat 64 hi32.toNat := by
    have e : Int32.ofUInt32 hi32 = Int32.ofInt (hi32.toNat : Int) := by
      apply Int32.toBitVec_inj.mp
      show hi32.toBitVec = BitVec.ofInt 32 (hi32.toNat : Int)
      rw [BitVec.ofInt_natCast]
      exact (BitVec.ofNat_toNat 32 hi32.toBitVec).symm
    rw [e]; exact sext_ofInt_nat _ (by omega)
  have h2 : lo16.toBitVec.setWidth 64 = BitVec.ofNat 64 lo16.toNat := by
    apply BitVec.eq_of_toNat_eq
    have : lo16.toBitVec.toNat < 2 ^ 16 := lo16.toBitVec.isLt
    have e : lo16.toNat = lo16.toBitVec.toNat := rfl
    rw [e, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [h1, h2, ← BitVec.ofNat_add]
  exact congrArg _ (by omega)

/-- **A fault stub, the dispatcher and the epilogue.** From any exit site standing at a fault
    stub, the stub, all of `emitX64FaultShared` and the epilogue return to the C caller in
    `HaltRel` for the exit code, halt pc and refund of the stub's descriptor. The descriptor is
    read out of the image, so the code span must be readable. -/
theorem faultStub_haltRel {vm : VmState} {ec : ExitCode} {refund p kF : Nat} {s0 : State}
    {off : UInt32 → Nat} {refundHigh idx shared table epi haltPc : UInt32} {lo16 : UInt16}
    {aux : UInt8} {bE : CodeBuf} (hwf : AbiWf a)
    (hR : X86SpanPerm prof.feat s0 a.codeSpan .read)
    (h0 : ExitSite prof a img vm refund p s0) (hp : 16 ≤ p) (hpD : p + 104 ≤ a.stackDepth)
    (hrip : s0.cpu.rip = a.codeBase.add kF) (hrefund : refund < 2 ^ 31)
    (hsum : lo16.toNat + refundHigh.toNat = refund)
    (hec : ec ≠ .syscallAbort) (hpc : vm.pc = haltPc.toNat)
    (hstub : ItemsAt img off kF (faultStubItems refundHigh idx shared))
    (hsh : ItemsAt img off (off shared) (faultSharedItems table epi))
    (hdesc : CodeBuf.SliceAt img (off table + 8 * idx.toNat)
      ((descBytes haltPc lo16 ec.toUInt32.toUInt8 aux).map byteToU8))
    (hshared : off shared < img.size) (htable : off table < img.size) (hepi : off epi < img.size)
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    ExecReach prof s0 (HaltRel a ec vm) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 16 := ⟨p - 16, by omega⟩
  have z : RunIn prof a img (q + 16) s0 := ⟨hwf, h0.env, by omega⟩
  have hsp' : s0.cpu.gpr.rsp = a.stackBase.add (q + 16) := h0.sp
  have hF : Held a s0.proc.mm.mem [.w64 (.stk (q + 24)) a.ctx] := by
    intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨show q + 24 + 8 ≤ _ by omega, h0.slotCtx⟩
  have hs := CS.start (lo := q) (c := true) z hrip hF
  obtain ⟨b1, b2⟩ := itemsAt_append.mp hstub
  obtain ⟨b2, b3, -⟩ := b2
  simp only [faultSharedItems, ItemsAt] at hsh
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, -⟩ := hsh
  -- the fields of the descriptor
  unfold descBytes at hdesc
  rw [List.map_append, List.map_append] at hdesc
  have hd12 := hdesc.append_left
  have hd3 := hdesc.append_right
  have hd1 := hd12.append_left
  have hd2 := hd12.append_right
  have hd4 := hd3.append_right (xs := [byteToU8 ec.toUInt32.toUInt8.toBitVec])
    (ys := [byteToU8 aux.toBitVec])
  have hd3 := hd3.append_left (xs := [byteToU8 ec.toUInt32.toUInt8.toBitVec])
    (ys := [byteToU8 aux.toBitVec])
  simp only [List.length_append, List.length_map, zellicX86_toBytesLE_length, List.length_singleton]
    at hd2 hd3 hd4
  kruns hs.optAdd z _ x64Cu _ (fun hz => by
    have h0 : refundHigh = 0 := by simpa using hz
    subst h0; decide +kernel) b1 => s1 h1
  krun h1.mov32ri z rax idx b2 => s2 h2
  krun h2.jmp z (off shared) hshared b3 => s3 h3
  krun h3.leaRip z rdx (Or.inl rfl) (off table) htable c1 => s4 h4
  krun h4.leaSib z rdx rdx rax ⟨3, by decide⟩ 0 (by decide) c2 => s5 h5
  have ed : a.codeBase.add (off table) + idx.toBitVec.setWidth 64 * BitVec.ofNat 64 (2 ^ 3) +
      (0 : Int32).toBitVec.signExtend 64 = a.codeBase.add (off table + 8 * idx.toNat) :=
    X64OpSimFault.lea_desc _ _ _
  rw [ed] at h5
  have ea : ∀ (disp : Int32) (d : Nat), disp.toBitVec.signExtend 64 = BitVec.ofNat 64 d →
      a.codeBase.add (off table + 8 * idx.toNat) + disp.toBitVec.signExtend 64 =
        a.codeBase.add (off table + 8 * idx.toNat + d) := by
    intro disp d hd
    rw [hd]; exact addr_add_add _ _ _
  krun h5.loadImg32 z hR rcx rdx 0 (off table + 8 * idx.toNat) haltPc.toBitVec hd1
    (ea 0 0 (by decide +kernel)) c3 => s6 h6
  krun h6.loadImg16 z hR rax rdx 4 (off table + 8 * idx.toNat + 4) lo16.toBitVec hd2
    (ea 4 4 (by decide +kernel)) c4 => s7 h7
  krun h7.addrr z r15 rax c5 => s8 h8
  krun h8.loadImg8 z hR rax rdx 7 (off table + 8 * idx.toNat + 7) aux.toBitVec
    (by have := hd4; exact this) (ea 7 7 (by decide +kernel)) c6 => s9 h9
  krun h9.push z rdx (q + 8) hsp' (by omega) (by omega) (by kclear) c7 => s10 h10
  krun h10.load z rdx rsp 16 (.stk (q + 24)) a.ctx (by kmem) (eas 16) c8 => s11 h11
  krun h11.push z rax q rfl (by omega) (by omega) (by kclear) c9 => s12 h12
  krun h12.and32 z rax 0x0F c10 => s13 h13
  krun h13.storeW z rdx 0x100 rax (.ctx 0x100) (show 0x100 + 4 ≤ 2328 by decide)
    ⟨rfl, by decide⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) c11 => s14 h14
  krun h14.pop z rax q _ (by kmem) rfl c12 => s15 h15
  krun h15.shr32 z rax 4 (by decide) (by decide) c13 => s16 h16
  krun h16.storeW z rdx 0x104 rax (.ctx 0x104) (show 0x104 + 4 ≤ 2328 by decide)
    ⟨rfl, by decide⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) c14 => s17 h17
  krun h17.pop z rdx (q + 8) _ (by kmem) rfl c15 => s18 h18
  krun h18.loadImg8 z hR rax rdx 6 (off table + 8 * idx.toNat + 6) ec.toUInt32.toUInt8.toBitVec
    (by have := hd3; exact this) (ea 6 6 (by decide +kernel)) c16 => s19 h19
  krun h19.jmp z (off epi) hepi c17 => s20 h20
  refine ExecReach.of_steps (epilogue_haltRel prof a img bE (off epi) ec vm (q + 16) s20 hwf hemE
    h20.rip (epilogueEntry_of_run hwf h0 (Nat.le_refl _) h20 (fun i => ?_) ?_ hsp'.symm ?_ ?_))
  · match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  · show s0.cpu.gpr.r15 + _ + _ = _
    rw [BitVec.add_assoc, refund_sum hrefund hsum]
  · refine ⟨fun _ => ?_, fun he => absurd he hec⟩
    cases ec <;> first | rfl | decide +kernel
  · show haltPc.toBitVec.setWidth 64 = _
    rw [hpc]
    apply BitVec.eq_of_toNat_eq
    have : haltPc.toBitVec.toNat < 2 ^ 32 := haltPc.toBitVec.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rfl

/-- A run of unknown length, on the host machine. -/
theorem of_execReach (arch : X64Arch) {s : State} {P : State → Prop}
    (h : ExecReach arch.profile s P) (pos : Nat) :
    ∃ j t, StepN arch.machine j (s, pos) t ∧ P t.1 := by
  obtain ⟨n, s', i, hr, hp⟩ := h arch.oracle arch.quiet pos
  exact ⟨n, (s', i), (arch.steps_iff _ _ _).mpr hr, hp⟩

/-- The words of the current frame that the stubs below read. -/
theorem ExitSite.ctxFact {vm : VmState} {refund p : Nat} (h : ExitSite prof a img vm refund p s) :
    Held a s.proc.mm.mem [.w64 (.stk (p + 8)) a.ctx] := by
  intro f hf
  obtain rfl := List.mem_singleton.mp hf
  exact ⟨show p + 8 + 8 ≤ _ by have := h.spFits; omega, h.slotCtx⟩

/-- **From a trapping slot to the C caller.** A slot that halts at its fault stub (`TrapStep`)
    from between slots returns to the C caller in `HaltRel` for the halting state, whatever the
    call depth. -/
theorem trapStep_haltRel {arch : X64Arch} {ir : PackedIrProg} {sys : SyscallHandler}
    {ms : X64Arch.MachineState} {ec : ExitCode} {vm' : VmState} {refund kF : Nat}
    {off : UInt32 → Nat} {refundHigh idx shared table epi haltPc : UInt32} {lo16 : UInt16}
    {aux : UInt8} {bE : CodeBuf} (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (himg : img.size ≤ a.codeLen)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk k st (refund + 1) ms.1)
    (ht : X64OpSimTrap.TrapStep arch a.codeBase img ir sys st ms ec vm' refund kF)
    (h10 : vm'.getReg 10 = st.vm.getReg 10)
    (hrefund : refund < 2 ^ 31) (hsum : lo16.toNat + refundHigh.toNat = refund)
    (hec : ec ≠ .syscallAbort) (hpc : vm'.pc = haltPc.toNat)
    (hstub : ItemsAt img off kF (faultStubItems refundHigh idx shared))
    (hsh : ItemsAt img off (off shared) (faultSharedItems table epi))
    (hdesc : CodeBuf.SliceAt img (off table + 8 * idx.toNat)
      ((descBytes haltPc lo16 ec.toUInt32.toUInt8 aux).map byteToU8))
    (hshared : off shared < img.size) (htable : off table < img.size) (hepi : off epi < img.size)
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    stepPackedIr ir sys st = .halt ec vm' ∧
    ∃ j t, 1 ≤ j ∧ StepN arch.machine j ms t ∧ HaltRel a ec vm' t.1 := by
  obtain ⟨mt, j, hg, hsteps, hf, hfr⟩ := ht
  obtain ⟨p, hp1, hp2, x⟩ := h.exitSite hwf hroom himg
  have hi : X64HostInv arch.profile.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames
    (st.vm.getReg 10) ms.1 := h.rel.2
  have hm : ∀ o, load64 mt.1.proc.mm.mem (a.stackBase.add o) =
      load64 ms.1.proc.mm.mem (a.stackBase.add o) := fun o => load64_of_frame hfr _
  have hproc := hi.proc.of_frame hfr
  have hperm := hi.perms.of_frame hfr
  have hs := h.saved
  have x' : ExitSite arch.profile a img vm' refund p mt.1 := {
    env := {
      imgFits := himg
      loaded := hf.host.2
      noAlias := hproc.noAlias
      ctxR := hperm.ctxR
      ctxW := hperm.ctxW
      stackR := hperm.stackR
      stackW := hperm.stackW
      tf := hf.regs.1
      ac := hproc.ac
      shstk := hproc.shstk }
    regs := hf.regs.2.2
    cu := hf.meter
    sp := (hfr.gpr Trjitt.Emit.X64Encoder.rsp hotMask_spares_rsp).trans x.sp
    spFits := x.spFits
    slotCtx := (hm _).trans x.slotCtx
    slotR10 := by rw [h10]; exact (hm _).trans x.slotR10
    slotEntry := (hm _).trans x.slotEntry
    saved := ⟨(hm _).trans hs.r15, (hm _).trans hs.r14, (hm _).trans hs.r13, (hm _).trans hs.r12,
      (hm _).trans hs.rbp, (hm _).trans hs.rbx, (hm _).trans hs.ret⟩ }
  obtain ⟨j2, t, ht2, hhalt⟩ := of_execReach arch (faultStub_haltRel (idx := idx) (aux := aux) hwf
    (hfr.spanPerm h.codeR) x' (by omega) (by omega) hf.host.1 hrefund hsum hec hpc hstub hsh hdesc
    hshared htable hepi hemE) mt.2
  exact ⟨hg, j + 1 + j2, t, by omega, hsteps.trans ht2, hhalt⟩

/-! ### Call depth exceeded, and `exit` at depth 0 -/

/-- The pad a direct callee's prologue branches to when the call depth is used up: drop the return
    address into the call site, load the exit code. -/
def depthFaultItems (epi : UInt32) : List Item :=
  [.ins (alu64ri32 .add rsp 8), .ins (mov32ri rax ExitCode.callDepthExceeded.toUInt32),
   .rel [0xE9#8] epi]

/-- **`callImm` with the call depth used up**: the C caller sees `callDepthExceeded`. -/
theorem callImm_depth_haltRel {off : UInt32 → Nat} {n kS refund : Nat} {s0 : State}
    {pc32 stub fault epi : UInt32} {step : Int32} {bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hmax : cfg.maxCallDepth < 2 ^ 31) (hrefund : refund < 2 ^ 31)
    (hpc : st.vm.pc = pc32.toNat)
    (h : Between prof a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hdepth : st.vm.frames.size + 1 ≥ cfg.maxCallDepth)
    (hsite : ItemsAt img off kS (callSiteItems pc32 refund stub))
    (hpro : ItemsAt img off (off stub) (proItems n
      (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) step fault))
    (hpad : ItemsAt img off (off fault) (depthFaultItems epi))
    (hstub : off stub < img.size) (hfault : off fault < img.size) (hepi : off epi < img.size)
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    ExecReach prof s0 (HaltRel a .callDepthExceeded { st.vm with cu := st.vm.cu - 1 }) := by
  obtain ⟨p, hp1, hp2, x⟩ := h.exitSite hwf hroom himg
  obtain ⟨p2, hsp2, -, -, hH⟩ := h.sp hwf hroom
  have hroom' := hroom
  unfold StackRoom at hroom'
  have hd := h.depth
  have hm : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ hd
  have hst := hwf.stack_lt
  have hpp : p2 = p := by
    have e := congrArg BitVec.toNat (hsp2.symm.trans x.sp)
    by_cases hb : p2 < 2 ^ 47
    · rw [addr_add_toNat _ _ (by omega), addr_add_toNat _ _ (by omega)] at e; omega
    · have := (hH (.w64 (.stk (p2 + 8)) _) (by unfold callerHeader; kmem)).1
      have h' : p2 + 8 + 8 ≤ a.stackDepth + 8 := this
      omega
  subst hpp
  obtain ⟨q, rfl⟩ : ∃ q, p2 = q + 8 := ⟨p2 - 8, by omega⟩
  have z : RunIn prof a img (q + 8) s0 := ⟨hwf, h.env himg, by omega⟩
  have hsp' : s0.cpu.gpr.rsp = a.stackBase.add (q + 8) := hsp2
  unfold callerHeader at hH
  have h0 := CS.start (lo := q) (c := false) z h.rip hH
  obtain ⟨c1, hsite⟩ := hsite
  obtain ⟨c2, c3⟩ := itemsAt_append.mp hsite
  obtain ⟨c3, -⟩ := c3
  obtain ⟨hhead, -⟩ := itemsAt_append.mp hpro
  simp only [thunkGuard, ItemsAt] at hhead
  obtain ⟨t1, t2, t3, -⟩ := hhead
  simp only [depthFaultItems, ItemsAt] at hpad
  obtain ⟨d1, d2, d3, -⟩ := hpad
  krun h0.mov32ri z rcx pc32 c1 => s1 h1
  kruns h1.optAdd z _ x64Cu _ (optRefund_zero refund) c2 => s2 h2
  krun h2.call z (off stub) q hsp' (by omega) (by omega) (by kclear) hstub c3 => s3 h3
  krun h3.load z rax rsp 48 (.stk (q + 8 + 40)) _ (by kmem) (eas 48) t1 => s4 h4
  kruns ExecReach.of_steps (h4.cmpJae_t z rax _ (off fault) hfault t2 t3 (by
    rw [maxDepth_sext _ hmax]
    show _ ≤ (BitVec.ofNat 64 st.vm.frames.size).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)) => s5 h5
  krun h5.addri z rsp 8 d1 => s6 h6
  krun h6.mov32ri z rax _ d2 => s7 h7
  krun h7.jmp z (off epi) hepi d3 => s8 h8
  refine ExecReach.of_steps (epilogue_haltRel prof a img bE (off epi) _ _ (q + 8) s8 hwf hemE
    h8.rip (epilogueEntry_of_run hwf x (Nat.le_refl _) h8 (fun i => ?_) ?_ ?_ ?_ ?_))
  · match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  · show s0.cpu.gpr.r15 + _ = _
    rw [sext_ofInt_nat refund hrefund]
  · show a.stackBase.add q + (8 : Int32).toBitVec.signExtend 64 = s0.cpu.gpr.rsp
    have e8 : (8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 8 := by decide +kernel
    rw [e8, hsp']; exact addr_add_add _ _ _
  · exact ⟨fun _ => rfl, fun he => by cases he⟩
  · show pc32.toBitVec.setWidth 64 = BitVec.ofNat 64 st.vm.pc
    rw [hpc]
    apply BitVec.eq_of_toNat_eq
    have : pc32.toBitVec.toNat < 2 ^ 32 := pc32.toBitVec.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rfl

/-- The deferred stub of an `exit` that found the call stack empty. -/
def exitTopItems (pc32 : UInt32) (refund : Nat) (epi : UInt32) : List Item :=
  optIns (refund == 0) (alu64ri32 .add x64Cu (Int32.ofInt refund)) ++
    [.ins (mov32ri rcx pc32), .ins (alu32rr .xor rax rax), .rel [0xE9#8] epi]

/-- From `s` to `t` memory changed only on the host stack and where the epilogue stores its results. -/
def EndKept (a : X64Abi) (s t : State) : Prop :=
  ∀ x : Addr, ¬ (a.stackBase.toNat ≤ x.toNat ∧ x.toNat < a.stackBase.toNat + (a.stackDepth + 8)) →
    ¬ (a.ctx.toNat ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 104) → ¬ (a.ctx.toNat + 192 ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 200) →
    t.proc.mm.mem.readByte x = s.proc.mm.mem.readByte x

/-- A run on the host stack, and the epilogue behind it. -/
theorem EndKept.of_run {lo hi : Nat} {s0 s t : State} (hw : Wrote (Zone a lo hi false) s0 s) (hhi : hi ≤ a.stackDepth + 8)
    (h : CtxOnly a s.proc.mm.mem t.proc.mm.mem) : EndKept a s0 t := by
  intro x h1 h2 h3
  refine (h x h2 h3).trans (hw.frame.read x ?_)
  rintro (hz | ⟨hz, -⟩)
  · omega
  · cases hz

/-- **The last instructions of an `exit` at depth 0**: return the refund, load the halt pc and `ok`, and leave
    through the epilogue. -/
theorem exitTail_haltRel {off : UInt32 → Nat} {vm : VmState} {kX refund p lo hi : Nat} {s0 s : State}
    {g : Gprs} {F : List Fact} {pc32 epi : UInt32} {bE : CodeBuf} (hwf : AbiWf a) (z : RunIn prof a img hi s0)
    (x : ExitSite prof a img vm refund p s0) (hhi : hi ≤ p) (hrefund : refund < 2 ^ 31) (hpc : vm.pc = pc32.toNat)
    (h : CS a lo hi false s0 kX g F s) (hregs : ∀ i : Fin 10, g.get (hostReg i) = s0.cpu.gpr.get (hostReg i))
    (hcu : g.r15 = s0.cpu.gpr.r15) (hsp : g.rsp = s0.cpu.gpr.rsp)
    (hcode : ItemsAt img off kX (exitTopItems pc32 refund epi)) (hepi : off epi < img.size)
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    ExecReach prof s (fun t => HaltRel a .ok vm t ∧ EndKept a s0 t) := by
  obtain ⟨d1, d2⟩ := itemsAt_append.mp hcode
  obtain ⟨d2, d3, d4, -⟩ := d2
  kruns h.optAdd z _ x64Cu _ (optRefund_zero refund) d1 => s3 h3
  krun h3.mov32ri z rcx pc32 d2 => s4 h4
  krun h4.xorSelf z rax d3 => s5 h5
  krun h5.jmp z (off epi) hepi d4 => s6 h6
  have hfit := x.spFits
  refine ExecReach.of_steps ((epilogue_run prof a img bE (off epi) _ _ p s6 hwf hemE
    h6.rip (epilogueEntry_of_run hwf x hhi h6 (fun i => ?_) ?_ hsp ?_ ?_)).mono fun t ht =>
      ⟨ht.1, EndKept.of_run h6.wrote (by omega) ht.2⟩)
  · rw [← hregs i]
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  · show g.r15 + _ = _
    rw [sext_ofInt_nat refund hrefund, hcu]
  · exact ⟨fun _ => rfl, fun he => by cases he⟩
  · show pc32.toBitVec.setWidth 64 = BitVec.ofNat 64 vm.pc
    rw [hpc]
    apply BitVec.eq_of_toNat_eq
    have : pc32.toBitVec.toNat < 2 ^ 32 := pc32.toBitVec.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rfl

/-- **`exit` at depth 0 in a program with internal calls**: the C caller sees `ok`, and guest memory where it was. -/
theorem exit_top_haltRel {off : UInt32 → Nat} {n kX refund : Nat} {step : Int32} {s0 : State}
    {pc32 exitTop epi : UInt32} {bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hrefund : refund < 2 ^ 31) (hpc : st.vm.pc = pc32.toNat)
    (h : Between prof a img ver cfg vmE bias ret thunk kX st (refund + 1) s0)
    (hfr : st.vm.frames.size = 0)
    (hcode : ItemsAt img off kX (exitNestedItems n step refund exitTop))
    (hstub : ItemsAt img off (off exitTop) (exitTopItems pc32 refund epi))
    (htop : off exitTop < img.size) (hepi : off epi < img.size)
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    ExecReach prof s0 (fun t => HaltRel a .ok { st.vm with cu := st.vm.cu - 1 } t ∧ EndKept a s0 t) := by
  obtain ⟨p, hp1, hp2, x⟩ := h.exitSite hwf hroom himg
  have hdep : load64 s0.proc.mm.mem (a.stackBase.add (p + 40)) = 0#64 := by
    have hi : X64HostInv prof.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames
      (st.vm.getReg 10) s0 := h.rel.2
    have := hi.header.depth
    rw [x.sp, hfr] at this
    rw [← this]
    exact congrArg _ (addr_add_add _ _ _).symm
  have z : RunIn prof a img 0 s0 := ⟨hwf, h.env himg, by omega⟩
  have hF : Held a s0.proc.mm.mem [.w64 (.stk (p + 40)) 0#64] := by
    intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨show p + 40 + 8 ≤ _ by omega, hdep⟩
  have h0 := CS.start (lo := 0) (c := false) z h.rip hF
  obtain ⟨c1, -⟩ := itemsAt_append.mp hcode
  simp only [exitTest, ItemsAt] at c1
  obtain ⟨c1, c2, c3, -⟩ := c1
  krun h0.load z rax rsp 40 (.stk (p + 40)) _ (by kmem)
    (ea_stk (d := 40) x.sp (by decide +kernel) (by omega)) c1 => s1 h1
  kruns ExecReach.of_steps (h1.testJe_t z rax (off exitTop) htop c2 c3 rfl) => s2 h2
  exact exitTail_haltRel hwf z x (Nat.zero_le _) hrefund hpc h2 (fun i => by
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl) rfl rfl
    hstub hepi hemE

end

#trjitt_verify_axioms Between.exitSite
#trjitt_verify_axioms epilogueEntry_of_run
#trjitt_verify_axioms faultStub_haltRel
#trjitt_verify_axioms trapStep_haltRel
#trjitt_verify_axioms callImm_depth_haltRel
#trjitt_verify_axioms exitTail_haltRel
#trjitt_verify_axioms exit_top_haltRel

end Trjitt.Backend.X64OpSimCall
