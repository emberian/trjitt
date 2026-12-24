import Trjitt.Backend.X64CallHalt
import Trjitt.Backend.X64CallTable

/-!
# Indirect internal calls of the x86-64 backend

`callReg_called` runs an indirect call to a leader, or to the shared cold entry for any other
slot. `callReg_fault` is the exhausted depth and the bad target, up to the fault stub.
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

/-! ## `callReg`, assembled -/

theorem guest_callReg {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {r : Sbpf.Reg}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .callReg r)
    (hdepth : ¬ st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth)
    (hlo : ¬ st.vm.getReg r < ir.cfg.textVaddr)
    (hhi : ¬ (st.vm.getReg r - ir.cfg.textVaddr).toNat / 8 ≥ ir.numSlots) :
    stepPackedIr ir sys st = .cont (PackedIrState.clearWins
      (calledVm ir st ((st.vm.getReg r - ir.cfg.textVaddr).toNat / 8))
      (!ir.isLeader ((st.vm.getReg r - ir.cfg.textVaddr).toNat / 8))) := by
  have hg : ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg r = st.vm.getReg r := rfl
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hdepth, ↓reduceIte, hg, hlo, hhi, IrOpView.slotSpan]
  rfl

theorem guest_callReg_depth {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {r : Sbpf.Reg}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .callReg r)
    (hdepth : st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth) :
    stepPackedIr ir sys st = .halt .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hdepth, ↓reduceIte]

theorem guest_callReg_target {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
    {r : Sbpf.Reg}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .callReg r)
    (hdepth : ¬ st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth)
    (hbad : st.vm.getReg r < ir.cfg.textVaddr ∨
      ir.numSlots ≤ (st.vm.getReg r - ir.cfg.textVaddr).toNat / 8) :
    stepPackedIr ir sys st = .halt .invalidCallTarget { st.vm with cu := st.vm.cu - 1 } := by
  have hg : ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg r = st.vm.getReg r := rfl
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hdepth, ↓reduceIte, hg]
  by_cases hlo : st.vm.getReg r < ir.cfg.textVaddr
  · simp only [hlo, ↓reduceIte]
  · have hhi := hbad.resolve_left hlo
    simp only [hlo, ↓reduceIte, ge_iff_le, hhi]

/-- An indirect call from its first instruction to its `call`. -/
def callRegHead (maxD step : Int32) (reg : Sbpf.Reg) (text nslots : UInt64) (refund : Nat)
    (depth inv table coldMid : UInt32) : List Item :=
  callRegChecks maxD reg text nslots depth inv ++
    (optIns (refund == 0) (alu64ri32 .add x64Cu (Int32.ofInt refund)) ++
      (indirectFrameItems step ++ (lookupItems table ++ dispatchItems coldMid)))

section

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig}
  {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
  {k n : Nat} {st : PackedIrState} {s : State} {off : UInt32 → Nat}

theorem hostRegOf_lt {r : Sbpf.Reg} (h : r.toNat < 10) : hostRegOf r = hostReg ⟨r.toNat, h⟩ := by
  unfold hostRegOf
  rw [dite_eq_left h]

/-- The guest register an indirect call reads, as its host sees it. -/
theorem Between.guestReg (h : Between prof a img ver cfg vmE bias ret thunk k st n s)
    {r : Sbpf.Reg} (hr : r.toNat < 11) :
    if r.toNat < 10 then s.cpu.gpr.get (hostRegOf r) = (st.vm.getReg r).toBitVec
    else st.vm.getReg r = st.vm.getReg 10 := by
  by_cases h10 : r.toNat < 10
  · rw [ite_eq_left h10, hostRegOf_lt h10]
    exact x64SimRel_read h.rel.1.1 h10
  · rw [ite_eq_right h10]
    have : r = 10 := by
      apply UInt8.toNat_inj.mp
      show r.toNat = 10
      omega
    rw [this]

/-- What an indirect call's callee finds: the callee's first slot when the slot is a leader, or
    the shared cold entry with the pool offset and the slot in the callee's header. -/
def IndirectLanding (prof : Profile) (a : X64Abi) (img : ByteArray) (ver : Version)
    (cfg : AgaveConfig) (vmE : VmState) (bias : Nat) (ret : Nat → Addr → Prop)
    (thunk : CallKind → Addr → Prop) (T tgt kCold : Nat) (e : BitVec 32) (st' : PackedIrState)
    (s : State) : Prop :=
  (e.msb = true → ∀ K, K < img.size → e.signExtend 64 + a.codeBase.add T = a.codeBase.add K →
    Between prof a img ver cfg vmE bias ret thunk K st' 0 s) ∧
  (e.msb = false → Between prof a img ver cfg vmE bias ret thunk kCold st' 0 s ∧
    load64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get rsp) 16) =
      ((e &&& 0x3FFFFFFF#32).setWidth 64) <<< 3 ∧
    load64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get rsp) 24) = BitVec.ofNat 64 tgt)

/-- An indirect call behind its checks: the callee's frame, the lookup of the slot in `rdx`, the dispatch. -/
def callTailItems (step : Int32) (table coldMid : UInt32) : List Item :=
  indirectFrameItems step ++ (lookupItems table ++ dispatchItems coldMid)

/-- **An indirect call behind its checks**, for a call site in compiled code (`.indirect`) or in the shared stepper (`.mid`). `s0` is
    between slots with the block's debit `refund` still out; `s3` is at the frame sequence, with the call depth in `rax`, the slot in
    `rdx` and the debit given back. The run ends at the callee's first slot, or at the shared cold entry, one guest frame deeper. -/
theorem callTail_called {ir : PackedIrProg} {kd : CallKind} {kS kC refund tgt K q : Nat} {s0 s3 : State} {g : Gprs}
    {table coldMid : UInt32} {e : BitVec 32} (hkd : kd = .indirect ∨ kd = .mid)
    (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (hpl : Placed a (.ofMem vmE.mem)) (himg : img.size ≤ a.codeLen)
    (hcfg : ir.cfg = cfg) (hver : ir.version = ver)
    (hfs : (if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize else cfg.stackFrameSize) < 2 ^ 31)
    (hslots : ir.numSlots < 2 ^ 31)
    (h : Between prof a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hdepth : ¬ st.vm.frames.size + 1 ≥ cfg.maxCallDepth) (hhi : tgt < ir.numSlots)
    (hsp : s0.cpu.gpr.get rsp = a.stackBase.add (q + 112)) (hq8 : 8 ≤ q) (hp1 : q + 112 + 264 ≤ a.stackDepth)
    (h3 : CS a (q - 8) (q + 112) false s0 kC g (callerHeader (q + 112) a.ctx (BitVec.ofNat 64 st.vm.frames.size)
      (st.vm.getReg 10).toBitVec a.frameBase) s3)
    (gregs : ∀ i : Fin 10, g.get (hostReg i) = s0.cpu.gpr.get (hostReg i)) (grax : g.rax = BitVec.ofNat 64 st.vm.frames.size)
    (grdx : g.rdx = BitVec.ofNat 64 tgt) (gcu : g.r15 = s0.cpu.gpr.get x64Cu + BitVec.ofNat 64 refund)
    (grbp : g.rbp = s0.cpu.gpr.get x64FrameTop) (grsp : g.rsp = a.stackBase.add (q + 112))
    (hcode : ItemsAt img off kC (callTailItems (x64CallFrameStep ver cfg) table coldMid))
    (hentry : PcEntry img (off table) tgt e)
    (hleader : e.msb = true → K < img.size ∧
      e.signExtend 64 + a.codeBase.add (off table) = a.codeBase.add K)
    (htt : off table < img.size) (hct : off coldMid < img.size)
    (hret : kd ≠ .mid → ret (st.vm.pc + 1) (a.codeBase.add (kC + itemsLen (callTailItems (x64CallFrameStep ver cfg) table coldMid) +
      (popTail kd).flatten.length)))
    (hmid : kd = .mid → load64 s0.proc.mm.mem (a.stackBase.add (q + 128)) = BitVec.ofNat 64 (st.vm.pc + 1))
    (hth : thunk kd (a.codeBase.add (kC + itemsLen (callTailItems (x64CallFrameStep ver cfg) table coldMid)))) :
    ExecReach prof s3 (fun s =>
      IndirectLanding prof a img ver cfg vmE bias ret thunk (off table) tgt (off coldMid) e
        { vm := calledVm ir st tgt } s ∧
      ∃ p, s0.cpu.gpr.get rsp = a.stackBase.add p ∧ p + 264 ≤ a.stackDepth ∧ Wrote (Zone a 0 p false) s0 s) := by
  have hroom' := hroom
  unfold StackRoom at hroom'
  have hm : 112 * (st.vm.frames.size + 1) ≤ 112 * cfg.maxCallDepth :=
    Nat.mul_le_mul_left _ (by omega)
  have z : RunIn prof a img (q + 112) s0 := ⟨hwf, h.env himg, by omega⟩
  have hst0 := hwf.stack_lt
  have hsize : st.vm.frames.size < 2 ^ 64 := by omega
  have hkend : kC + itemsLen (callTailItems (x64CallFrameStep ver cfg) table coldMid) =
      kC + itemsLen (indirectFrameItems (x64CallFrameStep ver cfg)) + itemsLen (lookupItems table) +
      itemsLen (dispatchItems coldMid) := by unfold callTailItems; klen
  have hdisp : kC + 7 + rsbAfterDispNat (x64CallFrameStep ver cfg) =
      kC + itemsLen (callTailItems (x64CallFrameStep ver cfg) table coldMid) := by
    have h0 := rsbAfterDisp_eq (x64CallFrameStep ver cfg) table coldMid
    rw [hkend]; omega
  obtain ⟨c3, c4⟩ := itemsAt_append.mp hcode
  obtain ⟨c4, c5⟩ := itemsAt_append.mp c4
  refine ExecReach.trans (indirectFrame_run z (by omega) h3 c3 grax grsp) fun s4 h4 => ?_
  rw [hdisp] at h4
  unfold indirectFrame at h4
  refine ExecReach.trans (lookup_run (o := q - 8) z h.codeR h4 (Or.inl rfl) c4 htt (by omega) grdx hentry
    (congrArg a.stackBase.add (by omega)) (Nat.le_refl _) (by omega) (by kclear)) fun s5 h5 => ?_
  -- the header and the record of the callee, from the words the frame left
  have hr := h.rel.1.1.2.2
  have hi : X64HostInv prof.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames
    (st.vm.getReg 10) s0 := h.rel.2
  have hr9 := (get_r14 g).symm.trans ((gregs ⟨9, by decide⟩).trans (hr ⟨9, by decide⟩))
  have hr8 := (get_r13 g).symm.trans ((gregs ⟨8, by decide⟩).trans (hr ⟨8, by decide⟩))
  have hr7 := (get_r12 g).symm.trans ((gregs ⟨7, by decide⟩).trans (hr ⟨7, by decide⟩))
  have hr6 := (get_r11 g).symm.trans ((gregs ⟨6, by decide⟩).trans (hr ⟨6, by decide⟩))
  have hstep := callStep_sext ver cfg hfs
  have land : ∀ (kT : Nat) (g' : Gprs) (F : List Fact) (s6 : State),
      CS a (q - 8) (q + 112) false s0 kT g' F s6 →
      (∀ i : Fin 10, g'.get (hostReg i) = s0.cpu.gpr.get (hostReg i)) →
      g'.get x64Cu = s0.cpu.gpr.get x64Cu + BitVec.ofNat 64 refund →
      g'.get x64FrameTop = s0.cpu.gpr.get x64FrameTop + (callFrameBump ver cfg).toBitVec →
      g'.get rsp = a.stackBase.add q →
      (∀ f ∈ indirectFrame a g q (kC + itemsLen (callTailItems (x64CallFrameStep ver cfg) table coldMid))
        a.ctx (BitVec.ofNat 64 st.vm.frames.size)
          (st.vm.getReg 10).toBitVec a.frameBase (callFrameBump ver cfg).toBitVec, f ∈ F) →
      Between prof a img ver cfg vmE bias ret thunk kT { vm := calledVm ir st tgt } 0 s6 := by
    intro kT g' F s6 hc g1 g2 g3 g4 hF
    have w : ∀ d v, Fact.w64 (.stk (q + d)) v ∈ F →
        load64 s6.proc.mm.mem ((a.stackBase.add q).add d) = v := fun d v hm => by
      rw [addr_add_add]; exact (hc.held _ hm).2
    unfold indirectFrame at hF
    have hq104 : load64 s6.proc.mm.mem ((a.stackBase.add q).add 104) = _ :=
      w 104 _ (hF _ (by kmem))
    have hhead : X64Header s6.proc.mm.mem (a.stackBase.add q) a.ctx (st.vm.getReg 10 + callFrameBump ir.version ir.cfg)
        (st.vm.frames.size + 1) a.frameBase := by
      rw [hcfg, hver]
      exact ⟨w 8 _ (hF _ (by kmem)), (w 32 _ (hF _ (by kmem))).trans UInt64.toBitVec_add.symm,
        (w 40 _ (hF _ (by kmem))).trans (ofNat_succ64 _), w 48 _ (hF _ (by kmem))⟩
    have g3' : g'.get x64FrameTop = s0.cpu.gpr.get x64FrameTop + (callFrameBump ir.version ir.cfg).toBitVec := by
      rw [hcfg, hver]; exact g3
    have t0 : thunk kd (load64 s6.proc.mm.mem ((a.stackBase.add q).add 104)) := by rw [hq104]; exact hth
    have w64 := (w 64 _ (hF _ (by kmem))).trans (grbp.trans hi.top)
    have w72 := (w 72 _ (hF _ (by kmem))).trans hr9
    have w80 := (w 80 _ (hF _ (by kmem))).trans hr8
    have w88 := (w 88 _ (hF _ (by kmem))).trans hr7
    have w96 := (w 96 _ (hF _ (by kmem))).trans hr6
    rcases hkd with rfl | rfl
    · refine h.called (kd := .indirect) (q := q) (refund := refund) hwf hroom hpl himg hsp
        (by show q + 112 + 264 ≤ _; omega) (by omega) hc g1 g2 g3' g4 hhead
        (.of_all t0 w64 w72 w80 w88 w96 (fun hk => ?_) (fun hx => by cases hx))
      show ret (st.vm.pc + 1) (load64 s6.proc.mm.mem ((a.stackBase.add q).add 104))
      rw [hq104]
      simpa only [popTail, List.flatten_nil, List.length_nil, Nat.add_zero] using hret hk
    · refine h.called (kd := .mid) (q := q) (refund := refund) hwf hroom hpl himg hsp
        (by show q + 112 + 264 ≤ _; omega) (by omega) hc g1 g2 g3' g4 hhead
        (.of_all t0 w64 w72 w80 w88 w96 (fun hk => absurd rfl hk) (fun _ => ?_))
      rw [addr_add_add, zone_load hwf hc.wrote (by omega) (by omega)]
      exact hmid rfl
  have wz : ∀ {s6 : State}, Wrote (Zone a (q - 8) (q + 112) false) s0 s6 →
      ∃ p, s0.cpu.gpr.get rsp = a.stackBase.add p ∧ p + 264 ≤ a.stackDepth ∧ Wrote (Zone a 0 p false) s0 s6 :=
    fun hw => ⟨q + 112, hsp, hp1, hw.mono fun x hx => hx.imp (fun hx => ⟨by omega, hx.2⟩) id⟩
  have hgr : ∀ (x y t b u v : BitVec 64) (i : Fin 10),
      ({ g with rax := x, rcx := y, rdx := t, rbp := b, rsp := u, r15 := v } : Gprs).get
        (hostReg i) = s0.cpu.gpr.get (hostReg i) := by
    intro x y t b u v i
    rw [← gregs i]
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  by_cases hneg : e.msb = true
  · obtain ⟨hK, hKe⟩ := hleader hneg
    refine ExecReach.mono (dispatchHot_run z h5 c5 hK rfl rfl hneg hKe) fun s6 h6 => ?_
    rw [hstep] at h6
    refine ⟨⟨fun _ K' hK' he' => ?_, fun hx => ?_⟩, wz h6.wrote⟩
    · have hKK : K' = K := by
        have e1 := congrArg BitVec.toNat (he'.symm.trans hKe)
        have hc := hwf.codeCanon
        have hcl : a.codeBase.toNat + a.codeLen < 2 ^ 47 := hc
        rw [addr_add_toNat _ _ (by omega), addr_add_toNat _ _ (by omega)] at e1
        omega
      subst hKK
      exact land _ _ _ s6 h6 (hgr _ _ _ _ _ _) gcu (congrArg (· + _) grbp) rfl
        (fun f hf => by unfold indirectFrame at hf; exact hf)
    · rw [hneg] at hx; exact absurd hx (by decide)
  · refine ExecReach.mono (dispatchCold_run (q := q) z h5 c5 hct rfl hneg rfl (by omega)
      (by omega) (by kclear) (by kclear)) fun s6 h6 => ?_
    rw [hstep] at h6
    have hrsp : s6.cpu.gpr.get rsp = a.stackBase.add q := by rw [h6.gpr]; rfl
    have w : ∀ (d : Nat) (v : BitVec 64), _ → load64 s6.proc.mm.mem (Addr.add (s6.cpu.gpr.get rsp) d) = v :=
      fun d v (hm : Fact.w64 (.stk (q + d)) v ∈ _) => by
        rw [hrsp, addr_add_add]; exact (h6.held _ hm).2
    refine ⟨⟨fun hx => absurd hx hneg, fun _ => ⟨?_, w 16 _ (by kmem), (w 24 _ (by kmem)).trans grdx⟩⟩,
      wz h6.wrote⟩
    refine land _ _ _ s6 h6 (hgr _ _ _ _ _ _) gcu (congrArg (· + _) grbp) rfl (fun f hf => ?_)
    unfold indirectFrame at hf
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)

/-- **`callReg`, call depth and target in range.** The checks, the callee frame, the pc-table
    lookup and the dispatch run to the callee's first slot (a leader), or to the shared cold
    entry (any other slot), one guest frame deeper. `hentry` is the layout's fact about the pc
    table. -/
theorem callReg_called {ir : PackedIrProg} {kS refund tgt K : Nat} {s0 : State}
    {reg : Sbpf.Reg} {depth inv table coldMid : UInt32} {e : BitVec 32}
    (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (hpl : Placed a (.ofMem vmE.mem)) (himg : img.size ≤ a.codeLen)
    (hcfg : ir.cfg = cfg) (hver : ir.version = ver)
    (hmax : cfg.maxCallDepth < 2 ^ 31) (hfs : (if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize else cfg.stackFrameSize) < 2 ^ 31)
    (hrefund : refund < 2 ^ 31) (hslots : ir.numSlots < 2 ^ 31) (hreg : reg.toNat < 11)
    (h : Between prof a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hdepth : ¬ st.vm.frames.size + 1 ≥ cfg.maxCallDepth)
    (hlo : ¬ st.vm.getReg reg < cfg.textVaddr)
    (htgt : tgt = (st.vm.getReg reg - cfg.textVaddr).toNat / 8) (hhi : tgt < ir.numSlots)
    (hcode : ItemsAt img off kS (callRegHead (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int))
      (x64CallFrameStep ver cfg) reg cfg.textVaddr ir.numSlots.toUInt64 refund depth inv table
      coldMid))
    (hentry : PcEntry img (off table) tgt e)
    (hleader : e.msb = true → K < img.size ∧
      e.signExtend 64 + a.codeBase.add (off table) = a.codeBase.add K)
    (hdt : off depth < img.size) (hit : off inv < img.size) (htt : off table < img.size)
    (hct : off coldMid < img.size)
    (hret : ret (st.vm.pc + 1) (a.codeBase.add (kS + itemsLen (callRegHead
      (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ver cfg) reg
      cfg.textVaddr ir.numSlots.toUInt64 refund depth inv table coldMid) +
      (popTail .indirect).flatten.length)))
    (hth : thunk .indirect (a.codeBase.add (kS + itemsLen (callRegHead
      (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ver cfg) reg
      cfg.textVaddr ir.numSlots.toUInt64 refund depth inv table coldMid)))) :
    ExecReach prof s0 (fun s =>
      IndirectLanding prof a img ver cfg vmE bias ret thunk (off table) tgt (off coldMid) e
        { vm := calledVm ir st tgt } s ∧
      ∃ p, s0.cpu.gpr.get rsp = a.stackBase.add p ∧ p + 264 ≤ a.stackDepth ∧ Wrote (Zone a 0 p false) s0 s) := by
  obtain ⟨p, hsp, hp1, hp2, hH⟩ := h.sp hwf hroom
  have hroom' := hroom
  unfold StackRoom at hroom'
  have hm : 112 * (st.vm.frames.size + 1) ≤ 112 * cfg.maxCallDepth :=
    Nat.mul_le_mul_left _ (by omega)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 112 := ⟨p - 112, by omega⟩
  have hq8 : 8 ≤ q := by omega
  have z : RunIn prof a img (q + 112) s0 := ⟨hwf, h.env himg, by omega⟩
  have hsize : st.vm.frames.size < 2 ^ 64 := by omega
  have hdn : (BitVec.ofNat 64 st.vm.frames.size).toNat = st.vm.frames.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsize]
  have hgreg := h.guestReg hreg
  have hkend : kS + itemsLen (callRegHead
      (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ver cfg) reg
      cfg.textVaddr ir.numSlots.toUInt64 refund depth inv table coldMid) =
      kS + itemsLen (callRegChecks (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) reg
        cfg.textVaddr ir.numSlots.toUInt64 depth inv) +
      itemsLen (optIns (refund == 0) (alu64ri32 .add x64Cu (Int32.ofInt refund))) +
      itemsLen (callTailItems (x64CallFrameStep ver cfg) table coldMid) := by unfold callRegHead callTailItems; klen
  obtain ⟨c1, c2⟩ := itemsAt_append.mp hcode
  obtain ⟨c2, c3⟩ := itemsAt_append.mp c2
  have hsp' : s0.cpu.gpr.rsp = a.stackBase.add (q + 112) := hsp
  have h0 := CS.start (lo := q - 8) (c := false) z h.rip hH
  refine ExecReach.trans (callRegDepth_run z h0 c1 hsp' (by unfold callerHeader; kmem) hdt)
    fun s1 h1 => ?_
  rw [ite_eq_right (by rw [maxDepth_sext _ hmax, hdn]; omega)] at h1
  refine ExecReach.trans (callRegBounds_run (v := st.vm.getReg reg) z h1 c1 hsp'
    (by unfold callerHeader; kmem) (by
      by_cases hr : reg.toNat < 10
      · rw [ite_eq_left hr] at hgreg ⊢
        rw [← hgreg, hostRegOf_lt hr]
        have := hostReg_ne_rax ⟨reg.toNat, hr⟩
        exact gprs_get_set_ne s0.cpu.gpr (Ne.symm this) _
      · rw [ite_eq_right hr] at hgreg ⊢; exact hgreg) hit) fun s2 h2 => ?_
  have hns : ir.numSlots.toUInt64.toNat = ir.numSlots := by
    show ir.numSlots % 2 ^ 64 = _
    omega
  rw [ite_eq_right (fun hh => hh.elim hlo (by rw [hns, ← htgt]; omega)), ← htgt] at h2
  kruns h2.optAdd z _ x64Cu _ (optRefund_zero refund) c2 => s3 h3
  rw [sext_ofInt_nat refund hrefund] at h3
  rw [hkend] at hret hth
  exact callTail_called (kd := .indirect) (q := q) (kC := _) (K := K) (.inl rfl) hwf hroom hpl himg hcfg hver hfs hslots h hdepth hhi hsp hq8 hp1 h3
    (fun i => by
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl)
    rfl rfl rfl rfl hsp c3 hentry hleader htt hct (fun _ => hret) (fun hx => by cases hx) hth

/-- A run that only moved scratch registers keeps the exit site. -/
theorem exitSite_of_run {vm : VmState} {refund p lo hi kE : Nat} {c : Bool} {s0 : State} {g : Gprs}
    {F : List Fact} (hwf : AbiWf a) (h0 : ExitSite prof a img vm refund p s0) (hhi : hi ≤ p)
    (hc : CS a lo hi c s0 kE g F s)
    (hregs : ∀ i : Fin 10, g.get (hostReg i) = s0.cpu.gpr.get (hostReg i))
    (hcu : g.r15 = s0.cpu.gpr.r15) (hsp : g.rsp = s0.cpu.gpr.rsp) :
    ExitSite prof a img vm refund p s := by
  have hfit := h0.spFits
  have z : RunIn prof a img hi s0 := ⟨hwf, h0.env, by omega⟩
  have hw := hc.wrote
  have hg := hc.gpr
  have w : ∀ o, p ≤ o → o + 8 ≤ a.stackDepth + 8 → _ := fun o h1 h2 =>
    zone_stack (o := o) hwf hw (by omega) h2
  have hD := hwf.stackRoom
  have hs := h0.saved
  exact {
    env := hc.env z
    regs := fun i => by rw [hg, hregs i]; exact h0.regs i
    cu := by rw [hg]; exact hcu.trans h0.cu
    sp := by rw [hg]; exact hsp.trans h0.sp
    spFits := hfit
    slotCtx := (w _ (by omega) (by omega)).trans h0.slotCtx
    slotR10 := (w _ (by omega) (by omega)).trans h0.slotR10
    slotEntry := (w _ (by omega) (by omega)).trans h0.slotEntry
    saved := ⟨(w _ (by omega) (by omega)).trans hs.r15, (w _ (by omega) (by omega)).trans hs.r14,
      (w _ (by omega) (by omega)).trans hs.r13, (w _ (by omega) (by omega)).trans hs.r12,
      (w _ (by omega) (by omega)).trans hs.rbp, (w _ (by omega) (by omega)).trans hs.rbx,
      (w _ (by omega) (by omega)).trans hs.ret⟩ }

/-- **`callReg` that halts**: with the call depth used up it reaches the fault stub `depth`, with
    a target below the text or past the last slot the stub `inv`, and from there the caller, by
    `faultStub_haltRel`. The conclusion is the exit site that theorem starts from. -/
theorem callReg_fault {kS refund : Nat} {s0 : State} {reg : Sbpf.Reg} {nslots : UInt64}
    {depth inv : UInt32} {rest : List Item}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hmax : cfg.maxCallDepth < 2 ^ 31) (hreg : reg.toNat < 11)
    (h : Between prof a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hcode : ItemsAt img off kS (callRegChecks (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int))
      reg cfg.textVaddr nslots depth inv ++ rest))
    (hdt : off depth < img.size) (hit : off inv < img.size)
    (hbad : st.vm.frames.size + 1 ≥ cfg.maxCallDepth ∨
      st.vm.getReg reg < cfg.textVaddr ∨
      nslots.toNat ≤ (st.vm.getReg reg - cfg.textVaddr).toNat / 8) :
    ExecReach prof s0 (fun s => ∃ p, 264 ≤ p ∧ p + 264 ≤ a.stackDepth ∧
      ExitSite prof a img { st.vm with cu := st.vm.cu - 1 } refund p s ∧
      s.cpu.rip = a.codeBase.add
        (off (if st.vm.frames.size + 1 ≥ cfg.maxCallDepth then depth else inv)) ∧
      Wrote (Zone a 0 0 false) s0 s) := by
  obtain ⟨p, hp1, hp2, x⟩ := h.exitSite hwf hroom himg
  have hi : X64HostInv prof.feat (a.site vmE bias ret thunk) st.vm.mem st.vm.frames
    (st.vm.getReg 10) s0 := h.rel.2
  have z : RunIn prof a img 0 s0 := ⟨hwf, h.env himg, by omega⟩
  have hd := h.depth
  have hdn : (BitVec.ofNat 64 st.vm.frames.size).toNat = st.vm.frames.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hF : Held a s0.proc.mm.mem [.w64 (.stk (p + 40)) (BitVec.ofNat 64 st.vm.frames.size),
      .w64 (.stk (p + 32)) (st.vm.getReg 10).toBitVec] := by
    have h40 := hi.header.depth
    have h32 := hi.header.r10
    rw [x.sp] at h40 h32
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨show p + 40 + 8 ≤ _ by omega, (congrArg (load64 _) (addr_add_add _ _ _).symm).trans h40⟩
    · exact ⟨show p + 32 + 8 ≤ _ by omega, (congrArg (load64 _) (addr_add_add _ _ _).symm).trans h32⟩
  obtain ⟨c1, -⟩ := itemsAt_append.mp hcode
  have h0 := CS.start (lo := 0) (c := false) z h.rip hF
  have hgreg := h.guestReg hreg
  have keep : ∀ (x y t : BitVec 64) (i : Fin 10),
      ({ s0.cpu.gpr with rax := x, rcx := y, rdx := t } : Gprs).get (hostReg i) =
        s0.cpu.gpr.get (hostReg i) := by
    intro x y t i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  refine ExecReach.trans (callRegDepth_run z h0 c1 x.sp (by kmem) hdt) fun s1 h1 => ?_
  rw [maxDepth_sext _ hmax, hdn] at h1
  by_cases hdep : st.vm.frames.size + 1 ≥ cfg.maxCallDepth
  · rw [ite_eq_left hdep]
    rw [ite_eq_left (by omega)] at h1
    exact ExecReach.refl ⟨p, hp1, hp2, exitSite_of_run hwf x (Nat.zero_le _) h1 (keep _ _ _) rfl rfl, h1.rip,
      h1.wrote⟩
  · rw [ite_eq_right hdep]
    rw [ite_eq_right (by omega)] at h1
    refine ExecReach.mono (callRegBounds_run (v := st.vm.getReg reg) z h1 c1 x.sp (by kmem) (by
      by_cases hr : reg.toNat < 10
      · rw [ite_eq_left hr] at hgreg ⊢
        rw [← hgreg, hostRegOf_lt hr]
        have := hostReg_ne_rax ⟨reg.toNat, hr⟩
        exact gprs_get_set_ne s0.cpu.gpr (Ne.symm this) _
      · rw [ite_eq_right hr] at hgreg ⊢; exact hgreg) hit) fun s2 h2 => ?_
    rw [ite_eq_left (hbad.resolve_left hdep)] at h2
    obtain ⟨y, t, h2⟩ := h2
    exact ⟨p, hp1, hp2, exitSite_of_run hwf x (Nat.zero_le _) h2 (keep _ _ _) rfl rfl, h2.rip, h2.wrote⟩

end

#trjitt_verify_axioms guest_callReg
#trjitt_verify_axioms guest_callReg_depth
#trjitt_verify_axioms guest_callReg_target
#trjitt_verify_axioms callTail_called
#trjitt_verify_axioms callReg_called
#trjitt_verify_axioms callReg_fault

end Trjitt.Backend.X64OpSimCall
