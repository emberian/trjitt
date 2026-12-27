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
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)

/-! ## Halting: from a slot to the C caller, at any call depth -/

theorem ofInt_sub64 (a b : Int) : BitVec.ofInt 64 (a - b) = BitVec.ofInt 64 a - BitVec.ofInt 64 b := by
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]; rfl

/-- What a slot gives back takes its part of the debit away. -/
theorem meter_back (cu : Int64) (refund β : Int) :
    cu.toBitVec - BitVec.ofInt 64 (refund + β) + BitVec.ofInt 64 refund = BitVec.ofInt 64 (cu.toInt - β) := by
  have h : BitVec.ofInt 64 cu.toInt = cu.toBitVec := BitVec.ofInt_toInt
  rw [BitVec.ofInt_add, ofInt_sub64, h]
  generalize BitVec.ofInt 64 refund = x; generalize BitVec.ofInt 64 β = y; generalize cu.toBitVec = z
  bv_omega

/-- Whatever the meter holds, some debit accounts for it. -/
theorem meter_any (x : BitVec 64) (cu : Int64) : x = cu.toBitVec - BitVec.ofInt 64 (cu.toInt - x.toInt) := by
  have h : BitVec.ofInt 64 cu.toInt = cu.toBitVec := BitVec.ofInt_toInt
  rw [ofInt_sub64, h, BitVec.ofInt_toInt]
  generalize cu.toBitVec = z
  bv_omega

section

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig}
  {vmE : VmState} {bias : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop}
  {k : Nat} {n : Int} {st : PackedIrState} {s : State}

/-- Only the guest registers and meter must agree to transfer `ExitSite`.
    In particular the two program counters may differ. -/
theorem exitSite_congr {vm vm' : VmState} {refund : Int} {p : Nat} (h : ExitSite prof a img vm refund p s)
    (hr : vm'.regs = vm.regs) (hcu : vm'.cu = vm.cu) : ExitSite prof a img vm' refund p s := by
  have hg : ∀ r, vm'.getReg r = vm.getReg r := fun r => by unfold VmState.getReg; rw [hr]
  exact { h with
    regs := fun i => by rw [hg]; exact h.regs i
    cu := by rw [hcu]; exact h.cu
    slotR10 := by rw [hg]; exact h.slotR10 }

/-- Between two slots at any call depth, the frame the epilogue unwinds from is in place, for the
    guest state after this slot's unit charge. -/
theorem Between.exitSite {refund : Int} (hroom : StackRoom a cfg)
    (himg : img.size ≤ a.codeLen)
    (h : Between prof a img ver cfg vmE bias ret thunk k st (refund + 1) s) :
    ∃ p, 264 ≤ p ∧ p + 264 ≤ a.stackDepth ∧
      ExitSite prof a img { st.vm with cu := st.vm.cu - 1 } refund p s := by
  obtain ⟨p, hsp, hp1, hp2, hH⟩ := h.sp hroom
  have hd := h.depth
  unfold StackRoom at hroom
  have hm : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ hd
  unfold callerHeader at hH
  exact ⟨p, by omega, hp1, {
    env := h.env himg
    regs := h.rel.1.1.2.2
    cu := h.rel.1.2.trans (cu_debit_step st.vm.cu refund)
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

/-- **At the epilogue.** A run from an exit site that kept `rsp` and guest `r0..r9`, put `vm.cu`
    in `r15`, and put the exit code in `eax` and the halt pc in `rcx`. -/
theorem epilogueEntry_of_run_cu {vm : VmState} {ec : ExitCode} {refund : Int} {p lo hi kE : Nat}
    {c : Bool} {s0 : State} {g : Gprs} {F : List Fact} (hwf : AbiWf a)
    (h0 : ExitSite prof a img vm refund p s0) (hhi : hi ≤ p)
    (hc : CS a lo hi c s0 kE g F s)
    (hregs : ∀ i : Fin 10, g.get (hostReg i) = s0.cpu.gpr.get (hostReg i))
    (hcu : g.r15 = vm.cu.toBitVec)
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
  exact {
    env := hc.env z
    regs := fun i => by rw [hg, hregs i]; exact h0.regs i
    cu := by rw [hg]; exact hcu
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

/-- **At the epilogue.** A run from an exit site that kept `rsp` and guest `r0..r9`, returned the
    refund, and put the exit code in `eax` and the halt pc in `rcx`. -/
theorem epilogueEntry_of_run {vm : VmState} {ec : ExitCode} {refund : Int} {p lo hi kE : Nat}
    {c : Bool} {s0 : State} {g : Gprs} {F : List Fact} (hwf : AbiWf a)
    (h0 : ExitSite prof a img vm refund p s0) (hhi : hi ≤ p)
    (hc : CS a lo hi c s0 kE g F s)
    (hregs : ∀ i : Fin 10, g.get (hostReg i) = s0.cpu.gpr.get (hostReg i))
    (hcu : g.r15 = s0.cpu.gpr.r15 + BitVec.ofInt 64 refund)
    (hsp : g.rsp = s0.cpu.gpr.rsp)
    (hrax : ExitWord ec (g.rax.setWidth 32)) (hrcx : g.rcx = BitVec.ofNat 64 vm.pc) :
    EpilogueEntry prof a img ec vm p s :=
  epilogueEntry_of_run_cu hwf h0 hhi hc hregs
    (by rw [hcu, show s0.cpu.gpr.r15 = _ from h0.cu, BitVec.sub_add_cancel]) hsp hrax hrcx

/-! ### `epilogueTested` and `oocPureShared` (`emitEpilogueTest` + `emitOocExit`) -/

/-- `emitEpilogueTest`: `test r15, r15; jge epilogueCommon`. -/
def epilogueTestItems (epi : UInt32) : List Item :=
  [.ins (test64rr x64Cu x64Cu), .rel [0x0F#8, 0x8D#8] epi]

/-- `emitOocExit`: clear fault fields, zero `rcx` and `r15`, set `eax := outOfCompute`, falling
    straight into `epilogueCommon`. -/
def oocExitItems : List Item :=
  [.ins (mov64rm rdx rsp frameOffCtx),
   .ins (alu32rr .xor rcx rcx),
   .ins (mov32mr rdx ctxOffFaultKind rcx),
   .ins (mov32mr rdx ctxOffFaultLen rcx),
   .ins (mov64mr rdx ctxOffFaultVaddr rcx),
   .ins (alu32rr .xor x64Cu x64Cu),
   .ins (mov32ri rax ExitCode.outOfCompute.toUInt32)]

/-- The tested epilogue in the image: `epilogueTestItems` falling into `oocExitItems` falling
    into `emitX64EpilogueCommon`. -/
structure TestedEpiAt (img : ByteArray) (off : UInt32 → Nat) (tested ooc epi : UInt32)
    (bE : CodeBuf) : Prop where
  testItems : ItemsAt img off (off tested) (epilogueTestItems epi)
  oocOff    : off ooc = off tested + itemsLen (epilogueTestItems epi)
  oocItems  : ItemsAt img off (off ooc) oocExitItems
  epiOff    : off epi = off ooc + itemsLen oocExitItems
  epiAt     : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)
  epiIn     : off epi < img.size
  testedIn  : off tested < img.size
  oocIn     : off ooc < img.size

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

/-- The shared exhaustion path returns with zero units and PC zero.
    It also clears the fault address, length and kind before returning. -/
theorem oocExit_cleared {vm : VmState} {d : Int} {p lo hi : Nat} {c : Bool} {s0 : State}
    {g : Gprs} {F : List Fact} {off : UInt32 → Nat} {tested ooc epi : UInt32} {bE : CodeBuf}
    (hwf : AbiWf a) (h0 : ExitSite prof a img vm d p s0) (hhi : hi ≤ p)
    (hc : CS a lo hi c s0 (off ooc) g F s)
    (hregs : ∀ i : Fin 10, g.get (hostReg i) = s0.cpu.gpr.get (hostReg i))
    (hsp : g.rsp = s0.cpu.gpr.rsp)
    (hT : TestedEpiAt img off tested ooc epi bE) :
    ExecReach prof s (fun t => HaltRel a .outOfCompute { vm with cu := 0, pc := 0 } t ∧
      rd64 t.proc.mm.mem (a.ctx.add 0xF8) = 0 ∧ rd32 t.proc.mm.mem (a.ctx.add 0x100) = 0 ∧
      rd32 t.proc.mm.mem (a.ctx.add 0x104) = 0) := by
  have hfit := h0.spFits
  have z : RunIn prof a img hi s0 := ⟨hwf, h0.env, by omega⟩
  have hctx : load64 s.proc.mm.mem (a.stackBase.add (p + 8)) = a.ctx :=
    (zone_stack (o := p + 8) hwf hc.wrote (by omega) (by omega)).trans h0.slotCtx
  have hF : Held a s.proc.mm.mem [.w64 (.stk (p + 8)) a.ctx] := by
    intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨show p + 8 + 8 ≤ _ by omega, hctx⟩
  have z' : RunIn prof a img p s := ⟨hwf, hc.env z, by omega⟩
  have hspS : s.cpu.gpr.rsp = a.stackBase.add p := by rw [hc.gpr]; exact hsp.trans h0.sp
  have hs := CS.start (lo := p) (c := true) z' hc.rip hF
  have hooc := hT.oocItems
  simp only [oocExitItems, ItemsAt] at hooc
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, -⟩ := hooc
  krun hs.load z' rdx rsp frameOffCtx (.stk (p + 8)) a.ctx (by kmem)
    (ea_stk (d := 8) hspS (by decide +kernel) (by omega)) c1 => s1 h1
  krun h1.xorSelf z' rcx c2 => s2 h2
  krun h2.storeW z' rdx ctxOffFaultKind rcx (.ctx 0x104) (show 0x104 + 4 ≤ 2328 by decide)
    ⟨rfl, Or.inr (by decide)⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) c3 => s3 h3
  krun h3.storeW z' rdx ctxOffFaultLen rcx (.ctx 0x100) (show 0x100 + 4 ≤ 2328 by decide)
    ⟨rfl, Or.inr (by decide)⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) c4 => s4 h4
  krun h4.store z' rdx ctxOffFaultVaddr rcx (.ctx 0xF8) (show 0xF8 + 8 ≤ 2328 by decide)
    ⟨rfl, Or.inr (by decide)⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) c5 => s5 h5
  krun h5.xorSelf z' x64Cu c6 => s6 h6
  krun h6.mov32ri z' rax ExitCode.outOfCompute.toUInt32 c7 => s7 h7
  have hripE : s7.cpu.rip = a.codeBase.add (off epi) := by
    rw [h7.rip, hT.epiOff]; unfold oocExitItems; congr 1 <;> klen
  have h0s : ExitSite prof a img { vm with cu := 0, pc := 0 } ((0 : Int64).toInt - (s.cpu.gpr.get r15).toInt) p s :=
    let w := fun o (h1 : p ≤ o) (h2 : o + 8 ≤ a.stackDepth + 8) =>
      zone_stack (o := o) hwf hc.wrote (by omega) h2
    let hs0 := h0.saved
    have hD := hwf.stackRoom
    { env := hc.env z
      regs := fun i => by rw [hc.gpr, hregs i]; exact h0.regs i
      cu := meter_any _ _
      sp := hspS
      spFits := hfit
      slotCtx := hctx
      slotR10 := (w _ (by omega) (by omega)).trans h0.slotR10
      slotEntry := (w _ (by omega) (by omega)).trans h0.slotEntry
      saved := ⟨(w _ (by omega) (by omega)).trans hs0.r15, (w _ (by omega) (by omega)).trans hs0.r14,
        (w _ (by omega) (by omega)).trans hs0.r13, (w _ (by omega) (by omega)).trans hs0.r12,
        (w _ (by omega) (by omega)).trans hs0.rbp, (w _ (by omega) (by omega)).trans hs0.rbx,
        (w _ (by omega) (by omega)).trans hs0.ret⟩ }
  have clearedAddr : rd64 s7.proc.mm.mem (a.ctx.add 0xF8) = 0 :=
    (h7.held (.w64 (.ctx 0xF8) 0) (by kmem)).2
  have clearedLen : rd32 s7.proc.mm.mem (a.ctx.add 0x100) = 0 :=
    (h7.held (.w32 (.ctx 0x100) 0) (by kmem)).2
  have clearedKind : rd32 s7.proc.mm.mem (a.ctx.add 0x104) = 0 :=
    (h7.held (.w32 (.ctx 0x104) 0) (by kmem)).2
  have keep : ∀ t : State, CtxOnly a s7.proc.mm.mem t.proc.mm.mem →
      ∀ o : Nat, 0xF8 ≤ o → o < 0x108 →
        t.proc.mm.mem.readByte (a.ctx.add o) = s7.proc.mm.mem.readByte (a.ctx.add o) := by
    intro t hf o hlow hhigh
    have := hwf.ctx_lt
    have hb := addr_add_toNat a.ctx o (by omega)
    exact hf _ (by omega) (by omega)
  refine ExecReach.of_steps ((epilogue_run prof a img bE (off epi) .outOfCompute
    { vm with cu := 0, pc := 0 } p s7 hwf hT.epiAt hripE ?_).mono fun t ht =>
      ⟨ht.1, (X64HostOracle.rd64_congr (a := a.ctx.add 0xF8) (fun i hi => by
        rw [addr_add_add]
        exact keep t ht.2 _ (by omega) (by omega))).trans clearedAddr,
        (X64HostOracle.rd32_congr (a := a.ctx.add 0x100) (fun i hi => by
          rw [addr_add_add]
          exact keep t ht.2 _ (by omega) (by omega))).trans clearedLen,
        (X64HostOracle.rd32_congr (a := a.ctx.add 0x104) (fun i hi => by
          rw [addr_add_add]
          exact keep t ht.2 _ (by omega) (by omega))).trans clearedKind⟩)
  refine epilogueEntry_of_run_cu hwf h0s (Nat.le_refl _) h7 (fun i => ?_) rfl rfl
    ⟨fun _ => rfl, fun he => by cases he⟩ rfl
  · match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl

/-- The `HaltRel` projection of `oocExit_cleared` omits the fault fields. -/
theorem oocExit_haltRel {vm : VmState} {d : Int} {p lo hi : Nat} {c : Bool} {s0 : State}
    {g : Gprs} {F : List Fact} {off : UInt32 → Nat} {tested ooc epi : UInt32} {bE : CodeBuf}
    (hwf : AbiWf a) (h0 : ExitSite prof a img vm d p s0) (hhi : hi ≤ p)
    (hc : CS a lo hi c s0 (off ooc) g F s)
    (hregs : ∀ i : Fin 10, g.get (hostReg i) = s0.cpu.gpr.get (hostReg i))
    (hsp : g.rsp = s0.cpu.gpr.rsp)
    (hT : TestedEpiAt img off tested ooc epi bE) :
    ExecReach prof s (HaltRel a .outOfCompute { vm with cu := 0, pc := 0 }) :=
  (oocExit_cleared hwf h0 hhi hc hregs hsp hT).mono fun _ ht => ht.1

/-- **From `epilogueTested`, negative meter (`r15 < 0`)**: falls through to `oocPureShared` and
    returns `HaltRel a .outOfCompute {vm with cu := 0, pc := 0}`, ignoring `rax` and `rcx`. -/
theorem epilogueTested_ooc {vm : VmState} {d : Int} {p lo hi : Nat} {c : Bool} {s0 : State}
    {g : Gprs} {F : List Fact} {off : UInt32 → Nat} {tested ooc epi : UInt32} {bE : CodeBuf}
    (hwf : AbiWf a) (h0 : ExitSite prof a img vm d p s0) (hhi : hi ≤ p)
    (hc : CS a lo hi c s0 (off tested) g F s)
    (hregs : ∀ i : Fin 10, g.get (hostReg i) = s0.cpu.gpr.get (hostReg i))
    (hsp : g.rsp = s0.cpu.gpr.rsp)
    (hneg : g.r15.toInt < 0)
    (hT : TestedEpiAt img off tested ooc epi bE) :
    ExecReach prof s (HaltRel a .outOfCompute { vm with cu := 0, pc := 0 }) := by
  have hfit := h0.spFits
  have z : RunIn prof a img hi s0 := ⟨hwf, h0.env, by omega⟩
  have hte := hT.testItems
  simp only [epilogueTestItems, ItemsAt] at hte
  obtain ⟨t1, t2, -⟩ := hte
  have hmsb : (g.get x64Cu).msb = true := by
    show g.r15.msb = true
    rw [BitVec.msb_eq_toInt]
    exact decide_eq_true hneg
  kruns ExecReach.of_steps (hc.testJge_f z x64Cu (off epi) hT.epiIn t1 t2 hmsb) => s1 h1
  have h1' : CS a lo hi c s0 (off ooc) g F s1 :=
    h1.cast (by rw [hT.oocOff]; unfold epilogueTestItems; klen) rfl fun _ hf => hf
  exact oocExit_haltRel hwf h0 hhi h1' hregs hsp hT

/-- A nonnegative adjusted meter gives `HaltRel` with that balance.
    For `c = false`, `EndKept` permits changes anywhere on the host stack and
    in the epilogue result fields. For `c = true` there is no extra memory frame. -/
theorem epilogueTested_pos {vm : VmState} {ec : ExitCode} {d v : Int} {p lo hi : Nat} {c : Bool}
    {s0 : State} {g : Gprs} {F : List Fact} {off : UInt32 → Nat} {tested ooc epi : UInt32}
    {bE : CodeBuf} (hwf : AbiWf a) (h0 : ExitSite prof a img vm d p s0) (hhi : hi ≤ p)
    (hc : CS a lo hi c s0 (off tested) g F s)
    (hregs : ∀ i : Fin 10, g.get (hostReg i) = s0.cpu.gpr.get (hostReg i))
    (hsp : g.rsp = s0.cpu.gpr.rsp)
    (hcu : g.r15 = BitVec.ofInt 64 v) (hv0 : 0 ≤ v) (hv1 : v < 2 ^ 63)
    (hrax : ExitWord ec (g.rax.setWidth 32)) (hrcx : g.rcx = BitVec.ofNat 64 vm.pc)
    (hT : TestedEpiAt img off tested ooc epi bE) :
    ExecReach prof s (fun t => HaltRel a ec { vm with cu := Int64.ofInt v } t ∧
      (c = false → EndKept a s0 t)) := by
  have hfit := h0.spFits
  have z : RunIn prof a img hi s0 := ⟨hwf, h0.env, by omega⟩
  have hte := hT.testItems
  simp only [epilogueTestItems, ItemsAt] at hte
  obtain ⟨t1, t2, -⟩ := hte
  have hmsb : (g.get x64Cu).msb = false := by
    show g.r15.msb = false
    rw [hcu, BitVec.msb_eq_toInt, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
    exact decide_eq_false (by omega)
  kruns ExecReach.of_steps (hc.testJge_t z x64Cu (off epi) hT.epiIn t1 t2 hmsb) => s1 h1
  have h0' : ExitSite prof a img { vm with cu := Int64.ofInt v } ((Int64.ofInt v).toInt - (s0.cpu.gpr.get r15).toInt) p s0 :=
    { h0 with cu := meter_any _ _ }
  have hecu : g.r15 = (Int64.ofInt v).toBitVec := hcu
  refine ExecReach.of_steps ((epilogue_run prof a img bE (off epi) ec { vm with cu := Int64.ofInt v }
    p s1 hwf hT.epiAt h1.rip (epilogueEntry_of_run_cu hwf h0' hhi h1 hregs hecu hsp hrax hrcx)).mono
    fun t ht => ⟨ht.1, fun hcf => by
      subst hcf
      exact EndKept.of_run h1.wrote (by omega) ht.2⟩)

/-- **From `epilogueTested`** (single statement for both signs of `v`): if `0 ≤ v`, returns
    `HaltRel a ec {vm with cu := Int64.ofInt v}`, else `HaltRel a .outOfCompute {vm with cu := 0, pc := 0}`. -/
theorem epilogueTested_haltRel {vm : VmState} {ec : ExitCode} {d v : Int} {p lo hi : Nat} {c : Bool}
    {s0 : State} {g : Gprs} {F : List Fact} {off : UInt32 → Nat} {tested ooc epi : UInt32}
    {bE : CodeBuf} (hwf : AbiWf a) (h0 : ExitSite prof a img vm d p s0) (hhi : hi ≤ p)
    (hc : CS a lo hi c s0 (off tested) g F s)
    (hregs : ∀ i : Fin 10, g.get (hostReg i) = s0.cpu.gpr.get (hostReg i))
    (hsp : g.rsp = s0.cpu.gpr.rsp)
    (hcu : g.r15 = BitVec.ofInt 64 v) (hv : -2 ^ 63 ≤ v ∧ v < 2 ^ 63)
    (hrax : ExitWord ec (g.rax.setWidth 32)) (hrcx : g.rcx = BitVec.ofNat 64 vm.pc)
    (hT : TestedEpiAt img off tested ooc epi bE) :
    ExecReach prof s (if 0 ≤ v then HaltRel a ec { vm with cu := Int64.ofInt v }
      else HaltRel a .outOfCompute { vm with cu := 0, pc := 0 }) := by
  by_cases hpos : 0 ≤ v
  · rw [ite_eq_left hpos]
    exact (epilogueTested_pos hwf h0 hhi hc hregs hsp hcu hpos hv.2 hrax hrcx hT).mono fun _ h => h.1
  · rw [ite_eq_right hpos]
    refine epilogueTested_ooc hwf h0 hhi hc hregs hsp ?_ hT
    rw [hcu, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
    omega

/-! ### The shared fault dispatcher -/

/-- The bytes of a fault descriptor. -/
def descBytes (haltPc : UInt32) (cuRefund : UInt16) (exitCode aux : UInt8) : List Byte :=
  toBytesLE haltPc.toBitVec 4 ++ toBytesLE cuRefund.toBitVec 2 ++ [exitCode.toBitVec, aux.toBitVec]

/-- A fault stub: the refund past 16 bits, the descriptor index, the jump to the dispatcher. -/
def faultStubItems (refundHigh idx : UInt32) (shared : UInt32) : List Item :=
  optIns (refundHigh == 0) (alu64ri32 .add x64Cu (Int32.ofUInt32 refundHigh)) ++
    [.ins (mov32ri rax idx), .rel [0xE9#8] shared]

/-- The dispatcher `emitX64FaultShared`: sign-extends the 16-bit refund and jumps to `epi`. -/
def faultSharedItems (table epi : UInt32) : List Item :=
  [.rel [0x48#8, 0x8D#8, 0x15#8] table, .ins (lea64Sib rdx rdx rax ⟨3, by decide⟩ 0),
   .ins (mov32rm rcx rdx 0), .ins (movzx16rm rax rdx 4), .ins (movsx16_64 rax rax),
   .ins (alu64rr .add r15 rax),
   .ins (movzx8rm rax rdx 7), .ins (Trjitt.Emit.X64Encoder.push64 rdx), .ins (mov64rm rdx rsp 16),
   .ins (Trjitt.Emit.X64Encoder.push64 rax), .ins (alu32ri32 .and rax 0x0F),
   .ins (mov32mr rdx 0x100 rax), .ins (Trjitt.Emit.X64Encoder.pop64 rax),
   .ins (shift32imm .shr rax 4), .ins (mov32mr rdx 0x104 rax),
   .ins (Trjitt.Emit.X64Encoder.pop64 rdx), .ins (movzx8rm rax rdx 6), .rel [0xE9#8] epi]

/-- The descriptor's signed 16-bit field and the stub's signed 32-bit addend sum to `refund` in 64 bits. -/
def RefundSplit (lo16 : UInt16) (hi32 : UInt32) (refund : Int) : Prop :=
  (Int32.ofUInt32 hi32).toBitVec.signExtend 64 + lo16.toBitVec.signExtend 64 = BitVec.ofInt 64 refund

theorem refundSplit_of_alloc (refund : Int) (hr : refund.natAbs < 2 ^ 30) :
    RefundSplit (Int16.ofInt refund).toUInt16
      (Int32.ofInt (refund - (Int16.ofInt refund).toInt)).toUInt32 refund := by
  unfold RefundSplit
  have h16 : (Int16.ofInt refund).toInt ≥ -32768 ∧ (Int16.ofInt refund).toInt < 32768 :=
    ⟨Int16.le_toInt _, Int16.toInt_lt _⟩
  have h1 : (Int32.ofUInt32 (Int32.ofInt (refund - (Int16.ofInt refund).toInt)).toUInt32).toBitVec.signExtend 64 =
      BitVec.ofInt 64 (refund - (Int16.ofInt refund).toInt) := by
    have e : Int32.ofUInt32 (Int32.ofInt (refund - (Int16.ofInt refund).toInt)).toUInt32 =
        Int32.ofInt (refund - (Int16.ofInt refund).toInt) := rfl
    rw [e]
    exact sext_ofInt _ (by omega)
  have h2 : (Int16.ofInt refund).toUInt16.toBitVec.signExtend 64 =
      BitVec.ofInt 64 (Int16.ofInt refund).toInt := by
    rw [← BitVec.ofInt_toInt (x := (Int16.ofInt refund).toUInt16.toBitVec.signExtend 64),
      BitVec.toInt_signExtend_of_le (by omega)]
    rfl
  rw [h1, h2, ← BitVec.ofInt_add]
  exact congrArg (BitVec.ofInt 64) (by omega)

theorem allocFaultStub_refundSplit (st : EmitState) (haltPc : UInt32) (r : Int) (code : ExitCode)
    (len kind : UInt8) (hr : r.natAbs < 2 ^ 30) :
    RefundSplit ((st.allocFaultStub haltPc r code len kind).1.faultDescs.back!).cuRefund
      ((st.allocFaultStub haltPc r code len kind).1.faultStubs.back!).refundHigh r := by
  simp only [EmitState.allocFaultStub, Array.back!_push]
  exact refundSplit_of_alloc r hr

/-- Run from a fault stub through `emitX64FaultShared` to `off epi` (which is `epilogueTested`),
    updating `r15` by `refund`, `rcx` to `haltPc`, and `rax` to `ec`. -/
theorem faultStub_to_tested {vm : VmState} {ec : ExitCode} {d refund : Int} {p kF : Nat} {s0 : State}
    {off : UInt32 → Nat} {refundHigh idx shared table tested haltPc : UInt32} {lo16 : UInt16}
    {aux : UInt8} (hwf : AbiWf a)
    (hR : X86SpanPerm prof.feat s0 a.codeSpan .read)
    (h0 : ExitSite prof a img vm d p s0) (hp : 16 ≤ p) (hpD : p + 104 ≤ a.stackDepth)
    (hrip : s0.cpu.rip = a.codeBase.add kF)
    (hsum : RefundSplit lo16 refundHigh refund)
    (hstub : ItemsAt img off kF (faultStubItems refundHigh idx shared))
    (hsh : ItemsAt img off (off shared) (faultSharedItems table tested))
    (hdesc : CodeBuf.SliceAt img (off table + 8 * idx.toNat)
      ((descBytes haltPc lo16 ec.toUInt32.toUInt8 aux).map byteToU8))
    (hshared : off shared < img.size) (htable : off table < img.size) (htested : off tested < img.size) :
    ExecReach prof s0 (fun s => ∃ g F, CS a (p - 16) p true s0 (off tested) g F s ∧
      (∀ i : Fin 10, g.get (hostReg i) = s0.cpu.gpr.get (hostReg i)) ∧
      g.r15 = s0.cpu.gpr.r15 + BitVec.ofInt 64 refund ∧
      g.rsp = s0.cpu.gpr.rsp ∧
      g.rax = ec.toUInt32.toUInt8.toBitVec.setWidth 64 ∧
      g.rcx = haltPc.toBitVec.setWidth 64) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 16 := ⟨p - 16, by omega⟩
  have hsub : q + 16 - 16 = q := by omega
  rw [hsub]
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
  obtain ⟨c1, c2, c3, c4, c4s, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, -⟩ := hsh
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
  krun h7.movsx16_64 z rax rax c4s => s7b h7b
  krun h7b.addrr z r15 rax c5 => s8 h8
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
  krun h19.jmp z (off tested) htested c17 => s20 h20
  refine ExecReach.refl ⟨_, _, h20, fun i => ?_, ?_, hsp'.symm, rfl, rfl⟩
  · match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  · show s0.cpu.gpr.r15 + (Int32.ofUInt32 refundHigh).toBitVec.signExtend 64 +
      ((lo16.toBitVec.setWidth 64).setWidth 16).signExtend 64 = _
    have h16 : (lo16.toBitVec.setWidth 64).setWidth 16 = lo16.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      have := lo16.toBitVec.isLt
      simp only [BitVec.toNat_setWidth]
      omega
    rw [h16, BitVec.add_assoc, hsum]

/-- **A fault stub, the dispatcher and `epilogueTested`** (for a shifted guest with shift `β`):
    reaches `HaltRel a ec {vm with cu := Int64.ofInt v}` if `0 ≤ v` (`v := vm.cu.toInt - β`),
    else `HaltRel a .outOfCompute {vm with cu := 0, pc := 0}`. -/
theorem faultStub_tested_haltRel {vm : VmState} {ec : ExitCode} {refund β : Int} {p kF : Nat}
    {s0 : State} {off : UInt32 → Nat} {refundHigh idx shared table tested ooc epi haltPc : UInt32}
    {lo16 : UInt16} {aux : UInt8} {bE : CodeBuf} (hwf : AbiWf a)
    (hR : X86SpanPerm prof.feat s0 a.codeSpan .read)
    (h0 : ExitSite prof a img vm (refund + β) p s0) (hp : 16 ≤ p) (hpD : p + 104 ≤ a.stackDepth)
    (hrip : s0.cpu.rip = a.codeBase.add kF)
    (hsum : RefundSplit lo16 refundHigh refund)
    (hv : -2 ^ 62 < vm.cu.toInt - β ∧ vm.cu.toInt - β < 2 ^ 62)
    (hec : ec ≠ .syscallAbort) (hpc : vm.pc = haltPc.toNat)
    (hstub : ItemsAt img off kF (faultStubItems refundHigh idx shared))
    (hsh : ItemsAt img off (off shared) (faultSharedItems table tested))
    (hdesc : CodeBuf.SliceAt img (off table + 8 * idx.toNat)
      ((descBytes haltPc lo16 ec.toUInt32.toUInt8 aux).map byteToU8))
    (hshared : off shared < img.size) (htable : off table < img.size)
    (hT : TestedEpiAt img off tested ooc epi bE) :
    ExecReach prof s0 (if 0 ≤ vm.cu.toInt - β then HaltRel a ec { vm with cu := Int64.ofInt (vm.cu.toInt - β) }
      else HaltRel a .outOfCompute { vm with cu := 0, pc := 0 }) := by
  refine ExecReach.trans (faultStub_to_tested hwf hR h0 hp hpD hrip hsum hstub hsh hdesc hshared
    htable hT.testedIn) fun s ⟨g, F, hc, hregs, hcu, hsp, hrax, hrcx⟩ => ?_
  refine epilogueTested_haltRel hwf h0 (Nat.le_refl _) hc hregs hsp ?_ (by omega) ?_ ?_ hT
  · rw [hcu, show s0.cpu.gpr.r15 = _ from h0.cu, meter_back]
  · rw [hrax]
    refine ⟨fun _ => ?_, fun he => absurd he hec⟩
    cases ec <;> first | rfl | decide +kernel
  · rw [hrcx, hpc]
    apply BitVec.eq_of_toNat_eq
    have : haltPc.toBitVec.toNat < 2 ^ 32 := haltPc.toBitVec.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rfl

/-- **A fault stub entered with negative meter (`RunLost`)**: always exits with `.outOfCompute`,
    `cu := 0`, `pc := 0`. -/
theorem faultStub_lost_haltRel {vm : VmState} {ec : ExitCode} {d refund : Int} {p kF : Nat}
    {s0 : State} {off : UInt32 → Nat} {refundHigh idx shared table tested ooc epi haltPc : UInt32}
    {lo16 : UInt16} {aux : UInt8} {bE : CodeBuf} (hwf : AbiWf a)
    (hR : X86SpanPerm prof.feat s0 a.codeSpan .read)
    (h0 : ExitSite prof a img vm d p s0) (hp : 16 ≤ p) (hpD : p + 104 ≤ a.stackDepth)
    (hrip : s0.cpu.rip = a.codeBase.add kF)
    (hsum : RefundSplit lo16 refundHigh refund)
    (hneg : (s0.cpu.gpr.get x64Cu + BitVec.ofInt 64 refund).toInt < 0)
    (hstub : ItemsAt img off kF (faultStubItems refundHigh idx shared))
    (hsh : ItemsAt img off (off shared) (faultSharedItems table tested))
    (hdesc : CodeBuf.SliceAt img (off table + 8 * idx.toNat)
      ((descBytes haltPc lo16 ec.toUInt32.toUInt8 aux).map byteToU8))
    (hshared : off shared < img.size) (htable : off table < img.size)
    (hT : TestedEpiAt img off tested ooc epi bE) :
    ExecReach prof s0 (HaltRel a .outOfCompute { vm with cu := 0, pc := 0 }) := by
  refine ExecReach.trans (faultStub_to_tested hwf hR h0 hp hpD hrip hsum hstub hsh hdesc hshared
    htable hT.testedIn) fun s ⟨g, F, hc, hregs, hcu, hsp, _, _⟩ => ?_
  exact epilogueTested_ooc hwf h0 (Nat.le_refl _) hc hregs hsp (by rw [hcu]; exact hneg) hT

/-- **A fault stub, the dispatcher and `epilogueTested`** (unshifted guest with `0 ≤ vm.cu.toInt`). -/
theorem faultStub_haltRel {vm : VmState} {ec : ExitCode} {refund : Int} {p kF : Nat} {s0 : State}
    {off : UInt32 → Nat} {refundHigh idx shared table tested ooc epi haltPc : UInt32} {lo16 : UInt16}
    {aux : UInt8} {bE : CodeBuf} (hwf : AbiWf a)
    (hR : X86SpanPerm prof.feat s0 a.codeSpan .read)
    (h0 : ExitSite prof a img vm refund p s0) (hp : 16 ≤ p) (hpD : p + 104 ≤ a.stackDepth)
    (hrip : s0.cpu.rip = a.codeBase.add kF)
    (hsum : RefundSplit lo16 refundHigh refund)
    (hcu0 : 0 ≤ vm.cu.toInt) (hcu1 : vm.cu.toInt < 2 ^ 62)
    (hec : ec ≠ .syscallAbort) (hpc : vm.pc = haltPc.toNat)
    (hstub : ItemsAt img off kF (faultStubItems refundHigh idx shared))
    (hsh : ItemsAt img off (off shared) (faultSharedItems table tested))
    (hdesc : CodeBuf.SliceAt img (off table + 8 * idx.toNat)
      ((descBytes haltPc lo16 ec.toUInt32.toUInt8 aux).map byteToU8))
    (hshared : off shared < img.size) (htable : off table < img.size)
    (hT : TestedEpiAt img off tested ooc epi bE) :
    ExecReach prof s0 (HaltRel a ec vm) := by
  have h := faultStub_tested_haltRel (β := 0) hwf hR (by simpa using h0) hp hpD hrip hsum
    (by omega) hec hpc hstub hsh hdesc hshared htable hT
  rw [Int.sub_zero, ite_eq_left hcu0] at h
  have evm : ({ vm with cu := Int64.ofInt vm.cu.toInt } : VmState) = vm := by
    cases vm; simp [Int64.ofInt_toInt]
  rwa [evm] at h

/-- A run of unknown length, on the host machine. -/
theorem of_execReach (arch : X64Arch) {s : State} {P : State → Prop}
    (h : ExecReach arch.profile s P) (pos : Nat) :
    ∃ j t, StepN arch.machine j (s, pos) t ∧ P t.1 := by
  obtain ⟨n, s', i, hr, hp⟩ := h arch.oracle arch.quiet pos
  exact ⟨n, (s', i), (arch.steps_iff _ _ _).mpr hr, hp⟩

/-- The words of the current frame that the stubs below read. -/
theorem ExitSite.ctxFact {vm : VmState} {refund : Int} {p : Nat} (h : ExitSite prof a img vm refund p s) :
    Held a s.proc.mm.mem [.w64 (.stk (p + 8)) a.ctx] := by
  intro f hf
  obtain rfl := List.mem_singleton.mp hf
  exact ⟨show p + 8 + 8 ≤ _ by have := h.spFits; omega, h.slotCtx⟩

/-- **From a trapping slot to the C caller.** A slot that halts at its fault stub (`TrapStep`)
    from between slots returns to the C caller in `HaltRel` for the halting state, whatever the
    call depth. -/
theorem trapStep_haltRel {arch : X64Arch} {ir : PackedIrProg} {sys : SyscallHandler}
    {ms : X64Arch.MachineState} {ec : ExitCode} {vm' : VmState} {refund : Int} {kF : Nat}
    {off : UInt32 → Nat} {refundHigh idx shared table tested ooc epi haltPc : UInt32} {lo16 : UInt16}
    {aux : UInt8} {bE : CodeBuf} (hwf : AbiWf a) (hroom : StackRoom a cfg)
    (himg : img.size ≤ a.codeLen)
    (h : Between arch.profile a img ver cfg vmE bias ret thunk k st (refund + 1) ms.1)
    (ht : X64OpSimTrap.TrapStep arch a.codeBase img ir sys st ms ec vm' refund kF)
    (h10 : vm'.getReg 10 = st.vm.getReg 10)
    (hsum : RefundSplit lo16 refundHigh refund)
    (hcu0 : 0 ≤ vm'.cu.toInt) (hcu1 : vm'.cu.toInt < 2 ^ 62)
    (hec : ec ≠ .syscallAbort) (hpc : vm'.pc = haltPc.toNat)
    (hstub : ItemsAt img off kF (faultStubItems refundHigh idx shared))
    (hsh : ItemsAt img off (off shared) (faultSharedItems table tested))
    (hdesc : CodeBuf.SliceAt img (off table + 8 * idx.toNat)
      ((descBytes haltPc lo16 ec.toUInt32.toUInt8 aux).map byteToU8))
    (hshared : off shared < img.size) (htable : off table < img.size)
    (hT : TestedEpiAt img off tested ooc epi bE) :
    stepPackedIr ir sys st = .halt ec vm' ∧
    ∃ j t, 1 ≤ j ∧ StepN arch.machine j ms t ∧ HaltRel a ec vm' t.1 := by
  obtain ⟨mt, j, hg, hsteps, hf, hfr⟩ := ht
  obtain ⟨p, hp1, hp2, x⟩ := h.exitSite hroom himg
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
    (hfr.spanPerm h.codeR) x' (by omega) (by omega) hf.host.1 hsum hcu0 hcu1 hec hpc hstub hsh hdesc
    hshared htable hT) mt.2
  exact ⟨hg, j + 1 + j2, t, by omega, hsteps.trans ht2, hhalt⟩

/-! ### Call depth exceeded, and `exit` at depth 0 -/

/-- The pad a direct callee's prologue branches to when the call depth is used up: drop the return
    address into the call site, load the exit code. -/
def depthFaultItems (epi : UInt32) : List Item :=
  [.ins (alu64ri32 .add rsp 8), .ins (mov32ri rax ExitCode.callDepthExceeded.toUInt32),
   .rel [0xE9#8] epi]

/-- **`callImm` with the call depth used up** (for shifted guest `refund + β`): via `epilogueTested`,
    the C caller sees `callDepthExceeded` when `0 ≤ v` (`v := st.vm.cu.toInt - 1 - β`), else `outOfCompute`. -/
theorem callImm_depth_tested_haltRel {off : UInt32 → Nat} {n kS : Nat} {refund β : Int} {s0 : State}
    {pc32 stub fault tested ooc epi : UInt32} {step : Int32} {bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hmax : cfg.maxCallDepth < 2 ^ 31) (hrefund : refund.natAbs < 2 ^ 31)
    (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62)
    (hcu : -2 ^ 62 < st.vm.cu.toInt ∧ st.vm.cu.toInt < 2 ^ 62)
    (hpc : st.vm.pc = pc32.toNat)
    (h : Between prof a img ver cfg vmE bias ret thunk kS st (refund + β + 1) s0)
    (hdepth : st.vm.frames.size + 1 ≥ cfg.maxCallDepth)
    (hsite : ItemsAt img off kS (callSiteItems pc32 refund stub))
    (hpro : ItemsAt img off (off stub) (proItems n
      (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) step fault))
    (hpad : ItemsAt img off (off fault) (depthFaultItems tested))
    (hstub : off stub < img.size) (hfault : off fault < img.size)
    (hT : TestedEpiAt img off tested ooc epi bE) :
    ExecReach prof s0 (if 0 ≤ st.vm.cu.toInt - 1 - β
      then HaltRel a .callDepthExceeded { st.vm with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) }
      else HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 }) := by
  obtain ⟨p, hp1, hp2, x⟩ := h.exitSite hroom himg
  obtain ⟨p2, hsp2, -, -, hH⟩ := h.sp hroom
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
  krun h7.jmp z (off tested) hT.testedIn d3 => s8 h8
  refine epilogueTested_haltRel (vm := { st.vm with cu := st.vm.cu - 1 }) hwf x (Nat.le_refl _) h8
    (fun i => ?_) ?_ ?_ (by omega) ⟨fun _ => rfl, fun he => by cases he⟩ ?_ hT
  · match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  · show a.stackBase.add q + (8 : Int32).toBitVec.signExtend 64 = s0.cpu.gpr.rsp
    have e8 : (8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 8 := by decide +kernel
    rw [e8, hsp']; exact addr_add_add _ _ _
  · show s0.cpu.gpr.r15 + (Int32.ofInt refund).toBitVec.signExtend 64 = _
    have h1 : (st.vm.cu - 1).toInt = st.vm.cu.toInt - 1 := by
      have e1 : (1 : Int64).toInt = 1 := by decide
      rw [Int64.toInt_sub, e1, Int.bmod_eq_of_le (by omega) (by omega)]
    rw [show s0.cpu.gpr.r15 = _ from x.cu, sext_ofInt refund hrefund, meter_back, h1]
  · show pc32.toBitVec.setWidth 64 = BitVec.ofNat 64 st.vm.pc
    rw [hpc]
    apply BitVec.eq_of_toNat_eq
    have : pc32.toBitVec.toNat < 2 ^ 32 := pc32.toBitVec.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rfl

/-- **`callImm` with the call depth used up** (unshifted, funded guest): the C caller sees `callDepthExceeded`. -/
theorem callImm_depth_haltRel {off : UInt32 → Nat} {n kS : Nat} {refund : Int} {s0 : State}
    {pc32 stub fault tested ooc epi : UInt32} {step : Int32} {bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hmax : cfg.maxCallDepth < 2 ^ 31) (hrefund : refund.natAbs < 2 ^ 31)
    (hcu0 : 1 ≤ st.vm.cu.toInt) (hcu1 : st.vm.cu.toInt < 2 ^ 62)
    (hpc : st.vm.pc = pc32.toNat)
    (h : Between prof a img ver cfg vmE bias ret thunk kS st (refund + 1) s0)
    (hdepth : st.vm.frames.size + 1 ≥ cfg.maxCallDepth)
    (hsite : ItemsAt img off kS (callSiteItems pc32 refund stub))
    (hpro : ItemsAt img off (off stub) (proItems n
      (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) step fault))
    (hpad : ItemsAt img off (off fault) (depthFaultItems tested))
    (hstub : off stub < img.size) (hfault : off fault < img.size)
    (hT : TestedEpiAt img off tested ooc epi bE) :
    ExecReach prof s0 (HaltRel a .callDepthExceeded { st.vm with cu := st.vm.cu - 1 }) := by
  have hr := callImm_depth_tested_haltRel (β := 0) hwf hroom himg hmax hrefund (by omega)
    (by omega) hpc (by simpa using h) hdepth hsite hpro hpad hstub hfault hT
  rw [Int.sub_zero, ite_eq_left (by omega)] at hr
  have ecu : Int64.ofInt (st.vm.cu.toInt - 1) = st.vm.cu - 1 := by
    apply Int64.toBitVec_inj.mp
    rw [Int64.toBitVec_sub, Int64.toBitVec_ofInt, ofInt_sub64, show BitVec.ofInt 64 st.vm.cu.toInt = st.vm.cu.toBitVec from BitVec.ofInt_toInt]
    rfl
  rwa [ecu] at hr

/-- The deferred stub of an `exit` that found the call stack empty. -/
def exitTopItems (pc32 : UInt32) (refund : Int) (epi : UInt32) : List Item :=
  optIns (refund == 0) (alu64ri32 .add x64Cu (Int32.ofInt refund)) ++
    [.ins (mov32ri rcx pc32), .ins (alu32rr .xor rax rax), .rel [0xE9#8] epi]

/-- **The last instructions of an `exit` at depth 0** (shifted guest `refund + β`): via `epilogueTested`,
    if `0 ≤ v` (`v := vm.cu.toInt - β`) returns `HaltRel a .ok {vm with cu := Int64.ofInt v}` and `EndKept`,
    else returns `HaltRel a .outOfCompute {vm with cu := 0, pc := 0}`. -/
theorem exitTail_tested_haltRel {off : UInt32 → Nat} {vm : VmState} {kX p lo hi : Nat}
    {refund β : Int} {s0 s : State} {g : Gprs} {F : List Fact} {pc32 tested ooc epi : UInt32}
    {bE : CodeBuf} (hwf : AbiWf a) (z : RunIn prof a img hi s0)
    (x : ExitSite prof a img vm (refund + β) p s0) (hhi : hi ≤ p) (hrefund : refund.natAbs < 2 ^ 31)
    (hv : -2 ^ 62 < vm.cu.toInt - β ∧ vm.cu.toInt - β < 2 ^ 62) (hpc : vm.pc = pc32.toNat)
    (h : CS a lo hi false s0 kX g F s) (hregs : ∀ i : Fin 10, g.get (hostReg i) = s0.cpu.gpr.get (hostReg i))
    (hcu : g.r15 = s0.cpu.gpr.r15) (hsp : g.rsp = s0.cpu.gpr.rsp)
    (hcode : ItemsAt img off kX (exitTopItems pc32 refund tested))
    (hT : TestedEpiAt img off tested ooc epi bE) :
    ExecReach prof s (if 0 ≤ vm.cu.toInt - β
      then (fun t => HaltRel a .ok { vm with cu := Int64.ofInt (vm.cu.toInt - β) } t ∧ EndKept a s0 t)
      else HaltRel a .outOfCompute { vm with cu := 0, pc := 0 }) := by
  obtain ⟨d1, d2⟩ := itemsAt_append.mp hcode
  obtain ⟨d2, d3, d4, -⟩ := d2
  kruns h.optAdd z _ x64Cu _ (optRefund_zero refund) d1 => s3 h3
  krun h3.mov32ri z rcx pc32 d2 => s4 h4
  krun h4.xorSelf z rax d3 => s5 h5
  krun h5.jmp z (off tested) hT.testedIn d4 => s6 h6
  have hregs' : ∀ i : Fin 10, (((g.set x64Cu (g.r15 + (Int32.ofInt refund).toBitVec.signExtend 64)).set rcx
      (pc32.toBitVec.setWidth 64)).set rax 0#64).get (hostReg i) =
      s0.cpu.gpr.get (hostReg i) := fun i => by
    rw [← hregs i]
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  have hcu' : (((g.set x64Cu (g.r15 + (Int32.ofInt refund).toBitVec.signExtend 64)).set rcx
      (pc32.toBitVec.setWidth 64)).set rax 0#64).r15 = BitVec.ofInt 64 (vm.cu.toInt - β) := by
    show g.r15 + (Int32.ofInt refund).toBitVec.signExtend 64 = _
    rw [hcu, show s0.cpu.gpr.r15 = _ from x.cu, sext_ofInt refund hrefund, meter_back]
  have hrcx' : (((g.set x64Cu (g.r15 + (Int32.ofInt refund).toBitVec.signExtend 64)).set rcx
      (pc32.toBitVec.setWidth 64)).set rax 0#64).rcx = BitVec.ofNat 64 vm.pc := by
    show pc32.toBitVec.setWidth 64 = _
    rw [hpc]
    apply BitVec.eq_of_toNat_eq
    have : pc32.toBitVec.toNat < 2 ^ 32 := pc32.toBitVec.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rfl
  by_cases hpos : 0 ≤ vm.cu.toInt - β
  · rw [ite_eq_left hpos]
    exact (epilogueTested_pos hwf x hhi h6 hregs' hsp hcu' hpos (by omega)
      ⟨fun _ => rfl, fun he => by cases he⟩ hrcx' hT).mono fun t ht => ⟨ht.1, ht.2 rfl⟩
  · rw [ite_eq_right hpos]
    refine epilogueTested_ooc hwf x hhi h6 hregs' hsp ?_ hT
    have e := (congrArg BitVec.toInt hcu').trans
      (by rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] : _ = vm.cu.toInt - β)
    exact Int.lt_of_le_of_lt (Int.le_of_eq e) (by omega)

/-- **The last instructions of an `exit` at depth 0** (unshifted, funded guest). -/
theorem exitTail_haltRel {off : UInt32 → Nat} {vm : VmState} {kX p lo hi : Nat} {refund : Int}
    {s0 s : State} {g : Gprs} {F : List Fact} {pc32 tested ooc epi : UInt32} {bE : CodeBuf}
    (hwf : AbiWf a) (z : RunIn prof a img hi s0)
    (x : ExitSite prof a img vm refund p s0) (hhi : hi ≤ p) (hrefund : refund.natAbs < 2 ^ 31)
    (hcu0 : 0 ≤ vm.cu.toInt) (hcu1 : vm.cu.toInt < 2 ^ 62) (hpc : vm.pc = pc32.toNat)
    (h : CS a lo hi false s0 kX g F s) (hregs : ∀ i : Fin 10, g.get (hostReg i) = s0.cpu.gpr.get (hostReg i))
    (hcu : g.r15 = s0.cpu.gpr.r15) (hsp : g.rsp = s0.cpu.gpr.rsp)
    (hcode : ItemsAt img off kX (exitTopItems pc32 refund tested))
    (hT : TestedEpiAt img off tested ooc epi bE) :
    ExecReach prof s (fun t => HaltRel a .ok vm t ∧ EndKept a s0 t) := by
  have hr := exitTail_tested_haltRel (β := 0) hwf z (by simpa using x) hhi hrefund (by omega)
    hpc h hregs hcu hsp hcode hT
  rw [Int.sub_zero, ite_eq_left hcu0] at hr
  have evm : ({ vm with cu := Int64.ofInt vm.cu.toInt } : VmState) = vm := by
    cases vm; simp [Int64.ofInt_toInt]
  rwa [evm] at hr

/-- **`exit` at depth 0 in a program with internal calls** (shifted guest `refund + β`). -/
theorem exit_top_tested_haltRel {off : UInt32 → Nat} {n kX : Nat} {refund β : Int} {step : Int32} {s0 : State}
    {pc32 exitTop tested ooc epi : UInt32} {bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hrefund : refund.natAbs < 2 ^ 31)
    (hv : -2 ^ 62 < st.vm.cu.toInt - 1 - β ∧ st.vm.cu.toInt - 1 - β < 2 ^ 62)
    (hcu : -2 ^ 62 < st.vm.cu.toInt ∧ st.vm.cu.toInt < 2 ^ 62)
    (hpc : st.vm.pc = pc32.toNat)
    (h : Between prof a img ver cfg vmE bias ret thunk kX st (refund + β + 1) s0)
    (hfr : st.vm.frames.size = 0)
    (hcode : ItemsAt img off kX (exitNestedItems n step refund exitTop))
    (hstub : ItemsAt img off (off exitTop) (exitTopItems pc32 refund tested))
    (htop : off exitTop < img.size)
    (hT : TestedEpiAt img off tested ooc epi bE) :
    ExecReach prof s0 (if 0 ≤ st.vm.cu.toInt - 1 - β
      then (fun t => HaltRel a .ok { st.vm with cu := Int64.ofInt (st.vm.cu.toInt - 1 - β) } t ∧ EndKept a s0 t)
      else HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 }) := by
  obtain ⟨p, hp1, hp2, x⟩ := h.exitSite hroom himg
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
  have hsub : (st.vm.cu - 1).toInt = st.vm.cu.toInt - 1 := by
    have e1 : (1 : Int64).toInt = 1 := by decide
    rw [Int64.toInt_sub, e1, Int.bmod_eq_of_le (by omega) (by omega)]
  have hr := exitTail_tested_haltRel (vm := { st.vm with cu := st.vm.cu - 1 }) (β := β) hwf z x
    (Nat.zero_le _) hrefund (by show -2 ^ 62 < (st.vm.cu - 1).toInt - β ∧ _; rw [hsub]; exact hv)
    hpc h2 (fun i => by
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl)
    rfl rfl hstub hT
  simpa only [hsub] using hr

/-- **`exit` at depth 0 in a program with internal calls** (unshifted, funded guest): the C caller sees `ok`, and guest memory where it was. -/
theorem exit_top_haltRel {off : UInt32 → Nat} {n kX : Nat} {refund : Int} {step : Int32} {s0 : State}
    {pc32 exitTop tested ooc epi : UInt32} {bE : CodeBuf}
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hrefund : refund.natAbs < 2 ^ 31)
    (hcu0 : 1 ≤ st.vm.cu.toInt) (hcu1 : st.vm.cu.toInt < 2 ^ 62) (hpc : st.vm.pc = pc32.toNat)
    (h : Between prof a img ver cfg vmE bias ret thunk kX st (refund + 1) s0)
    (hfr : st.vm.frames.size = 0)
    (hcode : ItemsAt img off kX (exitNestedItems n step refund exitTop))
    (hstub : ItemsAt img off (off exitTop) (exitTopItems pc32 refund tested))
    (htop : off exitTop < img.size)
    (hT : TestedEpiAt img off tested ooc epi bE) :
    ExecReach prof s0 (fun t => HaltRel a .ok { st.vm with cu := st.vm.cu - 1 } t ∧ EndKept a s0 t) := by
  have hr := exit_top_tested_haltRel (β := 0) hwf hroom himg hrefund (by omega) (by omega) hpc
    (by simpa using h) hfr hcode hstub htop hT
  rw [Int.sub_zero, ite_eq_left (by omega)] at hr
  have ecu : Int64.ofInt (st.vm.cu.toInt - 1) = st.vm.cu - 1 := by
    apply Int64.toBitVec_inj.mp
    rw [Int64.toBitVec_sub, Int64.toBitVec_ofInt, ofInt_sub64, show BitVec.ofInt 64 st.vm.cu.toInt = st.vm.cu.toBitVec from BitVec.ofInt_toInt]
    rfl
  rwa [ecu] at hr

end

#trjitt_verify_axioms exitSite_congr
#trjitt_verify_axioms Between.exitSite
#trjitt_verify_axioms epilogueEntry_of_run
#trjitt_verify_axioms oocExit_cleared
#trjitt_verify_axioms oocExit_haltRel
#trjitt_verify_axioms epilogueTested_ooc
#trjitt_verify_axioms epilogueTested_pos
#trjitt_verify_axioms epilogueTested_haltRel
#trjitt_verify_axioms refundSplit_of_alloc
#trjitt_verify_axioms faultStub_tested_haltRel
#trjitt_verify_axioms faultStub_lost_haltRel
#trjitt_verify_axioms faultStub_haltRel
#trjitt_verify_axioms trapStep_haltRel
#trjitt_verify_axioms callImm_depth_tested_haltRel
#trjitt_verify_axioms callImm_depth_haltRel
#trjitt_verify_axioms exitTail_tested_haltRel
#trjitt_verify_axioms exitTail_haltRel
#trjitt_verify_axioms exit_top_tested_haltRel
#trjitt_verify_axioms exit_top_haltRel

end Trjitt.Backend.X64OpSimCall
