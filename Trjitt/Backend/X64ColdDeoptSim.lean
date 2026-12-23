import Trjitt.Backend.X64ColdEntry
import Trjitt.Backend.X64ColdFrame
import Trjitt.Backend.X64MemBetween

/-!
# Cold runs from and to compiled code

`ooc_run`: from the descriptor of an underfunded block, in the state between slots, the host runs the block's
words and returns to the C caller where the guest halts. `deopt_run`: from the call site of a slice's cold
replay the host takes the guest over the slice's words and stands behind the call in the state between slots,
with the rest of the block's debit outstanding, or has returned to the C caller.
-/

namespace Trjitt.Backend.X64ColdSim

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64HostOracle (GuestMapped HostLayout HostCallContract)
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy hiding HostEnv
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64OpSimMem (MemInv extLayout_flat)
open Trjitt.Backend.X64OpSimSlow (LoadsAt StoresAt)
open Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64ColdOoc (unpackItems descItems setWidth_round zext32 u32_ext)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- **The cold stepper of an image** at the label `core`, with the pool, the epilogue and the translation
    helpers it uses. -/
structure ColdImage (arch : X64Arch) {ver : Version} {a : X64Abi} {sys : SyscallHandler}
    (H : HostCallContract ver arch.profile (oracleEnv a) sys) (cfg : AgaveConfig) (img : ByteArray) (off : UInt32 → Nat)
    (n : Nat) (core pool tl ts epi : UInt32) (mid : Option X64ColdMidConfig) (dict bias : Nat) : Prop where
  at_    : ∃ kD, CoreAt img off n pool tl ts epi mid dict bias (off core) kD
  coreIn : off core < img.size
  poolIn : off pool < img.size
  tlIn   : off tl < img.size
  tsIn   : off ts < img.size
  epiIn  : off epi < img.size
  biasLt : bias < 2 ^ 31
  dictLt : dict < 2 ^ 31
  epil   : ∃ bE, EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)
  loads  : LoadsAt arch.profile ver cfg (oracleEnv a) img (off tl)
  stores : StoresAt arch H cfg img (off ts)

/-- The argument words of a transfer, in front of the jump or call. -/
def argItems (x pc cost : UInt32) : List Item :=
  if pc < 0x400000 && cost < 1024 then
    [.ins (Trjitt.Emit.X64Encoder.mov32ri rax x), .ins (Trjitt.Emit.X64Encoder.mov32ri rdx (packColdArgs pc cost))]
  else [.ins (Trjitt.Emit.X64Encoder.mov32ri rax x), .ins (Trjitt.Emit.X64Encoder.mov32ri rdx pc),
    .ins (Trjitt.Emit.X64Encoder.mov32ri rcx cost)]

/-- Out-of-compute entry behind the unpacking: the charge back, mode 0. -/
def oocEntryItems (core : UInt32) : List Item :=
  [.ins (alu64rr .add r15 rcx), .ins (alu32rr .xor rcx rcx), .ins (Trjitt.Emit.X64Encoder.push64 rcx), .rel [0xE9#8] core]

/-- The two shared entries in an image. -/
structure EntriesAt (img : ByteArray) (off : UInt32 → Nat) (oocS oocW deoptS core : UInt32) : Prop where
  ooc    : ItemsAt img off (off oocS) (unpackItems ++ oocEntryItems core)
  wideAt : off oocW = off oocS + itemsLen unpackItems
  deopt  : ItemsAt img off (off deoptS) (unpackItems ++ [.rel [0xE9#8] core])
  sIn    : off oocS < img.size
  wIn    : off oocW < img.size
  dIn    : off deoptS < img.size

section Args

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi k : Nat} {c : Bool} {s0 s : State} {g : Gprs}
  {F : List Fact} {off : UInt32 → Nat}

theorem args_run (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {x pc cost : UInt32}
    (hc : ItemsAt img off k (argItems x pc cost)) :
    ExecReach prof s (CS a lo hi c s0 (k + itemsLen (argItems x pc cost))
      (if pc < 0x400000 && cost < 1024 then
        { g with rax := BitVec.ofNat 64 x.toNat, rdx := (packColdArgs pc cost).toBitVec.setWidth 64 }
      else { g with rax := BitVec.ofNat 64 x.toNat, rdx := BitVec.ofNat 64 pc.toNat, rcx := BitVec.ofNat 64 cost.toNat }) F) := by
  unfold argItems at hc ⊢
  split at hc
  · rename_i hp
    rw [ite_eq_left hp, ite_eq_left hp]
    obtain ⟨c1, c2, -⟩ := hc
    krun h.mov32ri z rax x c1 => s1 h1
    krun h1.mov32ri z rdx _ c2 => s2 h2
    rw [u32_ext x] at h2
    exact ExecReach.refl (h2.cast (by klen) rfl fun _ hf => hf)
  · rename_i hp
    rw [ite_eq_right hp, ite_eq_right hp]
    obtain ⟨c1, c2, c3, -⟩ := hc
    krun h.mov32ri z rax x c1 => s1 h1
    krun h1.mov32ri z rdx _ c2 => s2 h2
    krun h2.mov32ri z rcx _ c3 => s3 h3
    rw [u32_ext x, u32_ext pc, u32_ext cost] at h3
    exact ExecReach.refl (h3.cast (by klen) rfl fun _ hf => hf)

theorem unpack_run (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {pc cost : UInt32}
    (hp : (pc < 0x400000 && cost < 1024) = true) (hg : g.rdx = (packColdArgs pc cost).toBitVec.setWidth 64)
    (hc : ItemsAt img off k unpackItems) :
    ExecReach prof s (CS a lo hi c s0 (k + itemsLen unpackItems)
      { g with rdx := BitVec.ofNat 64 pc.toNat, rcx := BitVec.ofNat 64 cost.toNat } F) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨m1, m2⟩ := unpack_packColdArgs pc cost hp.1 hp.2
  unfold unpackItems at hc ⊢
  obtain ⟨u1, u2, u3, -⟩ := hc
  krun h.mov32rr z rcx rdx u1 => s1 h1
  krun h1.shr32 z rcx 22 (by decide) (by decide) u2 => s2 h2
  krun h2.and32 z rdx 0x3fffff u3 => s3 h3
  rw [hg] at h3
  refine ExecReach.refl (h3.cast (by klen) ?_ fun _ hf => hf)
  have e1 : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (packColdArgs pc cost).toBitVec) &&&
      (0x3fffff : Int32).toBitVec) = BitVec.ofNat 64 pc.toNat := by
    rw [setWidth_round, ← u32_ext pc]
    congr 1
    have e := congrArg UInt32.toBitVec m1
    rw [UInt32.toBitVec_and] at e
    exact e
  have e2 : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 (packColdArgs pc cost).toBitVec))) >>> (22 : UInt8).toNat) = BitVec.ofNat 64 cost.toNat := by
    rw [setWidth_round, setWidth_round, ← u32_ext cost]
    congr 1
    exact congrArg UInt32.toBitVec m2
  rw [e1, e2]

end Args

/-! ## Out of the state between slots -/

section

variable {arch : X64Arch} {ver : Version} {a : X64Abi} {sys : SyscallHandler}
  {H : HostCallContract ver arch.profile (oracleEnv a) sys} {cfg : AgaveConfig} {img : ByteArray} {off : UInt32 → Nat} {n : Nat}
  {core pool tl ts epi : UInt32} {mid : Option X64ColdMidConfig} {dict bias : Nat} {vmE : VmState}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {s : State}

/-- What a cold run takes from the state between slots. The frame lies at `q + 16`. -/
structure Start (prof : Profile) (ver : Version) (cfg : AgaveConfig) (a : X64Abi) (img : ByteArray) (vmE : VmState) (bias : Nat)
    (ret : Nat → Addr → Prop) (thunk : CallKind → Addr → Prop) (HL : HostLayout) (q : Nat) (st : PackedIrState) (s : State) :
    Prop where
  inv   : MemInv ver cfg prof.feat (oracleEnv a) HL (a.site vmE bias ret thunk) (entryTop a) st s
  rsp   : s.cpu.gpr.rsp = a.stackBase.add (q + 16)
  place : ColdPlace a (q + 16)
  env   : X64Adequacy.HostEnv prof a img s
  frame : EntryFrame a (q + 16) s
  mem   : ColdMem ver cfg prof a HL st.vm.mem s
  held  : Held a s.proc.mm.mem (.w64 (.stk (q + 48)) (regOf st.vm 10).toBitVec :: .w64 (.ctx 0x78) (HL.flatPtr .stack) ::
            [.w64 (.stk (q + 16)) (load64 s.proc.mm.mem (a.stackBase.add (q + 16))), .w64 (.stk (q + 24)) a.ctx])

theorem start_of_live {prof : Profile} (hwf : AbiWf a) (himg : img.size ≤ a.codeLen) {k nn : Nat} {st : PackedIrState}
    (h : Live prof a img ver cfg vmE bias ret thunk k st nn s) :
    ∃ HL q, Start prof ver cfg a img vmE bias ret thunk HL q st s := by
  have hB := h.between hwf
  obtain ⟨hb, hat, HL, hI⟩ := h
  obtain ⟨p, h1, h2, h3, h4⟩ := hI.rsp
  have h2' : 304 ≤ p := h2
  have hD := hwf.stackRoom
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 16 := ⟨p - 16, by omega⟩
  have h3' : q + 16 ≤ a.stackDepth - 264 := h3
  have hh := hI.inv.header
  have hrsp : s.cpu.gpr.rsp = a.stackBase.add (q + 16) := h1
  rw [show s.cpu.gpr.get rsp = a.stackBase.add (q + 16) from h1] at hh
  have w : ∀ d, (a.stackBase.add (q + 16)).add d = a.stackBase.add (q + 16 + d) := fun d => addr_add_add _ _ _
  refine ⟨HL, q, hI, hrsp, ⟨hwf, h2', by omega, h4⟩, hB.env himg, ⟨hB.saved, ?_⟩, ⟨hI.mapped, hI.serv, hI.tables, hI.tramp⟩, ?_⟩
  · have := hh.entry; rw [w] at this; exact this
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨show q + 48 + 8 ≤ a.stackDepth + 8 by omega, ?_⟩
      have := hh.r10; rw [w] at this; exact this
    · exact ⟨show 0x78 + 8 ≤ 2328 by decide, hI.mapped.flat_ptr .stack⟩
    · exact ⟨show q + 16 + 8 ≤ a.stackDepth + 8 by omega, rfl⟩
    · refine ⟨show q + 24 + 8 ≤ a.stackDepth + 8 by omega, ?_⟩
      have := hh.ctx; rw [w] at this; exact this

theorem frameG_stack (a : X64Abi) (q : Nat) (md v0 : BitVec 64) : StackFacts (q + 16) (frameG a q md v0) := by
  intro f hf
  unfold frameG at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨q + 8, md, rfl, by omega, by omega⟩
  · exact ⟨q + 16, v0, rfl, by omega, by omega⟩
  · exact ⟨q + 24, a.ctx, rfl, by omega, by omega⟩

theorem ready_of (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) {HL : HostLayout} {q : Nat}
    {st : PackedIrState} (S : Start arch.profile ver cfg a img vmE bias ret thunk HL q st s) (md v0 : BitVec 64) :
    ∃ kD, Ready arch H cfg img off n pool tl ts epi mid dict bias (off core) kD (q + 16) (frameG a q md v0) s := by
  obtain ⟨kD, C⟩ := I.at_
  obtain ⟨c, hc⟩ := C.halt
  exact ⟨kD, S.place, S.frame, frameG_stack a q md v0, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), C,
    haltCode_of hc, I.poolIn, I.tlIn, I.tsIn, I.epiIn, I.biasLt, I.epil, I.loads, I.stores⟩

/-- **From the stepper's label to the end of a run.** -/
theorem core_run (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) {HL : HostLayout} {q : Nat}
    {st : PackedIrState} (S : Start arch.profile ver cfg a img vmE bias ret thunk HL q st s) (hsz : 11 ≤ st.vm.regs.size)
    {prog : PackedIrProg} (hver : prog.version = ver) (hcfg : prog.cfg = cfg) {md rf cu : BitVec 64} (hmd : md ≠ 1#64)
    {toks : List Token} {x : Nat} (hS : StreamAt img (off pool) toks (off pool + dict + x)) (ht : ∀ t ∈ toks, ColdTok ver t)
    (hlen : 1 < md.toNat → (toks.length : Int) ≤ st.vm.cu.toInt) (hcu : backCu md rf cu = st.vm.cu.toBitVec) {s1 : State} {g : Gprs}
    (h : CS a 0 (q + 56) true s (off core) g (.w64 (.stk (q + 48)) (regOf st.vm 10).toBitVec ::
      .w64 (.ctx 0x78) (HL.flatPtr .stack) :: frameG a q md (load64 s.proc.mm.mem (a.stackBase.add (q + 16)))) s1)
    (A : AtCore a q g (regOf st.vm) x st.vm.pc rf cu) :
    X64Arch.OReach arch H s1 (fun s' => match runToks prog sys toks st with
      | .cont st' => ∃ HL' cu' rd', HL'.flatPtr = HL.flatPtr ∧ (1 < md.toNat → cu' = cu) ∧
          backCu md (leftRf md rf toks.length) cu' = st'.vm.cu.toBitVec ∧
          Cold ver cfg arch.profile a img (q + 16) (frameG a q md (load64 s.proc.mm.mem (a.stackBase.add (q + 16)))) s HL'
            st'.vm.mem (regOf st'.vm) st'.vm.pc md (leftRf md rf toks.length) cu' rd'
            (off (lid n (if 1 < md.toNat then 9 else 10))) s'
      | .halt code vm => HaltRel a code vm s'
      | _ => False) := by
  obtain ⟨kD, Rd⟩ := ready_of I S md (load64 s.proc.mm.mem (a.stackBase.add (q + 16)))
  have z : RunIn arch.profile a img (q + 56) s := S.place.runIn S.env
  refine X64Arch.OReach.trans (lift_exec (enter_run z Rd.core I.poolIn I.dictLt h A hmd)) fun s2 h2 => ?_
  obtain ⟨g', h2, L⟩ := h2
  have hc : Cold ver cfg arch.profile a img (q + 16) (frameG a q md (load64 s.proc.mm.mem (a.stackBase.add (q + 16)))) s HL
      st.vm.mem (regOf st.vm) st.vm.pc md rf cu (a.codeBase.add (off pool + dict + x)) (off (lid n 0)) s2 :=
    Cold.enter S.place S.env S.inv.codeR S.inv.df S.mem h2 L fun _ hf => hf
  exact cold_run Rd hver hcfg hmd hS ht hsz hlen hc hcu

/-! ## An underfunded block -/

theorem replay_eq (p : PackedIrProg) (sys : SyscallHandler) : ∀ (toks : List Token) (st : PackedIrState),
    (∀ t ∈ toks, ColdTok p.version t) → match runToks p sys toks st with
      | .cont st' => replay p sys toks st = .halt .outOfCompute st'.vm
      | .halt code vm => replay p sys toks st = .halt code vm
      | _ => False := by
  intro toks
  induction toks with
  | nil => intro st _; rfl
  | cons tok rest ih =>
    intro st ht
    have hg := (ht tok List.mem_cons_self).step sys st
    rw [runToks, replay]
    cases ho : stepToken p sys tok st false with
    | cont st1 => exact ih st1 fun t h => ht t (List.mem_cons_of_mem _ h)
    | halt code vm => rfl
    | contSpan => rw [ho] at hg; exact hg.elim
    | haltSpan => rw [ho] at hg; exact hg.elim

theorem hostRegs_same {g g' : Gprs} {R : Nat → UInt64} (h : ∀ i : Fin 10, g.get (hostReg i) = (R i.val).toBitVec)
    (e : g'.rbx = g.rbx ∧ g'.rdi = g.rdi ∧ g'.rsi = g.rsi ∧ g'.r8 = g.r8 ∧ g'.r9 = g.r9 ∧ g'.r10 = g.r10 ∧ g'.r11 = g.r11 ∧
      g'.r12 = g.r12 ∧ g'.r13 = g.r13 ∧ g'.r14 = g.r14) : ∀ i : Fin 10, g'.get (hostReg i) = (R i.val).toBitVec := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := e
  intro i
  rw [← h i]
  match i with
  | ⟨0, _⟩ => exact e0
  | ⟨1, _⟩ => exact e1
  | ⟨2, _⟩ => exact e2
  | ⟨3, _⟩ => exact e3
  | ⟨4, _⟩ => exact e4
  | ⟨5, _⟩ => exact e5
  | ⟨6, _⟩ => exact e6
  | ⟨7, _⟩ => exact e7
  | ⟨8, _⟩ => exact e8
  | ⟨9, _⟩ => exact e9

theorem boundary_regs {st : PackedIrState} {nn : Nat} (h : X64Boundary s st nn) (i : Fin 10) :
    s.cpu.gpr.get (hostReg i) = (regOf st.vm i.val).toBitVec := by
  rw [h.1.2.2 i, regOf_num st.vm (by omega)]

/-- The descriptor of a block with a cold run: the arguments and the jump. -/
def oocSite (x pc cost oocS oocW : UInt32) : List Item :=
  argItems x pc cost ++ [.rel [0xE9#8] (if pc < 0x400000 && cost < 1024 then oocS else oocW)]

/-- **An underfunded block with a cold run.** The host stands at the block's descriptor with the charge taken. The guest's
    run over the block's words halts, and the host is back in the C caller with its exit code, pc and meter. -/
theorem ooc_run (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) {oocS oocW deoptS : UInt32}
    (N : EntriesAt img off oocS oocW deoptS core) (hwf : AbiWf a) (himg : img.size ≤ a.codeLen) {k : Nat} {st : PackedIrState}
    {x pc cost : UInt32} (h : Live arch.profile a img ver cfg vmE bias ret thunk k st cost.toNat s)
    (hc : ItemsAt img off k (oocSite x pc cost oocS oocW)) (hpc : st.vm.pc = pc.toNat)
    {prog : PackedIrProg} (hver : prog.version = ver) (hcfg : prog.cfg = cfg) {toks : List Token}
    (hS : StreamAt img (off pool) toks (off pool + dict + x.toNat)) (ht : ∀ t ∈ toks, ColdTok ver t) :
    X64Arch.OReach arch H s (fun s' => ∃ code vm, replay prog sys toks st = .halt code vm ∧ HaltRel a code vm s') := by
  obtain ⟨HL, q, S⟩ := start_of_live hwf himg h
  obtain ⟨hb, hat, -⟩ := h
  have hsz : 11 ≤ st.vm.regs.size := hb.1.2.1
  have z : RunIn arch.profile a img (q + 56) s := S.place.runIn S.env
  have h0 := CS.start (lo := 0) (c := true) z hat.1 S.held
  obtain ⟨c1, c2⟩ := itemsAt_append.mp hc
  obtain ⟨u1, u2⟩ := itemsAt_append.mp N.ooc
  rw [← N.wideAt] at u2
  -- to the wide entry
  have hw : ExecReach arch.profile s (fun s1 => ∃ g, CS a 0 (q + 56) true s (off oocW) g
        (.w64 (.stk (q + 48)) (regOf st.vm 10).toBitVec :: .w64 (.ctx 0x78) (HL.flatPtr .stack) ::
          [.w64 (.stk (q + 16)) (load64 s.proc.mm.mem (a.stackBase.add (q + 16))), .w64 (.stk (q + 24)) a.ctx]) s1 ∧
      g.rdx = BitVec.ofNat 64 pc.toNat ∧ g.rcx = BitVec.ofNat 64 cost.toNat ∧ g.rax = BitVec.ofNat 64 x.toNat ∧
      g.rsp = s.cpu.gpr.rsp ∧ g.r15 = s.cpu.gpr.r15 ∧ (∀ i : Fin 10, g.get (hostReg i) = (regOf st.vm i.val).toBitVec)) := by
    refine ExecReach.trans (args_run z h0 c1) fun s1 h1 => ?_
    by_cases hp : (pc < 0x400000 && cost < 1024) = true
    · rw [ite_eq_left hp] at h1 c2
      krun h1.jmp z (off oocS) N.sIn c2.1 => s2 h2
      refine ExecReach.trans (unpack_run z h2 hp rfl u1) fun s3 h3 => ?_
      rw [← N.wideAt] at h3
      exact ExecReach.refl ⟨_, h3, rfl, rfl, rfl, rfl, rfl,
        hostRegs_same (boundary_regs hb) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · rw [ite_eq_right hp] at h1 c2
      krun h1.jmp z (off oocW) N.wIn c2.1 => s2 h2
      exact ExecReach.refl ⟨_, h2, rfl, rfl, rfl, rfl, rfl,
        hostRegs_same (boundary_regs hb) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  refine X64Arch.OReach.trans (lift_exec hw) fun s1 h1 => ?_
  obtain ⟨g, h1, e1, e2, e3, e4, e5, e6⟩ := h1
  -- the entry
  unfold oocEntryItems at u2
  obtain ⟨d1, d2, d3, d4, -⟩ := u2
  have hent : ExecReach arch.profile s1 (fun s2 => ∃ g', CS a 0 (q + 56) true s (off core) g'
      (.w64 (.stk (q + 48)) (regOf st.vm 10).toBitVec :: .w64 (.ctx 0x78) (HL.flatPtr .stack) ::
        frameG a q 0#64 (load64 s.proc.mm.mem (a.stackBase.add (q + 16)))) s2 ∧
      AtCore a q g' (regOf st.vm) x.toNat st.vm.pc 0#64 st.vm.cu.toBitVec) := by
    krun h1.addrr z r15 rcx d1 => s2 h2
    krun h2.xorSelf z rcx d2 => s3 h3
    krun h3.push z rcx (q + 8) (e4.trans S.rsp) (Nat.zero_le _) (by omega) (by kclear) d3 => s4 h4
    krun h4.jmp z (off core) I.coreIn d4 => s5 h5
    have e15 : g.r15 + g.rcx = st.vm.cu.toBitVec := by
      rw [e5, e2, show s.cpu.gpr.r15 = _ from hb.2, BitVec.sub_add_cancel]
    refine ExecReach.refl ⟨_, h5.cast rfl rfl fun f hf => ?_,
      ⟨hostRegs_same e6 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, e3, by rw [hpc]; exact e1, rfl, e15⟩⟩
    unfold frameG at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> kmem
  refine X64Arch.OReach.trans (lift_exec hent) fun s2 h2 => ?_
  obtain ⟨g', h2, A⟩ := h2
  refine X64Arch.OReach.trans (core_run I S hsz hver hcfg (by decide) hS ht (fun hm => absurd hm (by decide)) rfl h2 A) fun s3 h3 => ?_
  have hr := replay_eq prog sys toks st (hver ▸ ht)
  revert h3 hr
  cases runToks prog sys toks st with
  | cont st' =>
    rintro ⟨HL', cu', rd', -, -, hcu', h3⟩ hr
    obtain ⟨kD, Rd⟩ := ready_of I S 0#64 (load64 s.proc.mm.mem (a.stackBase.add (q + 16)))
    obtain ⟨bE, hem⟩ := Rd.epil
    exact lift_exec ((ooc_haltRel Rd.place Rd.entry Rd.ctx Rd.halt h3 rfl hcu' (fun i hi => regOf_num st'.vm hi) Rd.biasLt Rd.epiIn
      hem).mono fun s4 h4 => ⟨_, _, hr, h4⟩)
  | halt code vm => exact fun h3 hr => X64Arch.OReach.refl ⟨_, _, hr, h3⟩
  | contSpan => exact fun h3 => h3.elim
  | haltSpan => exact fun h3 => h3.elim

/-! ## A slice that is replayed -/

/-- The call of a slice's cold replay. -/
def deoptSite (x pc cost deoptS core : UInt32) : List Item :=
  argItems x pc cost ++ [.rel [0xE8#8] (if pc < 0x400000 && cost < 1024 then deoptS else core)]

theorem code_gt (hwf : AbiWf a) {K : Nat} (h1 : 5 ≤ K) (h2 : K < a.codeLen) : 1 < (a.codeBase.add K).toNat := by
  have h := X64HostOracle.span_add_toNat (sp := a.codeSpan) hwf.codeCanon (i := K) (Nat.le_of_lt h2)
  have e : (a.codeBase.add K).toNat = a.codeBase.toNat + K := h
  omega

/-- **From the end of a deopt run to compiled code.** -/
theorem back_live (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) (hwf : AbiWf a) {HL HL' : HostLayout}
    {q K : Nat} {st st' : PackedIrState} (S : Start arch.profile ver cfg a img vmE bias ret thunk HL q st s)
    (hsz : 11 ≤ st.vm.regs.size) {len : Nat} (hran : Ran st st' len) (hflat : HL'.flatPtr = HL.flatPtr) (hK : K < img.size)
    {rf cu rd : BitVec 64} {rest : Nat} {s1 : State} (hcu : cu = st'.vm.cu.toBitVec - BitVec.ofNat 64 rest)
    (h : Cold ver cfg arch.profile a img (q + 16)
      (frameG a q (a.codeBase.add K) (load64 s.proc.mm.mem (a.stackBase.add (q + 16)))) s HL'
      st'.vm.mem (regOf st'.vm) st'.vm.pc (a.codeBase.add K) rf cu rd (off (lid n 9)) s1) :
    ExecReach arch.profile s1 (Live arch.profile a img ver cfg vmE bias ret thunk K st' rest) := by
  obtain ⟨kD, C⟩ := I.at_
  have P := S.place
  have htop := P.top
  refine (back_run P C I.biasLt hK (List.mem_cons_self : Fact.w64 (.stk (q + 8)) _ ∈ _) h).mono fun t ht => ?_
  obtain ⟨F, hc, f32, fG⟩ := ht
  have z := P.runIn h.env
  have hw := hc.wrote
  have he := hc.env z
  have hg := hc.gpr
  have hM := h.mem.of_wrote P h.env hw
  have hI := S.inv
  have hHF : HL'.flatPtr = (a.site vmE bias ret thunk).arena.regionPtr := hflat.trans hI.flat
  have hst := hwf.stack_lt
  have hrs : s.cpu.gpr.get rsp = a.stackBase.add (q + 16) := S.rsp
  have w : ∀ d, (a.stackBase.add (q + 16)).add d = a.stackBase.add (q + 16 + d) := fun d => addr_add_add _ _ _
  have hdD := hwf.stackRoom
  have fact : ∀ {o : Nat} {v : BitVec 64}, Fact.w64 (.stk o) v ∈ F → load64 t.proc.mm.mem (a.stackBase.add o) = v :=
    fun hf => (hc.held _ hf).2
  have g0 := fact (fG (.w64 (.stk (q + 16)) _) (List.mem_cons_of_mem _ List.mem_cons_self) fun o ho => by
    cases ho; show q + 16 + 8 ≤ q + 16 + 32; omega)
  have g8 := fact (fG (.w64 (.stk (q + 24)) _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) fun o ho => by
    cases ho; show q + 24 + 8 ≤ q + 16 + 32; omega)
  have s8 : load64 s.proc.mm.mem (a.stackBase.add (q + 24)) = a.ctx := (S.held (.w64 (.stk (q + 24)) a.ctx) (by kmem)).2
  have hMI : MemInv ver cfg arch.profile.feat (oracleEnv a) HL' (a.site vmE bias ret thunk) (entryTop a) st' t := by
    refine hI.reframe (by rw [hg]; exact hrs.symm) ?_ he.ac (hc.df.trans h.df) he.shstk (envOk_of_hostEnv hwf he) hran.frames
      ?_ ?_ ?_ ?_ (hw.perm h.codeR) (fun rid => (extLayout_flat hran.layout rid).2) hHF hM.serv hM.mapped hM.tables hM.tramp
    · rw [hg]
      show topOf (HL'.flatPtr .stack) bias (regOf st'.vm 10) = _
      rw [hHF]; rfl
    · rw [hrs]; exact g0
    · rw [hrs, w]; exact g8.trans s8.symm
    · rw [hrs, w]; exact fact f32
    · intro x h1 h2 h3
      rw [hrs, addr_add_toNat _ _ (by omega)] at h1
      have h2' : x.toNat < a.stackBase.toNat + (a.stackDepth - 264) + 272 := h2
      refine (hw.frame.read x fun hz => ?_).trans (h.keep x (by omega) (by omega) h3)
      have hcs := hwf.ctx_stack_nat
      unfold Zone at hz
      omega
  refine ⟨⟨⟨he.tf, by rw [hran.size]; exact hsz, fun i => ?_⟩, ?_⟩, ⟨hc.rip, he.loaded⟩, HL', hMI⟩
  · rw [hg, regOf_num st'.vm (by omega)]
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  · rw [hg]
    exact h.regs.r15.trans hcu

/-- **A slice's cold replay.** The host stands at the call with `cost` units of the block's debit outstanding, all of which the
    guest has. Behind the call the guest has run the words and the host holds what is left of the debit; or the guest
    halted at one of the words and the host is back in the C caller. -/
theorem deopt_run (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) {oocS oocW deoptS : UInt32}
    (N : EntriesAt img off oocS oocW deoptS core) (hwf : AbiWf a) (himg : img.size ≤ a.codeLen) {k : Nat} {st : PackedIrState}
    {x pc cost : UInt32} (h : Live arch.profile a img ver cfg vmE bias ret thunk k st cost.toNat s)
    (hc : ItemsAt img off k (deoptSite x pc cost deoptS core)) (hK : k + itemsLen (deoptSite x pc cost deoptS core) < img.size)
    (hpc : st.vm.pc = pc.toNat) {prog : PackedIrProg} (hver : prog.version = ver) (hcfg : prog.cfg = cfg) {toks : List Token}
    (hS : StreamAt img (off pool) toks (off pool + dict + x.toNat)) (ht : ∀ t ∈ toks, ColdTok ver t)
    (hlen : toks.length ≤ cost.toNat) (hfund : (cost.toNat : Int) ≤ st.vm.cu.toInt) :
    X64Arch.OReach arch H s (fun s' => match runToks prog sys toks st with
      | .cont st' => Live arch.profile a img ver cfg vmE bias ret thunk (k + itemsLen (deoptSite x pc cost deoptS core)) st'
          (cost.toNat - toks.length) s'
      | .halt code vm => HaltRel a code vm s'
      | _ => False) := by
  obtain ⟨HL, q, S⟩ := start_of_live hwf himg h
  obtain ⟨hb, hat, -⟩ := h
  have hsz : 11 ≤ st.vm.regs.size := hb.1.2.1
  have z : RunIn arch.profile a img (q + 56) s := S.place.runIn S.env
  have h0 := CS.start (lo := 0) (c := true) z hat.1 S.held
  obtain ⟨c1, c2⟩ := itemsAt_append.mp hc
  obtain ⟨u1, u2⟩ := itemsAt_append.mp N.deopt
  have eK : k + itemsLen (deoptSite x pc cost deoptS core) = k + itemsLen (argItems x pc cost) + 5 := by
    unfold deoptSite; rw [itemsLen_append, Nat.add_assoc]; rfl
  rw [eK] at hK ⊢
  generalize hKe : k + itemsLen (argItems x pc cost) + 5 = K at hK
  have hmd := code_gt hwf (K := K) (by omega) (by omega)
  have hmd1 : a.codeBase.add K ≠ 1#64 := fun e => by rw [e] at hmd; exact absurd hmd (by decide)
  have hent : ExecReach arch.profile s (fun s2 => ∃ g', CS a 0 (q + 56) true s (off core) g'
      (.w64 (.stk (q + 48)) (regOf st.vm 10).toBitVec :: .w64 (.ctx 0x78) (HL.flatPtr .stack) ::
        frameG a q (a.codeBase.add K) (load64 s.proc.mm.mem (a.stackBase.add (q + 16)))) s2 ∧
      AtCore a q g' (regOf st.vm) x.toNat st.vm.pc (BitVec.ofNat 64 cost.toNat) (st.vm.cu.toBitVec - BitVec.ofNat 64 cost.toNat)) := by
    have sub : ∀ f ∈ Fact.w64 (.stk (q + 48)) (regOf st.vm 10).toBitVec :: .w64 (.ctx 0x78) (HL.flatPtr .stack) ::
        frameG a q (a.codeBase.add K) (load64 s.proc.mm.mem (a.stackBase.add (q + 16))),
        f ∈ Fact.w64 (.stk (q + 8)) (a.codeBase.add K) :: .w64 (.stk (q + 48)) (regOf st.vm 10).toBitVec ::
          .w64 (.ctx 0x78) (HL.flatPtr .stack) :: [.w64 (.stk (q + 16)) (load64 s.proc.mm.mem (a.stackBase.add (q + 16))),
            .w64 (.stk (q + 24)) a.ctx] := fun f hf => by
      unfold frameG at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> kmem
    refine ExecReach.trans (args_run z h0 c1) fun s1 h1 => ?_
    by_cases hp : (pc < 0x400000 && cost < 1024) = true
    · rw [ite_eq_left hp] at h1 c2
      krun h1.call z (off deoptS) (q + 8) S.rsp (Nat.zero_le _) (by omega) (by kclear) N.dIn c2.1 => s2 h2
      rw [hKe] at h2
      refine ExecReach.trans (unpack_run z h2 hp rfl u1) fun s3 h3 => ?_
      krun h3.jmp z (off core) I.coreIn u2.1 => s4 h4
      exact ExecReach.refl ⟨_, h4.cast rfl rfl sub,
        ⟨hostRegs_same (boundary_regs hb) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by rw [hpc], rfl, hb.2⟩⟩
    · rw [ite_eq_right hp] at h1 c2
      krun h1.call z (off core) (q + 8) S.rsp (Nat.zero_le _) (by omega) (by kclear) I.coreIn c2.1 => s2 h2
      rw [hKe] at h2
      exact ExecReach.refl ⟨_, h2.cast rfl rfl sub,
        ⟨hostRegs_same (boundary_regs hb) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by rw [hpc], rfl, hb.2⟩⟩
  refine X64Arch.OReach.trans (lift_exec hent) fun s2 h2 => ?_
  obtain ⟨g', h2, A⟩ := h2
  refine X64Arch.OReach.trans (core_run I S hsz hver hcfg hmd1 hS ht (fun _ => by omega)
    (by unfold backCu; rw [ite_eq_left hmd, BitVec.sub_add_cancel]) h2 A) fun s3 h3 => ?_
  revert h3
  cases hr : runToks prog sys toks st with
  | cont st' =>
    rintro ⟨HL', cu', rd', hflat, hk, hcu', h3⟩
    rw [ite_eq_left hmd] at h3
    refine lift_exec (back_live I hwf S hsz (runToks_ran sys (hver ▸ ht) hr) hflat hK ?_ h3)
    rw [← hcu']
    unfold backCu leftRf
    rw [ite_eq_left hmd, ite_eq_left hmd, BitVec.ofNat_sub_ofNat_of_le _ _ (by have := cost.toNat_lt; omega) hlen,
      BitVec.add_sub_cancel]
  | halt code vm => exact fun h3 => X64Arch.OReach.refl h3
  | contSpan => exact fun h3 => h3.elim
  | haltSpan => exact fun h3 => h3.elim

#trjitt_verify_axioms core_run
#trjitt_verify_axioms ooc_run
#trjitt_verify_axioms back_live
#trjitt_verify_axioms deopt_run

end

end Trjitt.Backend.X64ColdSim
