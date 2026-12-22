import Trjitt.Backend.X64ColdMem

/-!
# Guest stores in the cold stepper

The store helper may call the host to serve a copy-on-write region, so the step runs on the oracle machine
and the layout behind it is another one. In a deopt run the refund is on the meter while the host looks.
-/

namespace Trjitt.Backend.X64ColdSim

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy hiding HostEnv
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64OpSimAlu32.RegInsn
open Trjitt.Backend.X64OpSimSlow (LoadsAt StoresAt)
open Trjitt.Backend.X64Lazy (memLoadWidth memStoreWidth)
open Trjitt.Backend.X64RunKit (FlagInsn)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

section

variable {ver : Version} {cfg : AgaveConfig} {prof : Profile} {a : X64Abi} {img : ByteArray} {p : Nat} {G : List Fact}
  {E : State} {HL HL' : HostLayout} {m : GuestMem} {R : Nat → UInt64} {pc : Nat} {md rf cu rd : BitVec 64} {s s1 s2 : State}
  {off : UInt32 → Nat} {n k0 kD k : Nat} {pool tl ts epi : UInt32} {mid : Option X64ColdMidConfig} {dict bias : Nat}

/-! ## The meter around the call -/

/-- `cmp r8, 1; jbe +3; op r15, r9`. -/
theorem bump_run {lo hi : Nat} {c : Bool} {s0 : State} (z : RunIn prof a img hi s0) {g : Gprs} {F : List Fact}
    (h : CS a lo hi c s0 k g F s) (op : X64AluOp) (hop : op ≠ .cmp) (hl : (alu64rr op r15 r9).length = 3) (h8 : g.r8 = md)
    {rest : List Item} (hc : ItemsAt img off k
      ([.ins (alu64ri32 .cmp r8 1), .ins (jccRel8 .be (Int8.ofInt ((3 : Nat) : Int))), .ins (alu64rr op r15 r9)] ++ rest))
    (hin : k + (alu64ri32 .cmp r8 1).length + 2 + 3 < img.size) :
    ExecReach prof s (fun s' => CS a lo hi c s0 (k + (alu64ri32 .cmp r8 1).length + 2 + 3)
      { g with r15 := if 1 < md.toNat then evalX64Alu op g.r15 g.r9 else g.r15 } F s' ∧ s'.proc = s.proc) := by
  obtain ⟨c1, c2, c3, -⟩ := hc
  have f := flag_mode_be (prof := prof) (g := g) h8
  have hb := h.code z c1
  rw [← h.rip] at hb
  refine ExecReach.step (f s h.tf h.gpr hb) fun s1 hs => ?_
  have hs1 := hs.base
  rw [h.rip, addr_add_add, h.gpr] at hs1
  have h1 := h.of_stateAt hs1
  have hb2 : BytesAt prof.feat s1 s1.cpu.rip (jccRel8 .be (Int8.ofInt ((3 : Nat) : Int))) := by rw [h1.rip]; exact h1.code z c2
  have hrip2 : s1.cpu.rip.add 2 = a.codeBase.add (k + (alu64ri32 .cmp r8 1).length + 2) := by rw [h1.rip]; exact addr_add_add _ _ _
  have hex := rel8_exact a.codeBase (k + (alu64ri32 .cmp r8 1).length + 2) 3 (by decide)
  have step := step_jccRel8 prof s1 .be (Int8.ofInt ((3 : Nat) : Int)) h1.tf (fun _ => by
    rw [hrip2, hex]; exact code_canon z hin) hb2
  have hflag : ({ s1.cpu.rflags with rf := false } : Rflags).cond X64Cond.be.code = decide (md.toNat ≤ 1) := by
    rw [← hs.flags]; rfl
  dsimp only at step
  rw [hflag, hrip2, hex, h1.gpr] at step
  by_cases hm : 1 < md.toNat
  · rw [decide_eq_false (by omega)] at step
    rw [ite_eq_left hm]
    refine ExecReach.step step fun s2 h2 => ?_
    have h2' := h1.of_stateAt h2
    refine ExecReach.of_steps ((h2'.insnP z (X64OpSimAlu32.iAlu64rr prof op hop r15 r9) trivial c3).mono fun s3 ⟨h3, e3⟩ =>
      ⟨h3.cast ?_ rfl fun _ hf => hf, e3.trans (h2.proc_eq.trans hs1.proc_eq)⟩)
    show _ + (alu64rr op r15 r9).length = _
    rw [hl]
  · rw [decide_eq_true (by omega)] at step
    rw [ite_eq_right hm]
    exact ExecReach.of_steps (step.mono fun s2 h2 => ⟨h1.of_stateAt h2, h2.proc_eq.trans hs1.proc_eq⟩)

/-! ## The write -/

/-- **A guest write keeps the invariant**: it lies in memory the layout owns, which is apart from the
    context, the native stack and the code. -/
theorem Cold.wroteGuest (P : ColdPlace a p) (hG : StackFacts p G) {m' : GuestMem} {t : State}
    (h : Cold ver cfg prof a img p G E HL m R pc md rf cu rd k s) {sp : HostSpan} {o : Nat} {bs : List Byte}
    (hown : HL.Owns m sp) (hw : X64StoreFaultGuest.WroteIn s t sp o bs) (hm' : GuestMapped ver prof.feat (oracleEnv a) HL m' t)
    (hflat : ∀ rid, (getRegion m' rid).data.size = (getRegion m rid).data.size)
    (hext : m'.extRegions.size = m.extRegions.size) {k' : Nat} (hrip : t.cpu.rip = a.codeBase.add k')
    (hgpr : t.cpu.gpr = s.cpu.gpr) (htf : t.cpu.rflags.tf = false) (hac : t.cpu.rflags.ac = false)
    (hdf : t.cpu.rflags.df = false) (hss : t.thread.shstk = none) :
    Cold ver cfg prof a img p G E HL m' R pc md rf cu rd k' t := by
  have hwf := P.wf
  have ho := envOk_of_hostEnv hwf h.env
  have hna := ho.noalias
  have hcan := h.mem.mapped.owned_canon sp hown
  obtain ⟨dc, ds, dk⟩ := h.mem.mapped.owned_sep sp hown
  have ho' := hw.envOk ho
  have hst := hwf.stack_lt
  have stk : ∀ i, i < a.stackDepth + 8 → t.proc.mm.mem.readByte (a.stackBase.add i) = s.proc.mm.mem.readByte (a.stackBase.add i) :=
    fun i hi => hw.other hna hcan ho.stack_canon ds i hi
  have cod : ∀ i, i < a.codeLen → t.proc.mm.mem.readByte (a.codeBase.add i) = s.proc.mm.mem.readByte (a.codeBase.add i) :=
    fun i hi => hw.other hna hcan ho.code_canon dk i hi
  have ctx : ∀ o, o + 8 ≤ 0x118 → load64 t.proc.mm.mem (a.ctx.add o) = load64 s.proc.mm.mem (a.ctx.add o) :=
    fun o hi => hw.field64 ho hcan dc o hi
  have hck := hw.check hna
  obtain ⟨t1, t2⟩ := X64OpSimMem.slow_of_wrote (top := topOff a) ho hw hcan dc (fun i _ h2 => stk i (by
    have h2' : i < a.stackDepth - 264 + 216 := h2; have := P.top; omega)) h.mem.tables h.mem.tramp
  refine ⟨⟨h.env.imgFits, fun i hi => ?_, ho'.noalias, ho'.ctx_read, ho'.ctx_write, ho'.stack_read, ho'.stack_write, htf, hac, hss⟩,
    fun i hi => ?_, hdf, hrip, by rw [hgpr]; exact h.regs, ?_, ⟨hm', h.mem.serv.frame hw.pkru hck hflat hext, t1, t2⟩, ?_⟩
  · obtain ⟨b1, b2, b3⟩ := h.env.loaded i hi
    exact ⟨b1, by rw [hw.pkru, hck]; exact b2, (cod i (by have := h.env.imgFits; omega)).trans b3⟩
  · obtain ⟨b1, b2⟩ := h.codeR i hi
    exact ⟨b1, by rw [hw.pkru, hck]; exact b2⟩
  · intro f hf
    obtain ⟨f1, f2⟩ := h.held f hf
    refine ⟨f1, ?_⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · exact (ctx 0x78 (by decide)).trans f2
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨o', v, rfl, _, o2⟩ := hG f hf
      have := P.top
      refine Eq.trans (X64HostOracle.rd64_congr fun i hi => ?_) f2
      show t.proc.mm.mem.readByte ((a.stackBase.add o').add i) = s.proc.mm.mem.readByte ((a.stackBase.add o').add i)
      rw [addr_add_add]
      exact stk _ (by omega)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
      have := List.mem_range.mp hi
      exact (ctx (8 * i) (by omega)).trans f2
  · intro x x1 x2 x3
    have e : x = a.stackBase.add (x.toNat - a.stackBase.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [addr_add_toNat _ _ (by omega)]; omega
    refine Eq.trans ?_ (h.keep x x1 x2 x3)
    rw [e]
    exact stk _ (by omega)

#trjitt_verify_axioms bump_run
#trjitt_verify_axioms Cold.wroteGuest

/-! ## The step -/

theorem lift_exec {arch : X64Arch} {env : HostEnv} {sys : SyscallHandler} {H : HostCallContract ver arch.profile env sys}
    {Q : State → Prop} (h : ExecReach arch.profile s Q) : X64Arch.OReach arch H s Q := X64OpSimSlow.oreach_of_exec h

theorem back_bump (md rf cu : BitVec 64) :
    (if 1 < md.toNat then backCu md rf cu - rf else backCu md rf cu) = cu := by
  unfold backCu
  split
  · rw [BitVec.add_sub_cancel]
  · rfl

/-- **A guest store** of the second operand. -/
theorem store_step {arch : X64Arch} {sys : SyscallHandler} (H : HostCallContract ver arch.profile (oracleEnv a) sys)
    (P : ColdPlace a p) (hE : EntryFrame a p E) (hG : StackFacts p G) (hGc : Fact.w64 (.stk (p + 8)) a.ctx ∈ G)
    (C : CoreAt img off n pool tl ts epi mid dict bias k0 kD) (hts : off ts < img.size)
    (hT : StoresAt arch H cfg img (off ts)) {rd rd' : BitVec 64}
    (h : Cold ver cfg arch.profile a img p G E HL m R pc md rf cu rd k s) {b : UInt8} {o : Int16} {w : MemWidth} {q : Nat} {f : Fields}
    (hW : WordAt img q f) (hop : f.opc &&& coldOpcMask = stTag w) (hfd : f.dst = b) (hfo : f.off = o) (hb : b.toNat < 11)
    (hs : (f.opc &&& coldFlagReg) ≠ 0 → f.src.toNat < 11) {v : UInt64} (hv : rhsOf R f = v)
    (hdec : AtDecode a p s off n (coldF HL G R) pc md rf cu rd' q f.opc s1) :
    X64Arch.OReach arch H s1 (fun s' => match m.storeWithCfg cfg w (coldAddr R b.toNat o) v with
      | some m' => ∃ HL', HL'.flatPtr = HL.flatPtr ∧ Cold ver cfg arch.profile a img p G E HL' m' R (pc + 1) md (payRf md rf)
          (payCu md cu) rd' (off (lid n 28)) s'
      | none => ∃ HL', HL'.flatPtr = HL.flatPtr ∧ Cold ver cfg arch.profile a img p G E HL' m R pc md (payRf md rf)
          (payCu md cu) rd' (off (lid n 15)) s') := by
  obtain ⟨g0, hc, L, hrdx, h10⟩ := hdec
  subst hfd hfo hv
  have z := P.runIn h.env
  have hroom := P.room
  have ht48 : 48 < (stTag w).toNat := by cases w <;> decide
  refine X64Arch.OReach.trans (lift_exec (mem_body z h.codeR C hW hc L (coldF_regs HL G R) hrdx h10 hb hs
    (Or.inl (by rw [hop]; exact ht48)) (x := (stItems w (lid n 15) ts, lid n 8)) (by rw [hop]; cases w <;> rfl))) ?_
  rintro s2 ⟨⟨kb, h2, hbody⟩, L2⟩
  have h12 : (decoded g0 R f).r12 = (R f.dst.toNat).toBitVec := rfl
  have h13 : (decoded g0 R f).r13 = (rhsOf R f).toBitVec := rfl
  have hbp : (decoded g0 R f).rbp = f.off.toBitVec.signExtend 64 := rfl
  have hva := coldAddr_bv R f.dst.toNat f.off
  generalize decoded g0 R f = g2 at h2 L2 h12 h13 hbp
  have hsplit : stItems w (lid n 15) ts ++ [jm (lid n 8)] =
      [Item.ins (mov64rr rax r12), .ins (alu64rr .add rax rbp), .ins (mov64rr rdx rax),
        .ins (Trjitt.Emit.X64Encoder.mov32ri rcx w.bytes.toUInt32), .ins (Trjitt.Emit.X64Encoder.mov32ri r14 w.bytes.toUInt32)] ++
      (([.ins (alu64ri32 .cmp r8 1), .ins (jccRel8 .be (Int8.ofInt ((3 : Nat) : Int))), .ins (alu64rr .add r15 r9)] ++
        ([.rel [0xE8#8] ts])) ++
      (([.ins (alu64ri32 .cmp r8 1), .ins (jccRel8 .be (Int8.ofInt ((3 : Nat) : Int))), .ins (alu64rr .sub r15 r9)] ++
        [.ins (test64rr rax rax), jc .e (lid n 15), .ins (memStoreWidth w rax 0 r13), jm (lid n 8)]))) := by
    simp only [stItems, List.cons_append, List.nil_append]
  rw [hsplit] at hbody
  obtain ⟨b1, hbody⟩ := itemsAt_append.mp hbody
  obtain ⟨b2, b3⟩ := itemsAt_append.mp hbody
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := b1
  have ea : ∀ op, itemsLen ([Item.ins (alu64ri32 .cmp r8 1), .ins (jccRel8 .be (Int8.ofInt ((3 : Nat) : Int))), .ins (alu64rr op r15 r9)]) =
      (alu64ri32 .cmp r8 1).length + 2 + (alu64rr op r15 r9).length := fun op => by
    simp only [itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len,
      show (jccRel8 .be (Int8.ofInt ((3 : Nat) : Int))).length = 2 from rfl]; omega
  have el3 : (alu64rr .add r15 r9).length = 3 := rfl
  have el4 : (alu64rr .sub r15 r9).length = 3 := rfl
  have hl5 : itemsLen [Item.ins (mov64rr rax r12), .ins (alu64rr .add rax rbp), .ins (mov64rr rdx rax),
        .ins (Trjitt.Emit.X64Encoder.mov32ri rcx w.bytes.toUInt32), .ins (Trjitt.Emit.X64Encoder.mov32ri r14 w.bytes.toUInt32)] =
      (mov64rr rax r12).length + (alu64rr .add rax rbp).length + (mov64rr rdx rax).length +
        (Trjitt.Emit.X64Encoder.mov32ri rcx w.bytes.toUInt32).length + (Trjitt.Emit.X64Encoder.mov32ri r14 w.bytes.toUInt32).length := by
    simp only [itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len]; omega
  rw [hl5] at b2 b3
  simp only [← Nat.add_assoc] at b2 b3
  -- up to the call
  have call : ExecReach arch.profile s2 (fun s8 => ∃ kr g8, CS a 0 (p + 40) true s (off ts) g8
      (.w64 (.stk (p - 16)) (a.codeBase.add kr) :: coldF HL G R) s8 ∧ kr < img.size ∧
      ItemsAt img off kr ([.ins (alu64ri32 .cmp r8 1), .ins (jccRel8 .be (Int8.ofInt ((3 : Nat) : Int))), .ins (alu64rr .sub r15 r9)] ++
        [.ins (test64rr rax rax), jc .e (lid n 15), .ins (memStoreWidth w rax 0 r13), jm (lid n 8)]) ∧
      g8.rax = (coldAddr R f.dst.toNat f.off).toBitVec ∧ g8.rcx = BitVec.ofNat 64 w.bytes.toNat ∧ g8.r13 = (rhsOf R f).toBitVec ∧
      LoopRegs a (p - 16) g8 pc md (payRf md rf) (backCu md (payRf md rf) (payCu md cu)) rd') := by
    krun h2.mov64rr z rax r12 c1 => s3 h3
    krun h3.addrr z rax rbp c2 => s4 h4
    rw [h12, hbp, ← hva] at h4
    krun h4.mov64rr z rdx rax c3 => s5 h5
    krun h5.mov32ri z rcx _ c4 => s6 h6
    krun h6.mov32ri z r14 _ c5 => s7 h7
    have hw : w.bytes.toUInt32.toBitVec.setWidth 64 = BitVec.ofNat 64 w.bytes.toNat := by cases w <;> decide
    rw [hw] at h7
    obtain ⟨b2a, b2b⟩ := itemsAt_append.mp b2
    rw [ea, el3] at b2b
    simp only [← Nat.add_assoc] at b2b
    have hin5 := b2b.1.1
    rw [List.length_map, List.length_append, show (le32i _).length = 4 from rfl] at hin5
    refine ExecReach.trans (bump_run z h7 .add (by decide) rfl L2.r8 (rest := [.rel [0xE8#8] ts]) b2
      (by have : [0xE8#8].length = 1 := rfl; omega)) fun s8 ⟨h8, _⟩ => ?_
    kit_norm at h8
    refine ExecReach.of_steps ((h8.call z (off ts) (p - 16) (L2.rsp.trans (by rw [show p - 16 + 8 = p - 8 by omega])) (Nat.zero_le _)
      (by omega) (coldF_low (by omega) hG) hts b2b.1).mono fun s9 h9 => ?_)
    rw [itemsLen_append, ea, el3, show itemsLen [Item.rel [0xE8#8] ts] = 5 from rfl] at b3
    simp only [← Nat.add_assoc] at b3
    have hin6 := b3.1.1
    rw [List.length_map] at hin6
    have hp3 : 0 < (alu64ri32 .cmp r8 1).length := by decide
    refine ⟨_, _, h9, by omega, b3, rfl, rfl, h13, L2.rbx, rfl, L2.rsi, L2.r8, L2.r9, ?_, L2.rdi⟩
    show (if 1 < md.toNat then evalX64Alu .add g2.r15 g2.r9 else g2.r15) = _
    rw [L2.r15, L2.r9]
    rfl
  refine X64Arch.OReach.trans (lift_exec call) ?_
  rintro s8 ⟨kr, g8, h8, hkin, hrest, hrax8, hrcx8, h138, L8⟩
  have A := h.atCall (w := w) (va := coldAddr R f.dst.toNat f.off) P hE hGc h8 (fun _ hf _ => hf) hkin L8.rsp hrax8 hrcx8
  refine X64Arch.OReach.trans (hT HL m s8 (p - 16) (topOff a) w _ (rhsOf R f) A.entry A.ready h8.rip A.raxV A.loaded A.mem.mapped
    A.mem.serv A.mem.tables) ?_
  rintro s9 ⟨HL', res, hr, ST, htab⟩
  have hm9 : ColdMem ver cfg arch.profile a HL' m s9 := ⟨ST.trans.mapped, ST.serv A.mem.serv, htab, hr.tramp A.mem.tramp⟩
  obtain ⟨h9, hrax, hk⟩ := h.back P hG h8 (fun f hf hx => List.mem_cons_of_mem _ hf)
    (fun i hi => List.mem_cons_of_mem _ (coldF_regs HL G R i hi)) L8 A.retA hr ST.flat hm9
  have h139 : s9.cpu.gpr.r13 = (rhsOf R f).toBitVec := (hk Trjitt.Emit.X64Encoder.r13 (by decide)).trans h138
  obtain ⟨r1, r2⟩ := itemsAt_append.mp hrest
  rw [ea, el4] at r2
  simp only [← Nat.add_assoc] at r2
  obtain ⟨c7, c8, c9, c10⟩ := r2
  have h15 := C.inside 15 (by decide) (by decide)
  have h8' := C.inside 8 (by decide) (by decide)
  have z0 : RunIn arch.profile a img 0 s9 := ⟨P.wf, h9.env, Nat.zero_le _⟩
  have z9 := P.runIn h9.env
  have hin7 := c7.1
  rw [List.length_map, show (test64rr rax rax).length = 3 from rfl] at hin7
  -- the meter back, with nothing written
  refine X64Arch.OReach.trans (lift_exec (bump_run z0 (CS.start (lo := 0) (c := false) z0 h9.rip h9.held) .sub (by decide) rfl
    h9.regs.r8 (rest := [.ins (test64rr rax rax), jc .e (lid n 15), .ins (memStoreWidth w rax 0 r13), jm (lid n 8)])
    hrest (by omega))) fun s10 ⟨h10', e10⟩ => ?_
  have h15v : (if 1 < md.toNat then evalX64Alu .sub s9.cpu.gpr.r15 s9.cpu.gpr.r9 else s9.cpu.gpr.r15) = payCu md cu := by
    rw [h9.regs.r15, h9.regs.r9]; exact back_bump _ _ _
  rw [h15v] at h10'
  have L9 : LoopRegs a (p - 8) { s9.cpu.gpr with r15 := payCu md cu } pc md (payRf md rf) (payCu md cu) rd' :=
    ⟨h9.regs.rbx, h9.regs.rsp, h9.regs.rsi, h9.regs.r8, h9.regs.r9, rfl, h9.regs.rdi⟩
  cases hst : m.storeWithCfg cfg w (coldAddr R f.dst.toNat f.off) (rhsOf R f) with
  | none =>
    have h0 := ST.trans.fault hst
    refine lift_exec (ExecReach.of_steps ((h10'.testJe_t z0 rax _ h15 c7 c8 (hrax.trans h0)).mono fun s11 h11 => ?_))
    exact ⟨HL', ST.flat, h9.of_cs P hG (h11.widen (hi := p + 40)).1 L9 (coldF_regs HL' G R) fun _ hf _ => hf⟩
  | some m' =>
    obtain ⟨sp, o', hres, S⟩ := X64OpSimMem.StoreSite.of_translated ST.trans hst
    have hne : ¬ res = 0#64 := (ST.trans.hit m' hst).1
    have f0 : FlagInsn arch.profile (test64rr rax rax) { s9.cpu.gpr with r15 := payCu md cu } .e false := by
      have f := X64OpSimDivMacro.flag_test arch.profile false (S := rax) (G := { s9.cpu.gpr with r15 := payCu md cu })
        (y := UInt64.ofBitVec res) hrax
      have hz : X64OpSimDivMacro.isZero false (UInt64.ofBitVec res) = false := by
        show (UInt64.ofBitVec res == 0) = false
        rw [beq_eq_false_iff_ne]
        intro e; exact hne (congrArg UInt64.toBitVec e)
      rw [hz] at f
      exact f
    refine X64Arch.OReach.trans (lift_exec (ExecReach.of_steps (h10'.testJccP z0 f0 h15 ⟨c7, c8, trivial⟩)))
      fun s11 ⟨h11, e11⟩ => ?_
    obtain ⟨h11w, hsame⟩ := h11.widen (lo := 0) (hi := p + 40) (c := true)
    have cold11 := h9.of_cs P hG h11w L9 (coldF_regs HL' G R) fun _ hf _ => hf
    have hperm := h11.wrote.perm S.perm
    have hcode := h11.code z0 c9
    have hgp := h11.gpr
    obtain ⟨mem, vec, cf, zf, is, fr, -⟩ := h11
    have hmem : mem = s11.proc.mm.mem := is.mem.symm
    subst hmem
    refine lift_exec (ExecReach.trans (ExecReach.of_steps (X64OpSimMem.step_storeW is w rax 0 r13 ⟨Addr.add sp.base o', w.bytes.toNat⟩ 0 hcode hperm
      (Nat.le_of_eq (Nat.zero_add _)) (by
        rw [add0]
        show s9.cpu.gpr.rax = _
        rw [show s9.cpu.gpr.rax = res from hrax, hres]; exact (addr_add_zero _).symm))) fun s12 is12 => ?_)
    have hsb : (Addr.add (⟨Addr.add sp.base o', w.bytes.toNat⟩ : HostSpan).base 0) = Addr.add sp.base o' := addr_add_zero _
    have hval : toBytesLE ((({ s9.cpu.gpr with r15 := payCu md cu } : Gprs).get r13).setWidth (8 * w.bytes.toNat)) w.bytes.toNat =
        toBytesLE (rhsOf R f).toBitVec w.bytes.toNat := by
      show toBytesLE (s9.cpu.gpr.r13.setWidth _) _ = _
      rw [h139]; exact X64OpSimMem.storeBytes_eq w _
    have hwm : s12.proc.mm.mem = writeBytes s11.proc.mm.mem (Addr.add sp.base o') (toBytesLE (rhsOf R f).toBitVec w.bytes.toNat) := by
      rw [is12.mem]; dsimp only; rw [hval, hsb]
    have hpk11 := is.pkru
    have hw : X64StoreFaultGuest.WroteIn s11 s12 sp o' (toBytesLE (rhsOf R f).toBitVec w.bytes.toNat) :=
      ⟨hwm, is12.pkru.trans hpk11.symm, by rw [zellicX86_toBytesLE_length]; exact S.fits⟩
    have hmem9 : s11.proc.mm.mem = s9.proc.mm.mem := congrArg (·.mm.mem) (e11.trans e10)
    have hm12 : GuestMapped ver arch.profile.feat (oracleEnv a) HL' m' s12 :=
      S.done s12 (by rw [hwm, hmem9]) (hw.pkru.trans h11w.wrote.pkru)
    have cold12 := cold11.wroteGuest P hG S.owns hw hm12 (fun rid => (S.lay rid).1) S.exts (k' := kr +
        (alu64ri32 .cmp r8 1).length + 2 + 3 + (test64rr rax rax).length + 6 + (memStoreWidth w rax 0 r13).length)
      (by rw [is12.rip]; exact addr_add_add _ _ _) (is12.gpr.trans hgp.symm) is12.tf is12.ac
      (is12.df.trans h9.df) is12.shstk
    refine ExecReach.trans (ExecReach.of_steps ((cold12.run P).goto (P.runIn cold12.env) h8' c10)) fun s13 h13' => ?_
    have L12 := cold12.regs
    exact (next_run (P.runIn cold12.env) C.next h13').mono fun s14 h14' => ⟨HL', ST.flat, cold12.of_next P hG
      ⟨_, _, h14', ⟨L12.rbx, L12.rsp, (congrArg (· + 1#64) L12.rsi).trans (succ_pc pc), L12.r8, L12.r9, L12.r15, L12.rdi⟩,
        coldF_regs HL' G R, fun _ hf _ => hf⟩⟩

#trjitt_verify_axioms store_step

end

end Trjitt.Backend.X64ColdSim
