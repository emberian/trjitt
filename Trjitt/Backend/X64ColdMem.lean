import Trjitt.Backend.X64ColdHalt
import Trjitt.Backend.X64OpSimSlow

/-!
# Guest memory in the cold stepper

A load or store calls the shared translation helper, whose contract (`LoadsAt`, `StoresAt`) keeps the
native frame, every register but `rax` and `ctx.regs`. `Cold.back` rebuilds the loop invariant from it.
`load_step` and `store_step` then do the access, or go to the access-violation label.
-/

namespace Trjitt.Backend.X64ColdSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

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

/-! ## Around the helper call -/

/-- The guest address of an access. -/
def coldAddr (R : Nat → UInt64) (b : Nat) (o : Int16) : UInt64 := R b + sextInt64 o.toInt

theorem coldAddr_bv (R : Nat → UInt64) (b : Nat) (o : Int16) :
    (coldAddr R b o).toBitVec = (R b).toBitVec + o.toBitVec.signExtend 64 := by
  unfold coldAddr
  rw [UInt64.toBitVec_add]
  rfl

/-- At the helper's first instruction, one return address below the mode word. -/
structure AtCall (ver : Version) (cfg : AgaveConfig) (prof : Profile) (a : X64Abi) (img : ByteArray) (p : Nat)
    (E : State) (HL : HostLayout) (m : GuestMem) (kr : Nat) (w : MemWidth) (va : UInt64) (s1 : State)
    (policy : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  entry  : Entry prof.feat (oracleEnv a) s1 (p - 16) w.bytes.toNat
  ready  : CallbackReady prof.feat (oracleEnv a) (p - 16) (topOff a) s1
  raxV   : s1.cpu.gpr.get rax = va.toBitVec
  retA   : rd64 s1.proc.mm.mem (Addr.add a.stackBase (p - 16)) = Addr.add a.codeBase kr
  loaded : CodeBuf.LoadedX64 prof.feat s1 a.codeBase img
  mem    : ColdMem ver cfg prof a HL m s1 policy

/-- **The invariant behind the helper.** `Cold` with the registers of the call site: the helper returned
    `res`, moved `rsp` back and kept the rest. -/
theorem Cold.back {policy : HostLayout → GuestMem → Prop} (P : ColdPlace a p) (hG : StackFacts p G)
    (h : Cold ver cfg prof a img p G E HL m R pc md rf cu rd k s policy) {g : Gprs} {F : List Fact} {k1 kr : Nat}
    (hc : CS a 0 (p + 40) true s k1 g F s1) (hF : Stable (coldF HL G R) F) (hR : RegFacts R F) {md' rf' cu' rd' : BitVec 64}
    {pc' : Nat} (L : LoopRegs a (p - 16) g pc' md' rf' cu' rd')
    (hret : rd64 s1.proc.mm.mem (Addr.add a.stackBase (p - 16)) = Addr.add a.codeBase kr) {res : BitVec 64}
    (hr : Returned prof.feat (oracleEnv a) (p - 16) (topOff a) s1 res s2)
    (hm : ColdMem ver cfg prof a HL' m s2 policy) :
    Cold ver cfg prof a img p G E HL' m R pc' md' rf' cu' rd' kr s2 policy ∧
      s2.cpu.gpr.get rax = res ∧ Keep [rax, rsp] g s2.cpu.gpr := by
  have z := P.runIn h.env
  have hwf := P.wf
  have htop := P.top
  have hroom := P.room
  have hst := hwf.stack_lt
  have hcl := hwf.codeCanon
  have hpk : s2.cpu.pkru = s1.cpu.pkru := hr.pkru
  have h1 := hc.env z
  have hg := hc.gpr
  have hk : Keep [rax, rsp] g s2.cpu.gpr := by rw [← hg]; exact hr.keep
  -- a stack byte from the return address up
  have stk : ∀ o, p - 16 ≤ o → o < a.stackDepth + 8 → (o < topOff a + 56 ∨ topOff a + 216 ≤ o) →
      s2.proc.mm.mem.readByte (a.stackBase.add o) = s1.proc.mm.mem.readByte (a.stackBase.add o) := by
    intro o o1 o2 o3
    have e : (a.stackBase.add o).toNat = a.stackBase.toNat + o := addr_add_toNat _ _ (by omega)
    refine hr.frames _ (by show a.stackBase.toNat + (p - 16) ≤ _; rw [e]; omega)
      (by show _ < a.stackBase.toNat + (a.stackDepth + 8); rw [e]; omega) fun ht => ?_
    have t1 : a.stackBase.toNat + topOff a + 56 ≤ (a.stackBase.add o).toNat := ht.1
    have t2 : (a.stackBase.add o).toNat < a.stackBase.toNat + topOff a + 216 := ht.2
    rw [e] at t1 t2
    omega
  refine ⟨⟨⟨h1.imgFits, fun i hi => ?_, hr.env_ok.noalias, hr.env_ok.ctx_read, hr.env_ok.ctx_write, hr.env_ok.stack_read,
    hr.env_ok.stack_write, hr.tf, hr.ac, hr.shstk⟩, fun i hi => ?_, hr.df, hr.rip.trans hret, ?_, ?_, hm, ?_⟩, hr.rax, hk⟩
  · obtain ⟨b1, b2, b3⟩ := h1.loaded i hi
    obtain ⟨c1, c2⟩ := hr.code i (by show i < a.codeLen; have := h1.imgFits; omega)
    exact ⟨b1, by rw [hpk]; exact (congrArg Option.isNone (c2 _ _ _)).trans b2, c1.trans b3⟩
  · obtain ⟨b1, b2⟩ := (hc.wrote.perm h.codeR) i hi
    obtain ⟨c1, c2⟩ := hr.code i hi
    exact ⟨b1, by rw [hpk]; exact (c2 _ _ _).trans b2⟩
  · have hsp : s2.cpu.gpr.get rsp = a.stackBase.add (p - 8) := by
      refine hr.rsp.trans ?_
      show a.stackBase.add (p - 16 + 8) = _
      rw [show p - 16 + 8 = p - 8 by omega]
    obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := L
    exact ⟨(hk Trjitt.Emit.X64Encoder.rbx (by decide)).trans l1, hsp, (hk Trjitt.Emit.X64Encoder.rsi (by decide)).trans l3,
      (hk Trjitt.Emit.X64Encoder.r8 (by decide)).trans l4, (hk Trjitt.Emit.X64Encoder.r9 (by decide)).trans l5,
      (hk Trjitt.Emit.X64Encoder.r15 (by decide)).trans l6, (hk Trjitt.Emit.X64Encoder.rdi (by decide)).trans l7⟩
  · intro f hf
    have hheld := hc.held
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨by show 0x78 + 8 ≤ 2328; omega, hm.mapped.flat_ptr .stack⟩
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨o, v, rfl, o1, o2⟩ := hG f hf
      obtain ⟨f1, f2⟩ := hheld _ (hF _ (List.mem_cons_of_mem _ (List.mem_append_left _ hf)) fun o ho => by cases ho)
      refine ⟨f1, Eq.trans ?_ f2⟩
      refine X64HostOracle.rd64_congr fun i hi => ?_
      show s2.proc.mm.mem.readByte ((a.stackBase.add o).add i) = s1.proc.mm.mem.readByte ((a.stackBase.add o).add i)
      rw [addr_add_add]
      exact stk _ (by omega) (by omega) (Or.inl (by show _ < a.stackDepth - 264 + 56; omega))
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
      have hi' := List.mem_range.mp hi
      obtain ⟨f1, f2⟩ := hheld _ (hR i hi')
      exact ⟨f1, (hr.regs i hi').trans f2⟩
  · intro x x1 x2 x3
    have hcs := hwf.ctx_stack_nat
    refine Eq.trans (hr.frames x (by show a.stackBase.toNat + (p - 16) ≤ _; omega) x2 x3) ?_
    refine (hc.wrote.frame.read x fun hz => ?_).trans (h.keep x x1 x2 x3)
    unfold Zone at hz
    omega


theorem coldF_low (hp : 16 ≤ p) (hG : StackFacts p G) : Clear 8 (.stk (p - 16)) (coldF HL G R) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · trivial
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨o', v, rfl, h1, _⟩ := hG f hf
    exact Or.inr (by show p - 16 + 8 ≤ o'; omega)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf; trivial

/-- The entry of a translation helper, from a tracked run that has just called it. -/
theorem Cold.atCall {policy : HostLayout → GuestMem → Prop} (P : ColdPlace a p) (hE : EntryFrame a p E) (hGc : Fact.w64 (.stk (p + 8)) a.ctx ∈ G)
    (h : Cold ver cfg prof a img p G E HL m R pc md rf cu rd k s policy) {g : Gprs} {F : List Fact} {k1 kr : Nat} {w : MemWidth}
    {va : UInt64} (hc : CS a 0 (p + 40) true s k1 g (.w64 (.stk (p - 16)) (a.codeBase.add kr) :: F) s1) (hF : Stable (coldF HL G R) F)
    (hkr : kr < img.size) (hrsp : g.rsp = a.stackBase.add (p - 16)) (hrax : g.rax = va.toBitVec)
    (hrcx : g.rcx = BitVec.ofNat 64 w.bytes.toNat) : AtCall ver cfg prof a img p E HL m kr w va s1 policy := by
  have z := P.runIn h.env
  have hwf := P.wf
  have htop := P.top
  have hroom := P.room
  have h1 := hc.env z
  have ho := envOk_of_hostEnv hwf h1
  have hg := hc.gpr
  have hret : rd64 s1.proc.mm.mem (Addr.add a.stackBase (p - 16)) = a.codeBase.add kr := (hc.held _ List.mem_cons_self).2
  have hmem := h.mem.of_wrote P h.env hc.wrote
  have hctx := (hc.held _ (List.mem_cons_of_mem _ (hF _ (List.mem_cons_of_mem _ (List.mem_append_left _ hGc))
    fun o ho => by cases ho))).2
  have hent : load64 s1.proc.mm.mem (a.stackBase.add (p + 48)) = a.frameBase :=
    (zone_stack hwf hc.wrote (by omega) (by omega)).trans ((h.word P (by omega) (by omega) (by omega)).trans hE.entry)
  refine ⟨⟨h1.tf, h1.ac, hc.df.trans h.df, h1.shstk, by rw [hg]; exact hrsp, by omega, by show p - 16 + 72 ≤ a.stackDepth + 8; omega,
    ?_, by rw [hg]; exact hrcx, by cases w <;> decide, by cases w <;> decide, ?_, ho⟩, ⟨?_, by show p - 16 + 16 ≤ a.stackDepth - 264; omega,
    by show a.stackDepth - 264 + 272 ≤ a.stackDepth + 8; omega, ?_, hmem.tramp⟩, by rw [hg]; exact hrax, hret, h1.loaded, hmem⟩
  · show rd64 s1.proc.mm.mem (a.stackBase.add (p - 16 + 24)) = a.ctx
    rw [show p - 16 + 24 = p + 8 by omega]; exact hctx
  · show Addr.canonical prof.feat.la57 (rd64 s1.proc.mm.mem (Addr.add a.stackBase (p - 16))) = true
    rw [hret]; exact code_canon z hkr
  · show (a.stackBase.toNat + (p - 16)) % 16 = 0
    have := P.align; omega
  · show rd64 s1.proc.mm.mem (a.stackBase.add (p - 16 + 64)) = a.stackBase.add (a.stackDepth - 264)
    rw [show p - 16 + 64 = p + 48 by omega]; exact hent

/-- A run that wrote nothing is a run with any zone. -/
theorem _root_.Trjitt.Backend.X64CallKit.CS.widen {lo hi : Nat} {c : Bool} {s0 : State} {g : Gprs} {F : List Fact}
    (h : CS a 0 0 false s0 k g F s) : CS a lo hi c s0 k g F s ∧
      ∀ x : Addr, s.proc.mm.mem.readByte x = s0.proc.mm.mem.readByte x := by
  have hz : ∀ x, ¬ Zone a 0 0 false x := fun x hx => by
    unfold Zone at hx
    rcases hx with hx | hx
    · omega
    · exact absurd hx.1 (by decide)
  have hw := h.wrote
  obtain ⟨mem, vec, cf, zf, is, fr, hF⟩ := h
  exact ⟨⟨mem, vec, cf, zf, is, fr.mono fun x hx => absurd hx (hz x), hF⟩, fun x => hw.frame.read x (hz x)⟩

/-- A load of guest data into `r12`. -/
theorem _root_.Trjitt.Backend.X64CallKit.CS.loadGuest {lo hi : Nat} {c : Bool} {s0 : State} {g : Gprs} {F : List Fact}
    (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (w : MemWidth) {res : Addr}
    (hperm : X86SpanPerm prof.feat s ⟨res, w.bytes.toNat⟩ .read) (hrax : g.rax = res)
    (hc : CodeBuf.SliceAt img k ((memLoadWidth w r12 rax 0).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (memLoadWidth w r12 rax 0).length)
      (g.set r12 ((ofBytesLE (8 * w.bytes.toNat) (readBytes s.proc.mm.mem res w.bytes.toNat)).setWidth 64)) F) := by
  refine h.reg fun mem _ _ _ is => (X64OpSimMem.step_loadW is w r12 rax 0 ⟨res, w.bytes.toNat⟩ 0 (h.code z hc) hperm
    (Nat.le_of_eq (Nat.zero_add _)) (by rw [add0]; exact hrax.trans (addr_add_zero _).symm)).mono fun s' ⟨_, h'⟩ => ?_
  have hm : mem = s.proc.mm.mem := is.mem.symm
  subst hm
  have e : (Addr.add (⟨res, w.bytes.toNat⟩ : HostSpan).base 0) = res := addr_add_zero _
  rw [e, addr_add_add] at h'
  exact ⟨_, _, _, h'⟩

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

theorem back_bump (md rf cu : BitVec 64) :
    (if 1 < md.toNat then backCu md rf cu - rf else backCu md rf cu) = cu := by
  unfold backCu
  split
  · rw [BitVec.add_sub_cancel]
  · rfl

/-- **A guest load** into the destination register. With the meter below 0 the host may refuse a lazy-read load, whatever the guest does. -/
theorem load_step {policy : HostLayout → GuestMem → Prop} {arch : X64Arch} {sys : SyscallHandler}
    (H : HostCallContract ver arch.profile (oracleEnv a) sys policy)
    (P : ColdPlace a p) (hE : EntryFrame a p E) (hG : StackFacts p G) (hGc : Fact.w64 (.stk (p + 8)) a.ctx ∈ G)
    (C : CoreAt img off n pool tl ts epi mid dict bias k0 kD) (htl : off tl < img.size)
    (hT : LoadsAt arch H cfg img (off tl)) {rd rd' : BitVec 64}
    (h : Cold ver cfg arch.profile a img p G E HL m R pc md rf cu rd k s policy) {d b : UInt8} {o : Int16} {w : MemWidth} {q : Nat}
    (hW : WordAt img q ⟨ldxTag w ||| coldFlagReg, d, b, o, 0⟩) (hd : d.toNat < 11) (hb : b.toNat < 11)
    (hdec : AtDecode a p s off n (coldF HL G R) pc md rf cu rd' q (ldxTag w ||| coldFlagReg) s1) :
    X64Arch.OReach arch H s1 (fun s' => (match m.loadWithCfg cfg w (coldAddr R b.toNat o) with
      | some v => ∃ HL', HL'.flatPtr = HL.flatPtr ∧ Cold ver cfg arch.profile a img p G E HL' m (upd R d.toNat v) (pc + 1)
          md (payRf md rf) (payCu md cu) rd' (off (lid n 28)) s' policy
      | none => ∃ HL', HL'.flatPtr = HL.flatPtr ∧ Cold ver cfg arch.profile a img p G E HL' m R pc md (payRf md rf)
          (payCu md cu) rd' (off (lid n 14)) s' policy) ∨
      ((backCu md (payRf md rf) (payCu md cu)).toInt < 0 ∧ ∃ HL', HL'.flatPtr = HL.flatPtr ∧
        Cold ver cfg arch.profile a img p G E HL' m R pc md (payRf md rf) (payCu md cu) rd' (off (lid n 14)) s' policy)) := by
  have lift : ∀ {s0 : State} {Q : State → Prop}, ExecReach arch.profile s0 Q →
      X64Arch.OReach arch H s0 Q := X64OpSimSlow.oreach_of_exec
  obtain ⟨g0, hc, L, hrdx, h10⟩ := hdec
  have z := P.runIn h.env
  have hroom := P.room
  have ht : (ldxTag w ||| coldFlagReg) &&& coldOpcMask = ldxTag w ∧ 48 < (ldxTag w).toNat ∧
      ((ldxTag w ||| coldFlagReg) &&& coldFlagReg) ≠ 0 := by cases w <;> decide
  refine X64Arch.OReach.trans (lift (mem_body z h.codeR C hW hc L (coldF_regs HL G R) hrdx h10 hd (fun _ => hb)
    (Or.inl (by show 48 < ((ldxTag w ||| coldFlagReg) &&& coldOpcMask).toNat; rw [ht.1]; exact ht.2.1))
    (x := (ldxItems w (lid n 14) tl, lid n 7)) (by
      show memFind _ _ _ _ _ _ _ ((ldxTag w ||| coldFlagReg) &&& coldOpcMask) = _
      rw [ht.1]; cases w <;> rfl))) ?_
  rintro s2 ⟨⟨kb, h2, hbody⟩, L2⟩
  have hsplit : ldxItems w (lid n 14) tl ++ [jm (lid n 7)] =
      [.ins (mov64rr rax r13), .ins (alu64rr .add rax rbp), .ins (mov64rr rdx rax), .ins (mov32ri rcx w.bytes.toUInt32),
       .ins (mov32ri r14 w.bytes.toUInt32)] ++
      (([.ins (alu64ri32 .cmp r8 1), .ins (jccRel8 .be (Int8.ofInt ((3 : Nat) : Int))), .ins (alu64rr .add x64Cu r9)] ++ [.rel [0xE8#8] tl]) ++
       ([.ins (alu64ri32 .cmp r8 1), .ins (jccRel8 .be (Int8.ofInt ((3 : Nat) : Int))), .ins (alu64rr .sub x64Cu r9)] ++
        [.ins (test64rr rax rax), jc .e (lid n 14), .ins (X64Lazy.memLoadWidth w r12 rax 0), jm (lid n 7)])) := by
    simp only [ldxItems, List.cons_append, List.nil_append]
  rw [hsplit] at hbody
  obtain ⟨b1, b23⟩ := itemsAt_append.mp hbody
  obtain ⟨b2, b3⟩ := itemsAt_append.mp b23
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := b1
  have ea : (alu64rr .add x64Cu r9).length = 3 ∧ (alu64rr .sub x64Cu r9).length = 3 := ⟨rfl, rfl⟩
  have el3 : itemsLen [.ins (alu64ri32 .cmp r8 1), .ins (jccRel8 .be (Int8.ofInt ((3 : Nat) : Int))), .ins (alu64rr .add x64Cu r9)] =
      (alu64ri32 .cmp r8 1).length + 2 + 3 := by
    simp only [itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len, ea.1]; rfl
  have el4 : itemsLen [.ins (alu64ri32 .cmp r8 1), .ins (jccRel8 .be (Int8.ofInt ((3 : Nat) : Int))), .ins (alu64rr .sub x64Cu r9)] =
      (alu64ri32 .cmp r8 1).length + 2 + 3 := by
    simp only [itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len, ea.2]; rfl
  have hl5 : itemsLen [.ins (mov64rr rax r13), .ins (alu64rr .add rax rbp), .ins (mov64rr rdx rax), .ins (mov32ri rcx w.bytes.toUInt32),
      .ins (mov32ri r14 w.bytes.toUInt32)] =
      (mov64rr rax r13).length + (alu64rr .add rax rbp).length + (mov64rr rdx rax).length +
      (Trjitt.Emit.X64Encoder.mov32ri rcx w.bytes.toUInt32).length + (Trjitt.Emit.X64Encoder.mov32ri r14 w.bytes.toUInt32).length := by
    simp only [itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len]; omega
  rw [hl5] at b2 b3
  simp only [← Nat.add_assoc] at b2 b3
  have h13 : (decoded g0 R ⟨ldxTag w ||| coldFlagReg, d, b, o, 0⟩).r13 = (R b.toNat).toBitVec := by
    show (rhsOf R _).toBitVec = _
    unfold rhsOf
    rw [ite_eq_right (by simpa using ht.2.2)]
  have hva := coldAddr_bv R b.toNat o
  generalize hg2 : decoded g0 R ⟨ldxTag w ||| coldFlagReg, d, b, o, 0⟩ = g2 at h2 L2 h13
  have h11 : g2.r11 = BitVec.ofNat 64 d.toNat := by rw [← hg2]; rfl
  have hbp : g2.rbp = o.toBitVec.signExtend 64 := by rw [← hg2]; rfl
  have hcall : ExecReach arch.profile s2 (fun s8 => ∃ kr g8,
      CS a 0 (p + 40) true s (off tl) g8
        (.w64 (.stk (p - 16)) (a.codeBase.add kr) :: coldF HL G R) s8 ∧ kr < img.size ∧
      ItemsAt img off kr ([.ins (alu64ri32 .cmp r8 1), .ins (jccRel8 .be (Int8.ofInt ((3 : Nat) : Int))), .ins (alu64rr .sub x64Cu r9)] ++
        [.ins (test64rr rax rax), jc .e (lid n 14), .ins (X64Lazy.memLoadWidth w r12 rax 0), jm (lid n 7)]) ∧
      g8.rax = (coldAddr R b.toNat o).toBitVec ∧
      g8.rcx = BitVec.ofNat 64 w.bytes.toNat ∧
      g8.r11 = BitVec.ofNat 64 d.toNat ∧
      LoopRegs a (p - 16) g8 pc md (payRf md rf) (backCu md (payRf md rf) (payCu md cu)) rd') := by
    krun h2.mov64rr z rax r13 c1 => s3 h3
    krun h3.addrr z rax rbp c2 => s4 h4
    rw [h13, hbp, ← hva] at h4
    krun h4.mov64rr z rdx rax c3 => s5 h5
    krun h5.mov32ri z rcx _ c4 => s6 h6
    krun h6.mov32ri z r14 _ c5 => s7 h7
    have hw : w.bytes.toUInt32.toBitVec.setWidth 64 = BitVec.ofNat 64 w.bytes.toNat := by cases w <;> decide
    rw [hw] at h7
    obtain ⟨b2a, b2b⟩ := itemsAt_append.mp b2
    rw [el3] at b2b
    simp only [← Nat.add_assoc] at b2b
    have hin5 := b2b.1.1
    rw [List.length_map, List.length_append, show (le32i _).length = 4 from rfl] at hin5
    refine ExecReach.trans (bump_run z h7 .add (by decide) rfl L2.r8 (rest := [.rel [0xE8#8] tl]) b2
      (by have : [0xE8#8].length = 1 := rfl; omega)) fun s8 ⟨h8, _⟩ => ?_
    kit_norm at h8
    refine ExecReach.of_steps ((h8.call z (off tl) (p - 16) (L2.rsp.trans (by rw [show p - 16 + 8 = p - 8 by omega]))
      (Nat.zero_le _) (by omega) (coldF_low (by omega) hG) htl b2b.1).mono fun s9 h9 => ?_)
    rw [itemsLen_append, el3, show itemsLen [Item.rel [0xE8#8] tl] = 5 from rfl] at b3
    simp only [← Nat.add_assoc] at b3
    have hin6 := b3.1.1
    rw [List.length_map] at hin6
    have hp3 : 0 < (alu64ri32 .cmp r8 1).length := by decide
    refine ⟨_, _, h9, by omega, b3, rfl, rfl, h11, L2.rbx, rfl, L2.rsi, L2.r8, L2.r9, ?_, L2.rdi⟩
    show (if 1 < md.toNat then evalX64Alu .add g2.r15 g2.r9 else g2.r15) = _
    rw [L2.r15, L2.r9]
    rfl
  refine X64Arch.OReach.trans (lift hcall) ?_
  rintro s8 ⟨kr, g8, h8, hkin, hrest, hrax8, hrcx8, h118, L8⟩
  have A := h.atCall (w := w) (va := coldAddr R b.toNat o) P hE hGc h8 (fun _ hf _ => hf) hkin L8.rsp hrax8 hrcx8
  refine X64Arch.OReach.trans (hT.scalar HL m s8 (p - 16) (topOff a) w _ (by omega)
    A.entry A.ready h8.rip A.raxV A.loaded A.mem.mapped A.mem.serv) ?_
  rintro s9 ⟨HL', res, hr, -, -, hflat, hserv', hm', htab', hout⟩
  have hm9 : ColdMem ver cfg arch.profile a HL' m s9 policy :=
    ⟨hm', hserv', htab' A.mem.tables, hr.tramp A.mem.tramp⟩
  obtain ⟨h9, hrax, hk⟩ := h.back (HL' := HL') P hG h8 (fun f hf hx => List.mem_cons_of_mem _ hf)
    (fun i hi => List.mem_cons_of_mem _ (coldF_regs HL G R i hi)) L8 A.retA hr hm9
  obtain ⟨r1, r2⟩ := itemsAt_append.mp hrest
  rw [el4] at r2
  simp only [← Nat.add_assoc] at r2
  obtain ⟨c7, c8, c9, c10⟩ := r2
  have h14 := C.inside 14 (by decide) (by decide)
  have h7' := C.inside 7 (by decide) (by decide)
  have z0 : RunIn arch.profile a img 0 s9 := ⟨P.wf, h9.env, Nat.zero_le _⟩
  have hin7 := c7.1
  rw [List.length_map, show (test64rr rax rax).length = 3 from rfl] at hin7
  refine X64Arch.OReach.trans (lift (bump_run z0 (CS.start (lo := 0) (c := false) z0 h9.rip h9.held) .sub (by decide) rfl
    h9.regs.r8 (rest := [.ins (test64rr rax rax), jc .e (lid n 14), .ins (X64Lazy.memLoadWidth w r12 rax 0), jm (lid n 7)])
    hrest (by omega))) fun s10 ⟨h10', e10⟩ => ?_
  have h15v : (if 1 < md.toNat then evalX64Alu .sub s9.cpu.gpr.r15 s9.cpu.gpr.r9 else s9.cpu.gpr.r15) = payCu md cu := by
    rw [h9.regs.r15, h9.regs.r9]; exact back_bump _ _ _
  rw [h15v] at h10'
  have L9 : LoopRegs a (p - 8) { s9.cpu.gpr with r15 := payCu md cu } pc md (payRf md rf) (payCu md cu) rd' :=
    ⟨h9.regs.rbx, h9.regs.rsp, h9.regs.rsi, h9.regs.r8, h9.regs.r9, rfl, h9.regs.rdi⟩
  have fault : res = 0 → ExecReach arch.profile s10 (fun s' => ∃ HL', HL'.flatPtr = HL.flatPtr ∧
      Cold ver cfg arch.profile a img p G E HL' m R pc md (payRf md rf) (payCu md cu) rd' (off (lid n 14)) s' policy) := fun h0 => by
    refine ExecReach.of_steps ((h10'.testJe_t z0 rax _ h14 c7 c8 (hrax.trans h0)).mono fun s11 h11 => ?_)
    exact ⟨HL', hflat, h9.of_cs P hG (h11.widen (hi := p + 40)).1 L9 (coldF_regs HL' G R) fun _ hf _ => hf⟩
  rcases hout with hout | ⟨h0, hlow⟩
  rotate_left
  · refine lift ((fault h0).mono fun s' h' => .inr ⟨?_, h'⟩)
    rwa [show s8.cpu.gpr.get Trjitt.Emit.X64Encoder.r15 = backCu md (payRf md rf) (payCu md cu) from by rw [h8.gpr]; exact L8.r15] at hlow
  refine X64Arch.OReach.mono ?_ fun s' h' => .inl h'
  have LT := hout
  cases hv : m.loadWithCfg cfg w (coldAddr R b.toNat o) with
  | none => exact lift (fault (LT.fault hv))
  | some v =>
    obtain ⟨hne, hperm, hval⟩ := LT.hit v hv
    refine lift (ExecReach.trans (ExecReach.of_steps (h10'.testJe_f z0 rax _ h14 c7 c8 (by show ¬ s9.cpu.gpr.get rax = 0#64; rw [hrax]; exact hne))) fun s11 hq => ?_)
    obtain ⟨h11w, hsame⟩ := hq.widen (lo := 0) (hi := p + 40) (c := true)
    have hrd : readBytes s11.proc.mm.mem res w.bytes.toNat = readBytes s9.proc.mm.mem res w.bytes.toNat :=
      X64HostOracle.readBytes_congr fun i _ => hsame _
    refine ExecReach.step (h11w.loadGuest (P.runIn h9.env) w (res := res) (h11w.wrote.perm hperm) (show ({ s9.cpu.gpr with r15 := payCu md cu } : Gprs).get rax = res from hrax) c9) fun s12 h12 => ?_
    rw [hrd, hval] at h12
    refine ExecReach.trans (ExecReach.of_steps (h12.goto (P.runIn h9.env) h7' c10)) fun s13 h13 => ?_
    have h11'' : s9.cpu.gpr.r11 = BitVec.ofNat 64 d.toNat := (hk Trjitt.Emit.X64Encoder.r11 (by decide)).trans h118
    refine (finish_run (P.runIn h9.env) rfl C.next hd h13 ⟨L9.rbx, L9.rsp, L9.rsi, L9.r8, L9.r9, L9.r15, L9.rdi⟩ h11'' rfl (coldF_regs HL' G R)).mono fun s14 h14' => ⟨HL', hflat, h9.of_next P hG h14'⟩

#trjitt_verify_axioms bump_run
#trjitt_verify_axioms Cold.back
#trjitt_verify_axioms load_step

end
