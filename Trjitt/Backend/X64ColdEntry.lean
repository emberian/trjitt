import Trjitt.Backend.X64ColdSim

/-!
# Into the cold stepper and back

`enter_run` takes a host that stands at the stepper with the guest registers live into the loop invariant.
`back_run` takes the end of a deopt run to its return address, with the guest registers live again.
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
open Trjitt.Backend.X64HostOracle (GuestMapped HostLayout)
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64RunKit (FlagInsn)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

section

variable {ver : Version} {cfg : AgaveConfig} {prof : Profile} {a : X64Abi} {img : ByteArray} {p : Nat} {G : List Fact}
  {HL : HostLayout} {m : GuestMem} {R : Nat → UInt64} {md rf cu : BitVec 64} {s0 s : State}
  {off : UInt32 → Nat} {n k0 kD : Nat} {pool tl ts epi : UInt32} {mid : Option X64ColdMidConfig} {dict bias : Nat}

/-- A tracked run from outside that has put the guest registers in the context ends in the loop invariant. -/
theorem Cold.enter (P : ColdPlace a p) (he : HostEnv prof a img s0) (hR : X86SpanPerm prof.feat s0 a.codeSpan .read)
    (hdf : s0.cpu.rflags.df = false) (hM : ColdMem ver cfg prof a HL m s0) {k pc : Nat} {rd : BitVec 64} {g : Gprs}
    {F : List Fact} (hc : CS a 0 (p + 40) true s0 k g F s) (L : LoopRegs a (p - 8) g pc md rf cu rd)
    (hF : ∀ f ∈ coldF HL G R, f ∈ F) : Cold ver cfg prof a img p G s0 HL m R pc md rf cu rd k s := by
  have hw := hc.wrote
  refine ⟨hc.env (P.runIn he), hw.perm hR, hc.df.trans hdf, hc.rip, by rw [hc.gpr]; exact L, hc.held.sub hF,
    hM.of_wrote P he hw, fun x h1 h2 h3 => hw.frame.read x fun hz => ?_⟩
  have hcs := P.wf.ctx_stack_nat
  unfold Zone at hz
  omega

/-- The words of a frame the stepper relies on: the mode, the return address of the activation, the context. -/
def frameG (a : X64Abi) (q : Nat) (md v0 : BitVec 64) : List Fact :=
  [.w64 (.stk (q + 8)) md, .w64 (.stk (q + 16)) v0, .w64 (.stk (q + 24)) a.ctx]

/-- What the host holds at the stepper's label: the guest registers, the stream offset, the pc and the refund. -/
structure AtCore (a : X64Abi) (q : Nat) (g : Gprs) (R : Nat → UInt64) (x pc : Nat) (rf cu : BitVec 64) : Prop where
  regs : ∀ i : Fin 10, g.get (hostReg i) = (R i.val).toBitVec
  rsp  : g.rsp = a.stackBase.add (q + 8)
  rax  : g.rax = BitVec.ofNat 64 x
  rdx  : g.rdx = BitVec.ofNat 64 pc
  rcx  : g.rcx = rf
  r15  : g.r15 = cu

/-- The spill sequence, up to the word of guest `r10`. -/
def spillA : List Item :=
  [.ins (Trjitt.Emit.X64Encoder.push64 rax), .ins (mov64rm rax rsp (frameOffCtx + 16)), .ins (mov64mr rax 0 rbx),
   .ins (mov64mr rax 8 rdi), .ins (mov64mr rax 16 rsi), .ins (mov64mr rax 24 r8), .ins (mov64mr rax 32 r9),
   .ins (mov64mr rax 40 r10), .ins (mov64mr rax 48 r11), .ins (mov64mr rax 56 r12), .ins (mov64mr rax 64 r13),
   .ins (mov64mr rax 72 r14), .ins (mov64rm r8 rsp (frameOffGuestR10 + 16)), .ins (mov64mr rax 80 r8)]

def spillB (pool : UInt32) : List Item :=
  [.ins (mov64rr rbx rax), .ins (Trjitt.Emit.X64Encoder.pop64 rdi), .rel [0x48#8, 0x8D#8, 0x05#8] pool,
   .ins (alu64rr .add rdi rax), .ins (mov64rr rsi rdx), .ins (mov64rr r9 rcx), .ins (mov64rm r8 rsp 0)]

theorem spill_split (pool : UInt32) : spillItems pool = spillA ++ spillB pool := rfl

/-- The words the spill leaves: `R` in the context, the pushed offset, and what it started with. -/
def spillF (a : X64Abi) (q : Nat) (R : Nat → UInt64) (md v0 sp w : BitVec 64) : List Fact :=
  .w64 (.stk q) w :: .w64 (.ctx 0x78) sp :: (frameG a q md v0 ++ ctxRegs R)

theorem spillA_run {q : Nat} (z : RunIn prof a img (q + 56) s0) {k : Nat} (hc : ItemsAt img off k spillA) {g : Gprs}
    {v0 sp : BitVec 64} (hregs : ∀ i : Fin 10, g.get (hostReg i) = (R i.val).toBitVec) (h1 : g.rsp = a.stackBase.add (q + 8))
    (h : CS a 0 (q + 56) true s0 k g (.w64 (.stk (q + 48)) (R 10).toBitVec :: .w64 (.ctx 0x78) sp :: frameG a q md v0) s) :
    ExecReach prof s (CS a 0 (q + 56) true s0 (k + itemsLen spillA)
      { g with rax := a.ctx, r8 := (R 10).toBitVec, rsp := a.stackBase.add q } (spillF a q R md v0 sp g.rax)) := by
  have hz := z.hi
  have r0 : g.rbx = (R 0).toBitVec := hregs 0
  have r1 : g.rdi = (R 1).toBitVec := hregs 1
  have r2 : g.rsi = (R 2).toBitVec := hregs 2
  have r3 : g.r8 = (R 3).toBitVec := hregs 3
  have r4 : g.r9 = (R 4).toBitVec := hregs 4
  have r5 : g.r10 = (R 5).toBitVec := hregs 5
  have r6 : g.r11 = (R 6).toBitVec := hregs 6
  have r7 : g.r12 = (R 7).toBitVec := hregs 7
  have r8' : g.r13 = (R 8).toBitVec := hregs 8
  have r9' : g.r14 = (R 9).toBitVec := hregs 9
  unfold spillA at hc
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, -⟩ := hc
  unfold frameG at h
  have ek : ∀ (d : Nat) (i : Int32), i.toBitVec.signExtend 64 = BitVec.ofNat 64 d →
      a.ctx + i.toBitVec.signExtend 64 = (Loc.ctx d).addr a := fun d i hd => by rw [hd]; rfl
  krun h.push z rax q h1 (Nat.zero_le _) (by omega) (by kclear) c1 => s1 h1
  krun h1.load z rax rsp (frameOffCtx + 16) (.stk (q + 24)) _ (by kmem) (eas 24) c2 => s2 h2
  krun h2.store z rax 0 rbx (.ctx 0) (by show _ ≤ 2328; omega) ⟨rfl, Or.inl (by omega)⟩ (by kclear) (ek 0 _ (by decide)) c3 => s3 h3
  krun h3.store z rax 8 rdi (.ctx 8) (by show _ ≤ 2328; omega) ⟨rfl, Or.inl (by omega)⟩ (by kclear) (ek 8 _ (by decide)) c4 => s4 h4
  krun h4.store z rax 16 rsi (.ctx 16) (by show _ ≤ 2328; omega) ⟨rfl, Or.inl (by omega)⟩ (by kclear) (ek 16 _ (by decide)) c5 => s5 h5
  krun h5.store z rax 24 r8 (.ctx 24) (by show _ ≤ 2328; omega) ⟨rfl, Or.inl (by omega)⟩ (by kclear) (ek 24 _ (by decide)) c6 => s6 h6
  krun h6.store z rax 32 r9 (.ctx 32) (by show _ ≤ 2328; omega) ⟨rfl, Or.inl (by omega)⟩ (by kclear) (ek 32 _ (by decide)) c7 => s7 h7
  krun h7.store z rax 40 r10 (.ctx 40) (by show _ ≤ 2328; omega) ⟨rfl, Or.inl (by omega)⟩ (by kclear) (ek 40 _ (by decide)) c8 => s8 h8
  krun h8.store z rax 48 r11 (.ctx 48) (by show _ ≤ 2328; omega) ⟨rfl, Or.inl (by omega)⟩ (by kclear) (ek 48 _ (by decide)) c9 => s9 h9
  krun h9.store z rax 56 r12 (.ctx 56) (by show _ ≤ 2328; omega) ⟨rfl, Or.inl (by omega)⟩ (by kclear) (ek 56 _ (by decide)) c10 => s10 h10
  krun h10.store z rax 64 r13 (.ctx 64) (by show _ ≤ 2328; omega) ⟨rfl, Or.inl (by omega)⟩ (by kclear) (ek 64 _ (by decide)) c11 => s11 h11
  krun h11.store z rax 72 r14 (.ctx 72) (by show _ ≤ 2328; omega) ⟨rfl, Or.inl (by omega)⟩ (by kclear) (ek 72 _ (by decide)) c12 => s12 h12
  krun h12.load z r8 rsp (frameOffGuestR10 + 16) (.stk (q + 48)) _ (by kmem) (eas 48) c13 => s13 h13
  krun h13.store z rax 80 r8 (.ctx 80) (by show _ ≤ 2328; omega) ⟨rfl, Or.inl (by omega)⟩ (by kclear) (ek 80 _ (by decide)) c14 => s14 h14
  rw [r0, r1, r2, r3, r4, r5, r6, r7, r8', r9'] at h14
  refine ExecReach.refl (h14.cast (by unfold spillA; klen) (by rw [← r0, ← r1, ← r2, ← r4, ← r5, ← r6, ← r7, ← r8', ← r9']) fun f hf => ?_)
  unfold spillF frameG ctxRegs at hf
  simp only [List.cons_append, List.nil_append, List.mem_cons] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | hf
  · kmem
  · kmem
  · kmem
  · kmem
  · kmem
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    have hi' := List.mem_range.mp hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> kmem

theorem dict_bv {dict : Nat} (h : dict < 2 ^ 31) : (dict.toUInt32.toBitVec.setWidth 64 : BitVec 64) = BitVec.ofNat 64 dict := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  show dict % 2 ^ 32 % 2 ^ 64 = _
  omega

/-- **Entry.** From the stepper's label to its loop head. The frame lies at `q + 16`. -/
theorem enter_run {q : Nat} (z : RunIn prof a img (q + 56) s0) (C : CoreAt img off n pool tl ts epi mid dict bias k0 kD)
    (hpool : off pool < img.size) (hdict : dict < 2 ^ 31) {g : Gprs} {v0 sp : BitVec 64} {x pc : Nat}
    (h : CS a 0 (q + 56) true s0 k0 g (.w64 (.stk (q + 48)) (R 10).toBitVec :: .w64 (.ctx 0x78) sp :: frameG a q md v0) s)
    (A : AtCore a q g R x pc rf cu) (hmd : md ≠ 1#64) :
    ExecReach prof s (fun s' => ∃ g', CS a 0 (q + 56) true s0 (off (lid n 0)) g'
        (.w64 (.ctx 0x78) sp :: (frameG a q md v0 ++ ctxRegs R)) s' ∧
      LoopRegs a (q + 8) g' pc md rf cu (a.codeBase.add (off pool + dict + x))) := by
  obtain ⟨hregs, h1, h2, h3, h4, h5⟩ := A
  have hS := C.spill
  have hE := C.entry
  have hl0 := C.l0
  rw [spill_split] at hS hE hl0
  obtain ⟨hS1, hS2⟩ := itemsAt_append.mp hS
  unfold entryItems at hE
  unfold spillB at hS2
  obtain ⟨c15, c16, c17, c18, c19, c20, c21, -⟩ := hS2
  obtain ⟨d1, d2, d3, d4, d5, -⟩ := hE
  refine ExecReach.trans (spillA_run z hS1 hregs h1 h) fun s14 h14 => ?_
  have mp : Fact.w64 (.stk q) g.rax ∈ spillF a q R md v0 sp g.rax := List.mem_cons_self
  have mm : Fact.w64 (.stk (q + 8)) md ∈ spillF a q R md v0 sp g.rax :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self))
  have sub : ∀ f ∈ Fact.w64 (.ctx 0x78) sp :: (frameG a q md v0 ++ ctxRegs R), f ∈ spillF a q R md v0 sp g.rax := fun f hf =>
    List.mem_cons_of_mem _ hf
  generalize spillF a q R md v0 sp g.rax = F at h14 mp mm sub
  krun h14.mov64rr z rbx rax c15 => s15 h15
  krun h15.pop z rdi q _ mp rfl c16 => s16 h16
  krun h16.leaRax z (off pool) hpool c17 => s17 h17
  krun h17.addrr z rdi rax c18 => s18 h18
  krun h18.mov64rr z rsi rdx c19 => s19 h19
  krun h19.mov64rr z r9 rcx c20 => s20 h20
  krun h20.load z r8 rsp 0 (.stk (q + 8)) md mm (eas 0) c21 => s21 h21
  have h21' := h21.cast (k' := k0 + itemsLen (spillA ++ spillB pool))
    (by rw [itemsLen_append]; generalize itemsLen spillA = A; unfold spillB; klen) rfl fun _ hf => hf
  krun h21'.mov64rr z rdx rdi d1 => s22 h22
  have f : ∀ g' : Gprs, g'.get r8 = md → FlagInsn prof (alu64ri32 .cmp r8 1) g' .e false := fun g' hg => by
    have := flag_mode_e (prof := prof) hg
    rwa [show (md == 1#64) = false by simpa using hmd] at this
  kruns ExecReach.of_steps (h22.testF z (f _ rfl) (C.inside 26 (by decide) (by decide)) ⟨d2, d3, trivial⟩) => s23 h23
  krun h23.mov32ri z rax dict.toUInt32 d4 => s24 h24
  krun h24.addrr z rdi rax d5 => s25 h25
  refine ExecReach.refl ⟨_, h25.cast (by rw [hl0]; generalize itemsLen (spillA ++ spillB pool) = A; unfold entryItems; klen) rfl sub, ⟨rfl, rfl, h3, rfl, h4, h5, ?_⟩⟩
  show g.rax + a.codeBase.add (off pool) + (dict.toUInt32.toBitVec.setWidth 64) = _
  rw [dict_bv hdict, h2, BitVec.add_comm (BitVec.ofNat 64 x)]
  exact (congrArg (· + BitVec.ofNat 64 dict) (addr_add_add _ _ _)).trans
    ((addr_add_add _ _ _).trans (congrArg a.codeBase.add (by omega)))

#trjitt_verify_axioms enter_run

/-! ## The return of a deopt run -/

/-- The end label of a deopt run. -/
theorem retCode_of (C : CoreAt img off n pool tl ts epi mid dict bias k0 kD) :
    ItemsAt img off (off (lid n 9)) (reloadItems bias ++ [Item.ins Trjitt.Emit.X64Encoder.ret]) := by
  obtain ⟨c, h⟩ := C.halt
  rw [haltL_front] at h
  obtain ⟨-, h⟩ := segl h
  exact (seg h).1

/-- **Back.** From the end label of a deopt run to the return address `K` its mode word is. -/
theorem back_run (P : ColdPlace a p) (C : CoreAt img off n pool tl ts epi mid dict bias k0 kD) (hb : bias < 2 ^ 31)
    {K : Nat} (hK : K < img.size) (hGm : Fact.w64 (.stk (p - 8)) (a.codeBase.add K) ∈ G) {pc : Nat} {rd : BitVec 64}
    (h : Cold ver cfg prof a img p G s0 HL m R pc md rf cu rd (off (lid n 9)) s) :
    ExecReach prof s (fun s' => ∃ F, CS a 0 (p + 40) true s K
      { reloaded s.cpu.gpr R (HL.flatPtr .stack) bias with rsp := a.stackBase.add p } F s' ∧
      Fact.w64 (.stk (p + 32)) (R 10).toBitVec ∈ F ∧
      ∀ f ∈ G, (∀ o, f.loc = .stk o → o + f.len ≤ p + 32) → f ∈ F) := by
  have z := P.runIn h.env
  have hr := P.room
  obtain ⟨c1, c2, -⟩ := itemsAt_append.mp (retCode_of C)
  refine ExecReach.trans (reload_run z (h.run P) hb (coldF_regs HL G R) List.mem_cons_self h.regs.rbx h.regs.rsp
    (by omega) (by omega) c1) fun s1 h1 => ?_
  have e40 : p - 8 + 40 = p + 32 := by omega
  have e8 : p - 8 + 8 = p := by omega
  rw [e40] at h1
  have hG' : ∀ f ∈ G, (∀ o, f.loc = .stk o → o + f.len ≤ p + 32) →
      f ∈ Fact.w64 (.stk (p + 32)) (R 10).toBitVec :: OffS (p + 32) (coldF HL G R) := fun f hf ho => by
    refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _ hf), ?_⟩)
    cases hl : f.loc with
    | ctx o => rfl
    | stk o => exact decide_eq_true (Or.inl (ho o hl))
  have hrsp : (reloaded s.cpu.gpr R (HL.flatPtr .stack) bias).get rsp = a.stackBase.add (p - 8) := h.regs.rsp
  refine ExecReach.of_steps ((h1.ret z (p - 8) K (hG' _ hGm fun o ho => by cases ho; show p - 8 + 8 ≤ _; omega) hrsp hK
    c2).mono fun s2 h2 => ⟨_, h2.cast rfl (by rw [e8]; rfl) fun _ hf => hf, List.mem_cons_self, hG'⟩)

#trjitt_verify_axioms back_run

end

end Trjitt.Backend.X64ColdSim
