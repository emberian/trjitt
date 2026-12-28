import Trjitt.Backend.X64ColdOpStep
import Trjitt.Backend.X64SysKit

/-!
# Halting in the cold stepper

The out-of-compute, division and access-violation paths report `Told`. If the adjusted
meter is negative, the C caller observes exhaustion with zero units and PC zero.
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
open Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64OpSimAlu32.RegInsn

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## The pieces of the halt block -/

structure HaltCode (img : ByteArray) (off : UInt32 → Nat) (n bias : Nat) (epi : UInt32) : Prop where
  ooc  : ItemsAt img off (off (lid n 10)) (leaveItems bias epi ExitCode.outOfCompute.toUInt32)
  z11  : ItemsAt img off (off (lid n 11)) [.ins (Trjitt.Emit.X64Encoder.mov32ri rax faultKindDivZero.toUInt32), jm (lid n 13)]
  z12  : ItemsAt img off (off (lid n 12)) [.ins (Trjitt.Emit.X64Encoder.mov32ri rax faultKindDivOverflow.toUInt32)]
  l13  : off (lid n 13) = off (lid n 12) + (Trjitt.Emit.X64Encoder.mov32ri rax faultKindDivOverflow.toUInt32).length
  div  : ∃ k kr, ItemsAt img off (off (lid n 13)) [.ins (mov32mr rbx ctxOffFaultKind rax), .ins (mov32mi rbx ctxOffFaultLen 0),
           .ins (alu64ri32 .cmp r8 1), jc .be (lid n k), .ins (alu64rr .add x64Cu r9)] ∧
         off (lid n k) = off (lid n 13) + kr ∧ kr = itemsLen [Item.ins (mov32mr rbx ctxOffFaultKind rax), .ins (mov32mi rbx ctxOffFaultLen 0),
           .ins (alu64ri32 .cmp r8 1), jc .be (lid n k), .ins (alu64rr .add x64Cu r9)] ∧ off (lid n k) < img.size ∧
         ItemsAt img off (off (lid n k)) (leaveItems bias epi ExitCode.divByZeroOrOverflow.toUInt32)
  a14  : ItemsAt img off (off (lid n 14)) [.ins (Trjitt.Emit.X64Encoder.mov32ri rax faultKindLoadAv.toUInt32), jm (lid n 16)]
  a15  : ItemsAt img off (off (lid n 15)) [.ins (Trjitt.Emit.X64Encoder.mov32ri rax faultKindStoreAv.toUInt32)]
  l16  : off (lid n 16) = off (lid n 15) + (Trjitt.Emit.X64Encoder.mov32ri rax faultKindStoreAv.toUInt32).length
  av   : ∃ k kr, ItemsAt img off (off (lid n 16)) [.ins (mov64mr rbx ctxOffFaultVaddr rdx), .ins (mov32mr rbx ctxOffFaultLen r14),
           .ins (mov32mr rbx ctxOffFaultKind rax), .ins (alu64ri32 .cmp r8 1), jc .be (lid n k), .ins (alu64rr .add x64Cu r9)] ∧
         off (lid n k) = off (lid n 16) + kr ∧ kr = itemsLen [Item.ins (mov64mr rbx ctxOffFaultVaddr rdx), .ins (mov32mr rbx ctxOffFaultLen r14),
           .ins (mov32mr rbx ctxOffFaultKind rax), .ins (alu64ri32 .cmp r8 1), jc .be (lid n k), .ins (alu64rr .add x64Cu r9)] ∧
         off (lid n k) < img.size ∧ ItemsAt img off (off (lid n k)) (leaveItems bias epi ExitCode.accessViolation.toUInt32)

theorem haltL_front (n c bias : Nat) (epi : UInt32) : haltL n c bias epi =
    .lab 9 :: ((reloadItems bias ++ [Item.ins Trjitt.Emit.X64Encoder.ret]).map L.i ++ (.lab 10 ::
    ((leaveItems bias epi ExitCode.outOfCompute.toUInt32).map L.i ++ (.lab 11 ::
    ([Item.ins (Trjitt.Emit.X64Encoder.mov32ri rax faultKindDivZero.toUInt32), jm (lid n 13)].map L.i ++ (.lab 12 ::
    ([Item.ins (Trjitt.Emit.X64Encoder.mov32ri rax faultKindDivOverflow.toUInt32)].map L.i ++ (.lab 13 :: .al ::
    ([Item.ins (mov32mr rbx ctxOffFaultKind rax), .ins (mov32mi rbx ctxOffFaultLen 0),
      .ins (alu64ri32 .cmp r8 1), jc .be (lid n c), .ins (alu64rr .add x64Cu r9)].map L.i ++ (.lab c ::
    ((leaveItems bias epi ExitCode.divByZeroOrOverflow.toUInt32).map L.i ++ (.lab 14 ::
    ([Item.ins (Trjitt.Emit.X64Encoder.mov32ri rax faultKindLoadAv.toUInt32), jm (lid n 16)].map L.i ++ (.lab 15 ::
    ([Item.ins (Trjitt.Emit.X64Encoder.mov32ri rax faultKindStoreAv.toUInt32)].map L.i ++ (.lab 16 :: .al ::
    ([Item.ins (mov64mr rbx ctxOffFaultVaddr rdx), .ins (mov32mr rbx ctxOffFaultLen r14),
      .ins (mov32mr rbx ctxOffFaultKind rax), .ins (alu64ri32 .cmp r8 1), jc .be (lid n (c + 1)),
      .ins (alu64rr .add x64Cu r9)].map L.i ++ (.lab (c + 1) ::
    ((leaveItems bias epi ExitCode.accessViolation.toUInt32).map L.i ++ []))))))))))))))))))) := by
  simp only [haltL, refundL, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.map_cons,
    List.map_nil, List.map_append]

theorem leave_pos (bias : Nat) (epi ec : UInt32) {img : ByteArray} {off : UInt32 → Nat} {k : Nat}
    (h : ItemsAt img off k (leaveItems bias epi ec)) : k < img.size := by
  have h1 : CodeBuf.SliceAt img k ((mov64rr rcx rsi).map byteToU8) := by unfold leaveItems at h; exact h.1
  have := h1.1
  rw [List.length_map] at this
  have : (mov64rr rcx rsi).length = 3 := rfl
  omega

theorem lat_al {img : ByteArray} {off : UInt32 → Nat} {n k : Nat} {r : List L} (h : LAt img off n k (.al :: r)) :
    LAt img off n k r := h

theorem haltCode_of {img : ByteArray} {off : UInt32 → Nat} {n c bias : Nat} {epi : UInt32}
    (h : LAt img off n (off (lid n 9)) (haltL n c bias epi)) : HaltCode img off n bias epi := by
  rw [haltL_front] at h
  obtain ⟨-, h⟩ := segl h
  obtain ⟨-, h⟩ := seg h
  obtain ⟨-, h⟩ := segl h
  obtain ⟨q1, h⟩ := seg h
  obtain ⟨-, h⟩ := segl h
  obtain ⟨q2, h⟩ := seg h
  obtain ⟨-, h⟩ := segl h
  obtain ⟨q3, h⟩ := seg h
  obtain ⟨p13, h⟩ := segl h
  obtain ⟨q4, h⟩ := seg (lat_al h)
  obtain ⟨pc, h⟩ := segl h
  obtain ⟨q5, h⟩ := seg h
  obtain ⟨-, h⟩ := segl h
  obtain ⟨q6, h⟩ := seg h
  obtain ⟨-, h⟩ := segl h
  obtain ⟨q7, h⟩ := seg h
  obtain ⟨p16, h⟩ := segl h
  obtain ⟨q8, h⟩ := seg (lat_al h)
  obtain ⟨pd, h⟩ := segl h
  obtain ⟨q9, -⟩ := seg h
  have e1 : ∀ bs : List Byte, itemsLen [Item.ins bs] = bs.length := fun bs => by simp [itemsLen, Item.len]
  rw [e1] at p13 p16
  exact ⟨q1, q2, q3, p13, ⟨c, _, q4, pc, rfl, leave_pos _ _ _ q5, q5⟩, q6, q7, p16,
    ⟨c + 1, _, q8, pd, rfl, leave_pos _ _ _ q9, q9⟩⟩

#trjitt_verify_axioms haltCode_of

/-! ## To the caller -/

/-- The words of the entry state that a halt reads above the frame. -/
structure EntryFrame (a : X64Abi) (p : Nat) (E : State) : Prop where
  saved : SavedFrame a E.proc.mm.mem
  entry : load64 E.proc.mm.mem (a.stackBase.add (p + 48)) = a.frameBase

section

variable {ver : Version} {cfg : AgaveConfig} {prof : Profile} {a : X64Abi} {img : ByteArray} {p : Nat} {G : List Fact}
  {E : State} {HL : HostLayout} {m : GuestMem} {R : Nat → UInt64} {pc : Nat} {md rf cu rd : BitVec 64} {s : State}
  {off : UInt32 → Nat} {n k : Nat} {epi : UInt32} {bias : Nat} {β : Int}

theorem Cold.word {policy : HostLayout → GuestMem → Prop} (P : ColdPlace a p) (h : Cold ver cfg prof a img p G E HL m R pc md rf cu rd k s policy) {o : Nat}
    (h1 : p + 40 ≤ o) (h2 : o + 8 ≤ a.stackDepth + 8) (h3 : o + 8 ≤ a.stackDepth - 208 ∨ a.stackDepth - 48 ≤ o) :
    load64 s.proc.mm.mem (a.stackBase.add o) = load64 E.proc.mm.mem (a.stackBase.add o) := by
  have hst := P.wf.stack_lt
  have htop := P.top
  refine load64_congr fun i hi => ?_
  have e : ((a.stackBase.add o).add i).toNat = a.stackBase.toNat + (o + i) := by
    rw [addr_add_add, addr_add_toNat _ _ (by omega)]
  refine h.keep _ (by rw [e]; omega) (by rw [e]; omega) fun ht => ?_
  have h4 : a.stackBase.toNat + (a.stackDepth - 264) + 56 ≤ ((a.stackBase.add o).add i).toNat := ht.1
  have h5 : ((a.stackBase.add o).add i).toNat < a.stackBase.toNat + (a.stackDepth - 264) + 216 := ht.2
  rw [e] at h4 h5
  omega

theorem Cold.base (P : ColdPlace a p) (hE : EntryFrame a p E)
    (h : Cold ver cfg prof a img p G E HL m R pc md rf cu rd k s) : Base prof a img p s := by
  have htop := P.top
  have hr := P.room
  have hs := hE.saved
  exact ⟨h.env, h.codeR, by omega, ⟨(h.word P (by omega) (by omega) (by omega)).trans hs.r15,
    (h.word P (by omega) (by omega) (by omega)).trans hs.r14, (h.word P (by omega) (by omega) (by omega)).trans hs.r13,
    (h.word P (by omega) (by omega) (by omega)).trans hs.r12, (h.word P (by omega) (by omega) (by omega)).trans hs.rbp,
    (h.word P (by omega) (by omega) (by omega)).trans hs.rbx, (h.word P (by omega) (by omega) (by omega)).trans hs.ret⟩⟩

/-- **From a leave sequence to the caller**, for a run that has only scratch registers to its name. -/
theorem leave_haltRel (P : ColdPlace a p) (hE : EntryFrame a p E)
    (hGc : Fact.w64 (.stk (p + 8)) a.ctx ∈ G) (h : Cold ver cfg prof a img p G E HL m R pc md rf cu rd k s) {k' : Nat}
    {g : Gprs} {F : List Fact} {s' : State} (hc : CS a 0 (p + 40) true s k' g F s') (hF : Stable (coldF HL G R) F)
    (hR : RegFacts R F) (hrbx : g.rbx = a.ctx) (hrsp : g.rsp = a.stackBase.add (p - 8)) {vm : VmState}
    (hrsi : g.rsi = BitVec.ofNat 64 vm.pc) (h15 : g.r15 = BitVec.ofInt 64 (vm.cu.toInt - β)) (hrng : -2 ^ 63 ≤ vm.cu.toInt - β ∧ vm.cu.toInt - β < 2 ^ 63) (hvm : ∀ i, i < 11 → vm.getReg i.toUInt8 = R i)
    {ec : ExitCode} (hec : ec ≠ .syscallAbort) (hb : bias < 2 ^ 31) (hl : ItemsAt img off k' (leaveItems bias epi ec.toUInt32))
    {bE : CodeBuf} {ooc com : UInt32} (hT : TestedEpiAt img off epi ooc com bE) :
    ExecReach prof s' (Told a β ec vm) := by
  have hr := P.room
  have z := P.runIn h.env
  refine ExecReach.trans (leave_run z hc hb hR (hF _ List.mem_cons_self fun o ho => by cases ho; decide) hrbx hrsp
    (by omega) (by omega) hl hT.testedIn) fun s2 h2 => ?_
  have e8 : p - 8 + 8 = p := by omega
  have e40 : p - 8 + 40 = p + 32 := by omega
  rw [e8, e40] at h2
  refine (cold_haltRel P.wf (h.base P hE) h2 (Nat.le_refl _) (R := R) hT rfl hrng hec (fun i => ?_) hvm h15 rfl hrsi rfl
    (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hF _ (List.mem_cons_of_mem _ (List.mem_append_left _ hGc))
      (fun o ho => by cases ho), decide_eq_true (Or.inl (by show p + 8 + 8 ≤ p + 32; omega))⟩)) List.mem_cons_self
    ((h.word P (by omega) (by have := P.top; omega) (by have := P.top; omega)).trans hE.entry))
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl

/-- **Out of compute.** -/
theorem ooc_haltRel (P : ColdPlace a p) (hE : EntryFrame a p E)
    (hGc : Fact.w64 (.stk (p + 8)) a.ctx ∈ G) (H : HaltCode img off n bias epi)
    (h : Cold ver cfg prof a img p G E HL m R pc md rf cu rd (off (lid n 10)) s) {vm : VmState} (hpc : vm.pc = pc)
    (hcu : cu = BitVec.ofInt 64 (vm.cu.toInt - β)) (hrng : -2 ^ 63 ≤ vm.cu.toInt - β ∧ vm.cu.toInt - β < 2 ^ 63) (hvm : ∀ i, i < 11 → vm.getReg i.toUInt8 = R i) (hb : bias < 2 ^ 31)
    {bE : CodeBuf} {ooc com : UInt32} (hT : TestedEpiAt img off epi ooc com bE) :
    ExecReach prof s (Told a β .outOfCompute vm) :=
  leave_haltRel P hE hGc h (h.run P) (fun _ hf _ => hf) (coldF_regs HL G R) h.regs.rbx h.regs.rsp
    (h.regs.rsi.trans (by rw [hpc])) (h.regs.r15.trans hcu) hrng hvm (by decide) hb H.ooc hT

#trjitt_verify_axioms ooc_haltRel

/-- The known words of a cold run miss the fault fields. -/
theorem coldF_clear (hG : StackFacts p G) {nn o : Nat} (ho : 0xF8 ≤ o) : Clear nn (.ctx o) (coldF HL G R) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact Or.inl (by show 0x78 + 8 ≤ o; omega)
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨o', v, rfl, _, _⟩ := hG f hf; trivial
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    have := List.mem_range.mp hi
    exact Or.inl (by show 8 * i + 8 ≤ o; omega)

/-- The meter with the refund of a deopt run returned. -/
def backCu (md rf cu : BitVec 64) : BitVec 64 := if 1 < md.toNat then cu + rf else cu

theorem refund_run {lo hi : Nat} {s0 : State} (z : RunIn prof a img hi s0) {g : Gprs} {F : List Fact} {kr : Nat}
    (h : CS a lo hi true s0 k g F s) {t : UInt32} (h8 : g.r8 = md) (h9 : g.r9 = rf) (h15 : g.r15 = cu)
    (hc : ItemsAt img off k [.ins (alu64ri32 .cmp r8 1), jc .be t, .ins (alu64rr .add x64Cu r9)])
    (ht : off t = k + kr) (hkr : kr = (alu64ri32 .cmp r8 1).length + 6 + (alu64rr .add r15 r9).length) (hin : off t < img.size) :
    ExecReach prof s (CS a lo hi true s0 (off t) { g with r15 := backCu md rf cu } F) := by
  obtain ⟨c1, c2, c3, -⟩ := hc
  have f := flag_mode_be (prof := prof) (g := g) h8
  unfold backCu
  by_cases hm : 1 < md.toNat
  · rw [decide_eq_false (by omega)] at f
    rw [ite_eq_left hm]
    refine ExecReach.trans (ExecReach.of_steps (h.testF z f hin ⟨c1, c2, trivial⟩)) fun s1 h1 => ?_
    krun h1.addrr z r15 r9 c3 => s2 h2
    rw [show g.r15 + g.r9 = cu + rf by rw [h15, h9]] at h2
    exact ExecReach.refl (h2.cast (by rw [ht, hkr]; omega) rfl fun _ hf => hf)
  · rw [decide_eq_true (by omega)] at f
    rw [ite_eq_right hm]
    refine ExecReach.of_steps ((h.testT z f hin ⟨c1, c2, trivial⟩).mono fun s1 h1 => h1.cast rfl ?_ fun _ hf => hf)
    rw [← h15]

/-- **A division trap.** -/
theorem div_haltRel (P : ColdPlace a p) (hE : EntryFrame a p E) (hG : StackFacts p G)
    (hGc : Fact.w64 (.stk (p + 8)) a.ctx ∈ G) (H : HaltCode img off n bias epi) {j : Nat} (hj : j = 11 ∨ j = 12)
    (h13 : off (lid n 13) < img.size)
    (h : Cold ver cfg prof a img p G E HL m R pc md rf cu rd (off (lid n j)) s) {vm : VmState} (hpc : vm.pc = pc)
    (hcu : backCu md rf cu = BitVec.ofInt 64 (vm.cu.toInt - β)) (hrng : -2 ^ 63 ≤ vm.cu.toInt - β ∧ vm.cu.toInt - β < 2 ^ 63) (hvm : ∀ i, i < 11 → vm.getReg i.toUInt8 = R i) (hb : bias < 2 ^ 31)
    {bE : CodeBuf} {ooc com : UInt32} (hT : TestedEpiAt img off epi ooc com bE) :
    ExecReach prof s (Told a β .divByZeroOrOverflow vm) := by
  have z := P.runIn h.env
  have L := h.regs
  obtain ⟨k, kr, q, hk, hkr, hin, ql⟩ := H.div
  have first : ∃ v, ExecReach prof s (CS a 0 (p + 40) true s (off (lid n 13)) { s.cpu.gpr with rax := v } (coldF HL G R)) := by
    rcases hj with rfl | rfl
    · refine ⟨faultKindDivZero.toUInt32.toBitVec.setWidth 64, ExecReach.step ((h.run P).mov32ri z rax _ H.z11.1) fun s1 h1 => ?_⟩
      exact ExecReach.of_steps (h1.goto z h13 H.z11.2)
    · exact ⟨_, ExecReach.of_steps (((h.run P).mov32ri z rax _ H.z12.1).mono fun s1 h1 =>
        h1.cast H.l13.symm rfl fun _ hf => hf)⟩
  obtain ⟨v, first⟩ := first
  refine ExecReach.trans first fun s1 h1 => ?_
  obtain ⟨c1, c2, c3⟩ := q
  krun h1.storeW z rbx ctxOffFaultKind rax (.ctx 0x104) (by show _ ≤ 2328; omega) ⟨rfl, Or.inr (by omega)⟩
    (coldF_clear hG (by decide)) (by
      show s.cpu.gpr.rbx + _ = _
      rw [L.rbx, show ctxOffFaultKind.toBitVec.signExtend 64 = BitVec.ofNat 64 0x104 by decide]; rfl) c1 => s2 h2
  have h2' := h2.cast (F' := coldF HL G R) rfl rfl fun f hf => List.mem_cons_of_mem _ hf
  krun h2'.storeI z rbx ctxOffFaultLen 0 (.ctx 0x100) (by show _ ≤ 2328; omega) ⟨rfl, Or.inr (by omega)⟩
    (coldF_clear hG (by decide)) (by
      show s.cpu.gpr.rbx + _ = _
      rw [L.rbx, show ctxOffFaultLen.toBitVec.signExtend 64 = BitVec.ofNat 64 0x100 by decide]; rfl) c2 => s3 h3
  have h3' := h3.cast (F' := coldF HL G R) rfl rfl fun f hf => List.mem_cons_of_mem _ hf
  refine ExecReach.trans (refund_run (kr := (alu64ri32 .cmp r8 1).length + 6 + (alu64rr .add r15 r9).length) z h3' L.r8 L.r9
    L.r15 c3 (by rw [hk, hkr]; simp only [itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len, List.length_cons, List.length_nil, x64Cu]; omega) rfl hin) fun s4 h4 => ?_
  exact leave_haltRel P hE hGc h h4 (fun _ hf _ => hf) (coldF_regs HL G R) L.rbx L.rsp (L.rsi.trans (by rw [hpc])) hcu hrng hvm
    (by decide) hb ql hT

/-- Return from the access-violation path through `Told`. A negative adjusted meter
    yields out of compute. The contract leaves the fault address and width unspecified. -/
theorem av_haltRel (P : ColdPlace a p) (hE : EntryFrame a p E) (hG : StackFacts p G)
    (hGc : Fact.w64 (.stk (p + 8)) a.ctx ∈ G) (H : HaltCode img off n bias epi) {j : Nat} (hj : j = 14 ∨ j = 15)
    (h16 : off (lid n 16) < img.size)
    (h : Cold ver cfg prof a img p G E HL m R pc md rf cu rd (off (lid n j)) s) {vm : VmState} (hpc : vm.pc = pc)
    (hcu : backCu md rf cu = BitVec.ofInt 64 (vm.cu.toInt - β)) (hrng : -2 ^ 63 ≤ vm.cu.toInt - β ∧ vm.cu.toInt - β < 2 ^ 63) (hvm : ∀ i, i < 11 → vm.getReg i.toUInt8 = R i) (hb : bias < 2 ^ 31)
    {bE : CodeBuf} {ooc com : UInt32} (hT : TestedEpiAt img off epi ooc com bE) :
    ExecReach prof s (Told a β .accessViolation vm) := by
  have z := P.runIn h.env
  have L := h.regs
  obtain ⟨k, kr, q, hk, hkr, hin, ql⟩ := H.av
  have first : ∃ v, ExecReach prof s (CS a 0 (p + 40) true s (off (lid n 16)) { s.cpu.gpr with rax := v } (coldF HL G R)) := by
    rcases hj with rfl | rfl
    · refine ⟨faultKindLoadAv.toUInt32.toBitVec.setWidth 64, ExecReach.step ((h.run P).mov32ri z rax _ H.a14.1) fun s1 h1 => ?_⟩
      exact ExecReach.of_steps (h1.goto z h16 H.a14.2)
    · exact ⟨_, ExecReach.of_steps (((h.run P).mov32ri z rax _ H.a15.1).mono fun s1 h1 =>
        h1.cast H.l16.symm rfl fun _ hf => hf)⟩
  obtain ⟨v, first⟩ := first
  refine ExecReach.trans first fun s1 h1 => ?_
  obtain ⟨c0, c1, c2, c3⟩ := q
  have ea : ∀ (d : Nat) (i : Int32), i.toBitVec.signExtend 64 = BitVec.ofNat 64 d →
      s.cpu.gpr.rbx + i.toBitVec.signExtend 64 = (Loc.ctx d).addr a := fun d i hd => by rw [L.rbx, hd]; rfl
  krun h1.store z rbx ctxOffFaultVaddr rdx (.ctx 0xF8) (by show _ ≤ 2328; omega) ⟨rfl, Or.inr (by omega)⟩
    (coldF_clear hG (by decide)) (ea 0xF8 _ (by decide)) c0 => s2 h2
  have h2' := h2.cast (F' := coldF HL G R) rfl rfl fun f hf => List.mem_cons_of_mem _ hf
  krun h2'.storeW z rbx ctxOffFaultLen r14 (.ctx 0x100) (by show _ ≤ 2328; omega) ⟨rfl, Or.inr (by omega)⟩
    (coldF_clear hG (by decide)) (ea 0x100 _ (by decide)) c1 => s3 h3
  have h3' := h3.cast (F' := coldF HL G R) rfl rfl fun f hf => List.mem_cons_of_mem _ hf
  krun h3'.storeW z rbx ctxOffFaultKind rax (.ctx 0x104) (by show _ ≤ 2328; omega) ⟨rfl, Or.inr (by omega)⟩
    (coldF_clear hG (by decide)) (ea 0x104 _ (by decide)) c2 => s4 h4
  have h4' := h4.cast (F' := coldF HL G R) rfl rfl fun f hf => List.mem_cons_of_mem _ hf
  refine ExecReach.trans (refund_run (kr := (alu64ri32 .cmp r8 1).length + 6 + (alu64rr .add r15 r9).length) z h4' L.r8 L.r9
    L.r15 c3 (by rw [hk, hkr]; simp only [itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len, List.length_cons, List.length_nil, x64Cu]; omega) rfl hin) fun s5 h5 => ?_
  exact leave_haltRel P hE hGc h h5 (fun _ hf _ => hf) (coldF_regs HL G R) L.rbx L.rsp (L.rsi.trans (by rw [hpc])) hcu hrng hvm
    (by decide) hb ql hT

#trjitt_verify_axioms div_haltRel
#trjitt_verify_axioms av_haltRel

end

end Trjitt.Backend.X64ColdSim
