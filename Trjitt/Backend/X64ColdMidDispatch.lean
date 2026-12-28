import Trjitt.Backend.X64ColdMidExit

/-!
# Calls out of the middle of a block, and the way back

`MidDisp` is the part of the stepper behind a call word: the call through the pc table (label 20), its pop tail, and the dispatch on
the slot the callee returns to (label 21). `call_out` runs the call into the callee, `back_in` the way from the pop tail, and
`dispatch_run` the dispatch. The slot behind a call starts a block, or lies behind the last slot, so the dispatch ends in compiled
code, at the overrun stub, or in the C caller.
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
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy hiding HostEnv
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64HostOracle (GuestMapped HostLayout HostCallContract)
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64OpSimMem (MemInv extLayout_flat)
open Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64OpSimAlu32.RegInsn

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## The code -/

/-- What label 20 starts with: the callee's slot and the call depth out of the frame. -/
def outHead : List Item := [.ins (mov64rm rdx rsp frameOffWin1Spill), .ins (mov64rm rax rsp frameOffCallDepth)]

/-- Offset of the pop tail behind the stepper's own call. -/
def popAt (off : UInt32 → Nat) (n : Nat) (mc : X64ColdMidConfig) : Nat :=
  off (lid n 20) + itemsLen (outHead ++ callTailItems (x64CallFrameStep mc.ver mc.cfg) mc.pcTableTgt mc.coldMidTgt)

/-- The call and the dispatch behind it; `c0`, `c1`, `c2` are its inner labels. -/
structure MidDisp (img : ByteArray) (off : UInt32 → Nat) (n : Nat) (epi : UInt32) (mc : X64ColdMidConfig) (c0 c1 c2 : UInt32) : Prop where
  call   : ItemsAt img off (off (lid n 20)) (outHead ++ callTailItems (x64CallFrameStep mc.ver mc.cfg) mc.pcTableTgt mc.coldMidTgt)
  pop    : ItemsAt img off (popAt off n mc) (popItems .mid)
  reload : ItemsAt img off (popAt off n mc + (popTail .mid).flatten.length) [.ins (mov64rm rdx rsp frameOffWin0Spill)]
  l21    : off (lid n 21) = popAt off n mc + (popTail .mid).flatten.length + (mov64rm rdx rsp frameOffWin0Spill).length
  test   : ItemsAt img off (off (lid n 21)) [.ins (immInsn rax mc.numSlots.toUInt64), .ins (alu64rr .cmp rdx rax), jc .b c0,
             .ins (test64rr x64Cu x64Cu), jc .le c1, jm mc.overrunStubTgt]
  ooc    : ItemsAt img off (off c1) [.ins (mov64rr rcx rdx), .ins (mov32ri rax ExitCode.outOfCompute.toUInt32), jm epi]
  look   : ItemsAt img off (off c0) (lookupItems mc.pcTableTgt ++ [.ins (test32rr rax rax), jc .s c2])
  hot    : ItemsAt img off (off c2) [.ins (movsxd rax rax), .ins (alu64rr .add rax rcx), .ins (Trjitt.Emit.X64Encoder.jmpReg rax)]
  in20   : off (lid n 20) < img.size
  in21   : off (lid n 21) < img.size
  in0    : off c0 < img.size
  in1    : off c1 < img.size
  in2    : off c2 < img.size

attribute [local irreducible] LAt

theorem popLen (kd : CallKind) : itemsLen (popItems kd) = (popTail kd).flatten.length := by
  unfold popItems
  induction popTail kd with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, itemsLen_cons, ih, List.flatten_cons, List.length_append]; rfl

theorem midDisp_of {img : ByteArray} {off : UInt32 → Nat} {n k : Nat} {pool tl ts epi : UInt32} {mc : X64ColdMidConfig} {dict bias : Nat}
    (h : LAt img off n k (coreL n pool tl ts epi (some mc) dict bias)) (hend : EndsIn img k (coreL n pool tl ts epi (some mc) dict bias)) :
    MidDisp img off n epi mc (lid n (midEnd (some mc) + 4)) (lid n (midEnd (some mc) + 4 + 1)) (lid n (midEnd (some mc) + 4 + 2)) := by
  have hm : ∀ j, some j ∈ labs (dispatchL n (midEnd (some mc) + 4) epi mc) → off (lid n j) < img.size := fun j hj => by
    refine lab_lt h hend ?_
    unfold coreL
    exact mem_r (mem_l (mem_r hj))
  have e : labs (dispatchL n (midEnd (some mc) + 4) epi mc) = [some 20, some 21, none, none, none, some (midEnd (some mc) + 4 + 1),
      some (midEnd (some mc) + 4), some (midEnd (some mc) + 4 + 2)] := dispatch_labs _ _ _ _
  have i20 := hm 20 (by rw [e]; simp)
  have i21 := hm 21 (by rw [e]; simp)
  have i0 := hm (midEnd (some mc) + 4) (by rw [e]; simp)
  have i1 := hm (midEnd (some mc) + 4 + 1) (by rw [e]; simp)
  have i2 := hm (midEnd (some mc) + 4 + 2) (by rw [e]; simp)
  unfold coreL at h
  obtain ⟨-, h⟩ := lat_append.mp h
  dsimp only at h
  obtain ⟨h, -⟩ := lat_append.mp h
  obtain ⟨-, h⟩ := lat_append.mp h
  generalize midEnd (some mc) + 4 = c at h i0 i1 i2 ⊢
  have e2 : dispatchL n c epi mc = .lab 20 :: ((outHead ++ callTailItems (x64CallFrameStep mc.ver mc.cfg) mc.pcTableTgt mc.coldMidTgt).map L.i ++
      ((popItems .mid).map L.i ++ (([.ins (mov64rm rdx rsp frameOffWin0Spill)] : List Item).map L.i ++ (.lab 21 :: .al :: .al :: .al ::
      (([.ins (immInsn rax mc.numSlots.toUInt64), .ins (alu64rr .cmp rdx rax), jc .b (lid n c),
        .ins (test64rr x64Cu x64Cu), jc .le (lid n (c + 1)), jm mc.overrunStubTgt] : List Item).map L.i ++ (.lab (c + 1) ::
      (([.ins (mov64rr rcx rdx), .ins (mov32ri rax ExitCode.outOfCompute.toUInt32), jm epi] : List Item).map L.i ++ (.lab c ::
      ((lookupItems mc.pcTableTgt ++ [.ins (test32rr rax rax), jc .s (lid n (c + 2))] : List Item).map L.i ++
      (([.ins (alu32ri32 .and rax 0x3FFFFFFF), .ins (shift64imm .shl rax 3), .ins (mov32ri rcx 1), .ins (Trjitt.Emit.X64Encoder.push64 rcx),
        .ins (alu32rr .xor rcx rcx), jm mc.coldStepCoreTgt] : List Item).map L.i ++ (.lab (c + 2) ::
      (([.ins (movsxd rax rax), .ins (alu64rr .add rax rcx), .ins (Trjitt.Emit.X64Encoder.jmpReg rax)] : List Item).map L.i ++ [])))))))))))) := by
    unfold dispatchL outHead callTailItems
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
    rfl
  rw [e2] at h
  obtain ⟨-, h⟩ := segl h
  obtain ⟨q1, h⟩ := seg h
  obtain ⟨q2, h⟩ := seg h
  obtain ⟨q3, h⟩ := seg h
  obtain ⟨p21, h⟩ := segl h
  obtain ⟨q4, h⟩ := seg (lat_al (lat_al (lat_al h)))
  obtain ⟨-, h⟩ := segl h
  obtain ⟨q5, h⟩ := seg h
  obtain ⟨-, h⟩ := segl h
  obtain ⟨q6, h⟩ := seg h
  obtain ⟨-, h⟩ := seg h
  obtain ⟨-, h⟩ := segl h
  obtain ⟨q7, -⟩ := seg h
  rw [popLen] at q3 p21
  exact ⟨q1, q2, q3, by rw [p21]; simp [itemsLen, Item.len, popAt], q4, q5, q6, q7, i20, i21, i0, i1, i2⟩

/-! ## The runs -/

section
variable {arch : X64Arch} {a : X64Abi} {img : ByteArray} {ver : Version} {cfg : AgaveConfig} {vmE : VmState} {bias : Nat}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {st : PackedIrState} {off : UInt32 → Nat}

/-- The joint state speaks of the guest's machine state only. -/
theorem Live.congr {k : Nat} {m : Int} {t : PackedIrState} {s : State} (e : st.vm = t.vm)
    (h : Live arch.profile a img ver cfg vmE bias ret thunk k st m s) : Live arch.profile a img ver cfg vmE bias ret thunk k t m s := by
  obtain ⟨h1, h2, HL, hI⟩ := h
  have hp := hI.inv.proc
  exact ⟨by unfold X64Boundary at h1 ⊢; rw [← e]; exact h1, h2, HL,
    hI.sameMem rfl rfl rfl rfl hp.ac hI.df hp.shstk (by rw [e]) (by rw [e]) (by rw [e])⟩

/-- **A run below the frame** from the joint state: it wrote only under `rsp`, moved scratch registers, and stands between the same
    slots, at its own offset. -/
theorem live_run (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen) {k k' m p hi : Nat} {s t : State} {g : Gprs}
    {F : List Fact} (h : Live arch.profile a img ver cfg vmE bias ret thunk k st m s) (hp : s.cpu.gpr.get rsp = a.stackBase.add p)
    (hpD : p + 264 ≤ a.stackDepth) (hhi : hi ≤ p) (hc : CS a 0 hi false s k' g F t)
    (hg : ∀ r : X64Reg, r ≠ rax → r ≠ rcx → r ≠ rdx → r ≠ r15 → g.get r = s.cpu.gpr.get r) (h15 : g.get r15 = s.cpu.gpr.get r15) :
    Live arch.profile a img ver cfg vmE bias ret thunk k' st m t := by
  have hB := h.between hwf
  exact Live.of_wrote hwf hroom himg h (hB.below hwf hroom (h.placed hwf) himg hp hpD hhi hc hg (h15.trans hB.rel.1.2)) rfl (by omega) hc.wrote

/-- **The call out of a mid-block word**, from label 20 with the return slot and the callee's slot in the frame: to the callee's
    first slot, or to the shared entry of the stepper, one guest frame deeper. -/
theorem call_out {ir : PackedIrProg} {n tgt K : Nat} {epi c0 c1 c2 : UInt32} {mc : X64ColdMidConfig} {e : BitVec 32} {s0 : State}
    (D : MidDisp img off n epi mc c0 c1 c2) (hcv : mc.ver = ver) (hcc : mc.cfg = cfg)
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen) (hcfg : ir.cfg = cfg) (hver : ir.version = ver)
    (hfs : (if cfg.enableStackFrameGaps then 2 * cfg.stackFrameSize else cfg.stackFrameSize) < 2 ^ 31) (hslots : ir.numSlots < 2 ^ 31)
    (h : Live arch.profile a img ver cfg vmE bias ret thunk (off (lid n 20)) st 1 s0)
    (hdepth : ¬ st.vm.frames.size + 1 ≥ cfg.maxCallDepth) (hhi : tgt < ir.numSlots)
    (h16 : load64 s0.proc.mm.mem (Addr.add (s0.cpu.gpr.get rsp) 16) = BitVec.ofNat 64 (st.vm.pc + 1))
    (h24 : load64 s0.proc.mm.mem (Addr.add (s0.cpu.gpr.get rsp) 24) = BitVec.ofNat 64 tgt)
    (hentry : PcEntry img (off mc.pcTableTgt) tgt e)
    (hleader : e.msb = true → K < img.size ∧ e.signExtend 64 + a.codeBase.add (off mc.pcTableTgt) = a.codeBase.add K)
    (htt : off mc.pcTableTgt < img.size) (hct : off mc.coldMidTgt < img.size)
    (hth : thunk .mid (a.codeBase.add (popAt off n mc))) :
    ExecReach arch.profile s0 (fun s =>
      (e.msb = true ∧ Live arch.profile a img ver cfg vmE bias ret thunk K { vm := calledVm ir st tgt } 0 s) ∨
      (e.msb = false ∧ Live arch.profile a img ver cfg vmE bias ret thunk (off mc.coldMidTgt) { vm := calledVm ir st tgt } 0 s ∧
        load64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get rsp) 16) = ((e &&& 0x3FFFFFFF#32).setWidth 64) <<< 3 ∧
        load64 s.proc.mm.mem (Addr.add (s.cpu.gpr.get rsp) 24) = BitVec.ofNat 64 tgt)) := by
  subst hcv hcc
  have hB := h.between hwf
  obtain ⟨p, hsp, hp1, hp2, hH⟩ := hB.sp hroom
  have hroom' := hroom
  unfold StackRoom at hroom'
  have hm : 112 * (st.vm.frames.size + 1) ≤ 112 * mc.cfg.maxCallDepth := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 112 := ⟨p - 112, by omega⟩
  have hq8 : 8 ≤ q := by omega
  have z : RunIn arch.profile a img (q + 112) s0 := ⟨hwf, hB.env himg, by omega⟩
  rw [hsp, addr_add_add] at h16 h24
  have hF : Held a s0.proc.mm.mem (.w64 (.stk (q + 136)) (BitVec.ofNat 64 tgt) ::
      callerHeader (q + 112) a.ctx (BitVec.ofNat 64 st.vm.frames.size) (st.vm.getReg 10).toBitVec a.frameBase) := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨show q + 136 + 8 ≤ _ by omega, h24⟩
    · exact hH f hf
  have h0 := CS.start (lo := q - 8) (c := false) z hB.rip hF
  obtain ⟨c1, c2⟩ := itemsAt_append.mp D.call
  obtain ⟨d1, d2, -⟩ := c1
  krun h0.load z rdx rsp frameOffWin1Spill (.stk (q + 136)) _ List.mem_cons_self
    (by rw [hsp]; exact addr_add_add _ _ _) d1 => s1 h1
  krun h1.load z rax rsp frameOffCallDepth (.stk (q + 112 + 40)) (BitVec.ofNat 64 st.vm.frames.size) (by unfold callerHeader; kmem)
    (by show s0.cpu.gpr.rsp + _ = _
        rw [show s0.cpu.gpr.rsp = _ from hsp]; exact addr_add_add _ _ _) d2 => s2 h2
  have h2' := h2.cast (k' := off (lid n 20) + itemsLen outHead)
    (F' := callerHeader (q + 112) a.ctx (BitVec.ofNat 64 st.vm.frames.size) (st.vm.getReg 10).toBitVec a.frameBase)
    (by simp [outHead, itemsLen, Item.len, Nat.add_assoc]) rfl fun _ hf => List.mem_cons_of_mem _ hf
  have epop : off (lid n 20) + itemsLen outHead + itemsLen (callTailItems (x64CallFrameStep mc.ver mc.cfg) mc.pcTableTgt mc.coldMidTgt) = popAt off n mc := by
    unfold popAt; rw [itemsLen_append]; omega
  refine (callTail_called (kd := .mid) (refund := 0) (K := K) (.inr rfl) hwf hroom (h.placed hwf) himg hcfg hver hfs hslots hB hdepth hhi hsp hq8 hp1 h2'
    (fun i => by
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl)
    rfl rfl (by show s0.cpu.gpr.r15 = s0.cpu.gpr.r15 + _; simp) rfl hsp c2 hentry hleader htt hct (fun hx => absurd rfl hx)
    (fun _ => h16) (by rw [epop]; exact hth)).mono ?_
  rintro s ⟨⟨g1, g2⟩, p, -, hp, hw⟩
  cases he : e.msb with
  | true =>
    obtain ⟨k1, k2⟩ := hleader he
    exact .inl ⟨rfl, Live.of_wrote hwf hroom himg h (g1 he K k1 k2) rfl (by omega) hw⟩
  | false =>
    obtain ⟨b, r⟩ := g2 he
    exact .inr ⟨rfl, Live.of_wrote hwf hroom himg h b rfl (by omega) hw, r⟩

/-- **The dispatch on a slot that starts a block or lies behind the last one**, from label 21 with the slot in `rdx`. -/
theorem dispatch_run {n : Nat} {epi c0 c1 c2 : UInt32} {mc : X64ColdMidConfig} {prog : PackedIrProg} {pool : Nat} {tgtOf : Nat → Nat} {s0 : State}
    (D : MidDisp img off n epi mc c0 c1 c2) (hN : mc.numSlots = prog.numSlots) (h31 : prog.numSlots < 2 ^ 31)
    (T : MidTable prog img pool (off mc.pcTableTgt) a.codeBase tgtOf) (htab : off mc.pcTableTgt < img.size) (hovr : off mc.overrunStubTgt < img.size)
    {bE : CodeBuf} {ooc com : UInt32} (hT : TestedEpiAt img off epi ooc com bE)
    (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (h : Live arch.profile a img ver cfg vmE bias ret thunk (off (lid n 21)) st 0 s0) (hdx : s0.cpu.gpr.rdx = BitVec.ofNat 64 st.vm.pc)
    (hle : st.vm.pc ≤ prog.numSlots) (hl : st.vm.pc < prog.numSlots → prog.isLeader st.vm.pc = true) :
    ExecReach arch.profile s0 (fun s =>
      (st.vm.pc < prog.numSlots ∧ Live arch.profile a img ver cfg vmE bias ret thunk (tgtOf st.vm.pc) st 0 s) ∨
      (st.vm.pc = prog.numSlots ∧ ¬ st.vm.cu ≤ 0 ∧ Live arch.profile a img ver cfg vmE bias ret thunk (off mc.overrunStubTgt) st 0 s) ∨
      (st.vm.pc = prog.numSlots ∧ st.vm.cu ≤ 0 ∧ Told a 0 .outOfCompute st.vm s)) := by
  have hB := h.between hwf
  obtain ⟨p, hsp, hp1, hp2, -⟩ := hB.sp hroom
  have hroom' := hroom
  unfold StackRoom at hroom'
  have hm : 112 * st.vm.frames.size ≤ 112 * cfg.maxCallDepth := Nat.mul_le_mul_left _ hB.depth
  obtain ⟨o, rfl⟩ : ∃ o, p = o + 8 := ⟨p - 8, by omega⟩
  have z : RunIn arch.profile a img (o + 8) s0 := ⟨hwf, hB.env himg, by omega⟩
  have h0 := CS.start (lo := 0) (c := false) (F := []) z hB.rip (fun _ hf => nomatch hf)
  obtain ⟨t1, t2, t3, t4, t5, t6, -⟩ := D.test
  have h15 : s0.cpu.gpr.r15 = st.vm.cu.toBitVec := by
    have := hB.rel.1.2; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.sub_zero] at this; exact this
  krun h0.imm64 z rax mc.numSlots.toUInt64 t1 => s1 h1
  have hcmp := h1.aluJcc z (g' := { s0.cpu.gpr with rax := mc.numSlots.toUInt64.toBitVec }) (alu64rr .cmp rdx rax) .b (off c0) _ _ rfl D.in0
    (fun _ _ _ _ is => K.cmp64rr is rdx rax _ (h1.code z t2) rfl) t3
  have en : mc.numSlots.toUInt64.toBitVec.toNat = prog.numSlots := by
    show mc.numSlots % 2 ^ 64 = _; omega
  have ex : (s0.cpu.gpr.rdx).toNat = st.vm.pc := by rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ExecReach.trans (ExecReach.of_steps hcmp) fun s2 h2 => ?_
  by_cases hlt : st.vm.pc < prog.numSlots
  · have hx : ccVal .b (decide ((s0.cpu.gpr.rdx).toNat < mc.numSlots.toUInt64.toBitVec.toNat)) (s0.cpu.gpr.rdx == mc.numSlots.toUInt64.toBitVec) = true := by
      show decide _ = true
      rw [ex, en]; exact decide_eq_true hlt
    replace h2 := h2.cast (ite_eq_left hx) rfl (fun _ hf => hf)
    obtain ⟨e, he, hs, hK, hKe⟩ := T.hot _ hlt (hl hlt)
    obtain ⟨u1, u2⟩ := itemsAt_append.mp D.look
    refine ExecReach.trans (lookup_run (o := o) z hB.codeR h2 (.inl rfl) u1 htab (by omega) hdx he hsp (Nat.zero_le _) (Nat.le_refl _)
      (fun _ hf => nomatch hf)) fun s3 h3 => ?_
    have fs := flag_entry_s (prof := arch.profile) (g := { s0.cpu.gpr with rax := e.setWidth 64, rcx := a.codeBase.add (off mc.pcTableTgt) }) (e := e) rfl
    rw [hs] at fs
    kruns ExecReach.of_steps (h3.testT z fs D.in2 u2) => s4 h4
    obtain ⟨v1, v2, v3, -⟩ := D.hot
    krun h4.movsxd z rax rax v1 => s5 h5
    krun h5.addrr z rax rcx v2 => s6 h6
    have eK : (((e.setWidth 64).setWidth 32).signExtend 64) + a.codeBase.add (off mc.pcTableTgt) = a.codeBase.add (tgtOf st.vm.pc) := by
      rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]; exact hKe
    refine ExecReach.of_steps ((h6.jmpReg z rax _ eK hK v3).mono fun s7 h7 => .inl ⟨hlt, ?_⟩)
    refine live_run hwf hroom himg h hsp hp1 (Nat.le_refl _) h7 (fun r h1 h2 h3 h4 => ?_) rfl
    exact (gprs_get_set_ne _ (Ne.symm h1) _).trans (gprs_get_set_ne _ (Ne.symm h2) _)
  · have hx : ¬ ccVal .b (decide ((s0.cpu.gpr.rdx).toNat < mc.numSlots.toUInt64.toBitVec.toNat)) (s0.cpu.gpr.rdx == mc.numSlots.toUInt64.toBitVec) = true := by
      show ¬ decide _ = true
      rw [ex, en, decide_eq_true_iff]; exact hlt
    replace h2 := h2.cast (ite_eq_right hx) rfl (fun _ hf => hf)
    have heq : st.vm.pc = prog.numSlots := by omega
    have fc := flag_cu (prof := arch.profile) (g := { s0.cpu.gpr with rax := mc.numSlots.toUInt64.toBitVec }) (v := st.vm.cu) h15
    by_cases hcu : st.vm.cu ≤ 0
    · rw [decide_eq_true hcu] at fc
      kruns ExecReach.of_steps (h2.testT z fc D.in1 ⟨t4, t5, trivial⟩) => s3 h3
      obtain ⟨v1, v2, v3, -⟩ := D.ooc
      krun h3.mov64rr z rcx rdx v1 => s4 h4
      krun h4.mov32ri z rax _ v2 => s5 h5
      krun h5.jmp z _ hT.testedIn v3 => s6 h6
      have hB' : Between arch.profile a img ver cfg st.vm bias ret thunk (off (lid n 21)) st (-1 + 1) s0 := hB
      obtain ⟨p', p1, p2, x⟩ := Between.exitSite hroom himg hB'
      have x' : ExitSite arch.profile a img st.vm 0 p' s0 := { x with cu := h15.trans (by simp) }
      have hpp : o + 8 = p' := by
        have h2 := congrArg BitVec.toNat (hsp.symm.trans x.sp)
        have h3 := hwf.stack_lt
        rw [addr_add_toNat _ _ (by omega), addr_add_toNat _ _ (by omega)] at h2
        omega
      refine (epilogueTested_haltRel (ec := .outOfCompute) hwf x' (Nat.le_of_eq hpp) h6 (fun i => by
          match i with
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl)
          rfl (h15.trans (meter_full _)) (units_range _) ⟨fun _ => rfl, fun he => by cases he⟩ hdx hT).mono fun t ht => .inr (.inr ⟨heq, hcu, by unfold Told; split at ht <;> rename_i h0 <;> simp only [h0, ↓reduceIte] <;> exact ht⟩)
    · rw [decide_eq_false hcu] at fc
      kruns ExecReach.of_steps (h2.testF z fc D.in1 ⟨t4, t5, trivial⟩) => s3 h3
      refine ExecReach.of_steps ((h3.jmp z _ hovr t6).mono fun s4 h4 => .inr (.inl ⟨heq, hcu, ?_⟩))
      exact live_run hwf hroom himg h hsp hp1 (Nat.le_refl _) h4 (fun r h1 _ _ _ => gprs_get_set_ne _ (Ne.symm h1) _) rfl

/-- **Behind the stepper's own pop tail**, on to label 21 with the return slot, or behind a syscall word. -/
theorem back_in {k : Nat} {s0 : State} {pc : Nat} (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (h : Live arch.profile a img ver cfg vmE bias ret thunk k st 0 s0) (hc : ItemsAt img off k [.ins (mov64rm rdx rsp frameOffWin0Spill)])
    (h16 : load64 s0.proc.mm.mem (Addr.add (s0.cpu.gpr.get rsp) 16) = BitVec.ofNat 64 pc) :
    ExecReach arch.profile s0 (fun s =>
      Live arch.profile a img ver cfg vmE bias ret thunk (k + (mov64rm rdx rsp frameOffWin0Spill).length) st 0 s ∧
      s.cpu.gpr.rdx = BitVec.ofNat 64 pc) := by
  have hB := h.between hwf
  obtain ⟨p, hsp, hp1, hp2, -⟩ := hB.sp hroom
  have z : RunIn arch.profile a img 0 s0 := ⟨hwf, hB.env himg, by omega⟩
  rw [hsp, addr_add_add] at h16
  have hF : Held a s0.proc.mm.mem [.w64 (.stk (p + 16)) (BitVec.ofNat 64 pc)] := by
    intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨show p + 16 + 8 ≤ _ by omega, h16⟩
  have h0 := CS.start (lo := 0) (c := false) z hB.rip hF
  refine ExecReach.of_steps ((h0.load z rdx rsp frameOffWin0Spill (.stk (p + 16)) _ List.mem_cons_self
    (by rw [hsp]; exact addr_add_add _ _ _) hc.1).mono fun s1 h1 => ⟨?_, by rw [h1.gpr]; rfl⟩)
  exact live_run hwf hroom himg h hsp hp1 (Nat.zero_le _) h1 (fun r _ _ h3 _ => gprs_get_set_ne _ (Ne.symm h3) _) rfl

end

#trjitt_verify_axioms midDisp_of
#trjitt_verify_axioms call_out
#trjitt_verify_axioms dispatch_run
#trjitt_verify_axioms back_in

end Trjitt.Backend.X64ColdSim
