import Trjitt.Backend.X64ColdMidEntry

/-!
# From slot to slot of a mid-block run

`InMid k st`: the host stands at image offset `k` of the stepper, in mode 1, with the guest in `st`. `jump_word`, `jump_hot`,
`jump_past` are the three ways on from the jump label: to the next word, to a block of compiled code, past the last slot.
`straight_mid` runs one straight-line word.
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

section
variable {arch : X64Arch} {ver : Version} {a : X64Abi} {sys : SyscallHandler}
  {H : HostCallContract ver arch.profile (oracleEnv a) sys} {cfg : AgaveConfig} {img : ByteArray} {off : UInt32 → Nat} {n : Nat}
  {core pool tl ts epi : UInt32} {mid : Option X64ColdMidConfig} {dict bias : Nat} {vmE : VmState}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {s : State} {mc : X64ColdMidConfig} {j hh : UInt32} {st : PackedIrState}

/-- **In a mid-block run**: at image offset `k` of the stepper, with the guest in `st`. -/
def InMid (prof : Profile) (ver : Version) (cfg : AgaveConfig) (a : X64Abi) (img : ByteArray) (vmE : VmState) (bias : Nat)
    (ret : Nat → Addr → Prop) (thunk : CallKind → Addr → Prop) (k : Nat) (st : PackedIrState) (s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  ∃ (E : State) (HL HL' : HostLayout) (q : Nat) (st0 : PackedIrState) (rd : BitVec 64),
    Start prof ver cfg a img vmE bias ret thunk HL q st0 E ∧ 11 ≤ st0.vm.regs.size ∧ Kept st0 st ∧ HL'.flatPtr = HL.flatPtr ∧
      Cold ver cfg prof a img (q + 16) (frameG a q 1#64 (wordAt a E q)) E HL' st.vm.mem (regOf st.vm) st.vm.pc 1#64 0#64
        st.vm.cu.toBitVec rd k s

/-- At the word label with the word at image offset `w`. -/
def AtWord (prof : Profile) (ver : Version) (cfg : AgaveConfig) (a : X64Abi) (img : ByteArray) (vmE : VmState) (bias : Nat)
    (ret : Nat → Addr → Prop) (thunk : CallKind → Addr → Prop) (k w : Nat) (st : PackedIrState) (s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  InMid prof ver cfg a img vmE bias ret thunk k st s ∧ s.cpu.gpr.rdx = a.codeBase.add w

/-- The masked entry, scaled: the byte offset of its word in the pool. -/
theorem word_offset (e : BitVec 32) : evalX64Shift .shl ((((e.setWidth 64).setWidth 32) &&& (0x3FFFFFFF : Int32).toBitVec).setWidth 64)
    ((3 : UInt8).toNat % 64) = BitVec.ofNat 64 (8 * (e &&& 0x3FFFFFFF#32).toNat) := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, show (0x3FFFFFFF : Int32).toBitVec = 0x3FFFFFFF#32 by decide]
  apply BitVec.eq_of_toNat_eq
  have h := (e &&& 0x3FFFFFFF#32).isLt
  show (BitVec.setWidth 64 (e &&& 0x3FFFFFFF#32) <<< 3).toNat = _
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := (e &&& 0x3FFFFFFF#32).toNat) (by omega)]
  omega

/-- **To the next word.** -/
theorem jump_word (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) (M : MidCode img off n bias pool mc j hh)
    (hN : mc.numSlots < 2 ^ 31) (hlt : st.vm.pc < mc.numSlots) (ht : off mc.pcTableTgt < img.size) {e : BitVec 32}
    (he : PcEntry img (off mc.pcTableTgt) st.vm.pc e) (hs : e.msb = false)
    (h : InMid arch.profile ver cfg a img vmE bias ret thunk (off (lid n 17)) st s) :
    ExecReach arch.profile s (fun s' => AtWord arch.profile ver cfg a img vmE bias ret thunk (off (lid n 26))
      (off pool + 8 * (e &&& 0x3FFFFFFF#32).toNat) st s') := by
  obtain ⟨E, HL, HL', q, st0, rd, S, hsz, hk, hflat, h⟩ := h
  obtain ⟨kD, C⟩ := I.at_
  have P := S.place
  have htop := P.top
  have hroom := P.room
  have z := P.runIn h.env
  have L := h.regs
  have hG := frameG_stack a q 1#64 (wordAt a E q)
  have h0 := h.run P
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := itemsAt_append.mp M.bound |>.1
  obtain ⟨d1, d2⟩ := itemsAt_append.mp M.look
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, -⟩ := d2
  krun h0.imm64 z rax mc.numSlots.toUInt64 c1 => s1 h1
  have hN64 : mc.numSlots.toUInt64.toBitVec = BitVec.ofNat 64 mc.numSlots := rfl
  have fb := flag_slot_b (prof := arch.profile) (g := { s.cpu.gpr with rax := mc.numSlots.toUInt64.toBitVec }) (x := st.vm.pc) (y := mc.numSlots)
    L.rsi hN64 (by omega) (by omega)
  rw [decide_eq_true hlt] at fb
  kruns ExecReach.of_steps (h1.testT z fb M.inJ ⟨c2, c3, trivial⟩) => s2 h2
  have hlow := coldF_low (HL := HL') (R := regOf st.vm) (show 16 ≤ q + 16 by omega) hG
  refine ExecReach.trans (lookup_run z h.codeR h2 (pc := st.vm.pc) (o := q) (.inr rfl) d1 ht (by omega) L.rsi he L.rsp (Nat.zero_le _) (by omega)
    hlow) fun s3 h3 => ?_
  have fs := flag_entry_s (prof := arch.profile) (g := { s.cpu.gpr with rax := e.setWidth 64, rcx := a.codeBase.add (off mc.pcTableTgt) }) (e := e) rfl
  rw [hs] at fs
  kruns ExecReach.of_steps (h3.testF z fs M.inH ⟨e1, e2, trivial⟩) => s4 h4
  krun h4.and32 z rax 0x3FFFFFFF e3 => s5 h5
  krun h5.shift64 z .shl rax 3 e4 => s6 h6
  krun h6.leaRip z rdx (Or.inl rfl) (off pool) I.poolIn e5 => s7 h7
  krun h7.addrr z rdx rax e6 => s8 h8
  krun h8.jmp z (off (lid n 26)) (C.inside 26 (by decide) (by decide)) e7 => s9 h9
  refine ExecReach.refl ⟨⟨E, HL, HL', q, st0, rd, S, hsz, hk, hflat, h.of_cs P hG h9 ⟨L.rbx, L.rsp, L.rsi, L.r8, L.r9, L.r15, L.rdi⟩
    (coldF_regs HL' _ _) fun _ hf _ => hf⟩, ?_⟩
  rw [h9.gpr]
  exact (congrArg (a.codeBase.add (off pool) + ·) (word_offset e)).trans (addr_add_add _ _ _)

/-- **To compiled code**: the slot starts a block, whose code is at `K`. -/
theorem jump_hot (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) (M : MidCode img off n bias pool mc j hh) (hwf : AbiWf a)
    (hN : mc.numSlots < 2 ^ 31) (hlt : st.vm.pc < mc.numSlots) (ht : off mc.pcTableTgt < img.size) {e : BitVec 32} {K : Nat}
    (he : PcEntry img (off mc.pcTableTgt) st.vm.pc e) (hs : e.msb = true) (hK : K < img.size)
    (hKe : e.signExtend 64 + a.codeBase.add (off mc.pcTableTgt) = a.codeBase.add K)
    (h : InMid arch.profile ver cfg a img vmE bias ret thunk (off (lid n 17)) st s) :
    ExecReach arch.profile s (Live arch.profile a img ver cfg vmE bias ret thunk K st 0) := by
  obtain ⟨E, HL, HL', q, st0, rd, S, hsz, hk, hflat, h⟩ := h
  have P := S.place
  have htop := P.top
  have hroom := P.room
  have z := P.runIn h.env
  have L := h.regs
  have hG := frameG_stack a q 1#64 (wordAt a E q)
  have h0 := h.run P
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := itemsAt_append.mp M.bound |>.1
  obtain ⟨d1, d2⟩ := itemsAt_append.mp M.look
  obtain ⟨e1, e2, -⟩ := d2
  obtain ⟨f1, f2⟩ := itemsAt_append.mp M.hot
  obtain ⟨f3, f4, -⟩ := f1
  obtain ⟨f5, f6⟩ := itemsAt_append.mp f2
  obtain ⟨f7, f8, -⟩ := f6
  krun h0.imm64 z rax mc.numSlots.toUInt64 c1 => s1 h1
  have hN64 : mc.numSlots.toUInt64.toBitVec = BitVec.ofNat 64 mc.numSlots := rfl
  have fb := flag_slot_b (prof := arch.profile) (g := { s.cpu.gpr with rax := mc.numSlots.toUInt64.toBitVec }) (x := st.vm.pc) (y := mc.numSlots)
    L.rsi hN64 (by omega) (by omega)
  rw [decide_eq_true hlt] at fb
  kruns ExecReach.of_steps (h1.testT z fb M.inJ ⟨c2, c3, trivial⟩) => s2 h2
  have hlow := coldF_low (HL := HL') (R := regOf st.vm) (show 16 ≤ q + 16 by omega) hG
  refine ExecReach.trans (lookup_run z h.codeR h2 (pc := st.vm.pc) (o := q) (.inr rfl) d1 ht (by omega) L.rsi he L.rsp (Nat.zero_le _) (by omega)
    hlow) fun s3 h3 => ?_
  have fs := flag_entry_s (prof := arch.profile) (g := { s.cpu.gpr with rax := e.setWidth 64, rcx := a.codeBase.add (off mc.pcTableTgt) }) (e := e) rfl
  rw [hs] at fs
  kruns ExecReach.of_steps (h3.testT z fs M.inH ⟨e1, e2, trivial⟩) => s4 h4
  krun h4.movsxd z rax rax f3 => s5 h5
  krun h5.addrr z rax rcx f4 => s6 h6
  have hbias := I.biasLt
  refine ExecReach.trans (reload_run z (h6.cast (k' := off hh + itemsLen [Item.ins (movsxd rax rax), .ins (alu64rr .add rax rcx)])
    (by have : (Trjitt.Emit.X64Encoder.movsxd rax rax).length = 3 := rfl
        klen) rfl fun _ hf => hf) (bias := bias) (q := q + 8) hbias (coldF_regs HL' _ (regOf st.vm)) List.mem_cons_self L.rbx L.rsp
    (Nat.zero_le _) (by omega) f5) fun s7 h7 => ?_
  krun h7.addri z rsp 8 f7 => s8 h8
  have hG' : ∀ f ∈ frameG a q 1#64 (wordAt a E q), f ∈ Fact.w64 (.stk (q + 8 + 40)) (regOf st.vm 10).toBitVec ::
      OffS (q + 8 + 40) (coldF HL' (frameG a q 1#64 (wordAt a E q)) (regOf st.vm)) := fun f hf => by
    refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _ hf), ?_⟩)
    obtain ⟨o, v, rfl, h1, h2⟩ := hG f hf
    exact decide_eq_true (Or.inl (by show o + 8 ≤ _; omega))
  have eK : (((e.setWidth 64).setWidth 32).signExtend 64) + a.codeBase.add (off mc.pcTableTgt) = a.codeBase.add K := by
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]; exact hKe
  refine ExecReach.of_steps ((h8.jmpReg z rax K eK hK f8).mono fun s9 h9 => ?_)
  refine live_of_reload hwf S hsz hk hflat h h9 ?_ rfl ?_ ?_ (hG' _ (by unfold frameG; kmem)) (hG' _ (by unfold frameG; kmem)) List.mem_cons_self
  · show s.cpu.gpr.rsp + _ = _
    rw [L.rsp]
    exact addr_add_add _ _ _
  · intro i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  · show s.cpu.gpr.r15 = _
    rw [L.r15]; simp

/-- **Past the last slot, with units left**: the overrun stub, between slots. -/
theorem jump_past (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) (M : MidCode img off n bias pool mc j hh) (hwf : AbiWf a)
    (hN : mc.numSlots < 2 ^ 31) (hge : mc.numSlots ≤ st.vm.pc) (hpc : st.vm.pc < 2 ^ 64) (ht : off mc.overrunStubTgt < img.size)
    (hcu : ¬ st.vm.cu ≤ 0) (h : InMid arch.profile ver cfg a img vmE bias ret thunk (off (lid n 17)) st s) :
    ExecReach arch.profile s (Live arch.profile a img ver cfg vmE bias ret thunk (off mc.overrunStubTgt) st 0) := by
  obtain ⟨E, HL, HL', q, st0, rd, S, hsz, hk, hflat, h⟩ := h
  obtain ⟨kD, C⟩ := I.at_
  have P := S.place
  have htop := P.top
  have z := P.runIn h.env
  have L := h.regs
  have hG := frameG_stack a q 1#64 (wordAt a E q)
  have h0 := h.run P
  obtain ⟨cc, f5'⟩ := itemsAt_append.mp M.bound
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := cc
  obtain ⟨f5, f6⟩ := itemsAt_append.mp f5'
  obtain ⟨f7, f8, -⟩ := f6
  krun h0.imm64 z rax mc.numSlots.toUInt64 c1 => s1 h1
  have hN64 : mc.numSlots.toUInt64.toBitVec = BitVec.ofNat 64 mc.numSlots := rfl
  have fb := flag_slot_b (prof := arch.profile) (g := { s.cpu.gpr with rax := mc.numSlots.toUInt64.toBitVec }) (x := st.vm.pc) (y := mc.numSlots)
    L.rsi hN64 hpc (by omega)
  rw [decide_eq_false (by omega)] at fb
  kruns ExecReach.of_steps (h1.testF z fb M.inJ ⟨c2, c3, trivial⟩) => s2 h2
  have fc := flag_cu (prof := arch.profile) (g := { s.cpu.gpr with rax := mc.numSlots.toUInt64.toBitVec }) (v := st.vm.cu) L.r15
  rw [decide_eq_false hcu] at fc
  kruns ExecReach.of_steps (h2.testF z fc (C.inside 10 (by decide) (by decide)) ⟨c4, c5, trivial⟩) => s3 h3
  refine ExecReach.trans (reload_run z (h3.cast (k' := off (lid n 17) + itemsLen [Item.ins (immInsn rax mc.numSlots.toUInt64),
    .ins (alu64rr .cmp rsi rax), jc .b j, .ins (test64rr x64Cu x64Cu), jc .le (lid n 10)]) (by
      have e1 : (test64rr x64Cu x64Cu).length = 3 := rfl
      have e2 : (test64rr r15 r15).length = 3 := rfl
      simp only [itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len, List.length_cons, List.length_nil, e1, e2]
      omega) rfl fun _ hf => hf) (bias := bias)
    (q := q + 8) I.biasLt (coldF_regs HL' _ (regOf st.vm)) List.mem_cons_self L.rbx L.rsp (Nat.zero_le _) (by omega) f5) fun s7 h7 => ?_
  krun h7.addri z rsp 8 f7 => s8 h8
  have hG' : ∀ f ∈ frameG a q 1#64 (wordAt a E q), f ∈ Fact.w64 (.stk (q + 8 + 40)) (regOf st.vm 10).toBitVec ::
      OffS (q + 8 + 40) (coldF HL' (frameG a q 1#64 (wordAt a E q)) (regOf st.vm)) := fun f hf => by
    refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _ hf), ?_⟩)
    obtain ⟨o, v, rfl, h1, h2⟩ := hG f hf
    exact decide_eq_true (Or.inl (by show o + 8 ≤ _; omega))
  refine ExecReach.of_steps ((h8.jmp z (off mc.overrunStubTgt) ht f8).mono fun s9 h9 => ?_)
  refine live_of_reload hwf S hsz hk hflat h h9 ?_ rfl ?_ ?_ (hG' _ (by unfold frameG; kmem)) (hG' _ (by unfold frameG; kmem)) List.mem_cons_self
  · show s.cpu.gpr.rsp + _ = _
    rw [L.rsp]
    exact addr_add_add _ _ _
  · intro i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl
  · show s.cpu.gpr.r15 = _
    rw [L.r15]; simp

/-- In the middle of a block the meter is the guest's. -/
theorem meter_full (c : Int64) : c.toBitVec = BitVec.ofInt 64 (c.toInt - 0) := by
  rw [Int.sub_zero]; exact BitVec.ofInt_toInt.symm

theorem units_range (c : Int64) : -2 ^ 63 ≤ c.toInt - 0 ∧ c.toInt - 0 < 2 ^ 63 := by
  have h1 := c.le_toInt; have h2 := c.toInt_lt; omega

theorem units_left {c : Int64} (h : ¬ c ≤ 0) : 1 ≤ c.toInt ∧ 0 ≤ (c - 1).toInt := by
  have h1 : 1 ≤ c.toInt := Int64.lt_iff_toInt_lt.mp (Int64.not_le.mp h)
  rw [Arm64SliceSim.cu_pred_toInt h1]; omega

theorem told_of_halt {ec : ExitCode} {vm : VmState} (hcu : 0 ≤ vm.cu.toInt) (h : HaltRel a ec vm s) : Told a 0 ec vm s := by
  unfold Told
  rw [Int.sub_zero, ite_eq_left hcu, Int64.ofInt_toInt]
  exact h

/-- **Past the last slot, out of compute.** -/
theorem jump_ooc (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) (M : MidCode img off n bias pool mc j hh)
    (hN : mc.numSlots < 2 ^ 31) (hge : mc.numSlots ≤ st.vm.pc) (hpc : st.vm.pc < 2 ^ 64)
    (hcu : st.vm.cu ≤ 0) (h : InMid arch.profile ver cfg a img vmE bias ret thunk (off (lid n 17)) st s) :
    ExecReach arch.profile s (Told a 0 .outOfCompute st.vm) := by
  obtain ⟨E, HL, HL', q, st0, rd, S, hsz, hk, hflat, h⟩ := h
  obtain ⟨kD, Rd⟩ := ready_of I S 1#64 (wordAt a E q)
  have P := Rd.place
  have z := P.runIn h.env
  have L := h.regs
  have h0 := h.run P
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := (itemsAt_append.mp M.bound).1
  krun h0.imm64 z rax mc.numSlots.toUInt64 c1 => s1 h1
  have hN64 : mc.numSlots.toUInt64.toBitVec = BitVec.ofNat 64 mc.numSlots := rfl
  have fb := flag_slot_b (prof := arch.profile) (g := { s.cpu.gpr with rax := mc.numSlots.toUInt64.toBitVec }) (x := st.vm.pc) (y := mc.numSlots)
    L.rsi hN64 hpc (by omega)
  rw [decide_eq_false (by omega)] at fb
  kruns ExecReach.of_steps (h1.testF z fb M.inJ ⟨c2, c3, trivial⟩) => s2 h2
  have fc := flag_cu (prof := arch.profile) (g := { s.cpu.gpr with rax := mc.numSlots.toUInt64.toBitVec }) (v := st.vm.cu) L.r15
  rw [decide_eq_true hcu] at fc
  kruns ExecReach.of_steps (h2.testT z fc (Rd.core.inside 10 (by decide) (by decide)) ⟨c4, c5, trivial⟩) => s3 h3
  have h4 := h.of_cs (rd' := rd) (pc' := st.vm.pc) P Rd.stk h3 ⟨L.rbx, L.rsp, L.rsi, L.r8, L.r9, L.r15, L.rdi⟩ (coldF_regs HL' _ _) fun _ hf _ => hf
  obtain ⟨bE, ooc, com, hem⟩ := Rd.epil
  exact ooc_haltRel P Rd.entry Rd.ctx Rd.halt h4 rfl (meter_full _) (units_range _) (fun i hi => regOf_num st.vm hi) Rd.biasLt hem

/-! ## One word -/

/-- The stepper with everything it relies on, for the run `InMid` speaks of. -/
theorem InMid.ready (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) {E : State} {HL : HostLayout} {q : Nat}
    {st0 : PackedIrState} (S : Start arch.profile ver cfg a img vmE bias ret thunk HL q st0 E) :
    ∃ kD, Ready arch H cfg img off n pool tl ts epi mid dict bias (off core) kD (q + 16) (frameG a q 1#64 (wordAt a E q)) E :=
  ready_of I S 1#64 (wordAt a E q)

/-- **Out of compute in front of a word.** -/
theorem word_ooc (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) {w : Nat} {op : UInt8}
    (hop : CodeBuf.SliceAt img w [op]) (hm : mid.isSome = true) (hcu : st.vm.cu ≤ 0)
    (h : AtWord arch.profile ver cfg a img vmE bias ret thunk (off (lid n 26)) w st s) :
    ExecReach arch.profile s (Told a 0 .outOfCompute st.vm) := by
  obtain ⟨⟨E, HL, HL', q, st0, rd, S, hsz, hk, hflat, h⟩, hrdx⟩ := h
  obtain ⟨kD, Rd⟩ := InMid.ready I S
  have P := Rd.place
  have L := h.regs
  refine ExecReach.trans (meter_run (P.runIn h.env) h.codeR Rd.core.meter (h.run P) L.r8 (v := st.vm.cu) (.inr L.r15) hrdx hop
    fun e => absurd (e.symm.trans hm) (by decide)) fun s1 h1 => ?_
  dsimp only at h1
  unfold meterNext at h1
  rw [ite_eq_right (by decide), ite_eq_left hcu] at h1
  have h2 := h.of_cs (rd' := rd) (pc' := st.vm.pc) P Rd.stk h1 ⟨L.rbx, L.rsp, L.rsi, L.r8, L.r9, L.r15, L.rdi⟩ (coldF_regs HL' _ _) fun _ hf _ => hf
  obtain ⟨bE, ooc, com, hem⟩ := Rd.epil
  exact ooc_haltRel P Rd.entry Rd.ctx Rd.halt h2 rfl (meter_full _) (units_range _) (fun i hi => regOf_num st.vm hi) Rd.biasLt hem

/-- What a straight-line instruction leaves alone in the guest. -/
theorem straight_kept {p : PackedIrProg} (sys : SyscallHandler) {i : Insn} {tok : Token} (he : encodeColdInsn p.version i = some tok)
    {st st' : PackedIrState} (h : stepOpView p sys (IrOpView.ofInsn i) st true = .cont st') :
    Kept st st' ∧ st'.vm.cu = st.vm.cu - 1 ∧ st'.coldMidBlock = !p.isLeader st'.vm.pc := by
  revert h
  cases i <;> first
    | (simp only [encodeColdInsn, reduceCtorEq] at he; done)
    | skip
  all_goals
    simp only [IrOpView.ofInsn, stepOpView]
    first
      | (rintro ⟨⟩; exact ⟨⟨size_set! _ _ _, rfl, extMemLayoutEq_refl _⟩, rfl, rfl⟩)
      | (split <;> rename_i heq <;> first
          | (intro h; cases h; done)
          | (rintro ⟨⟩; exact ⟨⟨size_set! _ _ _, rfl, extMemLayoutEq_refl _⟩, rfl, rfl⟩)
          | (rintro ⟨⟩; exact ⟨⟨rfl, rfl, extMemLayoutEq_guestMem_storeWithCfg heq⟩, rfl, rfl⟩))

/-- A straight-line instruction goes on at the next slot, or the one behind it. -/
theorem straight_pc {p : PackedIrProg} (sys : SyscallHandler) {i : Insn} {tok : Token} (he : encodeColdInsn p.version i = some tok)
    {st st' : PackedIrState} (h : stepOpView p sys (IrOpView.ofInsn i) st true = .cont st') : st'.vm.pc ≤ st.vm.pc + 2 := by
  revert h
  cases i <;> first
    | (simp only [encodeColdInsn, reduceCtorEq] at he; done)
    | skip
  all_goals
    simp only [IrOpView.ofInsn, stepOpView]
    first
      | (rintro ⟨⟩; first | exact Nat.le_refl _ | exact Nat.le_succ _)
      | (split <;> first
          | (intro h; cases h; done)
          | (rintro ⟨⟩; first | exact Nat.le_refl _ | exact Nat.le_succ _))

/-- **One straight-line word of a mid-block run**, up to the jump label. -/
theorem straight_mid (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) {prog : PackedIrProg} (hver : prog.version = ver)
    (hcfg : prog.cfg = cfg) {i : Insn} (hi : RegsIn i) {tok : Token} (he : encodeColdInsn ver i = some tok) {w : Nat} (hT : TokAt img w tok)
    (hm : mid.isSome = true) (hcu : ¬ st.vm.cu ≤ 0)
    (h : AtWord arch.profile ver cfg a img vmE bias ret thunk (off (lid n 26)) w st s) :
    X64Arch.OReach arch H s (fun s' => match stepOpView prog sys (IrOpView.ofInsn i) st true with
      | .cont st' => InMid arch.profile ver cfg a img vmE bias ret thunk (off (lid n 17)) st' s'
      | .halt code vm => Told a 0 code vm s'
      | _ => False) := by
  obtain ⟨⟨E, HL, HL', q, st0, rd, S, hsz, hk, hflat, h⟩, hrdx⟩ := h
  obtain ⟨kD, Rd⟩ := InMid.ready I S
  have P := Rd.place
  have L := h.regs
  have hopc : (unpackColdWord tok.1).opc ≠ 0 := (ColdTok.insn hi he).opc_ne
  refine X64Arch.OReach.trans (lift_exec (word_decode P Rd.core (P.runIn h.env) h.codeR (h.run P) L (.inr ⟨st.vm.cu, rfl, hcu⟩)
    (fun e => absurd (e.symm.trans hm) (by decide)) hT.word hopc hrdx)) fun s1 h1 => ?_
  refine X64Arch.OReach.trans (insn_step Rd hver hcfg hi he (by rw [hk.size]; exact hsz) true h (β := 0) (units_left hcu).1
    ⟨by have := (units_left hcu).1; omega, (units_range _).2⟩ (by unfold backCu; rw [ite_eq_right (by decide)]; exact meter_full _) hT h1) fun s2 h2 => ?_
  replace h2 := h2.resolve_right fun hd => by have := (units_left hcu).1; have := hd.1; omega
  split at h2
  · rename_i st' heq
    obtain ⟨HL2, e2, h2⟩ := h2
    rw [heq]
    obtain ⟨k1, k2, -⟩ := straight_kept sys (hver ▸ he) heq
    have L2 := h2.regs
    refine lift_exec ((again_run (P.runIn h2.env) Rd.core.next (h2.run P) fun e => absurd (e.symm.trans hm) (by decide)).mono fun s3 h3 => ?_)
    rw [ite_eq_left L2.r8] at h3
    have hcu' : payCu 1#64 st.vm.cu.toBitVec = st'.vm.cu.toBitVec := by
      unfold payCu; rw [ite_eq_right (by decide), k2]; rfl
    have h4 := h2.of_cs P Rd.stk h3 L2 (coldF_regs HL2 _ _) fun _ hf _ => hf
    rw [hcu', show payRf 1#64 0#64 = 0#64 from rfl] at h4
    exact ⟨E, HL, HL2, q, st0, rd, S, hsz, hk.trans k1, e2.trans hflat, h4⟩
  · rename_i heq
    rw [heq]
    exact X64Arch.OReach.refl h2
  · exact h2.elim

#trjitt_verify_axioms jump_past
#trjitt_verify_axioms word_ooc
#trjitt_verify_axioms straight_mid
#trjitt_verify_axioms jump_word
#trjitt_verify_axioms jump_hot

end

end Trjitt.Backend.X64ColdSim
