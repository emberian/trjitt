import Trjitt.Backend.X64ColdMidDispatch
import Trjitt.Backend.X64MemServe

/-!
# The call words in the middle of a block

`word_callImm` and `word_callReg` check the call depth and the target, park the return
slot and the callee's slot in the frame, put the guest registers back and stand at label 20 (`OutAt`), or trap. `sys_word` and `sys_out` run a
syscall word through the trampoline, one step of the host contract and back to label 21, in the placement the host left guest memory
in, or unwind to the C caller.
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
open Trjitt.Backend.X64HostOracle (GuestMapped HostLayout HostCallContract HostSide)
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64OpSimMem (MemInv extLayout_flat)
open Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64OpSimAlu32 Trjitt.Backend.X64OpSimAlu32.RegInsn

set_option maxHeartbeats 400000
set_option maxRecDepth 8192

attribute [local irreducible] LAt

section
variable {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi k : Nat} {c : Bool} {s0 s : State} {g : Gprs} {F : List Fact}

theorem _root_.Trjitt.Backend.X64CallKit.CS.leaDisp (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (dst base : X64Reg)
    (disp : Int32) (hc : CodeBuf.SliceAt img k ((lea64Disp dst base disp).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (lea64Disp dst base disp).length) (g.set dst (g.get base + disp.toBitVec.signExtend 64)) F) := by
  have hb := h.code z hc
  rw [← h.rip] at hb
  refine (step_lea64Disp prof s dst base disp h.tf hb).mono fun s' hs => h.of_stateAt ?_
  have hb' := hs.base
  rw [h.rip, addr_add_add, h.gpr] at hb'
  exact hb'

/-- The target check of an indirect call: an address in the text, turned into its slot. -/
theorem target_check {off : UInt32 → Nat} {inv : UInt32} (z : RunIn prof a img hi s0) (hi' : off inv < img.size) (h : CS a lo hi c s0 k g F s)
    {v text ns : UInt64} (hv : g.r12 = v.toBitVec)
    (hc : ItemsAt img off k [.ins (mov64rr rax r12), .ins (immInsn rdx text), .ins (alu64rr .sub rax rdx), jc .b inv,
      .ins (shift64imm .shr rax 3), .ins (immInsn rdx ns), .ins (alu64rr .cmp rax rdx), jc .ae inv]) :
    ExecReach prof s (fun t =>
      ((v < text ∨ ns.toNat ≤ (v - text).toNat / 8) ∧ ∃ x y, CS a lo hi c s0 (off inv) { g with rax := x, rdx := y } F t) ∨
      (¬ v < text ∧ (v - text).toNat / 8 < ns.toNat ∧
        CS a lo hi c s0 (k + itemsLen [Item.ins (mov64rr rax r12), .ins (immInsn rdx text), .ins (alu64rr .sub rax rdx), jc .b inv,
          .ins (shift64imm .shr rax 3), .ins (immInsn rdx ns), .ins (alu64rr .cmp rax rdx), jc .ae inv])
          { g with rax := BitVec.ofNat 64 ((v - text).toNat / 8), rdx := ns.toBitVec } F t)) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, -⟩ := hc
  krun h.mov64rr z rax r12 c1 => s1 h1
  krun h1.imm64 z rdx text c2 => s2 h2
  replace h2 := h2.cast (g' := { g with rax := v.toBitVec, rdx := text.toBitVec }) rfl (by rw [← hv]) fun _ hf => hf
  have hsub := h2.aluJcc z (g' := { g with rax := v.toBitVec - text.toBitVec, rdx := text.toBitVec }) (alu64rr .sub rax rdx) .b (off inv) _ _ rfl hi'
    (fun _ _ _ _ is => K.sub64rr is rax rdx _ (h2.code z c3) rfl) c4
  refine ExecReach.trans (ExecReach.of_steps hsub) fun s3 h3 => ?_
  by_cases hlt : v < text
  · have hx : ccVal .b (decide (v.toBitVec.toNat < text.toBitVec.toNat)) (v.toBitVec == text.toBitVec) = true := decide_eq_true hlt
    exact ExecReach.refl (.inl ⟨.inl hlt, _, _, h3.cast (ite_eq_left hx) rfl fun _ hf => hf⟩)
  have hx : ¬ ccVal .b (decide (v.toBitVec.toNat < text.toBitVec.toNat)) (v.toBitVec == text.toBitVec) = true := by
    show ¬ decide (v.toBitVec.toNat < text.toBitVec.toNat) = true
    rw [decide_eq_true_iff]; exact hlt
  replace h3 := h3.cast (ite_eq_right hx) rfl (fun _ hf => hf)
  krun h3.shift64 z .shr rax 3 c5 => s4 h4
  have e3 : evalX64Shift .shr (v.toBitVec - text.toBitVec) ((3 : UInt8).toNat % 64) = BitVec.ofNat 64 ((v - text).toNat / 8) := by
    show (v.toBitVec - text.toBitVec) >>> 3 = _
    apply BitVec.eq_of_toNat_eq
    have e : (v - text).toNat = (v.toBitVec - text.toBitVec).toNat := rfl
    have := (v.toBitVec - text.toBitVec).isLt
    rw [e, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [e3] at h4
  krun h4.imm64 z rdx ns c6 => s5 h5
  have hcmp := h5.aluJcc z (g' := { g with rax := BitVec.ofNat 64 ((v - text).toNat / 8), rdx := ns.toBitVec }) (alu64rr .cmp rax rdx) .ae (off inv) _ _ rfl hi'
    (fun _ _ _ _ is => K.cmp64rr is rax rdx _ (h5.code z c7) rfl) c8
  refine (ExecReach.of_steps hcmp).mono fun s6 h6 => ?_
  have ht : (BitVec.ofNat 64 ((v - text).toNat / 8)).toNat = (v - text).toNat / 8 := by
    have : (v - text).toNat < 2 ^ 64 := (v - text).toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases hge : ns.toNat ≤ (v - text).toNat / 8
  · have hy : ccVal .ae (decide ((BitVec.ofNat 64 ((v - text).toNat / 8)).toNat < ns.toBitVec.toNat)) (BitVec.ofNat 64 ((v - text).toNat / 8) == ns.toBitVec) = true := by
      show (!decide _) = true
      rw [ht, show ns.toBitVec.toNat = ns.toNat from rfl, decide_eq_false (by omega)]; rfl
    exact .inl ⟨.inr hge, _, _, h6.cast (ite_eq_left hy) rfl fun _ hf => hf⟩
  · have hy : ¬ ccVal .ae (decide ((BitVec.ofNat 64 ((v - text).toNat / 8)).toNat < ns.toBitVec.toNat)) (BitVec.ofNat 64 ((v - text).toNat / 8) == ns.toBitVec) = true := by
      show ¬ (!decide _) = true
      rw [ht, show ns.toBitVec.toNat = ns.toNat from rfl, decide_eq_true (by omega)]; decide
    exact .inr ⟨hlt, by omega, h6.cast ((ite_eq_right hy).trans (by simp [itemsLen, Item.len, Nat.add_assoc])) rfl fun _ hf => hf⟩

/-- The largest depth that may still call, as the stepper compares it. -/
theorem maxDepth_toNat {mc : X64ColdMidConfig} (h : mc.cfg.maxCallDepth < 2 ^ 31) :
    ((maxDepth mc).toBitVec.signExtend 64).toNat = mc.cfg.maxCallDepth - 1 := by
  have e : maxDepth mc = Int32.ofInt ((mc.cfg.maxCallDepth - 1 : Nat) : Int) := by
    unfold maxDepth
    congr 1
    split <;> omega
  rw [e]; exact maxDepth_sext _ h

end

section
variable {arch : X64Arch} {ver : Version} {a : X64Abi} {sys : SyscallHandler}
  {H : HostCallContract ver arch.profile (oracleEnv a) sys} {cfg : AgaveConfig} {img : ByteArray} {off : UInt32 → Nat} {n : Nat}
  {core pool tl ts epi : UInt32} {mid : Option X64ColdMidConfig} {dict bias : Nat} {vmE : VmState}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {s : State} {mc : X64ColdMidConfig} {j hh : UInt32} {st : PackedIrState}

/-- **At label 20**, about to call slot `tgt` out of the slot `st` stands at. -/
def OutAt (arch : X64Arch) (ver : Version) (cfg : AgaveConfig) (a : X64Abi) (img : ByteArray) (off : UInt32 → Nat) (n : Nat) (vmE : VmState)
    (bias : Nat) (ret : Nat → Addr → Prop) (thunk : CallKind → Addr → Prop) (st : PackedIrState) (tgt : Nat) (t : State)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  Live arch.profile a img ver cfg vmE bias ret thunk (off (lid n 20)) st 1 t policy ∧
    load64 t.proc.mm.mem (Addr.add (t.cpu.gpr.get rsp) 16) = BitVec.ofNat 64 (st.vm.pc + 1) ∧
    load64 t.proc.mm.mem (Addr.add (t.cpu.gpr.get rsp) 24) = BitVec.ofNat 64 tgt

/-- **Out of a call word**: with both slots parked in the frame, the registers back and the jump to label 20. -/
theorem leave_out (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen) (hwf : AbiWf a) (hb : bias < 2 ^ 31) (h20 : off (lid n 20) < img.size)
    {E s0 : State} {HL HL' : HostLayout} {q k0 tgt : Nat} {st0 : PackedIrState}
    {rd : BitVec 64} (T : Tracked arch ver cfg a img vmE bias ret thunk st E s0 HL HL' q st0 rd k0) {g : Gprs} {k : Nat} {F : List Fact}
    (h : CS a 0 (q + 16 + 40) true s0 k g F s) (hF : ∀ f ∈ midF a E HL' q st, f ∈ F) (hrbx : g.rbx = a.ctx)
    (hrsp : g.rsp = a.stackBase.add (q + 8)) (h15 : g.r15 = st.vm.cu.toBitVec - 1#64)
    (w32 : Fact.w64 (.stk (q + 32)) (BitVec.ofNat 64 (st.vm.pc + 1)) ∈ F) (w40 : Fact.w64 (.stk (q + 40)) (BitVec.ofNat 64 tgt) ∈ F)
    (hc : ItemsAt img off k (backItems bias ++ [jm (lid n 20)])) :
    ExecReach arch.profile s (OutAt arch ver cfg a img off n vmE bias ret thunk st tgt) := by
  obtain ⟨c1, c2, -⟩ := itemsAt_append.mp hc
  refine ExecReach.trans (reload_live hwf hb T h hF hrbx hrsp h15 c1) fun s1 h1 => ?_
  obtain ⟨g', hc', -, -, hsp, hL⟩ := h1
  have htop := T.start.place.top
  have z : RunIn arch.profile a img 0 s1 := ⟨hwf, (hL.between hwf).env himg, by omega⟩
  have keep : ∀ {o : Nat} {v : BitVec 64}, o + 8 ≤ q + 48 → Fact.w64 (.stk o) v ∈ F → load64 s1.proc.mm.mem (a.stackBase.add o) = v := fun ho hm =>
    (hc'.held _ (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hm, decide_eq_true (Or.inl ho)⟩))).2
  have e1 : s1.cpu.gpr.get rsp = a.stackBase.add (q + 16) := by rw [hc'.gpr]; exact hsp
  have h0 := CS.start (lo := 0) (c := false) (F := []) z hL.2.1.1 (fun _ hf => nomatch hf)
  refine ExecReach.of_steps ((h0.jmp z _ h20 c2).mono fun t ht => ⟨live_run hwf hroom himg hL e1 (by omega) (Nat.zero_le _) ht (fun _ _ _ _ _ => rfl) rfl, ?_, ?_⟩)
  all_goals
    have e2 : t.cpu.gpr.get rsp = a.stackBase.add (q + 16) := by rw [ht.gpr]; exact e1
    rw [e2, addr_add_add, zone_load hwf ht.wrote (Nat.zero_le _) (by omega)]
  · exact keep (by omega) w32
  · exact keep (by omega) w40

/-- The slot behind the one in `rsi`. -/
theorem next_slot (pc : Nat) : BitVec.ofNat 64 pc + (1 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 (pc + 1) := by
  rw [show (1 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 1 by decide]; exact (BitVec.ofNat_add pc 1).symm

/-- The parking places are free. -/
theorem midF_clear {E : State} {HL' : HostLayout} {q o : Nat} (ho : q + 32 ≤ o) : Clear 8 (.stk o) (midF a E HL' q st) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · trivial
  rcases List.mem_append.mp hf with hf | hf
  · unfold frameG at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact Or.inl (by show _ + 8 ≤ o; omega)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf; trivial

/-- What a call word does behind its checks: park the slot behind it and the callee's, and leave. -/
def parkItems (bias n : Nat) (r1 r2 : X64Reg) : List Item :=
  [.ins (lea64Disp r1 rsi 1), .ins (mov64mr rsp (frameOffWin0Spill + 8) r1), .ins (mov64mr rsp (frameOffWin1Spill + 8) r2)] ++
    (backItems bias ++ [jm (lid n 20)])

theorem park_out (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen) (hb : bias < 2 ^ 31) (h20 : off (lid n 20) < img.size)
    {E s0 : State} {HL HL' : HostLayout} {q k0 tgt : Nat} {st0 : PackedIrState} {rd : BitVec 64} {f : Fields}
    (T : Tracked arch ver cfg a img vmE bias ret thunk st E s0 HL HL' q st0 rd k0) {g : Gprs} (La : Hand a q st rd f g) {k : Nat}
    (h : CS a 0 (q + 16 + 40) true s0 k g (midF a E HL' q st) s) {r1 r2 : X64Reg} (h1 : r1 = rax ∨ r1 = rdx) (h12 : r1 ≠ r2)
    (h2 : g.get r2 = BitVec.ofNat 64 tgt) (hc : ItemsAt img off k (parkItems bias n r1 r2)) :
    ExecReach arch.profile s (OutAt arch ver cfg a img off n vmE bias ret thunk st tgt) := by
  have P := T.start.place
  have htop := P.top
  have z := P.runIn T.cold.env
  obtain ⟨b3, b4⟩ := itemsAt_append.mp hc
  have l3 : itemsLen [Item.ins (lea64Disp r1 rsi 1), .ins (mov64mr rsp (frameOffWin0Spill + 8) r1), .ins (mov64mr rsp (frameOffWin1Spill + 8) r2)] =
      (lea64Disp r1 rsi 1).length + (mov64mr rsp (frameOffWin0Spill + 8) r1).length + (mov64mr rsp (frameOffWin1Spill + 8) r2).length := by
    simp [itemsLen, Item.len, Nat.add_assoc]
  rw [l3, ← Nat.add_assoc, ← Nat.add_assoc] at b4
  obtain ⟨d1, d2, d3, -⟩ := b3
  krun h.leaDisp z r1 rsi 1 d1 => s1 h1'
  rw [show g.rsi = BitVec.ofNat 64 st.vm.pc from La.1.rsi, next_slot] at h1'
  have keepR : ∀ r : X64Reg, r ≠ rax → r ≠ rdx → (g.set r1 (BitVec.ofNat 64 (st.vm.pc + 1))).get r = g.get r := fun r hr1 hr2 =>
    gprs_get_set_ne _ (fun e => h1.elim (fun h => hr1 (e.symm.trans h)) (fun h => hr2 (e.symm.trans h))) _
  have esp : (g.set r1 (BitVec.ofNat 64 (st.vm.pc + 1))).get rsp = a.stackBase.add (q + 8) := (keepR rsp (by decide) (by decide)).trans La.1.rsp
  krun h1'.store z rsp (frameOffWin0Spill + 8) r1 (.stk (q + 32)) (by show _ ≤ a.stackDepth + 8; omega) ⟨Nat.zero_le _, by omega⟩
    (midF_clear (Nat.le_refl _)) (by rw [esp]; exact addr_add_add _ _ _) d2 => s2 h2'
  rw [gprs_get_set_self] at h2'
  krun h2'.store z rsp (frameOffWin1Spill + 8) r2 (.stk (q + 40)) (by show _ ≤ a.stackDepth + 8; omega) ⟨Nat.zero_le _, by omega⟩
    (by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact Or.inl (by show q + 32 + 8 ≤ q + 40; omega)
      · exact midF_clear (by omega) f hf) (by rw [esp]; exact addr_add_add _ _ _) d3 => s3 h3'
  rw [gprs_get_set_ne _ h12 _, h2] at h3'
  exact leave_out hroom himg P.wf hb h20 T h3' (fun f hf => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))
    ((keepR rbx (by decide) (by decide)).trans La.1.rbx) esp ((keepR r15 (by decide) (by decide)).trans La.1.r15)
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self b4

/-- **The depth check of a call word.** -/
theorem depth_check (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) (MH : MidHalt img off n bias epi)
    (hcc : mc.cfg = cfg) (hmax : cfg.maxCallDepth < 2 ^ 31) (hcu : ¬ st.vm.cu ≤ 0)
    {E s0 : State} {HL HL' : HostLayout} {q k0 : Nat} {st0 : PackedIrState} {rd : BitVec 64} {f : Fields}
    (T : Tracked arch ver cfg a img vmE bias ret thunk st E s0 HL HL' q st0 rd k0) {g : Gprs} (La : Hand a q st rd f g) {k : Nat}
    (h : CS a 0 (q + 16 + 40) true s0 k g (midF a E HL' q st) s)
    (hc : ItemsAt img off k [.ins (mov64rm rax rsp (frameOffCallDepth + 8)), .ins (alu64ri32 .cmp rax (maxDepth mc)), jc .ae (lid n 24)]) :
    ExecReach arch.profile s (fun t =>
      (st.vm.frames.size + 1 ≥ cfg.maxCallDepth ∧ HaltRel a .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } t) ∨
      (¬ st.vm.frames.size + 1 ≥ cfg.maxCallDepth ∧ CS a 0 (q + 16 + 40) true s0
        (k + (mov64rm rax rsp (frameOffCallDepth + 8)).length + (alu64ri32 .cmp rax (maxDepth mc)).length + 6)
        { g with rax := BitVec.ofNat 64 st.vm.frames.size } (midF a E HL' q st) t)) := by
  subst hcc
  have P := T.start.place
  have z := P.runIn T.cold.env
  obtain ⟨c1, c2, c3, -⟩ := hc
  have hcalls : st0.vm.frames.size ≤ mc.cfg.maxCallDepth := T.start.inv.calls
  rw [← T.kept.frames] at hcalls
  krun (T.depth h).load z rax rsp (frameOffCallDepth + 8) (.stk (q + 56)) _ List.mem_cons_self
    (by show g.rsp + _ = _
        rw [show g.rsp = a.stackBase.add (q + 8) from La.1.rsp]; exact addr_add_add _ _ _) c1 => s1 h1
  have h1' := h1.cast (F' := midF a E HL' q st) rfl rfl fun _ hf => List.mem_cons_of_mem _ hf
  have hd : (BitVec.ofNat 64 st.vm.frames.size).toNat = st.vm.frames.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases hx : st.vm.frames.size + 1 ≥ mc.cfg.maxCallDepth
  · refine ExecReach.trans (ExecReach.of_steps (h1'.cmpJae_t z rax _ (off (lid n 24)) (MH.inside 24 (by decide) (by decide)) c2 c3
      (by show _ ≤ (BitVec.ofNat 64 st.vm.frames.size).toNat; rw [maxDepth_toNat hmax, hd]; omega))) fun s2 h2 => ?_
    exact (trap_mid I T (f := f) (g := { g with rax := BitVec.ofNat 64 st.vm.frames.size })
      ⟨⟨La.1.rbx, La.1.rsp, La.1.rsi, La.1.r8, La.1.r9, La.1.r15, La.1.rdi⟩, La.2⟩ (by decide) MH.depth
      (vm := { st.vm with cu := st.vm.cu - 1 }) rfl rfl rfl hcu h2).mono fun t ht => .inl ⟨hx, ht⟩
  · exact ExecReach.of_steps ((h1'.cmpJae_f z rax _ (off (lid n 24)) (MH.inside 24 (by decide) (by decide)) c2 c3
      (by show (BitVec.ofNat 64 st.vm.frames.size).toNat < _; rw [maxDepth_toNat hmax, hd]; omega)).mono fun s2 h2 => .inr ⟨hx, h2⟩)

/-- **A direct call in the middle of a block**, up to the shared call sequence. -/
theorem word_callImm (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) (MH : MidHalt img off n bias epi)
    (hMC : ∀ kD, kD = off (lid n 5) + (mov32rr rax r10).length + (alu32ri32 .and rax 0x3F).length → MidCases img off n bias mc tl ts kD)
    (h20 : off (lid n 20) < img.size) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hcc : mc.cfg = cfg) (hmax : cfg.maxCallDepth < 2 ^ 31) (hN : mc.numSlots < 2 ^ 31)
    (hm : mid.isSome = true) (hcu : ¬ st.vm.cu ≤ 0) {w : Nat} {t : UInt32} (ht : t.toNat < mc.numSlots) (hW : WordAt img w ⟨coldOpcCallImm, 0, 0, 0, t⟩)
    (h : AtWord arch.profile ver cfg a img vmE bias ret thunk (off (lid n 26)) w st s) :
    ExecReach arch.profile s (fun u =>
      (st.vm.frames.size + 1 ≥ cfg.maxCallDepth ∧ HaltRel a .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } u) ∨
      (¬ st.vm.frames.size + 1 ≥ cfg.maxCallDepth ∧ OutAt arch ver cfg a img off n vmE bias ret thunk st t.toNat u)) := by
  refine ExecReach.trans (to_tail I hMC hm hcu hW (show 25 < (coldOpcCallImm &&& coldOpcMask).toNat by decide)
    (show (coldOpcCallImm &&& coldOpcMask).toNat < 30 by decide) (show (0 : UInt8).toNat < 11 by decide)
    (fun _ => show (0 : UInt8).toNat < 11 by decide) h) fun s1 h1 => ?_
  obtain ⟨E, HL, HL', q, st0, rd, g, k, T, La, lat, room, hc⟩ := h1
  have P := T.start.place
  have htop := P.top
  have z := P.runIn T.cold.env
  have hrax : (decoded g (regOf st.vm) ⟨coldOpcCallImm, 0, 0, 0, t⟩).get rax = BitVec.ofNat 64 coldOpcCallImm.toNat := by
    show BitVec.ofNat 64 (coldOpcCallImm &&& coldOpcMask).toNat = _; decide
  unfold midTailL at lat room
  simp only [codeLen_append] at room
  obtain ⟨l1, -⟩ := lat_append.mp lat
  refine ExecReach.trans (cases_hit z hc hrax (x := (coldOpcCallImm, callImmItems bias mc (lid n 23) (lid n 24))) rfl l1 (by omega)) fun s2 h2 => ?_
  obtain ⟨kb, h2, hb⟩ := h2
  have eb : callImmItems bias mc (lid n 23) (lid n 24) ++ [jm (lid n 20)] =
      [.ins (immInsn rdx mc.numSlots.toUInt64), .ins (alu64rr .cmp r14 rdx), jc .ae (lid n 23)] ++
      ([.ins (mov64rm rax rsp (frameOffCallDepth + 8)), .ins (alu64ri32 .cmp rax (maxDepth mc)), jc .ae (lid n 24)] ++
      parkItems bias n rax r14) := by simp [callImmItems, backItems, parkItems]
  rw [show (coldOpcCallImm, callImmItems bias mc (lid n 23) (lid n 24)).2 = callImmItems bias mc (lid n 23) (lid n 24) from rfl, eb] at hb
  obtain ⟨b1, hb⟩ := itemsAt_append.mp hb
  obtain ⟨b2, b3⟩ := itemsAt_append.mp hb
  obtain ⟨c1, c2, c3, -⟩ := b1
  krun h2.imm64 z rdx mc.numSlots.toUInt64 c1 => s3 h3
  have e14 : (t.toBitVec.setWidth 64).toNat = t.toNat := by
    rw [BitVec.toNat_setWidth]
    have : t.toBitVec.toNat < 2 ^ 32 := t.toBitVec.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have en : mc.numSlots.toUInt64.toBitVec.toNat = mc.numSlots := by show mc.numSlots % 2 ^ 64 = _; omega
  have hcmp := h3.aluJcc z (g' := { decoded g (regOf st.vm) ⟨coldOpcCallImm, 0, 0, 0, t⟩ with rdx := mc.numSlots.toUInt64.toBitVec }) (alu64rr .cmp r14 rdx) .ae (off (lid n 23)) _ _ rfl
    (MH.inside 23 (by decide) (by decide)) (fun _ _ _ _ is => K.cmp64rr is r14 rdx _ (h3.code z c2) rfl) c3
  refine ExecReach.trans (ExecReach.of_steps hcmp) fun s4 h4 => ?_
  have hx : ¬ ccVal .ae (decide ((t.toBitVec.setWidth 64).toNat < mc.numSlots.toUInt64.toBitVec.toNat)) (t.toBitVec.setWidth 64 == mc.numSlots.toUInt64.toBitVec) = true := by
    show ¬ (!decide _) = true
    rw [e14, en, decide_eq_true ht]; decide
  replace h4 := h4.cast (ite_eq_right hx) rfl (fun _ hf => hf)
  have l1 : itemsLen [Item.ins (immInsn rdx mc.numSlots.toUInt64), .ins (alu64rr .cmp r14 rdx), jc .ae (lid n 23)] =
      (immInsn rdx mc.numSlots.toUInt64).length + (alu64rr .cmp r14 rdx).length + 6 := by simp [itemsLen, Item.len, Nat.add_assoc]
  have l2 : itemsLen [Item.ins (mov64rm rax rsp (frameOffCallDepth + 8)), .ins (alu64ri32 .cmp rax (maxDepth mc)), jc .ae (lid n 24)] =
      (mov64rm rax rsp (frameOffCallDepth + 8)).length + (alu64ri32 .cmp rax (maxDepth mc)).length + 6 := by simp [itemsLen, Item.len, Nat.add_assoc]
  rw [l2, ← Nat.add_assoc, ← Nat.add_assoc] at b3
  rw [l1, ← Nat.add_assoc, ← Nat.add_assoc] at b2 b3
  refine ExecReach.trans (depth_check I MH hcc hmax hcu T (f := ⟨coldOpcCallImm, 0, 0, 0, t⟩) (g := { decoded g (regOf st.vm) ⟨coldOpcCallImm, 0, 0, 0, t⟩ with rdx := mc.numSlots.toUInt64.toBitVec })
    ⟨⟨La.1.rbx, La.1.rsp, La.1.rsi, La.1.r8, La.1.r9, La.1.r15, La.1.rdi⟩, La.2⟩ h4 b2) fun s5 h5 => ?_
  rcases h5 with ⟨hx, h5⟩ | ⟨hx, h5⟩
  · exact ExecReach.refl (.inl ⟨hx, h5⟩)
  refine (park_out hroom himg I.biasLt h20 T (f := ⟨coldOpcCallImm, 0, 0, 0, t⟩) ?_ h5
    (.inl rfl) (by decide) (tgt := t.toNat) ?_ b3).mono fun u hu => .inr ⟨hx, hu⟩
  · exact ⟨⟨La.1.rbx, La.1.rsp, La.1.rsi, La.1.r8, La.1.r9, La.1.r15, La.1.rdi⟩, La.2⟩
  show t.toBitVec.setWidth 64 = _
  apply BitVec.eq_of_toNat_eq
  rw [e14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **An indirect call in the middle of a block**, up to the shared call sequence. -/
theorem word_callReg (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias) (MH : MidHalt img off n bias epi)
    (hMC : ∀ kD, kD = off (lid n 5) + (mov32rr rax r10).length + (alu32ri32 .and rax 0x3F).length → MidCases img off n bias mc tl ts kD)
    (h20 : off (lid n 20) < img.size) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen)
    (hcc : mc.cfg = cfg) (hmax : cfg.maxCallDepth < 2 ^ 31) (hN : mc.numSlots < 2 ^ 31)
    (hm : mid.isSome = true) (hcu : ¬ st.vm.cu ≤ 0) {w : Nat} {r : Sbpf.Reg} (hr : r.toNat < 11) (hW : WordAt img w ⟨coldOpcCallReg, r, 0, 0, 0⟩)
    (h : AtWord arch.profile ver cfg a img vmE bias ret thunk (off (lid n 26)) w st s) :
    ExecReach arch.profile s (fun u =>
      (st.vm.frames.size + 1 ≥ cfg.maxCallDepth ∧ HaltRel a .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } u) ∨
      (¬ st.vm.frames.size + 1 ≥ cfg.maxCallDepth ∧ (st.vm.getReg r < cfg.textVaddr ∨ mc.numSlots ≤ (st.vm.getReg r - cfg.textVaddr).toNat / 8) ∧
        HaltRel a .invalidCallTarget { st.vm with cu := st.vm.cu - 1 } u) ∨
      (¬ st.vm.frames.size + 1 ≥ cfg.maxCallDepth ∧ ¬ st.vm.getReg r < cfg.textVaddr ∧ (st.vm.getReg r - cfg.textVaddr).toNat / 8 < mc.numSlots ∧
        OutAt arch ver cfg a img off n vmE bias ret thunk st ((st.vm.getReg r - cfg.textVaddr).toNat / 8) u)) := by
  subst hcc
  refine ExecReach.trans (to_tail I hMC hm hcu hW (show 25 < (coldOpcCallReg &&& coldOpcMask).toNat by decide)
    (show (coldOpcCallReg &&& coldOpcMask).toNat < 30 by decide) hr
    (fun _ => show (0 : UInt8).toNat < 11 by decide) h) fun s1 h1 => ?_
  obtain ⟨E, HL, HL', q, st0, rd, g, k, T, La, lat, room, hc⟩ := h1
  have z := T.start.place.runIn T.cold.env
  have hrax : (decoded g (regOf st.vm) ⟨coldOpcCallReg, r, 0, 0, 0⟩).get rax = BitVec.ofNat 64 coldOpcCallReg.toNat := by
    show BitVec.ofNat 64 (coldOpcCallReg &&& coldOpcMask).toNat = _; decide
  unfold midTailL at lat room
  simp only [codeLen_append] at room
  obtain ⟨l1, lat⟩ := lat_append.mp lat
  obtain ⟨l2, lat⟩ := lat_append.mp lat
  obtain ⟨l3, -⟩ := lat_append.mp lat
  refine ExecReach.trans (cases_miss z hc hrax (find_none 26 26 rfl (.inr (by decide))) l1 (by omega)) fun s2 h2 => ?_
  refine ExecReach.trans (sys_pass z h2 hrax (by decide) l2 (by omega)) fun s3 h3 => ?_
  refine ExecReach.trans (cases_hit z h3 hrax (x := (coldOpcCallReg, callRegItems bias mc (lid n 24) (lid n 25))) rfl l3 (by omega)) fun s4 h4 => ?_
  obtain ⟨kb, h4, hb⟩ := h4
  have eb : callRegItems bias mc (lid n 24) (lid n 25) ++ [jm (lid n 20)] =
      [.ins (mov64rm rax rsp (frameOffCallDepth + 8)), .ins (alu64ri32 .cmp rax (maxDepth mc)), jc .ae (lid n 24)] ++
      ([.ins (mov64rr rax r12), .ins (immInsn rdx mc.cfg.textVaddr), .ins (alu64rr .sub rax rdx), jc .b (lid n 25),
        .ins (shift64imm .shr rax 3), .ins (immInsn rdx mc.numSlots.toUInt64), .ins (alu64rr .cmp rax rdx), jc .ae (lid n 25)] ++
      parkItems bias n rdx rax) := by simp [callRegItems, backItems, parkItems]
  rw [show (coldOpcCallReg, callRegItems bias mc (lid n 24) (lid n 25)).2 = callRegItems bias mc (lid n 24) (lid n 25) from rfl, eb] at hb
  obtain ⟨b1, hb⟩ := itemsAt_append.mp hb
  obtain ⟨b2, b3⟩ := itemsAt_append.mp hb
  have l1 : itemsLen [Item.ins (mov64rm rax rsp (frameOffCallDepth + 8)), .ins (alu64ri32 .cmp rax (maxDepth mc)), jc .ae (lid n 24)] =
      (mov64rm rax rsp (frameOffCallDepth + 8)).length + (alu64ri32 .cmp rax (maxDepth mc)).length + 6 := by simp [itemsLen, Item.len, Nat.add_assoc]
  rw [l1, ← Nat.add_assoc, ← Nat.add_assoc] at b2 b3
  refine ExecReach.trans (depth_check I MH rfl hmax hcu T La h4 b1) fun s5 h5 => ?_
  rcases h5 with ⟨hx, h5⟩ | ⟨hx, h5⟩
  · exact ExecReach.refl (.inl ⟨hx, h5⟩)
  have hv : regOf st.vm r.toNat = st.vm.getReg r := regOf_get _ _
  have i25 := MH.inside 25 (by decide) (by decide)
  refine (target_check z i25 h5 (v := st.vm.getReg r) (text := mc.cfg.textVaddr) (ns := mc.numSlots.toUInt64)
    (by show (regOf st.vm r.toNat).toBitVec = _; rw [hv]) b2).trans fun s6 h6 => ?_
  have en : mc.numSlots.toUInt64.toNat = mc.numSlots := by show mc.numSlots % 2 ^ 64 = _; omega
  rcases h6 with ⟨hbad, x, y, h6⟩ | ⟨h7, h8, h6⟩
  · refine (trap_mid I T (f := ⟨coldOpcCallReg, r, 0, 0, 0⟩) ?_ (by decide) MH.inv
      (vm := { st.vm with cu := st.vm.cu - 1 }) rfl rfl rfl hcu h6).mono fun t ht => .inr (.inl ⟨hx, ?_, ht⟩)
    · exact ⟨⟨La.1.rbx, La.1.rsp, La.1.rsi, La.1.r8, La.1.r9, La.1.r15, La.1.rdi⟩, La.2⟩
    · rwa [en] at hbad
  · refine (park_out hroom himg I.biasLt h20 T (f := ⟨coldOpcCallReg, r, 0, 0, 0⟩) ?_ h6
      (.inr rfl) (by decide) rfl b3).mono fun u hu => .inr (.inr ⟨hx, h7, ?_, hu⟩)
    · exact ⟨⟨La.1.rbx, La.1.rsp, La.1.rsi, La.1.r8, La.1.r9, La.1.r15, La.1.rdi⟩, La.2⟩
    · rwa [en] at h8

/-! ## Syscalls -/

/-- One jump between slots. -/
theorem live_jmp (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen) {k m tgt : Nat}
    (h : Live arch.profile a img ver cfg vmE bias ret thunk k st m s) (ht : tgt < img.size)
    (hc : CodeBuf.SliceAt img k ((jmpRel32 (rel32Disp (k + 5) tgt)).map byteToU8)) :
    ExecReach arch.profile s (fun t => Live arch.profile a img ver cfg vmE bias ret thunk tgt st m t ∧ t.cpu.gpr = s.cpu.gpr) := by
  have hB := h.between hwf
  obtain ⟨p, hsp, hp1, -, -⟩ := hB.sp hroom
  have z : RunIn arch.profile a img 0 s := ⟨hwf, hB.env himg, by omega⟩
  have h0 := CS.start (lo := 0) (c := false) (F := []) z hB.rip (fun _ hf => nomatch hf)
  exact ExecReach.of_steps ((h0.jmp z _ ht hc).mono fun t ht =>
    ⟨live_run hwf hroom himg h hsp hp1 (Nat.zero_le _) ht (fun _ _ _ _ _ => rfl) rfl, ht.gpr⟩)

/-- **At the `call` of the trampoline**, out of a syscall word: the hash in `eax`, the slot in `ecx`, the slot behind it in the frame. -/
structure AtSys (arch : X64Arch) (ver : Version) (cfg : AgaveConfig) (a : X64Abi) (img : ByteArray) (off : UInt32 → Nat) (n : Nat) (tramp : UInt32)
    (vmE : VmState) (bias : Nat) (ret : Nat → Addr → Prop) (thunk : CallKind → Addr → Prop) (st : PackedIrState) (hash : UInt32) (k : Nat)
    (t : State)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  live : Live arch.profile a img ver cfg vmE bias ret thunk k st 1 t policy
  rax  : t.cpu.gpr.rax = hash.toBitVec.setWidth 64
  rcx  : t.cpu.gpr.rcx = st.vm.pc.toUInt32.toBitVec.setWidth 64
  next : load64 t.proc.mm.mem (Addr.add (t.cpu.gpr.get rsp) 16) = BitVec.ofNat 64 (st.vm.pc + 1)
  code : ItemsAt img off k [.rel [0xE8#8] tramp, .ins (mov64rm rdx rsp frameOffWin0Spill), jm (lid n 21)]

/-- A syscall word, up to the trampoline. -/
theorem sys_word (I : ColdImage arch H cfg img off n core pool tl ts epi mid dict bias)
    (hMC : ∀ kD, kD = off (lid n 5) + (mov32rr rax r10).length + (alu32ri32 .and rax 0x3F).length → MidCases img off n bias mc tl ts kD)
    (hsys : mc.hasSyscalls = true) (hm : mid.isSome = true) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < 2 ^ 32) {w : Nat} {hash : UInt32}
    (hW : WordAt img w ⟨coldOpcCallSys, 0, 0, 0, hash⟩)
    (h : AtWord arch.profile ver cfg a img vmE bias ret thunk (off (lid n 26)) w st s) :
    ExecReach arch.profile s (fun u => ∃ k, AtSys arch ver cfg a img off n mc.syscallTrampTgt vmE bias ret thunk st hash k u) := by
  refine ExecReach.trans (to_tail I hMC hm hcu hW (show 25 < (coldOpcCallSys &&& coldOpcMask).toNat by decide)
    (show (coldOpcCallSys &&& coldOpcMask).toNat < 30 by decide) (show (0 : UInt8).toNat < 11 by decide)
    (fun _ => show (0 : UInt8).toNat < 11 by decide) h) fun s1 h1 => ?_
  obtain ⟨E, HL, HL', q, st0, rd, g, k, T, La, lat, room, hc⟩ := h1
  have P := T.start.place
  have htop := P.top
  have z := P.runIn T.cold.env
  have hrax : (decoded g (regOf st.vm) ⟨coldOpcCallSys, 0, 0, 0, hash⟩).get rax = BitVec.ofNat 64 coldOpcCallSys.toNat := by
    show BitVec.ofNat 64 (coldOpcCallSys &&& coldOpcMask).toNat = _; decide
  unfold midTailL at lat room
  rw [hsys, ite_eq_left rfl] at lat room
  simp only [codeLen_append] at room
  obtain ⟨l1, lat⟩ := lat_append.mp lat
  obtain ⟨l2, -⟩ := lat_append.mp lat
  refine ExecReach.trans (cases_miss z hc hrax (find_none 26 26 rfl (.inr (by decide))) l1 (by omega)) fun s2 h2 => ?_
  refine ExecReach.trans (cases_hit z h2 hrax (x := (coldOpcCallSys, callSysItems bias mc.syscallTrampTgt)) rfl l2 (by omega)) fun s3 h3 => ?_
  obtain ⟨kb, h3, hb⟩ := h3
  have eb : callSysItems bias mc.syscallTrampTgt ++ [jm (lid n 21)] =
      [.ins (lea64Disp rax rsi 1), .ins (mov64mr rsp (frameOffWin0Spill + 8) rax), .ins (mov32rr rax r14), .ins (mov32rr rcx rsi)] ++
      (backItems bias ++ [.rel [0xE8#8] mc.syscallTrampTgt, .ins (mov64rm rdx rsp frameOffWin0Spill), jm (lid n 21)]) := by simp [callSysItems, backItems]
  rw [show (coldOpcCallSys, callSysItems bias mc.syscallTrampTgt).2 = callSysItems bias mc.syscallTrampTgt from rfl, eb] at hb
  obtain ⟨b1, hb⟩ := itemsAt_append.mp hb
  have l3 : itemsLen [Item.ins (lea64Disp rax rsi 1), .ins (mov64mr rsp (frameOffWin0Spill + 8) rax), .ins (mov32rr rax r14), .ins (mov32rr rcx rsi)] =
      (lea64Disp rax rsi 1).length + (mov64mr rsp (frameOffWin0Spill + 8) rax).length + (mov32rr rax r14).length + (mov32rr rcx rsi).length := by
    simp [itemsLen, Item.len, Nat.add_assoc]
  rw [l3, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc] at hb
  obtain ⟨b2, b3⟩ := itemsAt_append.mp hb
  obtain ⟨d1, d2, d3, d4, -⟩ := b1
  have hrsp : (decoded g (regOf st.vm) ⟨coldOpcCallSys, 0, 0, 0, hash⟩).rsp = a.stackBase.add (q + 8) := La.1.rsp
  krun h3.leaDisp z rax rsi 1 d1 => s4 h4
  rw [show (decoded g (regOf st.vm) ⟨coldOpcCallSys, 0, 0, 0, hash⟩).rsi = BitVec.ofNat 64 st.vm.pc from La.1.rsi, next_slot] at h4
  krun h4.store z rsp (frameOffWin0Spill + 8) rax (.stk (q + 32)) (by show _ ≤ a.stackDepth + 8; omega) ⟨Nat.zero_le _, by omega⟩
    (midF_clear (Nat.le_refl _)) (by
      show (decoded g (regOf st.vm) ⟨coldOpcCallSys, 0, 0, 0, hash⟩).rsp + _ = _
      rw [hrsp]; exact addr_add_add _ _ _) d2 => s5 h5
  krun h5.mov32rr z rax r14 d3 => s6 h6
  krun h6.mov32rr z rcx rsi d4 => s7 h7
  refine (reload_live P.wf I.biasLt T h7 (fun f hf => List.mem_cons_of_mem _ hf) La.1.rbx hrsp La.1.r15 b2).mono fun s8 h8 => ?_
  obtain ⟨g', hc', e1, e2, e3, hL⟩ := h8
  refine ⟨_, hL, ?_, ?_, ?_, b3⟩
  · rw [hc'.gpr, e1]
    show ((hash.toBitVec.setWidth 64).setWidth 32).setWidth 64 = _
    rw [setWidth_64_32]
  · rw [hc'.gpr, e2]
    show (((BitVec.ofNat 64 st.vm.pc).setWidth 32).setWidth 64) = _
    apply BitVec.eq_of_toNat_eq
    have : st.vm.pc.toUInt32.toBitVec.toNat = st.vm.pc := toUInt32_toNat_of_lt hpc
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, this, BitVec.toNat_ofNat]
    omega
  · rw [hc'.gpr, show g'.get rsp = a.stackBase.add (q + 16) from e3, addr_add_add]
    exact (hc'.held _ (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true (Or.inl (by show q + 32 + 8 ≤ q + 48; omega))⟩))).2

/-- **A syscall out of the middle of a block**: the handler's answer in the C caller, or at label 21 with the slot behind the call,
    in the placement the host left guest memory in. -/
theorem sys_out (hwf : AbiWf a) (hroom : StackRoom a cfg) (himg : img.size ≤ a.codeLen) (hbias : bias < 2 ^ 31) (hpc : st.vm.pc < 2 ^ 32)
    (hkeeps : SyscallKeeps sys) (hgap : cfg.enableStackFrameGaps = false) (hmem : a.answers = true → AnswersMem sys cfg)
    (hcu : ¬ st.vm.cu ≤ 0) {tramp ooc refresh l s' tl : UInt32} {hash : UInt32} {k : Nat}
    (h : AtSys arch ver cfg a img off n tramp vmE bias ret thunk st hash k s) (h21 : off (lid n 21) < img.size)
    (LK : LookAt img off (off tramp) ooc) (FR : FrontAt arch H cfg img off (off tramp + 5) bias refresh epi l s' tl) (hrf : off refresh < img.size) (hepi : off epi < img.size) {bR bE : CodeBuf}
    (hemR : EmittedAt bR (emitRet (emitX64InitRegionTables ver cfg bR rdi frameOffRoWinTbl frameOffWrWinTbl rsi)) img (off refresh))
    (hemE : EmittedAt bE (emitX64EpilogueCommon bE) img (off epi)) :
    arch.OReachSide H s (.of st.vm) (fun t g => match sys hash (syscallVm st) with
      | .cont vm' => g = .of vm' ∧ ∃ HL', AbiWf (movedAbi a HL') ∧
          Live arch.profile (movedAbi a HL') img ver cfg vm' bias ret thunk (off (lid n 21)) { vm := vm' } 0 t ∧
          t.cpu.gpr.rdx = BitVec.ofNat 64 (st.vm.pc + 1)
      | .halt ec vm' => ec ≠ .ok ∧ HaltRel a ec { vm' with pc := st.vm.pc } t) := by
  obtain ⟨hL, hax, hcx, h16, c1, c2, c3, -⟩ := h
  have hB := hL.between hwf
  obtain ⟨hb0, ha0, HL, hI⟩ := hL
  have e0 : (Int32.ofInt 0).toBitVec.signExtend 64 = 0#64 := by decide
  have hkR : k + 5 < img.size := by
    have : k + 5 + ((mov64rm rdx rsp frameOffWin0Spill).map byteToU8).length ≤ img.size := c2.1
    rw [List.length_map] at this
    have h0 : 0 < (mov64rm rdx rsp frameOffWin0Spill).length := by decide
    omega
  have cyc := syscall_from (sys := sys) (H := H) (kS := k) (k3 := k) (refund := 0) (hash := hash) (pc32 := st.vm.pc.toUInt32) (tramp := tramp) hwf hroom himg
    (by decide) hbias (toUInt32_toNat_of_lt hpc).symm hkeeps hgap hmem hcu hB (between_of_memInv hwf hI hb0 ha0).1 hI.mapped hI.serv hI.tramp
    (fun {q FF} z hH => by
      have r := CS.start (lo := q) (c := true) z hB.rip hH
      refine ExecReach.refl (r.cast rfl ?_ fun _ hf => hf)
      rw [e0, BitVec.add_zero, ← hax, ← hcx]) c1 LK FR hkR hrf hepi hemR hemE
  refine X64Arch.OReachSide.trans cyc fun t g hd => ?_
  unfold SyscallDone at hd
  cases hs : sys hash (syscallVm st) with
  | halt ec vm' => rw [hs] at hd; exact X64Arch.OReachSide.refl hd
  | cont vm' =>
    rw [hs] at hd
    obtain ⟨d1, HL', d2, d3, d4, d5, d6, d7, d8, d9⟩ := hd
    have hL' : Live arch.profile (movedAbi a HL') img ver cfg vm' bias ret thunk (k + 5) { vm := vm' } 0 t :=
      ⟨d2.rel.1, ⟨d2.rip, d2.loaded⟩, HL', memInv_of_between (a := movedAbi a HL') d3 hroom himg d2 (layoutOf_moved a HL') d5 (d6 hI.serv) d8⟩
    have run : ExecReach arch.profile t (fun u => Live arch.profile (movedAbi a HL') img ver cfg vm' bias ret thunk (off (lid n 21)) { vm := vm' } 0 u ∧
        u.cpu.gpr.rdx = BitVec.ofNat 64 (st.vm.pc + 1)) := by
      refine ExecReach.trans (back_in (off := off) (pc := st.vm.pc + 1) d3 hroom himg hL' (show ItemsAt img off (k + 5) [.ins (mov64rm rdx rsp frameOffWin0Spill)] from ⟨c2, trivial⟩) ((d9 16 (by decide)).trans h16)) fun u hu => ?_
      exact (live_jmp d3 hroom himg hu.1 h21 c3).mono fun v hv => ⟨hv.1, by rw [hv.2]; exact hu.2⟩
    exact (oreach_of_execReach H run g).mono fun u g' ⟨hu, hg⟩ => ⟨hg.trans d1, HL', d3, hu⟩

end

#trjitt_verify_axioms word_callImm
#trjitt_verify_axioms word_callReg
#trjitt_verify_axioms sys_word
#trjitt_verify_axioms sys_out

end Trjitt.Backend.X64ColdSim
