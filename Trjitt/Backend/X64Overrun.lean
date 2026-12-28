import Trjitt.Backend.X64ReturnSites

/-!
# Falling off the end of the program

A jump or a fall past the last slot goes to the overrun stub. `overrun_run`: there the host reports what the
guest's next step does, `outOfCompute` when the meter is used up and `executionOverrun` otherwise.
-/

namespace Trjitt.Backend.X64CallKit
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy

namespace KY
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

variable {prof : Profile} {pk : BitVec 32} {df : Bool} {s : State} {e : Addr} {k : Nat}
  {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

/-- `test r, r; jg off`: taken when `r` is positive as a signed number. -/
theorem testJg8 (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (r : X64Reg) (off : Int8)
    (kt : Nat)
    (hc1 : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.test64rr r r))
    (hc2 : ∀ s1 : State, s1.proc.mm.mem = s.proc.mm.mem → s1.cpu.pkru = s.cpu.pkru →
      BytesAt prof.feat s1 (Addr.add e (k + (Trjitt.Emit.X64Encoder.test64rr r r).length))
        (jccRel8 .g off))
    (hkt : Addr.add e (k + (Trjitt.Emit.X64Encoder.test64rr r r).length + 2) +
      off.toBitVec.signExtend 64 = Addr.add e kt)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add e kt) = true) :
    ExecSteps prof 2 s (fun s' => ∃ cf' zf', Is pk df s'
      ⟨if !(g.get r == 0#64) && !(g.get r).msb then Addr.add e kt else
          Addr.add e (k + (Trjitt.Emit.X64Encoder.test64rr r r).length + 2),
        g, mem, vec, cf', zf'⟩) := by
  have step1 : ExecSteps prof 1 s (fun s' => (∃ cf' zf', Is pk df s'
      ⟨Addr.add e (k + (Trjitt.Emit.X64Encoder.test64rr r r).length), g, mem, vec, cf', zf'⟩) ∧
      (!s'.cpu.rflags.zf && s'.cpu.rflags.sf == s'.cpu.rflags.of) = (!(g.get r == 0#64) && !(g.get r).msb)) := by
    kit_open h
    rw [← hrip] at hc1
    refine ExecSteps.one_of_bytesAt htf hc1 (fun f => decode_test64rr prof.feat f r r) ?_
    trjitt_x86_req
    refine ⟨_, rfl, ⟨_, _, rip_step hrip rfl, rfl, rfl, rfl, rfl, rfl, by simp [Rflags.arith, htf],
      by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩, ?_⟩
    simp [Rflags.arith]
  refine ExecSteps.trans (n1 := 1) (n2 := 1) step1 fun s1 ⟨⟨c1, z1, h1⟩, hcc⟩ => ?_
  have hc := hc2 s1 (h1.mem.trans h.mem.symm) (h1.pkru.trans h.pkru.symm)
  clear hc1 hc2 h step1
  generalize (!(g.get r == 0#64) && !(g.get r).msb) = b at hcc ⊢
  kit_open h1
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_jccRel8 prof.feat f .g off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 8 64 off.toUInt8.toNat) = off.toBitVec.signExtend 64 :=
    decode_sext8_64_toNat off.toBitVec
  have hcond : ({ s1.cpu.rflags with rf := false } : Rflags).cond X64Cond.g.code = b := by
    rw [← hcc]; show (!(s1.cpu.rflags.zf || (s1.cpu.rflags.sf != s1.cpu.rflags.of))) = _
    cases s1.cpu.rflags.zf <;> cases s1.cpu.rflags.sf <;> cases s1.cpu.rflags.of <;> rfl
  have hnext := rip_step hrip (rfl : _ + 2 = _)
  clear hcc
  cases b with
  | false =>
    trjitt_x86_req
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, _, _, ⟨hnext, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  | true =>
    have hcan' : Addr.canonical prof.feat.la57
        (Addr.add s1.cpu.rip 2 + off.toBitVec.signExtend 64) = true := by
      rw [hnext, hkt]; exact hcan
    trjitt_x86_req
    simp only [hcond, hsext, hcan', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    refine ⟨_, rfl, _, _, ⟨?_, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
    simp only [hsext]
    rw [← hkt, ← hnext]

end KY

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi : Nat} {c : Bool} {s0 s : State}
  {k : Nat} {g : Gprs} {F : List Fact}

/-- `test r, r; jg +n`. -/
theorem CS.testJg8 (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (n : Nat) (hn : n < 128) (ht : k + (test64rr r r).length + 2 + n < img.size)
    (hc1 : CodeBuf.SliceAt img k ((test64rr r r).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + (test64rr r r).length)
      ((jccRel8 .g (Int8.ofInt (n : Int))).map byteToU8)) :
    ExecSteps prof 2 s (CS a lo hi c s0
      (if !(g.get r == 0#64) && !(g.get r).msb then k + (test64rr r r).length + 2 + n
        else k + (test64rr r r).length + 2) g F) := by
  have hc1' := h.code z hc1
  have he := (h.env z).loaded
  obtain ⟨mem, vec, cf, zf, is, fr, hF⟩ := h
  refine (KY.testJg8 is r _ _ hc1' (fun s1 hm hp => bytesAt_of_sliceAt_x64
    (loadedX64_of_same_mem_pkru he hm hp) hc2) (rel8_exact _ _ n hn) (code_canon z ht)).mono
      fun s' ⟨c', z', h'⟩ => ⟨mem, vec, c', z', ?_, fr, hF⟩
  cases hb : (!(g.get r == 0#64) && !(g.get r).msb) <;> rw [hb] at h' <;> exact h'

#trjitt_verify_axioms CS.testJg8

end Trjitt.Backend.X64CallKit

namespace Trjitt.Backend.X64ReturnSites
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween

/-- The overrun stub. A guest without units leaves by the way that looks at the meter. -/
def overrunItems (n tested epi : UInt32) : List Item :=
  [.ins (mov32ri rcx n), .ins (test64rr r15 r15)] ++ (.ins (jccRel8 .g (Int8.ofInt ((10 : Nat) : Int))) ::
    [.ins (mov32ri rax ExitCode.outOfCompute.toUInt32), .rel [0xE9#8] tested, .ins (alu64ri32 .sub r15 1),
      .ins (mov32ri rax ExitCode.executionOverrun.toUInt32), .rel [0xE9#8] epi])

theorem overrun_emits (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState) :
    Emits st.cb (emitOverrun st.cb ir.numSlots (drvTargets ir inp))
      (overrunItems ir.numSlots.toUInt32 (drvTargets ir inp).epilogueTested (drvTargets ir inp).epilogueCommon) := by
  have h1 : Emits st.cb (emitTest64rr (emitMov32ri st.cb rcx ir.numSlots.toUInt32) x64Cu x64Cu)
      [.ins (mov32ri rcx ir.numSlots.toUInt32), .ins (test64rr r15 r15)] := by apply Emits.via; eitems
  have h2 : Emits st.cb (emitJmpFixup (emitMov32ri (emitJccRel8 (emitTest64rr (emitMov32ri st.cb rcx
      ir.numSlots.toUInt32) x64Cu x64Cu) .g 0) rax ExitCode.outOfCompute.toUInt32) (drvTargets ir inp).epilogueTested)
      ([.ins (mov32ri rcx ir.numSlots.toUInt32), .ins (test64rr r15 r15)] ++ (.ins (jccRel8 .g 0) ::
        [.ins (mov32ri rax ExitCode.outOfCompute.toUInt32), .rel [0xE9#8] (drvTargets ir inp).epilogueTested])) := by
    apply Emits.via; eitems
  have s1 := h1.size
  have s2 := h2.size
  unfold emitOverrun overrunItems
  dsimp only
  have hd : (((emitJmpFixup (emitMov32ri (emitJccRel8 (emitTest64rr (emitMov32ri st.cb rcx
      ir.numSlots.toUInt32) x64Cu x64Cu) .g 0) rax ExitCode.outOfCompute.toUInt32) (drvTargets ir inp).epilogueTested).bytes.size : Int) -
      (((emitTest64rr (emitMov32ri st.cb rcx ir.numSlots.toUInt32) x64Cu x64Cu).bytes.size + 2 : Nat) : Int)) = ((10 : Nat) : Int) := by
    have ea : ∀ xs ys : List Item, itemsLen (xs ++ ys) = itemsLen xs + itemsLen ys := fun xs ys => by simp [itemsLen]
    rw [ea] at s2
    have e1 : itemsLen (.ins (jccRel8 .g 0) :: [.ins (mov32ri rax ExitCode.outOfCompute.toUInt32),
      .rel [0xE9#8] (drvTargets ir inp).epilogueTested]) = 12 := by rfl
    omega
  rw [hd]
  have h3 := Emits.patch8 (v := (Int8.ofInt ((10 : Nat) : Int)).toBitVec) h2 (congrArg (· + 1) s1)
  have h4 : ∀ b0 : CodeBuf, Emits b0 (emitJmpFixup (emitMov32ri (emitAlu64ri32 b0 .sub x64Cu 1) rax
      ExitCode.executionOverrun.toUInt32) (drvTargets ir inp).epilogueCommon) [.ins (alu64ri32 .sub r15 1),
        .ins (mov32ri rax ExitCode.executionOverrun.toUInt32), .rel [0xE9#8] (drvTargets ir inp).epilogueCommon] := by
    intro b0; apply Emits.via; eitems
  exact h3.trans (h4 _)

section

variable {ir : PackedIrProg} {plan : MachPlan} {arch : X64Arch} {a : X64Abi} {vmE : VmState} {sys : SyscallHandler}
  {st : PackedIrState} {ms : X64Arch.MachineState}

/-- **Past the last slot.** `st` is the guest that runs natively, and may have less than nothing left. -/
theorem overrun_run (h : DriverFits ir plan) (hn : ir.numSlots < 2 ^ 32) (hwf : AbiWf a) (hroom : StackRoom a ir.cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) (hpc : st.vm.pc = ir.numSlots) (hv : -2 ^ 62 < st.vm.cu.toInt ∧ st.vm.cu.toInt < 2 ^ 62)
    (hL : LiveIn arch a ir plan vmE (finalAt ir plan (ir.numSlots + 9)) st 0 ms.1) :
    ∃ code vm, stepPackedIr ir sys st = .halt code vm ∧ ExecReach arch.profile ms.1 (if 0 ≤ st.vm.cu.toInt
      then HaltRel a code vm else HaltRel a .outOfCompute { st.vm with cu := 0, pc := 0 }) := by
  have I := Emits.at_label h (compiled_overrun h) (overrun_emits ir (drvInp plan) (sFault ir (drvInp plan)))
    fun opc t ht => by
      have : t = (drvTargets ir (drvInp plan)).epilogueTested ∨ t = (drvTargets ir (drvInp plan)).epilogueCommon := by
        simp only [overrunItems, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
          false_or, Item.rel.injEq] at ht
        rcases ht with ht | ht
        · exact .inl ht.2
        · exact .inr ht.2
      rcases this with rfl | rfl
      · exact (fixedId_lt h (show 20 ≤ 20 by decide)).2
      · exact (fixedId_lt h (show 0 ≤ 20 by decide)).2
  change ItemsAt _ _ _ (overrunItems ir.numSlots.toUInt32 (ir.numSlots + 20).toUInt32 (ir.numSlots + 0).toUInt32) at I
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, -⟩ := I
  have hB := hL.between hwf
  have hinE := epi_inside h
  have hem := epilogueAt_compiled h
  -- with no debit outstanding the meter is the guest's
  have hB' : Between arch.profile a (compileX64 ir plan).code ir.version ir.cfg st.vm (x64FrameBias ir plan.cfg)
      (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase) (finalAt ir plan (ir.numSlots + 9)) st (-1 + 1) ms.1 :=
    { hB with rel := ⟨⟨hB.rel.1.1, by rw [hB.rel.1.2]; rfl⟩, hB.rel.2⟩ }
  obtain ⟨p, p1, p2, x⟩ := Between.exitSite hroom himg hB'
  have z : RunIn arch.profile a (compileX64 ir plan).code 0 ms.1 := ⟨hwf, x.env, by omega⟩
  have h0 := CS.start (lo := 0) (c := false) (F := []) z hB.rip (fun _ hf => nomatch hf)
  have hcu : ms.1.cpu.gpr.r15 = st.vm.cu.toBitVec := by
    have := hB.rel.1.2; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.sub_zero] at this; exact this
  have hpc32 : ir.numSlots.toUInt32.toBitVec.setWidth 64 = BitVec.ofNat 64 st.vm.pc := by
    rw [hpc]
    apply BitVec.eq_of_toNat_eq
    have e1 : ir.numSlots.toUInt32.toBitVec.toNat = ir.numSlots := toUInt32_toNat_of_lt hn
    rw [BitVec.toNat_setWidth, e1, BitVec.toNat_ofNat]
  have hin6 : finalAt ir plan (ir.numSlots + 9) + (mov32ri rcx ir.numSlots.toUInt32).length + (test64rr r15 r15).length +
      2 + 10 < (compileX64 ir plan).code.size := by
    have := i6.1; rw [List.length_map] at this
    have e6 : 0 < (alu64ri32 .sub r15 1).length := by decide
    refine Nat.lt_of_lt_of_le ?_ this
    exact Nat.lt_add_of_pos_right e6
  have hpos : (!(st.vm.cu.toBitVec == 0#64) && !st.vm.cu.toBitVec.msb) = true ↔ ¬ st.vm.cu ≤ 0 := by
    rw [Int64.le_iff_toInt_le]
    show _ ↔ ¬ st.vm.cu.toBitVec.toInt ≤ 0
    generalize st.vm.cu.toBitVec = v
    rw [BitVec.msb_eq_toInt]
    have h0 : (v == 0#64) = decide (v.toInt = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toInt_inj]; rfl
    rw [h0]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  by_cases hle : st.vm.cu ≤ 0
  · refine ⟨_, _, stepPackedIr_cu_le_zero ir sys st hle, ?_⟩
    have x' : ExitSite arch.profile a (compileX64 ir plan).code st.vm 0 p ms.1 :=
      { x with cu := hcu.trans (by simp) }
    refine ExecReach.step (h0.mov32ri z rcx _ i1) fun s1 h1 => ?_
    refine ExecReach.trans (ExecReach.of_steps (h1.testJg8 z r15 10 (by decide) ?_ i2 i3)) fun s2 h2 => ?_
    · exact hin6
    rw [ite_eq_right ?_] at h2
    · refine ExecReach.step (h2.mov32ri z rax _ i4) fun s3 h3 => ?_
      have hT := testedEpi_compiled h
      refine ExecReach.step (h3.jmp z _ hT.testedIn i5) fun s4 h4 => ?_
      have key := epilogueTested_haltRel (vm := st.vm) (ec := .outOfCompute) (v := st.vm.cu.toInt) hwf x' (Nat.zero_le _) h4 (fun i => by
          match i with
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl) rfl
        (by show ms.1.cpu.gpr.r15 = _; rw [hcu]; exact (BitVec.ofInt_toInt (x := st.vm.cu.toBitVec)).symm) (by omega)
        ⟨fun _ => rfl, fun he => by cases he⟩ hpc32 hT
      rw [Int64.ofInt_toInt] at key
      exact key
    · rw [show (ms.1.cpu.gpr.set rcx (ir.numSlots.toUInt32.toBitVec.setWidth 64)).get r15 = ms.1.cpu.gpr.r15 from rfl, hcu]
      exact fun hc => hpos.mp hc hle
  · refine ⟨_, _, by unfold stepPackedIr; rw [ite_eq_right hle, ite_eq_left (Nat.le_of_eq hpc.symm)], ?_⟩
    rw [ite_eq_left (show 0 ≤ st.vm.cu.toInt by
      rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hle; omega)]
    refine ExecReach.step (h0.mov32ri z rcx _ i1) fun s1 h1 => ?_
    refine ExecReach.trans (ExecReach.of_steps (h1.testJg8 z r15 10 (by decide) hin6 i2 i3)) fun s2 h2 => ?_
    rw [ite_eq_left ?_] at h2
    · refine ExecReach.step (h2.subri z r15 1 i6) fun s3 h3 => ?_
      refine ExecReach.step (h3.mov32ri z rax _ i7) fun s4 h4 => ?_
      refine ExecReach.step (h4.jmp z _ hinE i8) fun s5 h5 => ?_
      exact ExecReach.of_steps (epilogue_haltRel arch.profile a _ _ _ _ _ p s5 hwf hem h5.rip
        (epilogueEntry_of_run hwf x (Nat.zero_le _) h5 (fun i => by
          match i with
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl)
          (by show ms.1.cpu.gpr.r15 - _ = ms.1.cpu.gpr.r15 + _; rw [BitVec.sub_eq_add_neg]; rfl) rfl
          ⟨fun _ => rfl, fun he => by cases he⟩ hpc32))
    · rw [show (ms.1.cpu.gpr.set rcx (ir.numSlots.toUInt32.toBitVec.setWidth 64)).get r15 = ms.1.cpu.gpr.r15 from rfl, hcu]
      exact hpos.mpr hle

end

#trjitt_verify_axioms overrun_emits
#trjitt_verify_axioms overrun_run

end Trjitt.Backend.X64ReturnSites
