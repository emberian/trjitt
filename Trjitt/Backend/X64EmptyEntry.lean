import Trjitt.Backend.X64AdequacyBundle

/-!
# Programs entered at an empty slot

`verifyProgramWithConfig` accepts an entry at the second slot of an `lddw`. Such a program halts in its first step, out of compute or
with an invalid call target. `emitX64EmptyEntry` reports that halt behind the prologue and enters no block, so nothing about the plan
matters: `emptyEntry_adequate` is `AdequateFor` for every program of this kind.
-/

namespace Trjitt.Backend.X64EmptyEntry
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.X64HostOracle (HostCallContract HostSide)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.X64EntryLive Trjitt.Backend.X64ProgramSim
open Trjitt.Backend.X64AdequacyBundle

/-! ## The code -/

/-- `emitX64EmptyEntry` as items. -/
def emptyItems (pc epi : UInt32) : List Item :=
  [.ins (mov32ri rcx pc), .ins (test64rr r15 r15), .ins (jccRel8 .g (Int8.ofInt ((10 : Nat) : Int))),
    .ins (mov32ri rax ExitCode.outOfCompute.toUInt32), .rel [0xE9#8] epi, .ins (alu64ri32 .sub r15 1),
    .ins (mov64rm rdx Trjitt.Emit.X64Encoder.rsp frameOffCtx), .ins (mov32mi rdx ctxOffFaultLen 0),
    .ins (mov32mi rdx ctxOffFaultKind faultKindUnsupported.toUInt32), .ins (mov32ri rax ExitCode.invalidCallTarget.toUInt32), .rel [0xE9#8] epi]

theorem empty_emits (b : CodeBuf) (pc epi : UInt32) : Emits b (emitX64EmptyEntry b pc epi) (emptyItems pc epi) := by
  unfold emitX64EmptyEntry
  dsimp only
  apply Emits.via
  unfold emptyItems
  eitems

section

variable {ir : PackedIrProg} {plan : MachPlan} {arch : X64Arch} {a : X64Abi} {vmE : VmState} {sys : SyscallHandler}
  {st : PackedIrState} {ms : X64Arch.MachineState}

/-- **The code is behind the prologue.** -/
theorem empty_at (h : DriverFits ir plan) (he : (ir.getSlot ir.entryPc == .empty) = true) :
    ItemsAt (compileX64 ir plan).code (land ir plan) (headEnd ir plan) (emptyItems ir.entryPc.toUInt32 (ir.numSlots + 0).toUInt32) := by
  obtain ⟨-, -, -, w, -, o⟩ := compiled_head h
  have ecb : (hotStart ir (drvInp plan)).cb =
      emitX64EmptyEntry (headCb ir (drvInp plan)) ir.entryPc.toUInt32 (ir.numSlots + 0).toUInt32 := by
    rw [hotStart_cb]; unfold emitX64Entry; rw [ite_eq_left he, prologue_headCb, ite_eq_left rfl]; rfl
  have gE : Grew (hotStart ir (drvInp plan)).cb (sEnd ir (drvInp plan)).cb :=
    (frontW ir (drvInp plan)).cb.trans (grew_fault h)
  have g4 := (compiled_head h).2.2.2.2.1
  have hsE := h.small.2
  have hw := (g4.ext (by have := gE.le; omega) w).2
  have ext := ext_compiled h hw gE
  rw [ecb] at ext
  have I := (empty_emits _ _ _).link (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable w ext (wf_compiled h)
    fun opc t ht => by
      have e : t = (ir.numSlots + 0).toUInt32 := by
        simp only [emptyItems, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Item.rel.injEq] at ht
        rcases ht with ht | ht <;> exact ht.2
      have L := (fixedId_lt h (show 0 ≤ 20 by decide)).2
      rw [e]; exact ⟨L, (compiled_valid h _ L).1⟩
  rw [o] at I
  exact I

/-- The guest's only step. -/
theorem empty_step (he : (ir.getSlot ir.entryPc == .empty) = true) (hlt : ir.entryPc < ir.numSlots) (hpc : st.vm.pc = ir.entryPc)
    (hcu : ¬ st.vm.cu ≤ 0) : stepPackedIr ir sys st =
      .halt .invalidCallTarget { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN } := by
  have e : ir.getSlot st.vm.pc = .empty := by
    rw [hpc]
    revert he
    cases ir.getSlot ir.entryPc <;> first | exact fun _ => rfl | exact fun h => nomatch h
  unfold stepPackedIr
  rw [ite_eq_right hcu, ite_eq_right (by omega), e]
  split
  · rfl
  · rfl

theorem positive_iff (cu : Int64) : (!(cu.toBitVec == 0#64) && !cu.toBitVec.msb) = true ↔ ¬ cu ≤ 0 := by
  rw [Int64.le_iff_toInt_le]
  show _ ↔ ¬ cu.toBitVec.toInt ≤ 0
  generalize cu.toBitVec = v
  rw [BitVec.msb_eq_toInt]
  have h0 : (v == 0#64) = decide (v.toInt = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toInt_inj]; rfl
  rw [h0]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- **The code reports the guest's halt**, wherever it stands. -/
theorem empty_run (h : DriverFits ir plan) (hir : TargetIrWf ir) (hwf : AbiWf a) (hroom : StackRoom a ir.cfg)
    (himg : (compileX64 ir plan).code.size ≤ a.codeLen) (he : (ir.getSlot ir.entryPc == .empty) = true) (hpc : st.vm.pc = ir.entryPc)
    {K : Nat} (I : ItemsAt (compileX64 ir plan).code (land ir plan) K (emptyItems ir.entryPc.toUInt32 (ir.numSlots + 0).toUInt32))
    (hL : LiveIn arch a ir plan vmE K st 0 ms.1) :
    ∃ code vm, stepPackedIr ir sys st = .halt code vm ∧ (code = .outOfCompute → HostSide.of vm = .of st.vm) ∧ ExecReach arch.profile ms.1 (HaltRel a code vm) := by
  have hlt := hir.entryLt
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, -⟩ := I
  have hB := hL.between hwf
  have hinE := epi_inside h
  have hem := epilogueAt_compiled h
  -- with no debit outstanding the meter is the guest's
  have hB' : Between arch.profile a (compileX64 ir plan).code ir.version ir.cfg st.vm (x64FrameBias ir plan.cfg)
      (RetAt ir plan a.codeBase) (ThunkAt ir plan a.codeBase) K st (2 ^ 64 - 1 + 1) ms.1 :=
    { hB with rel := ⟨⟨hB.rel.1.1, by rw [hB.rel.1.2]; rfl⟩, hB.rel.2⟩ }
  obtain ⟨p, p1, p2, x⟩ := Between.exitSite hroom himg hB'
  have z : RunIn arch.profile a (compileX64 ir plan).code 0 ms.1 := ⟨hwf, x.env, by omega⟩
  have hsp : ms.1.cpu.gpr.rsp = a.stackBase.add p := x.sp
  have h0 := CS.start (lo := 0) (c := true) z hB.rip (X64OpSimCall.ExitSite.ctxFact x)
  have hcu : ms.1.cpu.gpr.r15 = st.vm.cu.toBitVec := by
    have := hB.rel.1.2; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.sub_zero] at this; exact this
  have hpc32 : ir.entryPc.toUInt32.toBitVec.setWidth 64 = BitVec.ofNat 64 st.vm.pc := by
    rw [hpc]
    apply BitVec.eq_of_toNat_eq
    have e1 : ir.entryPc.toUInt32.toBitVec.toNat = ir.entryPc := toUInt32_toNat_of_lt (by have := hir.numSlots_lt; omega)
    rw [BitVec.toNat_setWidth, e1, BitVec.toNat_ofNat]
  have hin6 : K + (mov32ri rcx ir.entryPc.toUInt32).length + (test64rr r15 r15).length + 2 + 10 <
      (compileX64 ir plan).code.size := by
    have := i6.1; rw [List.length_map] at this
    have e6 : 0 < (alu64ri32 .sub r15 1).length := by decide
    refine Nat.lt_of_lt_of_le ?_ this
    exact Nat.lt_add_of_pos_right e6
  have r15v : (ms.1.cpu.gpr.set rcx (ir.entryPc.toUInt32.toBitVec.setWidth 64)).get r15 = st.vm.cu.toBitVec := hcu
  by_cases hle : st.vm.cu ≤ 0
  · refine ⟨_, _, stepPackedIr_cu_le_zero ir sys st hle, fun _ => rfl, ?_⟩
    have x' : ExitSite arch.profile a (compileX64 ir plan).code st.vm 0 p ms.1 :=
      { x with cu := hcu.trans (by simp) }
    refine ExecReach.step (h0.mov32ri z rcx _ i1) fun s1 h1 => ?_
    refine ExecReach.trans (ExecReach.of_steps (h1.testJg8 z r15 10 (by decide) hin6 i2 i3)) fun s2 h2 => ?_
    rw [ite_eq_right (by rw [r15v]; exact fun hc => (positive_iff _).mp hc hle)] at h2
    refine ExecReach.step (h2.mov32ri z rax _ i4) fun s3 h3 => ?_
    refine ExecReach.step (h3.jmp z _ hinE i5) fun s4 h4 => ?_
    exact ExecReach.of_steps (epilogue_haltRel arch.profile a _ _ _ _ _ p s4 hwf hem h4.rip
      (epilogueEntry_of_run hwf x' (Nat.zero_le _) h4 (fun i => by
        match i with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl)
        (by show ms.1.cpu.gpr.r15 = _; simp) rfl ⟨fun _ => rfl, fun he => by cases he⟩ hpc32))
  · refine ⟨_, _, empty_step he hlt hpc hle, fun _ => rfl, ?_⟩
    refine ExecReach.step (h0.mov32ri z rcx _ i1) fun s1 h1 => ?_
    refine ExecReach.trans (ExecReach.of_steps (h1.testJg8 z r15 10 (by decide) hin6 i2 i3)) fun s2 h2 => ?_
    rw [ite_eq_left (by rw [r15v]; exact (positive_iff _).mpr hle)] at h2
    refine ExecReach.step (h2.subri z r15 1 i6) fun s3 h3 => ?_
    refine ExecReach.step (h3.load z rdx Trjitt.Emit.X64Encoder.rsp frameOffCtx (.stk (p + 8)) a.ctx (by kmem)
      (ea_stk hsp (by decide +kernel) rfl) i7) fun s4 h4 => ?_
    refine ExecReach.step (h4.storeI z rdx ctxOffFaultLen 0 (.ctx 0x100) (show 0x100 + 4 ≤ 2328 by decide)
      ⟨rfl, by decide⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) i8) fun s5 h5 => ?_
    refine ExecReach.step (h5.storeI z rdx ctxOffFaultKind _ (.ctx 0x104) (show 0x104 + 4 ≤ 2328 by decide)
      ⟨rfl, by decide⟩ (by kclear) (ea_ctxt rfl (by decide +kernel)) i9) fun s6 h6 => ?_
    refine ExecReach.step (h6.mov32ri z rax _ i10) fun s7 h7 => ?_
    refine ExecReach.step (h7.jmp z _ hinE i11) fun s8 h8 => ?_
    exact ExecReach.of_steps (epilogue_haltRel arch.profile a _ _ _ _ _ p s8 hwf hem h8.rip
      (epilogueEntry_of_run hwf (exitSite_congr x (vm' := { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN }) rfl rfl)
        (Nat.zero_le _) h8 (fun i => by
          match i with
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl)
        (by show ms.1.cpu.gpr.r15 - _ = ms.1.cpu.gpr.r15 + _; rw [BitVec.sub_eq_add_neg]; rfl) rfl
        ⟨fun _ => rfl, fun he => by cases he⟩ hpc32))

end

/-! ## The simulation -/

section

variable {ir : PackedIrProg} {plan : MachPlan} {sys : SyscallHandler}

/-- What the run needs of the program. -/
structure EmptyWf (ir : PackedIrProg) (plan : MachPlan) : Prop where
  wf    : TargetIrWf ir
  canon : LaidPlanWf packedSemantics ir plan
  fits  : DriverFits ir plan
  empty : (ir.getSlot ir.entryPc == .empty) = true

/-- **The C caller has just called the image.** No other state is reached before the return. -/
structure Called (s : Site) (ir : PackedIrProg) (plan : MachPlan) (st : PackedIrState) (m : HostedState) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  pc     : st.vm.pc = ir.entryPc
  regs   : 11 ≤ st.vm.regs.size
  frames : st.vm.frames = #[]
  fresh  : st = { vm := st.vm }
  call   : AbiCall s.arch.profile s.abi (compileX64 ir plan).code ir.version ir.cfg st.vm m.1.1
  side   : m.2 = .of st.vm
  units  : UnitsOk st.vm

theorem called_halts (W : EmptyWf ir plan) {s : Site} (host : Host s (compileX64 ir plan) ir.version ir.cfg sys) {st : PackedIrState}
    {m : HostedState} (C : Called s ir plan st m) :
    ∃ code vm k m', stepPackedIr ir sys st = .halt code vm ∧ 1 ≤ k ∧ StepN host.machine k m m' ∧ ObservedWith s.abi code vm m' False := by
  obtain ⟨k, t, run, hL⟩ := of_execReach s.arch (prologue_live (ret := RetAt ir plan s.abi.codeBase) (thunk := ThunkAt ir plan s.abi.codeBase)
    (fall := 0) W.fits W.canon.toMachPlanWf.cfg_eq C.call C.regs C.frames (.inl rfl)) m.1.2
  obtain ⟨code, vm, hs, side, hr⟩ := empty_run (sys := sys) (ms := t) (st := st) W.fits W.wf host.wf host.room host.fits W.empty C.pc
    (empty_at W.fits W.empty) (by rw [C.fresh]; exact hL)
  obtain ⟨k', t', run', hh⟩ := of_execReach s.arch hr t.2
  refine ⟨code, vm, k + k', (t', m.2), hs, ?_, (X64Arch.stepN_oracle_of_machine s.arch host.call m.2 run).trans
    (X64Arch.stepN_oracle_of_machine s.arch host.call m.2 run'), .failed ?_ (fun e => C.side.trans (side e).symm) (.of_haltRel hh)⟩
  rotate_left
  · have he := W.empty
    rw [← C.pc] at he
    exact stepPackedIr_slot_not_ok (by rw [C.fresh]) (fun e => by rw [e] at he; cases he) (fun _ e => by rw [e] at he; cases he) hs
  cases run' with
  | zero => exact absurd hh (live_not_halted host.wf host.room hL)
  | succ _ _ => omega

/-- **The compiled image simulates a program entered at an empty slot.** -/
def emptySim (W : EmptyWf ir plan) {s : Site} (host : Host s (compileX64 ir plan) ir.version ir.cfg sys) :
    PackedSegmentSimSpec host.machine packedSemantics ir sys where
  endsUnit := fun _ => true
  entryRel := Called s ir plan
  haltRel := fun code vm m => ObservedMem s.abi sys code vm m
  step_valid := fun hv => stepPackedIr_preserves_valid ir sys hv
  unit_cont := fun st0 m st st' h _ hp _ hs => by
    obtain ⟨_, _, _, _, hh, -⟩ := called_halts W host h
    have hs : stepPackedIr ir sys st0 = .cont st' := path_refl hp ▸ hs
    rw [hs] at hh; cases hh
  unit_span := fun st0 m st st' d short h _ hp hs => by
    obtain ⟨_, _, _, _, hh, -⟩ := called_halts W host h
    have hs : stepPackedIr ir sys st0 = .contSpan d st' short := path_refl hp ▸ hs
    rw [hs] at hh; cases hh
  unit_halt := fun st0 m st code vm' h _ hp hs => by
    obtain ⟨_, _, k, m', hh, hk, run, ho⟩ := called_halts W host h
    have hs : stepPackedIr ir sys st0 = .halt code vm' := path_refl hp ▸ hs
    rw [hs] at hh; cases hh
    exact ⟨k, m', hk, run, ho.map False.elim⟩
  unit_haltSpan := fun st0 m st d code vm' short h _ hp hs => by
    obtain ⟨_, _, _, _, hh, -⟩ := called_halts W host h
    have hs : stepPackedIr ir sys st0 = .haltSpan d code vm' short := path_refl hp ▸ hs
    rw [hs] at hh; cases hh

/-- Entry at an empty slot cannot dispatch a syscall. -/
theorem empty_calls (W : EmptyWf ir plan) {s : Site}
    (host : Host s (compileX64 ir plan) ir.version ir.cfg sys) :
    MatchesHalt (emptySim W host) := by
  refine ⟨fun {_ _} h => side_of_no_reply (a := s.abi) (sys := sys) h, ?_⟩
  intro st m code vm h hs
  obtain ⟨ec, w, k, t, hh, hk, run, ho⟩ := called_halts W host h
  rcases hs with hs | ⟨_, _, hs⟩ <;> rw [hs] at hh <;> cases hh
  exact ⟨k, t, hk, run, ho.map False.elim, fun e => .inl ((ho.2.2 e).resolve_right id)⟩

#trjitt_verify_axioms empty_calls

/-- **Every program entered at an empty slot is adequate.** -/
def emptyEntry_adequate (hir : TargetIrWf ir) (hcanon : LaidPlanWf packedSemantics ir plan)
    (hfits : DriverFits ir plan) (hempty : (ir.getSlot ir.entryPc == .empty) = true) : AdequateFor ir plan :=
  have W : EmptyWf ir plan := ⟨hir, hcanon, hfits, hempty⟩
  { sim := fun _ _ host _ => emptySim W host
    nonvacuous := fun _ _ _ hs hsys hu hm hr hS hsz =>
      host_entered hs hsz hsys hu hm hr hir.noGaps hir.callDepth_pos hir.callDepth_lt hir.frameSize_lt hS
    units := fun _ _ _ _ _ => rfl
    accepts := fun _ _ _ _ _ _ he e => ⟨he.pc, he.regsWf, he.frames, rfl, e.call, e.side, e.units⟩
    loads := fun _ _ _ _ _ _ h => h.call.pre.env.loaded
    observes := fun _ _ _ _ _ _ _ h => ⟨h.1.clean, h.1.exit, h.1.abort, h.1.cu, h.1.haltPc, h.1.r0⟩
    final := fun _ _ _ _ _ _ h => h.2.1 rfl
    calls := fun _ _ host _ => empty_calls W host }

end

#trjitt_verify_axioms empty_emits
#trjitt_verify_axioms empty_at
#trjitt_verify_axioms empty_step
#trjitt_verify_axioms empty_run
#trjitt_verify_axioms called_halts
#trjitt_verify_axioms emptyEntry_adequate

end Trjitt.Backend.X64EmptyEntry
