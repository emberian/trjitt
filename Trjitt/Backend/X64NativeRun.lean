import Trjitt.Backend.X64NativeSlots

/-!
# A block copied slot by slot, on a guest that cannot pay for all of it

`native_moves`: the guest enters a block with fewer units than its dearest path costs, and the block has a macro whose price depends on the
data. The host is at the block's copy. It follows the guest to the slot where the units run out, to a trap or a branch in front of that, or,
when the cheap outcomes leave enough, through the block and on.
-/

namespace Trjitt.Backend.X64Native

open Trjitt.Backend.X64OpSimRegMacro
open Trjitt.Backend.X64OpSimMacro (udiv64Clob sliceOp_macro sim_emitX64Op_constUdiv64)
open Trjitt.Emit.ConstDiv (Udiv64Magic chooseUdiv64Magic)
open Trjitt.Backend.X64ColdMacro (HaltsAt Alike Cacheless)
open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.X64HostOracle (HostLayout HostCallContract HostSide)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimMem (MemInv FramePos)
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64EntryLive Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.PlanFlow Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64ColdRepair (cleared)
open Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64OpSimLatch Trjitt.Backend.X64OpSimMacro Trjitt.Backend.X64OpSimFused
open Trjitt.Backend.X64OpSim (SpanStep)

/-! ## The slots the copy is simulated for -/

/-- A slot of a block the copy covers. -/
inductive NativeSlot : IrOpView → Prop
  | op {op : IrOpView} (h : CopyOp op) : NativeSlot op
  | exit : NativeSlot .exit
  | test (w32 isImm : Bool) (op : AluOp) (cond : JmpCond) (d : Fin 10) (src : Sbpf.Reg) (off : Int16) (a c : Int32)
      (hok : fusedOpOk w32 isImm op = true) (hs : isImm = false → src.toNat < 11) (hw : fusedWritesDst op = false) :
      NativeSlot (.fusedCmpBranch w32 isImm op cond d.val.toUInt8 src off a c)
  | fixed {op : IrOpView} (h : MacroSlot op) (h1 : 1 < opCuMax op) (h2 : opCuMax op ≤ op.slotSpan) : NativeSlot op
  | fork {op : IrOpView} (h : ForkSlot op) (h1 : 1 < opCuMax op) (h2 : opCuMax op ≤ op.slotSpan) (h4 : op.slotSpan ≠ 4) : NativeSlot op

theorem copyOp_unit {op : IrOpView} (h : CopyOp op) : opCuMax op = 1 ∧ op ≠ .empty ∧ op.slotStride = op.slotSpan := by
  cases h with
  | run h => exact ⟨X64BlockRun.RunOp.cost h, (by rintro rfl; cases h <;> rename_i h _ <;> cases h), (by
      cases h with
      | alu h _ => cases h <;> rfl
      | div h _ => cases h <;> rfl
      | _ => rfl)⟩
  | far hf => cases op <;> first | (cases hf; done) | exact ⟨rfl, by simp, rfl⟩
  | jcc h => cases h <;> exact ⟨rfl, by simp, rfl⟩
  | ja => exact ⟨rfl, by simp, rfl⟩

theorem copyOp_local {op : IrOpView} (h : CopyOp op) : Local op := by
  cases h with
  | run h => cases h with
    | alu h _ => cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
    | div h _ => cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
    | _ => exact ⟨by simp, by simp, by simp, by simp⟩
  | far hf => cases op <;> first | (cases hf; done) | exact ⟨by simp, by simp, by simp, by simp⟩
  | jcc h => cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩
  | ja => exact ⟨by simp, by simp, by simp, by simp⟩

/-- A slot of the copy is walked by its span. -/
theorem NativeSlot.stride {op : IrOpView} (h : NativeSlot op) : op.slotStride = op.slotSpan := by
  cases h with
  | op h => exact (copyOp_unit h).2.2
  | fixed h => cases h <;> rfl
  | fork h => cases h <;> rfl
  | _ => rfl

theorem fork_shape {op : IrOpView} (h : ForkSlot op) : ∃ (k : MacroKind) (sp ct ca r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32),
    op = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1 ∧ ForkKind k := by
  cases h <;> exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, trivial⟩

theorem grew_forkCmp (r1 r2 : UInt8) (a0 a1 : UInt32) (k : MacroKind) (b : CodeBuf) : Grew b (forkCmp r1 r2 a0 a1 k b) := by
  unfold forkCmp
  split <;> (try split) <;> infer_instance

/-! ## The guest at a macro -/

section Guest
variable {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}

/-- A macro of cost `cost` with `i` units left. -/
theorem cond_short {cost i : Nat} {f : Nat → Nat} {next : PackedIrState} (h1 : 1 ≤ i) (h2 : i < cost) (h3 : st.vm.cu.toInt = i)
    (hg : stepPackedIr ir sys st = stepMacroCond { st with coldMidBlock := false } cost f next) :
    HaltsAt ir sys .outOfCompute { st.vm with cu := 0, pc := f i } st := by
  unfold stepMacroCond at hg
  dsimp only at hg
  have hm : Nat.max 1 cost = cost := Nat.max_eq_right (by omega)
  rw [hm, ite_eq_left (by omega), h3, Int.toNat_natCast] at hg
  split at hg
  · exact .now hg
  · exact .span _ _ hg

/-- **A conditional macro.** `tkn` is the verdict its copy branches on; the guest pays by it. -/
theorem fork_guest {op : IrOpView} (h : ForkSlot op) (hop : ir.getSlot st.vm.pc = op) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (h4 : op.slotSpan ≠ 4) (prof : ZellicX86.Profile) :
    ∃ (k : MacroKind) (sp ct ca r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32) (tkn : Bool) (rho : Sbpf.Reg) (f : Nat → Nat) (next : PackedIrState),
      op = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1 ∧ ForkKind k ∧ rho.toNat < 11 ∧
      (∀ b, CondBuf prof st.vm b (forkCmp r1 r2 a0 a1 k b) rho (forkCc a0 k) tkn) ∧
      stepPackedIr ir sys st = stepMacroCond { st with coldMidBlock := false } (if tkn then decodeMacroCu ct else decodeMacroCu ca) f next ∧
      (∀ i, f i = st.vm.pc + i) ∧
      ∀ (a : X64Arch) (base : Addr) (b cb : CodeBuf) (offs : Array UInt32) (tid : UInt32) (tk : EmitTasks) (p : MachPlan)
        (ms : X64Arch.MachineState), ((if tkn then decodeMacroCu ct else decodeMacroCu ca : Nat) : Int) ≤ st.vm.cu.toInt →
        X64Boundary ms.1 st (opCuMax op) → CodeBufFixupsWf b → X64RelaxFixupsWf cb →
        X64Ext (emitX64Op ir p ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) 0 0 false false true none).cb cb →
        X64At a.profile.feat base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) ms.1 →
        SpanStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs tid).1 ir sys st ms (if tkn then decodeMacroCu ct else decodeMacroCu ca) 0
          (st.vm.pc + op.slotSpan) (x64RemapOff cb offs (emitX64Op ir p ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) 0 0 false false true none).cb.bytes.size) := by
  have step := Arm64SliceSim.stepPackedIr_hot (sys := sys) hcu hpc hcold hop
  have lt : ∀ d : Fin 10, (d.val.toUInt8 : UInt8).toNat < 11 := by decide
  have ok : ∀ d : Fin 10, RegOk d.val.toUInt8 := fun d => .inl (fin10_lt10 d)
  have rhoLt : ∀ {l r : Sbpf.Reg}, l.toNat < 11 → r.toNat < 11 → (cmpRho l r).toNat < 11 := fun h1 h2 => by unfold cmpRho; split <;> assumption
  have pcs : ∀ (sp : UInt8) (x : Bool), (if sp == 0 then 1 else sp.toNat) ≠ 4 → ∀ i, (if ((if sp == 0 then 1 else sp.toNat) == 4 && x) = true then st.vm.pc + 3 else st.vm.pc + i) = st.vm.pc + i :=
    fun sp x h i => by rw [beq_eq_false_iff_ne.mpr h]; rfl
  cases h with
  | csel sp ct ca d l t f a0 a1 hr =>
    refine ⟨.csel64, sp, ct, ca, _, _, _, _, a0, a1, cselTaken st.vm l.val.toUInt8 a0 a1, if ((a0 >>> 8) &&& 1) == 1 then l.val.toUInt8 else cmpRho l.val.toUInt8 (a0 >>> 16).toUInt8,
      _, _, rfl, trivial, ?_, fun b => ?_, step.trans rfl, pcs sp _ h4, fun a base b cb offs tid tk p ms hf hrel hw wf ext hat => ?_⟩
    · split
      · exact lt l
      · rename_i h; exact rhoLt (lt l) (by have := hr.resolve_left (by simpa using h); omega)
    · unfold forkCmp forkCc
      dsimp only
      rw [cselTaken_eq]
      by_cases h : (((a0 >>> 8) &&& 1) == 1) = true
      · simp only [h, ↓reduceIte]; exact condBuf_cmp64Imm prof st.vm b _ _ _
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact condBuf_cmp64Reg prof st.vm b _ (ok l) (.inl (hr.resolve_left (by simpa using h)))
    · exact SpanStep.weaken (fun _ _ _ _ h => h.1) (sim_emitX64Op_csel64 a base (n := 0) hcu hpc hcold hop hr hf (by rw [Nat.zero_add]; exact hrel) hw wf ext hat)
  | cset sp ct ca d l r r3 a0 a1 =>
    refine ⟨.boolCset64, sp, ct, ca, _, _, _, _, a0, a1, csetTaken st.vm l.val.toUInt8 r.val.toUInt8 a0 a1, if ((a0 >>> 8) &&& 1) == 1 then l.val.toUInt8 else cmpRho l.val.toUInt8 r.val.toUInt8,
      _, _, rfl, trivial, ?_, fun b => ?_, step.trans rfl, pcs sp _ h4, fun a base b cb offs tid tk p ms hf hrel hw wf ext hat => ?_⟩
    · split
      · exact lt l
      · exact rhoLt (lt l) (lt r)
    · unfold forkCmp forkCc
      dsimp only
      rw [csetTaken_eq]
      by_cases h : (((a0 >>> 8) &&& 1) == 1) = true
      · simp only [h, ↓reduceIte]; exact condBuf_cmp64Imm prof st.vm b _ _ _
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact condBuf_cmp64Reg prof st.vm b _ (ok l) (ok r)
    · exact SpanStep.weaken (fun _ _ _ _ h => h.1) (sim_emitX64Op_boolCset64 a base (n := 0) hcu hpc hcold hop hf (by rw [Nat.zero_add]; exact hrel) hw wf ext hat)
  | min sp ct ca d l r r3 a0 a1 =>
    have h0 := step.trans (rfl : _ = stepMacroCond { st with coldMidBlock := false }
      (if st.vm.getReg l.val.toUInt8 < st.vm.getReg r.val.toUInt8 then decodeMacroCu ct else decodeMacroCu ca) _ _)
    rw [← ite_decide] at h0
    refine ⟨.uMin64, sp, ct, ca, _, _, _, _, a0, a1, decide (st.vm.getReg l.val.toUInt8 < st.vm.getReg r.val.toUInt8), cmpRho l.val.toUInt8 r.val.toUInt8,
      _, _, rfl, trivial, rhoLt (lt l) (lt r), fun b => condBuf_cmp64Reg prof st.vm b .lt (ok l) (ok r), h0, pcs sp _ h4,
      fun a base b cb offs tid tk p ms hf hrel hw wf ext hat => ?_⟩
    exact SpanStep.weaken (fun _ _ _ _ h => h.1) (sim_emitX64Op_uMin64 a base (n := 0) hcu hpc hcold hop hf (by rw [Nat.zero_add]; exact hrel) hw wf ext hat)
  | max sp ct ca d l r r3 a0 a1 =>
    have h0 := step.trans (rfl : _ = stepMacroCond { st with coldMidBlock := false }
      (if st.vm.getReg l.val.toUInt8 > st.vm.getReg r.val.toUInt8 then decodeMacroCu ct else decodeMacroCu ca) _ _)
    rw [← ite_decide] at h0
    refine ⟨.uMax64, sp, ct, ca, _, _, _, _, a0, a1, decide (st.vm.getReg l.val.toUInt8 > st.vm.getReg r.val.toUInt8), cmpRho l.val.toUInt8 r.val.toUInt8,
      _, _, rfl, trivial, rhoLt (lt l) (lt r), fun b => condBuf_cmp64Reg prof st.vm b .gt (ok l) (ok r), h0, pcs sp _ h4,
      fun a base b cb offs tid tk p ms hf hrel hw wf ext hat => ?_⟩
    exact SpanStep.weaken (fun _ _ _ _ h => h.1) (sim_emitX64Op_uMax64 a base (n := 0) hcu hpc hcold hop hf (by rw [Nat.zero_add]; exact hrel) hw wf ext hat)

end Guest

/-! ## Out of a slot -/

section Sim
variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} {vm0 vmE : VmState} {i j : Nat} {L : List Nat}
  {st : PackedIrState} {m : X64Arch.MachineState × HostSide} {s : EmitState}

/-- Behind a slot of the copy, in front of slot `pcN`, or already matched. -/
def Goes1 (H : HostCallContract ir.version arch.profile (oracleEnv a) sys) (plan : MachPlan) (fast : Bool) (vm0 vmE : VmState)
    (e : EmitState) (pcN : Nat) (st : PackedIrState) (m : X64Arch.MachineState × HostSide) : Prop :=
  (∃ (c : Nat) (st' : PackedIrState) (k : Nat) (mt : X64Arch.MachineState), Took ir sys c st st' ∧ StepN (arch.oracleMachine H) k m (mt, m.2) ∧
    Guest ir plan fast sys vm0 vmE st' m.2 ∧ Cur arch a ir plan fast vmE (offAt ir plan e) 0 pcN st' mt.1) ∨
  Moves arch a ir plan fast H vm0 st m

theorem Goes1.after {e : EmitState} {pcN k : Nat} {mt : X64Arch.MachineState} (h : StepN arch.machine k m.1 mt)
    (h1 : Goes1 H plan fast vm0 vmE e pcN st (mt, m.2)) : Goes1 H plan fast vm0 vmE e pcN st m := by
  have h := X64Arch.stepN_oracle_of_machine arch H m.2 h
  rcases h1 with ⟨c, st', k', mu, t1, t2, t3⟩ | h1
  · exact .inl ⟨c, st', _, mu, t1, h.trans t2, t3⟩
  · exact .inr (Moves.trans (m1 := (mt, m.2)) h h1)

/-- The end of a hot slot is one of the copy's. -/
theorem goes_end (X : Setting arch a ir plan fast H) (hi : i < plan.blocks.size) (hj : j < plan.coldOocDescs.size) {e : EmitState} {n pcN : Nat}
    (hd : Strides ir plan.blocks[i]!.startPc.toNat st.vm.pc) (hE : st.vm.pc < plan.blocks[i]!.endPc.toNat) (hloc : Local (ir.getSlot st.vm.pc))
    (hcu : ¬ st.vm.cu ≤ 0) (hlt : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (G : Guest ir plan fast sys vm0 vmE st m.2)
    (C : Host arch a ir plan fast vmE (offAt ir plan s) n st m.1.1) (h : CopyEnd H plan fast vmE j e 0 pcN st.vm.pc st m) :
    Goes1 H plan fast vm0 vmE e pcN st m := by
  have hF := X.cov.fits
  have hBd := X.bounds hi
  have G' : ∀ {c : Nat} {st' : PackedIrState}, Took ir sys c st st' → Guest ir plan fast sys vm0 vmE st' m.2 := fun t => G.step hcu hlt hcold hloc t
  rcases h with ⟨c, st', mt, k, t1, t2, -, C', -⟩ | ⟨c, tgt, st', mt, k, t1, t2, t3, C'⟩ | hh
  · exact .inl ⟨c, st', k, mt, t1, t2, G' t1, C'⟩
  · right
    rw [jumpId_eq hF rfl] at C'
    have hb1 : (ir.getSlot st.vm.pc).isBlockTerminator = true ∧ tgt ∈ Reach.starts ir st.vm.pc (ir.getSlot st.vm.pc) ∧ tgt < ir.numSlots := by
      have hw := X.cov.wf.operands _ hlt
      revert t3 hw
      cases ir.getSlot st.vm.pc with
      | ja off => intro t3 hw; exact ⟨rfl, by rw [t3]; exact List.mem_cons_self, by rw [t3]; simpa [IrOpView.operandOk, jumpOk] using hw⟩
      | jcc64Imm _ _ off _ => intro t3 hw; exact ⟨rfl, by rw [t3]; exact List.mem_cons_self, by rw [t3]; simp [IrOpView.operandOk, jumpOk] at hw; exact hw.2⟩
      | jcc64Reg _ _ _ off => intro t3 hw; exact ⟨rfl, by rw [t3]; exact List.mem_cons_self, by rw [t3]; simp [IrOpView.operandOk, jumpOk] at hw; exact hw.2⟩
      | jcc32Imm _ _ off _ => intro t3 hw; exact ⟨rfl, by rw [t3]; exact List.mem_cons_self, by rw [t3]; simp [IrOpView.operandOk, jumpOk] at hw; exact hw.2⟩
      | jcc32Reg _ _ _ off => intro t3 hw; exact ⟨rfl, by rw [t3]; exact List.mem_cons_self, by rw [t3]; simp [IrOpView.operandOk, jumpOk] at hw; exact hw.2⟩
      | fusedCmpBranch => intro t3 hw; exact ⟨rfl, by rw [t3]; exact List.mem_cons_self, by rw [t3]; simp [IrOpView.operandOk, jumpOk] at hw; exact hw.1.2⟩
      | _ => intro t3; exact t3.elim
    exact Moves.arrive X (m' := (mt, m.2)) t1.goes t2 (G' t1) C'.pc (fun _ => C'.cold)
      (.inr ⟨hb1.2.2, hBd.lands X.heads hd hE hb1.1 hb1.2.1 hb1.2.2⟩) ⟨C'.rel, C'.at_, C'.inv.mem⟩
  · right
    obtain ⟨code, vm', mt, k, r1, r2, r3⟩ := runHalt_haltRel hF X.abi X.room X.img (copy_tasks hj) hh
    exact halts_of_run X r1 (fun e => absurd e (stepPackedIr_slot_not_ok hcold hloc.2.2.2 hloc.2.1 r1)) ⟨C.rel, C.at_, C.inv.mem⟩ r2 r3

/-- A macro step that computes in registers, whatever the guest has beyond its price. -/
theorem goes_span (X : Setting arch a ir plan fast H) {e : EmitState} {n c pcN : Nat} (hloc : Local (ir.getSlot st.vm.pc))
    (hcu : ¬ st.vm.cu ≤ 0) (hlt : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (hc : (c : Int) ≤ st.vm.cu.toInt)
    (G : Guest ir plan fast sys vm0 vmE st m.2) (C : Host arch a ir plan fast vmE (offAt ir plan s) n st m.1.1)
    (h : SpanStep arch (Quiet arch.profile.feat) a.codeBase (compileX64 ir plan).code ir sys st m.1 c 0 pcN (offAt ir plan e)) :
    Goes1 H plan fast vm0 vmE e pcN st m := by
  obtain ⟨st', mt, k, h1, h2, h3, -, h5, h6, h7, h8, hq⟩ := h
  obtain ⟨HL, hM⟩ := C.inv.mem
  have hM' := memInv_quiet hq hM
  refine .inl ⟨c, st', k, mt, h1, X64Arch.stepN_oracle_of_machine arch H m.2 h6, G.step hcu hlt hcold hloc h1,
    ⟨h2, h5, ?_, h7, h8, ⟨HL, hM'⟩, fun hf => framePos_of hM hM' hq.2.2.2 (C.inv.frame hf)⟩⟩
  rw [h3, int64_sub_nat_toInt_exact _ c (by omega)]; omega

end Sim

#trjitt_verify_axioms fork_guest

end Trjitt.Backend.X64Native
