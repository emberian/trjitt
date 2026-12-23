import Trjitt.Backend.X64NativeSlots
import Trjitt.Ir.OpClass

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
open Trjitt.Backend.X64SymRun Trjitt.Backend.X64RunKit

/-! ## The slots the copy is simulated for -/

/-- A slot of a block the copy covers. -/
inductive NativeSlot : IrOpView → Prop
  | op {op : IrOpView} (h : CopyOp op) : NativeSlot op
  | exit : NativeSlot .exit
  | nop (c : UInt8) (h : opCuMax (.nop c) = 1) : NativeSlot (.nop c)
  | bump (delta : Int32) : NativeSlot (.frameBump delta)
  /-- The same as the program wrote it. -/
  | addFrame (delta : Int32) : NativeSlot (.alu64Imm .add 10 delta)
  | window (ws : UInt8) (wr : Bool) (base : Sbpf.Reg) (mo : Int32) (span : UInt32) (hws : ws = 0 ∨ ws = 1) : NativeSlot (.checkedWindow ws wr base mo span)
  | fused (w32 isImm : Bool) (op : AluOp) (cond : JmpCond) (d : Fin 10) (src : Sbpf.Reg) (off : Int16) (a c : Int32)
      (hok : fusedOpOk w32 isImm op = true) (hs : isImm = false → src.toNat < 11) :
      NativeSlot (.fusedCmpBranch w32 isImm op cond d.val.toUInt8 src off a c)
  | regs {op : IrOpView} (h : RegMacro.Ok op) (hs : opCuMax op ≤ op.slotSpan) : NativeSlot op

/-- A slot that ends the copy: the guest traps, or it calls and comes back behind the block. -/
inductive Closes : IrOpView → Prop
  | empty : Closes .empty
  | call (t : UInt32) : Closes (.callImm t)
  | syscall (hash : UInt32) : Closes (.callSyscall hash)
  | callReg (r : Sbpf.Reg) : Closes (.callReg r)

/-- What the copy covers at slot `q`. -/
def CopySlot (ir : PackedIrProg) (q : Nat) : Prop :=
  NativeSlot (ir.getSlot q) ∨ Closes (ir.getSlot q) ∨ (∃ i t, X64ColdMacro.PairAt ir q i t) ∨ (ir.getSlot q).isKey = true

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
  | regs h => exact h.meta.1
  | _ => rfl

theorem grew_forkCmp (r0 r1 r2 : UInt8) (a0 a1 : UInt32) (k : MacroKind) (b : CodeBuf) : Grew b (forkCmp r0 r1 r2 a0 a1 k b) := by
  unfold forkCmp macroCmp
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

/-- **The comparison of the copy** decides the outcome the price follows. -/
theorem fork_decides (prof : ZellicX86.Profile) (vm : VmState) {k : MacroKind} {ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32} (hk : ForkKind k)
    (h : macroOperandOk k ct ca r0 r1 r2 r3 a0 = true) (b : CodeBuf) :
    Decides prof vm b (forkCmp r0 r1 r2 a0 a1 k b) (forkCc a0 k) (RegMacro.verdict vm k r0 r1 r2 a0 a1) := fun G0 H => by
  have reg : ∀ {c : JmpCond} {l r : Sbpf.Reg}, l.toNat < 11 → r.toNat < 11 → ∃ G, Sym prof (vm.getReg 10) G0 b (emitX64Cmp64Reg b c l r) G
      (Verdict (jmpCondToX64 c) (evalJcc64 c (vm.getReg l) (vm.getReg r))) ∧ ∀ q, q ≠ rax → q ≠ rcx → G.get q = G0.get q := fun {c l r} hl hr => by
    obtain ⟨G, S, k⟩ := Sym.cond (prof := prof) (b := b) .start true_stable H (by unfold cmpRho; split <;> assumption) (condBuf_cmp64Reg prof vm b c (regOk hl) (regOk hr))
    exact ⟨G, S, fun q hq _ => k q hq⟩
  have imm : ∀ {l r : Sbpf.Reg}, l.toNat < 11 → ((a0 >>> 8) &&& 1) = 1 ∨ r.toNat < 11 → ∃ G, Sym prof (vm.getReg 10) G0 b (macroCmp b l r a0 a1) G
      (Verdict (jmpCondToX64 (jmpCondOfU8 a0.toUInt8)) (csetTaken vm l r a0 a1)) ∧ ∀ q, q ≠ rax → q ≠ rcx → G.get q = G0.get q := fun hl hr => by
    obtain ⟨G, S, k⟩ := macroCmp_run prof vm a0 a1 b H hl hr
    exact ⟨G, S, fun q hq _ => k q hq⟩
  cases k <;> first | exact hk.elim | skip
  all_goals simp only [macroOperandOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  case csel64 =>
    have := imm (r := (a0 >>> 16).toUInt8) (RegMacro.lt_of h.1.1.1.2) (h.2.imp id fun h => by rw [u32_and_ff_toUInt8] at h; exact RegMacro.lt_of h)
    rwa [show csetTaken vm r1 (a0 >>> 16).toUInt8 a0 a1 = cselTaken vm r1 a0 a1 by rw [csetTaken_eq, cselTaken_eq]] at this
  case boolCset64 => exact imm (RegMacro.lt_of h.1.2) (h.2.imp id RegMacro.lt_of)
  case satSub64 => exact reg (c := .ge) (RegMacro.lt_of h.1.2) (RegMacro.lt_of h.2)
  case uMin64 => exact reg (c := .lt) (RegMacro.lt_of h.1.2) (RegMacro.lt_of h.2)
  case uMax64 => exact reg (c := .gt) (RegMacro.lt_of h.1.2) (RegMacro.lt_of h.2)
  case u128Sub => exact reg (c := .ge) (by obtain ⟨d, rfl⟩ := RegMacro.fin_of h.1.1.1.1; exact fin_lt11 d) (RegMacro.lt_of h.1.2)
  case u128Add =>
    obtain ⟨d, rfl⟩ := RegMacro.fin_of h.1.1.1.1
    obtain ⟨G1, S1, j1⟩ := start_load (prof := prof) b H (fin_lt11 d) hot_rax
    obtain ⟨G2, S2, k1, k2, -⟩ := S1.src true_stable (r := r2) (fun h => by rw [j1, ite_eq_right (Ne.symm (hostReg_ne_rax _)), H.at h]) (RegMacro.lt_of h.1.2) hot_rcx
    have S3 := S2.add (S := (resolveGuestSrc (emitLoadGuestReg b rax d.val.toUInt8) r2 rcx).2) hot_rax (by rw [k2 _ (by decide), j1, ite_eq_left rfl]) k1
    have hne : rax ≠ (resolveGuestSrc (emitLoadGuestReg b rax d.val.toUInt8) r2 rcx).2 := by
      unfold resolveGuestSrc
      split
      · rename_i h; rw [X64RunKit.hostRegOf_lt h]; exact Ne.symm (hostReg_ne_rax _)
      · show rax ≠ rcx; decide
    have S4 := S3.cmp (y := vm.getReg r2) (A := rax) (B := (resolveGuestSrc (emitLoadGuestReg b rax d.val.toUInt8) r2 rcx).2) (gprs_get_set_self _ _ _) (by rw [gprs_get_set_ne _ hne]; exact k1)
    refine ⟨_, S4.mono fun f hf => hf .ge (by decide), fun q q1 q2 => ?_⟩
    rw [gprs_get_set_ne _ (Ne.symm q1), k2 q q2, j1, ite_eq_right (Ne.symm q1)]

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

theorem Goes1.oracle {e : EmitState} {pcN k : Nat} {mt : X64Arch.MachineState} (h : StepN (arch.oracleMachine H) k m (mt, m.2))
    (h1 : Goes1 H plan fast vm0 vmE e pcN st (mt, m.2)) : Goes1 H plan fast vm0 vmE e pcN st m := by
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

#trjitt_verify_axioms fork_decides

end Trjitt.Backend.X64Native
