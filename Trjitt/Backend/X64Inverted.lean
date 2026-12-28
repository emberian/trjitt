import Trjitt.Backend.X64DriverTableEmit
import Trjitt.Backend.X64OpSimFused

/-!
# Inverted x86-64 block terminators

A public label immediately after the emitted instruction represents the original
taken edge. The relaxable fixup represents the other edge. Both destination
offsets are in the final image. This includes fused ALU traps at the first debit.
-/

namespace Trjitt.Backend.X64Inverted
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64Adequacy (load64)
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.CfgTraceSim
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64OpSim
open Trjitt.Backend.X64OpSimMacro
open Trjitt.Backend.X64OpSimTrap
open Trjitt.Backend.X64OpSimAlu32
open Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64ConstDivSeq
open Trjitt.Backend.X64OpSimDivMacro
open Trjitt.Backend.X64OpSimAluAll
open Trjitt.Backend.X64CondBranch
open Trjitt.Backend.X64OpSimLatch
open Trjitt.Backend.X64OpSimFused

open Trjitt.Backend.X64DriverTotal

/-- The layout selector only accepts a terminal conditional whose taken PC
    is the next public entry. -/
theorem invertAt_spec {ir : PackedIrProg} {blk : MachBlock} {next? : Option Nat}
    {kind : SliceKind} {route : Option (UInt32 × Meter.At)} {xmm : X64Xmm.Plan} {q : Nat}
    (h : invertAt ir blk next? kind route xmm = some q) :
    ∃ t, next? = some t ∧ t ≠ blk.endPc.toNat ∧ route = none ∧
      (X64Xmm.hint xmm t).incoming = 0 ∧ q < blk.endPc.toNat ∧
      q + opSlotAdvance (ir.getSlot q) = blk.endPc.toNat ∧ condTarget q (ir.getSlot q) = some t := by
  cases next? with
  | none => contradiction
  | some t =>
    refine ⟨t, rfl, ?_⟩
    unfold invertAt at h
    dsimp only at h
    split at h
    · rename_i he
      simp only [Bool.and_eq_true, bne_iff_ne, Option.isNone_iff_eq_none, beq_iff_eq] at he
      refine ⟨he.1.1, he.1.2, he.2, ?_⟩
      split at h
      · contradiction
      · split at h
        · rename_i hq
          cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq
          exact ⟨hq.1.1, hq.1.2, hq.2⟩
        · contradiction
    · contradiction

/-- The optimized block ends immediately after a single redirected slot.
    Its prefix retains the same public label, meter and deopt descriptors. -/
theorem block_eq {ir : PackedIrProg} {p : MachPlan} {s : EmitState} {i : Nat}
    {blk : MachBlock} {next? : Option Nat} {m : Meter.At} {kind : SliceKind}
    {body pid : Option UInt32} {route : Option (UInt32 × Meter.At)} {xmm : X64Xmm.Plan} {q : Nat}
    (h : invertAt ir blk next? kind route xmm = some q) :
    emitX64Block ir p s i blk next? m kind body route xmm pid true =
      emitInverted ir p (emitOrdinaryBlock ir p
        (blockOpen ir p s (X64Xmm.hint xmm blk.startPc.toNat).incoming blk.startPc pid)
        (beforeCond blk q) m kind body route xmm) q blk.endPc.toNat m.paid
        (blk.blockMaxCu.toNat - opCuMax (ir.getSlot q)) := by
  unfold emitX64Block blockOpen blockHead
  cases pid <;> cases hin : ((X64Xmm.hint xmm blk.startPc.toNat).incoming == 0) <;>
    simp only [h, hin, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- Neither a clear nor a callee prologue separates an accepted edge from
    the following label. Allocation of an entry target emits no bytes. -/
theorem next_label {ir : PackedIrProg} {p : MachPlan} {blk : MachBlock} {next : UInt32}
    {kind : SliceKind} {route : Option (UInt32 × Meter.At)} {xmm : X64Xmm.Plan}
    {pid : Option UInt32} {q : Nat} (s : EmitState) (alloc : Bool)
    (h : invertAt ir blk (if pid.isNone then some next.toNat else none) kind route xmm = some q) :
    (blockHead ir p (if alloc then s.allocTarget.1 else s)
      (X64Xmm.hint xmm next.toNat).incoming next pid).cb = s.cb := by
  obtain ⟨t, he, _, _, hi, _⟩ := invertAt_spec h
  cases pid with
  | some => contradiction
  | none =>
    have ht : next.toNat = t := Option.some.inj he
    subst t
    unfold blockHead
    rw [hi]
    cases alloc <;> rfl

/-- The marked table slot supplies the taken-edge offset in the step
    theorems, provided later emission preserves this public label. -/
theorem next_binding {ir : PackedIrProg} {p : MachPlan} {blk : MachBlock} {next : UInt32}
    {kind : SliceKind} {route : Option (UInt32 × Meter.At)} {xmm : X64Xmm.Plan}
    {pid : Option UInt32} {q : Nat} (s : EmitState) (alloc : Bool)
    (h : invertAt ir blk (if pid.isNone then some next.toNat else none) kind route xmm = some q)
    (hs : s.cb.bytes.size < 2 ^ 32) (T : FixedTargets) (hlt : next.toNat < T.numSlots)
    (offs : Array UInt32) :
    let label := blockHead ir p (if alloc then s.allocTarget.1 else s)
      (X64Xmm.hint xmm next.toNat).incoming next pid
    label.targets.skip = 0 → next.toNat < label.targetOffs.size →
    offs[next.toNat]! = (label.markTargetHere next).targetOffs[next.toNat]! →
    offs[(resolveJumpTarget T next.toNat).toNat]!.toNat = s.cb.bytes.size := by
  intro label skip bound keep
  have bytes : label.cb = s.cb := next_label s alloc h
  have targetId : resolveJumpTarget T next.toNat = next := by simp [resolveJumpTarget, hlt]
  rw [targetId, keep, mark_offs label next skip, set!_get!_eq _ bound, bytes, toUInt32_toNat_of_lt hs]

/-- The shortened body and its branch preserve the cursor and pending
    task invariants, including any fused division stubs. -/
theorem walk_inverted {B : Nat} {s : EmitState} (ir : PackedIrProg) (plan : MachPlan)
    (st : EmitState) (blk : MachBlock) (q : Nat) (m : Meter.At) (kind : SliceKind)
    (body : Option UInt32) (route : Option (UInt32 × Meter.At)) (xmm : X64Xmm.Plan)
    (h : Walk B s st) (hb : BodyAt B s body) :
    Walk B s (emitInverted ir plan (emitOrdinaryBlock ir plan st (beforeCond blk q) m kind body route xmm)
      q blk.endPc.toNat m.paid (blk.blockMaxCu.toNat - opCuMax (ir.getSlot q))) := by
  haveI := walk_emitOrdinaryBlock ir plan st (beforeCond blk q) m kind body route xmm h hb
  unfold emitInverted
  infer_instance

#trjitt_verify_axioms next_binding
#trjitt_verify_axioms walk_inverted
#trjitt_verify_axioms invertAt_spec
#trjitt_verify_axioms block_eq
#trjitt_verify_axioms next_label

def target (T : FixedTargets) (cb : CodeBuf) (offs : Array UInt32) (pc : Nat) : Nat :=
  x64RemapOff cb offs offs[(resolveJumpTarget T pc).toNat]!.toNat

theorem jcc_inverted (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {ptid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat} {n : Int}
    {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState} {op : IrOpView} {cond : JmpCond}
    {off : Int16} {cmp : CodeBuf → CodeBuf} {rho : Sbpf.Reg} {tkn : Bool}
    (hj : JccAny st.vm op cond off cmp rho tkn)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = op) (hsrc : SrcOk a.profile.feat ms.1 st.vm rho)
    (hrel : X64Boundary ms.1 st (n + 1))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31)
    (ext : X64Ext (emitInverted ir plan ⟨tk, b⟩ st.vm.pc (st.vm.pc + 1) paid cuB).cb cb)
    (hlabel : offs[(resolveJumpTarget tk.targets (jumpTargetPc st.vm.pc off)).toNat]!.toNat =
      (emitInverted ir plan ⟨tk, b⟩ st.vm.pc (st.vm.pc + 1) paid cuB).cb.bytes.size)
    (hlt : (resolveJumpTarget tk.targets (st.vm.pc + 1)).toNat < offs.size)
    (hv : ValidX64TargetOff cb offs[(resolveJumpTarget tk.targets (st.vm.pc + 1)).toNat]!.toNat)
    (hin : x64RemapOff cb offs offs[(resolveJumpTarget tk.targets (st.vm.pc + 1)).toNat]!.toNat <
      (finalizeX64CodeBuf cb offs ptid).1.size)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    SlotStep a (WinsKept a.profile.feat false false false false) base
      (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms n
      (if tkn then jumpTargetPc st.vm.pc off else st.vm.pc + 1)
      (target tk.targets cb offs (if tkn then jumpTargetPc st.vm.pc off else st.vm.pc + 1)) := by
  unfold emitInverted at ext hlabel
  rw [hop] at ext hlabel
  have sim := jcc_emitX64Op_redirect a base (sys := sys) (inv := true) (w0 := false) (w1 := false)
    (slow := false) hj hcu hpc hcold hop hsrc hrel hw wf hsize ext hlt hv hin hat
  cases tkn
  · exact sim
  · unfold target
    rw [ite_eq_left rfl, hlabel]
    exact sim

theorem fused_inverted (a : X64Arch) (base : Addr) {b cb : CodeBuf}
    {offs : Array UInt32} {ptid : UInt32} {tk : EmitTasks} {plan : MachPlan} {paid : Int} {cuB : Nat} {n : Int}
    {w32 isImm : Bool} {op : AluOp} {cond : JmpCond} {d : Fin 10} {src : Sbpf.Reg}
    {brOff : Int16} {aluImm cmpImm : Int32} {ir : PackedIrProg} {sys : SyscallHandler}
    {st : PackedIrState} {ms : X64Arch.MachineState}
    (hok : fusedOpOk w32 isImm op = true)
    (hsrc : isImm = false → SrcOk a.profile.feat ms.1 st.vm src)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc =
      .fusedCmpBranch w32 isImm op cond d.val.toUInt8 src brOff aluImm cmpImm)
    (hfund : (2 : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (n + 2))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31)
    (hwA : fusedWritesDst op = true → CodeBufFixupsWf (emitAluAt ⟨tk, b⟩ ir.version
      st.vm.pc.toUInt32 (paid - (cuB + 1)) false false w32 isImm op d.val.toUInt8 src
      aluImm).cb)
    (ext : X64Ext (emitInverted ir plan ⟨tk, b⟩ st.vm.pc (st.vm.pc + 2) paid cuB).cb cb)
    (hlabel : offs[(resolveJumpTarget tk.targets (jumpTargetPc (st.vm.pc + 1) brOff)).toNat]!.toNat =
      (emitInverted ir plan ⟨tk, b⟩ st.vm.pc (st.vm.pc + 2) paid cuB).cb.bytes.size)
    (stubs : ¬ NoTrap op → StubsOk cb offs ptid (stubZero tk) (divOverflowId tk op))
    (hlt : (resolveJumpTarget tk.targets (st.vm.pc + 2)).toNat < offs.size)
    (hv : ValidX64TargetOff cb offs[(resolveJumpTarget tk.targets (st.vm.pc + 2)).toNat]!.toNat)
    (hin : x64RemapOff cb offs offs[(resolveJumpTarget tk.targets (st.vm.pc + 2)).toNat]!.toNat <
      (finalizeX64CodeBuf cb offs ptid).1.size)
    (hat : X64At a.profile.feat base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    (∃ v tkn, fusedVal ir.version st.vm w32 isImm op d.val.toUInt8 src aluImm = some v ∧
      tkn = jccW w32 cond v (sext32To64 cmpImm) ∧
      SpanStep a (Quiet a.profile.feat) base (finalizeX64CodeBuf cb offs ptid).1 ir sys st ms 2 n
        (if tkn then jumpTargetPc (st.vm.pc + 1) brOff else st.vm.pc + 2)
        (target tk.targets cb offs (if tkn then jumpTargetPc (st.vm.pc + 1) brOff else st.vm.pc + 2))) ∨
    FusedTraps op a base cb offs ptid tk ir sys st ms (n + 1) := by
  unfold emitInverted at ext hlabel
  rw [hop] at ext hlabel
  have sim := fused_emitX64Op_redirect a base (sys := sys) (inv := true) (w0 := false) (w1 := false)
    (slow := false) hok hsrc hcu hpc hcold hop hfund hrel hw wf hsize hwA ext stubs hlt hv hin hat
  rcases sim with ⟨v, tkn, hv', ht, hs⟩ | ht
  · refine .inl ⟨v, tkn, hv', ht, ?_⟩
    cases tkn
    · exact hs
    · unfold target
      rw [ite_eq_left rfl, hlabel]
      exact hs
  · exact .inr ht

#trjitt_verify_axioms jcc_inverted
#trjitt_verify_axioms fused_inverted

end Trjitt.Backend.X64Inverted
