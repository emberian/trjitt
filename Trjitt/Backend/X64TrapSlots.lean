-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64GuardedSlots
import Trjitt.Backend.X64Certs

/-!
# The operations that can halt without calling the host

A load through the region lookup and a division (`TrapOp`) leave the layout of guest memory, the window registers and the vector registers
alone, like the operations of `GuardedOp`, but the guest may halt at them. `trap_host` simulates one: the conclusion of `guarded_host`,
or the guest halts and the host stands at the slot's stub.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64BlockRun
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}
open Trjitt.Backend.X64OpSimTrap (divOverflowId)

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64OpSimAluAll Trjitt.Backend.X64OpSimDivMacro Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64SlowSite Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimRaw Trjitt.Backend.X64RunSlots Trjitt.Backend.X64OpSimWinGuard
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.Reach
open Trjitt.Backend.FrameGuest (stackBase frameFits)
open Trjitt.Backend.Arm64SliceSim (cu_pos_of_funded cu_pred_toInt stepPackedIr_hot wrote)

/-- An operation that can halt and never calls the host. -/
inductive TrapOp : IrOpView → Prop
  | div {op : IrOpView} (h : DivSlot op) (hs : ∀ src, aluSrc op = some src → src.toNat < 11) : TrapOp op
  | load (w : MemWidth) (d : Fin 10) (src : Sbpf.Reg) (off : Int16) (hs : src.toNat < 11) : TrapOp (.ldx w d.val.toUInt8 src off)

theorem TrapOp.run {fast : Bool} {F : Nat} {op : IrOpView} (h : TrapOp op) : RunOp fast F op := by
  cases h with
  | div h hs => exact .div h hs
  | load w d src off hs => exact .ldx w d src off hs

theorem TrapOp.meta {op : IrOpView} (h : TrapOp op) : op.slotStride = 1 ∧ op.slotSpan = 1 ∧ op.maxCu = 1 ∧ Falls op := by
  cases h with
  | div h _ => cases h <;> exact ⟨rfl, rfl, rfl, trivial⟩
  | load => exact ⟨rfl, rfl, rfl, trivial⟩

theorem trap_made {xmm : X64Xmm.Plan} {pc : Nat} {op : IrOpView} (h : TrapOp op) : madeAt xmm pc op = none := by
  cases h with
  | div h _ => cases h <;> rfl
  | load => rfl

/-- The slice loop writes it with `emitX64Op`, in either mode. -/
theorem sliceOp_trap {ir : PackedIrProg} {env : SliceEnv} {pc cu : Nat} (s : EmitState) (hlt : pc < env.endPc) (h : TrapOp (ir.getSlot pc)) :
    sliceOp ir env pc cu s.toEmitTasks s.cb =
      emitX64Op ir env.plan s pc (ir.getSlot pc) env.paid cu env.win0Spilled env.win1Spilled env.forceSlowWin none := by
  rcases s with ⟨tk, b⟩
  unfold sliceOp
  rw [emitX64SliceBody.go]
  simp only [ge_iff_le, Nat.not_le.mpr hlt, ↓reduceIte]
  generalize ir.getSlot pc = op at h
  cases h with
  | div h _ =>
    cases h with
    | reg64 sg q d src => cases sg <;> cases q <;> rfl
    | reg32 sg q d src => cases sg <;> cases q <;> rfl
    | imm64 sg q d imm => cases sg <;> cases q <;> rfl
    | imm32 sg q d imm => cases sg <;> cases q <;> rfl
  | load => rfl

/-- **On the guest**: such a step writes one register. -/
theorem trap_spares {ir : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState} {c : Nat} (hop : TrapOp (ir.getSlot st.vm.pc))
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (h : Took ir sys c st st') :
    Spares (ir.getSlot st.vm.pc) st st' := by
  unfold Took at h
  rw [stepPackedIr_hot hcu hpc hcold rfl] at h
  generalize ir.getSlot st.vm.pc = op at hop h ⊢
  cases hop with
  | div h' _ =>
    cases h' <;> rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> simp only [stepOpView] at h <;> (repeat' split at h) <;>
      first
        | (cases h; exact spares_wrote rfl)
        | cases h
  | load =>
    rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> simp only [stepOpView] at h <;> (repeat' split at h) <;>
      first
        | (cases h; exact spares_wrote rfl)
        | cases h

theorem trap_leaves {ir : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState} {c : Nat} (hop : TrapOp (ir.getSlot st.vm.pc))
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (h : Took ir sys c st st') :
    Leaves1 ir.cfg (ir.getSlot st.vm.pc) st st' :=
  ⟨trap_spares hop hcu hpc hcold h, fun _ hk => frame_kept hcu hpc hcold h hk⟩

theorem trap_next {ir : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState} {c : Nat} (hop : TrapOp (ir.getSlot st.vm.pc))
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (h : Took ir sys c st st') :
    st'.vm.pc = st.vm.pc + (ir.getSlot st.vm.pc).slotSpan ∧ st'.coldMidBlock = false := by
  unfold Took at h
  rw [stepPackedIr_hot hcu hpc hcold rfl] at h
  generalize ir.getSlot st.vm.pc = op at hop h ⊢
  cases hop with
  | div h' _ =>
    cases h' <;> rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> simp only [stepOpView] at h <;> (repeat' split at h) <;>
      first
        | (cases h; exact ⟨rfl, rfl⟩)
        | cases h
  | load =>
    rcases h with ⟨h, -⟩ | ⟨_, h, -⟩ <;> simp only [stepOpView] at h <;> (repeat' split at h) <;>
      first
        | (cases h; exact ⟨rfl, rfl⟩)
        | cases h

/-- **An operation behind the guards `gs`**: one of `GuardedOp`, or one that can halt. -/
abbrev Behind (ir : PackedIrProg) (fast : Bool) (F : Nat) (xmm : X64Xmm.Plan) (gs : List WindowGuardPlan) (pc : Nat) (op : IrOpView) : Prop :=
  GuardedOp ir fast F xmm gs pc op ∨ TrapOp op

section Behind
variable {ir : PackedIrProg} {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} {gs : List WindowGuardPlan} {sys : SyscallHandler}
  {st st' : PackedIrState} {c : Nat}

theorem behind_meta {pc : Nat} {op : IrOpView} (h : Behind ir fast F xmm gs pc op) : op.slotStride = op.slotSpan ∧ 1 ≤ op.maxCu ∧ Falls op :=
  h.elim GuardedOp.meta fun h => ⟨h.meta.1.trans h.meta.2.1.symm, Nat.le_of_eq h.meta.2.2.1.symm, h.meta.2.2.2⟩

theorem behind_r10 {pc : Nat} {op : IrOpView} (h : Behind ir fast F xmm gs pc op) : movesR10 op = false :=
  h.elim guarded_r10 fun h => (h.run (fast := fast) (F := F)).r10

theorem behind_spares (h : Behind ir fast F xmm gs st.vm.pc (ir.getSlot st.vm.pc)) (hg : ir.cfg.enableStackFrameGaps = false) (hv : PackedIrStateValid st)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (t : Took ir sys c st st') :
    Spares (ir.getSlot st.vm.pc) st st' :=
  h.elim (fun h => guarded_spares (sys := sys) h hg hv hcu hpc hcold (t.imp (fun h => h.1) fun ⟨sh, h, _⟩ => ⟨_, sh, h⟩)) fun h => trap_spares h hcu hpc hcold t

theorem behind_next (h : Behind ir fast F xmm gs st.vm.pc (ir.getSlot st.vm.pc)) (hg : ir.cfg.enableStackFrameGaps = false)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (t : Took ir sys c st st') :
    st'.vm.pc = st.vm.pc + (ir.getSlot st.vm.pc).slotSpan ∧ st'.coldMidBlock = false :=
  h.elim (fun h => guarded_next h hg hcu hpc hcold t) fun h => trap_next h hcu hpc hcold t

end Behind

section Step
variable {ver : Version} {env : HostEnv} {a : X64Arch} {sys : SyscallHandler} {H : HostCallContract ver a.profile env sys}
  {cb : CodeBuf} {offs : Array UInt32} {tid : UInt32} {L : X64Site} {top B N : Nat} {st : PackedIrState}
  {ms : X64Arch.MachineState} {g : HostSide} {ir : PackedIrProg} {plan : MachPlan} {paid : Int} {cuB : Nat} {n β : Int} {w0 w1 : Bool} {HL : HostLayout}
  {E : EmitState} {tk : EmitTasks} {b : CodeBuf}

/-- **One such operation on the host**: done, with the layout and the window registers as `guarded_host` leaves them, or at its stub. -/
theorem trap_host (P : ImageOk a H ir.cfg cb offs tid tk.targets B N) (hop : TrapOp (ir.getSlot st.vm.pc)) (hver : ir.version = ver)
    (hB : B ≤ tk.targetOffs.size) (hid : tk.targetOffs.size + slotIds (ir.getSlot st.vm.pc) + tk.targets.skip ≤ N)
    (hE : TasksLe (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 false none) E)
    (hn : n = restCu paid cuB) (hn30 : n.natAbs < 2 ^ 30) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hM : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st (n + 1 + β)) (hw : CodeBufFixupsWf b)
    (ext : X64Ext (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 false none).cb cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs b.bytes.size) ms.1) :
    (∃ (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir sys 1 st st' ∧ StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
      st'.vm.pc = st.vm.pc + 1 ∧ st'.coldMidBlock = false ∧ st'.vm.cu.toInt = st.vm.cu.toInt - 1 ∧ X64Boundary mt.1 st' (n + β) ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs
        (emitX64Op ir plan ⟨tk, b⟩ st.vm.pc (ir.getSlot st.vm.pc) paid cuB w0 w1 false none).cb.bytes.size) mt.1 ∧
      (∃ HL', HL.Wider HL' ∧ MemInv ver ir.cfg a.profile.feat env HL' L top st' mt.1) ∧ WinRegs (ir.getSlot st.vm.pc) w0 w1 ms.1 mt.1) ∨
    RunHalt a H ir.cfg L top E cb offs tid ir β st ms g := by
  subst hver
  have wf := P.wf
  rw [show n + 1 + β = n + β + 1 by omega] at hrel
  have hc1 : 1 ≤ st.vm.cu.toInt := by rw [Int64.le_iff_toInt_le] at hcu; have : ¬ st.vm.cu.toInt ≤ 0 := hcu; omega
  have fresh : ∀ i, B ≤ i → i < N → i.toUInt32.toNat < offs.size ∧
      offs[i.toUInt32.toNat]!.toNat ≤ cb.bytes.size ∧
      x64RemapOff cb offs offs[i.toUInt32.toNat]!.toNat < (finalizeX64CodeBuf cb offs tid).1.size := fun i h1 h2 => by
    rw [toUInt32_toNat_of_lt (Nat.lt_of_lt_of_le h2 P.id32)]
    exact ⟨Nat.lt_of_lt_of_le h2 P.ids, P.bound i h1 h2⟩
  have done : ∀ {F : Effect} {off' : Nat}, OSlotStep a H F (finalizeX64CodeBuf cb offs tid).1 ir st ms g (n + β) (st.vm.pc + 1) off' →
      (∀ st' t, F st ms.1 st' t → (∃ HL', HL.Wider HL' ∧ MemInv ir.version ir.cfg a.profile.feat env HL' L top st' t) ∧ WinRegs (ir.getSlot st.vm.pc) w0 w1 ms.1 t) →
      ∃ (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir sys 1 st st' ∧ StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
        st'.vm.pc = st.vm.pc + 1 ∧ st'.coldMidBlock = false ∧ st'.vm.cu.toInt = st.vm.cu.toInt - 1 ∧ X64Boundary mt.1 st' (n + β) ∧
        X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 off' mt.1 ∧
        (∃ HL', HL.Wider HL' ∧ MemInv ir.version ir.cfg a.profile.feat env HL' L top st' mt.1) ∧ WinRegs (ir.getSlot st.vm.pc) w0 w1 ms.1 mt.1 := by
    rintro F off' ⟨st', mt, k, g1, g2, g3, -, g5, g6, g7, g8, g9⟩ hF
    obtain ⟨e1, e2⟩ := hF _ _ g9
    exact ⟨st', mt, k, .inl ⟨g1, rfl⟩, g6, g2, g5, by rw [g3]; exact cu_pred_toInt hc1, g7, g8, e1, e2⟩
  generalize hopv : ir.getSlot st.vm.pc = op at hop ext hid hE done ⊢
  cases hop with
  | div h hs =>
    have S : StubsOk cb offs tid (stubZero tk) (divOverflowId tk (divAlu op)) := by
      have ht : trapsOnDiv (divAlu op) = true := by cases h <;> rename_i sg q _ _ <;> cases sg <;> cases q <;> rfl
      have h2 : slotIds op = divIds (divAlu op) := by cases h <;> rfl
      obtain ⟨hp, j, hj, e⟩ := divIndices tk ht
      have i0 := fresh (tk.targetOffs.size + tk.targets.skip) (by omega) (by omega)
      have i1 := fresh (tk.targetOffs.size + j + tk.targets.skip) (by omega) (by omega)
      rw [e]
      exact ⟨i0.1, i0.2.1, i0.2.2, i1.1, i1.2.1, i1.2.2, P.buf⟩
    have tr : TrapOf E (stubZero tk) st.vm.pc.toUInt32 n .divByZeroOrOverflow ∧
        TrapOf E (divOverflowId tk (divAlu op)) st.vm.pc.toUInt32 n .divByZeroOrOverflow := by
      rw [hn]
      cases h <;> rename_i sg q _ _ <;> exact traps_of_div (by cases sg <;> cases q <;> rfl) hE
    rcases div_emitX64Op a env.code.base (sys := sys) h hcu hpc hcold hopv (fun src he => srcOk_of hM (hs src he)) hrel hw wf
      ext S hat with h | h | h
    · exact .inl (done (.of_slotStep h) fun st' t e => ⟨⟨HL, HostLayout.Wider.refl HL, memInv_quiet e.quiet hM⟩, fun i => xmmLo_of_vec e.quiet.vec i, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2⟩)
    · exact .inr (halt_of_trap hM tr.1 hn30 (by decide) h hpc ⟨rfl, rfl, rfl⟩)
    · exact .inr (halt_of_trap hM tr.2 hn30 (by decide) h hpc ⟨rfl, rfl, rfl⟩)
  | load w d src off hs =>
    have tr : TrapOf E (tk.targetOffs.size + tk.targets.skip).toUInt32 st.vm.pc.toUInt32 (restCu paid cuB)
        .accessViolation := ⟨⟨tk, b⟩, w.bytes.toUInt8, faultKindLoadAv, rfl, by
          refine TasksLe.trans ?_ hE; exact .of_eq rfl rfl rfl rfl⟩
    have h1 : slotIds (.ldx w d.val.toUInt8 src off) = 1 := rfl
    have i0 := fresh (tk.targetOffs.size + tk.targets.skip) (by omega) (by omega)
    have T : Targets env cb offs tid tk.targets.translateLoad (tk.targetOffs.size + tk.targets.skip).toUInt32 :=
      ⟨P.loadId.1, P.loadId.2.1, i0.1, i0.2.1, P.len, P.size, P.loadId.2.2, i0.2.2⟩
    rw [emitX64Op_ldx] at ext ⊢
    rcases sim_ldx (H := H) (g := g) (w0 := w0) (w1 := w1) hopv hs hcu hpc hcold hM hrel hw wf ext T hat P.loads with h | h
    · refine .inl (done h fun st' t e => ?_)
      obtain ⟨⟨e1, e2, e3⟩, e4⟩ := e
      have h5 : t.cpu.gpr.get rdx = ms.1.cpu.gpr.get rdx := e2 _ ((by decide : ∀ d : Fin 10, rdx ∉ [rax, rcx, hostReg d]) d)
      exact ⟨e1, e3, fun _ => h5, (fun h => nomatch h), fun _ h => by rw [h5, h, e3 5], fun h _ => e4 h⟩
    · exact .inr (halt_of_mem (hn ▸ tr) hn30 h hpc ⟨rfl, rfl, rfl⟩)

/-- `trap_host` for a slot of an emission: `cu` units of the block debit are used in front of it. -/
theorem trap_step {T : FixedTargets} {S0 S1 s : EmitState} {cu : Nat} (X : BlockCtx ver ir L T paid)
    (I : ImageOk a H ir.cfg cb offs tid T B N) (P : Placed cb offs tid T B N S0 S1) (h0 : Walk B S0 s)
    (h1 : Walk B (slotOut ir plan paid w0 w1 st.vm.pc cu s) S1) (hop : TrapOp (ir.getSlot st.vm.pc)) (hlt : st.vm.pc < ir.numSlots)
    (hcost : paid.natAbs + cu + 1 < 2 ^ 30) (hcold : st.coldMidBlock = false) (hfund : 1 ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st (paid - cu + β)) (hM : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs s.cb.bytes.size) ms.1) :
    (∃ (st' : PackedIrState) (mt : X64Arch.MachineState) (k : Nat), Took ir sys 1 st st' ∧ StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
      st'.vm.pc = st.vm.pc + 1 ∧ st'.coldMidBlock = false ∧ st'.vm.cu.toInt = st.vm.cu.toInt - 1 ∧ X64Boundary mt.1 st' (paid - (cu + 1) + β) ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs
        (slotOut ir plan paid w0 w1 st.vm.pc cu s).cb.bytes.size) mt.1 ∧
      (∃ HL', HL.Wider HL' ∧ MemInv ver ir.cfg a.profile.feat env HL' L top st' mt.1) ∧ WinRegs (ir.getSlot st.vm.pc) w0 w1 ms.1 mt.1) ∨
    RunHalt a H ir.cfg L top S1 cb offs tid ir β st ms g := by
  have hws : Walk B s (slotOut ir plan paid w0 w1 st.vm.pc cu s) := inferInstance
  have G := P.good_at h0 (hws.trans h1)
  have hT : s.targets = T := h0.targets.trans P.targets
  have ext := P.ext_at (h0.trans hws) h1
  have hsk : s.targets.skip = 0 := G.skip
  have hBs := G.base
  have hsz : (slotOut ir plan paid w0 w1 st.vm.pc cu s).targetOffs.size ≤ N := Nat.le_trans h1.size P.ids
  have hids := slotIds_le (ir := ir) (plan := plan) (paid := paid) (w0 := w0) (w1 := w1) (hop.run (fast := false) (F := 0)) s st.vm.pc cu
  subst hT
  rcases s with ⟨tk, b⟩
  have hsk' : tk.targets.skip = 0 := hsk
  rw [show paid - (cu : Int) + β = (paid - ((cu : Int) + 1)) + 1 + β by omega] at hrel
  exact trap_host I hop X.ver hBs (by rw [hsk']; exact Nat.le_trans hids hsz) h1.tasks (by unfold X64OpSimRaw.restCu; omega) (by omega)
    (cu_pos_of_funded (m := 0) hfund) hlt hcold hM hrel G.wf ext hat

end Step

#trjitt_verify_axioms trap_spares
#trjitt_verify_axioms trap_next
#trjitt_verify_axioms behind_spares
#trjitt_verify_axioms sliceOp_trap
#trjitt_verify_axioms trap_host
#trjitt_verify_axioms trap_step

end Trjitt.Backend.X64BlockRun
