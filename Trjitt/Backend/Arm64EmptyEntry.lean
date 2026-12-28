import Trjitt.Backend.Arm64ProgramSim

/-!
# ARM64 programs entered at an empty slot

The verifier accepts an entry in the second slot of an `lddw`. Such a program halts in its first step, out of compute or with an invalid
call target. Its image goes from the prologue straight to the stop entry (`emitStopEntry`), which reports that halt, and enters no block. So
nothing about the blocks matters: `emptySim` is the simulation for every program of this kind.
-/

namespace Trjitt.Backend.Arm64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Call Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64FaultPath
open Trjitt.Backend.Arm64Driver
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)

variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

/-- The first step of a program entered at an empty slot. -/
theorem empty_step (he : (ir.getSlot ir.entryPc == .empty) = true) (wf : TargetIrWf ir) {vm : VmState} (S : EntryState ir vm) :
    stepPackedIr ir sys { vm := vm } = if vm.cu ≤ 0 then .halt .outOfCompute vm else
      .halt .invalidCallTarget { vm with cu := vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN } := by
  have hop : ir.getSlot vm.pc = .empty := by
    rw [S.pc]
    revert he
    cases ir.getSlot ir.entryPc <;> first | exact fun _ => rfl | exact fun h => nomatch h
  split
  · rename_i h; exact stepPackedIr_cu_le_zero ir sys _ h
  · rename_i h
    have hlt := wf.toPackedIrWf.entryLt
    unfold stepPackedIr
    rw [ite_eq_right h, ite_eq_right (show ¬ vm.pc ≥ ir.numSlots by rw [S.pc]; omega)]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hop]
    rfl

/-- **The C call of such an image comes back with the guest's halt.** -/
theorem empty_run (F : Fits ir plan) (R : relocOk (fin ir plan).1 (fin ir plan).2 = true) (wf : TargetIrWf ir) (planWf : MachPlanWf ir plan)
    (he : (ir.getSlot ir.entryPc == .empty) = true) {vm : VmState} (S : EntryState ir vm) {m : ArmState × HostSide} (hsp : r (.GPR 31#5) m.1 = sp)
    (hat : AtWord base (image ir plan) 0 m.1) (C : AbiCall ir.version env fb ra vm m.1) :
    ∃ code vm', stepPackedIr ir sys { vm := vm } = .halt code vm' ∧ ∃ k t, 1 ≤ k ∧ StepN (oracleMachine H) k m (t, m.2) ∧ Observed env.ctx sp ra code vm' t ∧ code ≠ .ok := by
  obtain ⟨w, z, ext⟩ := F.prologue
  rw [planWf.version_eq, planWf.cfg_eq] at ext
  obtain ⟨k, t, L, run, rel, ha, I, C'⟩ := prologue_entry_linked (i := 0) R (stk ir plan base fun _ => false) plan.hasInternalCalls wf.noGaps C S.frames w z ext hat
  rw [hsp] at C'
  obtain ⟨b, wE, zE, xE⟩ := F.epilogue.2.2.word F
  have ha : AtWord base (image ir plan) (fidWord ir plan 6) t := by
    have e : entryTgt ir plan = fid plan 6 := by unfold entryTgt; exact ite_eq_left he
    rw [e] at ha; exact ha
  obtain ⟨k', u, run', hh⟩ := stop_at F R ⟨wE, zE, xE⟩ (vm := vm) (by rw [ite_eq_left he]; exact S.pc) rel ha (I.inv.ctx.1.trans I.site.ctx) I.inv.fp C'
  have hk : r (.GPR 31#5) u = sp → 1 ≤ k' := fun hu => by
    cases run' with
    | succ _ _ => omega
    | zero =>
      -- in front of the epilogue the image's frame is still on the stack
      have h1 := I.stackRoom.2
      have h2 := I.site.top
      have h3 := I.site.wf.stack_canon
      unfold Trjitt.Emit.MemAndCallSim.HostSpan.canonicalLa48 Trjitt.Emit.MemAndCallSim.la48UserLimit at h3
      have h4 : (fb + 192#64).toNat = fb.toNat + 192 := add_toNat (i := 192) (by omega)
      rw [hu, ← C'.top, h4] at h1
      omega
  have go := (stepN_oracle H m.2 run).trans (stepN_oracle H m.2 run')
  rw [empty_step he wf S]
  by_cases hle : vm.cu ≤ 0
  · rw [ite_eq_left hle] at hh ⊢
    exact ⟨_, _, rfl, _, u, Nat.le_trans (hk hh.2.2.1) (Nat.le_add_left _ _), go, .of_haltRel hh, by decide⟩
  · rw [ite_eq_right hle, ite_eq_left he] at hh
    rw [ite_eq_right hle]
    exact ⟨_, _, rfl, _, u, Nat.le_trans (hk hh.2.2.1) (Nat.le_add_left _ _), go, .of_haltRel hh, by decide⟩

/-- **The simulation of a program entered at an empty slot**, from the C call to the return. -/
def emptySim (F : Fits ir plan) (R : relocOk (fin ir plan).1 (fin ir plan).2 = true) (wf : TargetIrWf ir) (planWf : MachPlanWf ir plan)
    (he : (ir.getSlot ir.entryPc == .empty) = true) : PackedSegmentSimSpec (oracleMachine H) packedSemantics ir sys :=
  let entered := fun (st : PackedIrState) (m : ArmState × HostSide) => ∃ vm, st = { vm := vm } ∧ EntryState ir vm ∧ r (.GPR 31#5) m.1 = sp ∧ AtWord base (image ir plan) 0 m.1 ∧
    AbiCall ir.version env fb ra vm m.1
  have halts : ∀ {st m}, entered st m → ∃ code vm', stepPackedIr ir sys st = .halt code vm' ∧ ∃ k t, 1 ≤ k ∧ StepN (oracleMachine H) k m (t, m.2) ∧ Observed env.ctx sp ra code vm' t ∧ code ≠ .ok :=
    fun ⟨_, e, S, h1, h2, h3⟩ => e ▸ empty_run F R wf planWf he S h1 h2 h3
  { endsUnit := fun _ => true
    entryRel := entered
    haltRel := fun code vm m => Observed env.ctx sp ra code vm m.1 ∧ code ≠ .ok
    step_valid := fun hv => stepPackedIr_preserves_valid ir sys hv
    unit_cont := fun st0 m st st' h _ hp _ hs => by
      have hs : stepPackedIr ir sys st0 = .cont st' := path_refl hp ▸ hs
      obtain ⟨_, _, hh, -⟩ := halts h
      rw [hs] at hh; cases hh
    unit_span := fun st0 m st st' d short h _ hp hs => by
      have hs : stepPackedIr ir sys st0 = .contSpan d st' short := path_refl hp ▸ hs
      obtain ⟨_, _, hh, -⟩ := halts h
      rw [hs] at hh; cases hh
    unit_halt := fun st0 m st code vm' h _ hp hs => by
      have hs : stepPackedIr ir sys st0 = .halt code vm' := path_refl hp ▸ hs
      obtain ⟨_, _, hh, k, t, hk, run, ho⟩ := halts h
      rw [hs] at hh; cases hh
      exact ⟨k, (t, m.2), hk, run, ho⟩
    unit_haltSpan := fun st0 m st d code vm' short h _ hp hs => by
      have hs : stepPackedIr ir sys st0 = .haltSpan d code vm' short := path_refl hp ▸ hs
      obtain ⟨_, _, hh, -⟩ := halts h
      rw [hs] at hh; cases hh }

#trjitt_verify_axioms empty_run
#trjitt_verify_axioms emptySim

end Trjitt.Backend.Arm64ProgramSim
