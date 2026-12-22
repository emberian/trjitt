import Trjitt.Backend.Arm64ColdTextStep
import Trjitt.Backend.Arm64CoverCheck
import Trjitt.Backend.Arm64SliceHead

/-!
# What the cold stepper serves

`coldB` decides, by a computation on the program and its plan, that the shared stepper serves an underfunded entry into a block.
`failed_all` discharges `Broke` for every block that it or the earlier check `brokeB` accepts. `middleB` decides what indirect calls ask of the
program's text. `stepperB` is both for a whole program, and `cold_of_check` is what it buys.
-/

namespace Trjitt.Backend.Arm64Cold

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend.ColdOp Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64CoverCheck
open Trjitt.Backend.X64ColdBroke (coldTakes)

open Trjitt.Backend.X64CoverCheck (coldAll coldAll_sound)

set_option autoImplicit false

/-- The block costs more than one unit, is not one of the pure blocks, holds slots the cold path goes over, and the pool takes it. -/
def coldB (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Bool :=
  let s := plan.blocks[i]!.startPc.toNat
  let e := plan.blocks[i]!.endPc.toNat
  let c := plan.blocks[i]!.blockMaxCu.toNat
  decide (1 < c) && !isPureSingleSlotBlock ir s e && coldAll ir (e - s) s && coldTakes ir s e c

/-- An underfunded entry into the block is served, by a stub or by the shared stepper. -/
def servedB (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Bool := brokeB ir plan i || coldB ir plan i

variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}
  {O : ExitCode → VmState → ArmState → Prop}

/-- **Every underfunded block that the check accepts.** -/
theorem failed_all (X : Setting ir plan H base fb) {i : Nat} (hi : i < plan.blocks.size) (h : servedB ir plan i = true) : BrokeTo (Failed env sp ra) ir plan H base sp ra fb i := by
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact failed_of_check X hi h
  · simp only [coldB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine cold_block_ooc X hi h1 h2 (fun pc a b => ?_) h4
    exact coldAll_sound X.cov.wf.toPackedIrWf X.cov.wf.operands (X.cov.bounds hi).2 _ _ h3 pc a ⟨by omega, b⟩

theorem broke_all (X : Setting ir plan H base fb) {i : Nat} (hi : i < plan.blocks.size) (h : servedB ir plan i = true) : Broke ir plan H base sp ra fb i :=
  (failed_all X hi h).mono fun h => h.2

/-! ## Indirect calls -/

/-- What the slot behind slot `pc` is, the planner's entry for `pc`, and the instruction there. -/
def midSlotB (ir : PackedIrProg) (plan : MachPlan) (pc : Nat) : Bool :=
  (match ir.getSlot pc with
    | .callImm _ | .callReg _ => afterB ir (pc + 1)
    | _ => true) &&
  (ir.isLeader pc || if ir.getSlot pc == .empty then (match plan.callxTable[pc]! with | .invalidTarget => true | _ => false) else
    (match plan.callxTable[pc]! with | .coldMidBlock q _ => q.toNat == pc | _ => false) &&
    match decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls with
    | .ok i => textB ir plan pc i
    | .error _ => true)

/-- `TextOk`, for a program with indirect calls. -/
def middleB (ir : PackedIrProg) (plan : MachPlan) : Bool :=
  !decide (CallxLive ir plan) || (decide (plan.callxTable.size = ir.numSlots) && (decide (ir.numSlots < 2 ^ 30) && (List.range ir.numSlots).all (midSlotB ir plan)))

theorem middleB_sound (h : middleB ir plan = true) (hcr : CallxLive ir plan) : TextOk ir plan := by
  unfold middleB at h
  rw [decide_eq_true hcr] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h3 := fun pc hpc => Bool.and_eq_true_iff.mp (h3 pc hpc)
  refine ⟨⟨h1, h2, fun pc hpc hl he => ?_, fun pc hpc hl he => ?_⟩, fun pc hpc hc => ?_, fun pc hpc hl he i hi => ?_⟩
  · have k := (h3 pc hpc).2
    simp only [hl, he, Bool.false_or, ↓reduceIte] at k
    split at k
    · assumption
    · cases k
  · have k := (h3 pc hpc).2
    simp only [hl, he, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at k
    have k := k.1
    split at k
    · exact ⟨_, _, by assumption, beq_iff_eq.mp k⟩
    · cases k
  · have k := (h3 pc hpc).1
    rcases hc with ⟨t, hc⟩ | ⟨r, hc⟩ <;> (rw [hc] at k; exact k)
  · have k := (h3 pc hpc).2
    simp only [hl, he, hi, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at k
    exact k.2

/-- **The check of the cold stepper**: every underfunded block is served, and so is the text behind an indirect call. -/
def stepperB (ir : PackedIrProg) (plan : MachPlan) : Bool := (List.range plan.blocks.size).all (servedB ir plan) && middleB ir plan

theorem _root_.Trjitt.Backend.Arm64ProgramSim.Headed.mono {O' : ExitCode → VmState → ArmState → Prop} {isl : Arm64Island} {i : Nat} {t : Arm64Driver.HotSt} {k : Nat} {st : PackedIrState} {m : ArmState × X64HostOracle.HostSide}
    (h : Headed O' ir plan H base sp ra fb isl i t k st m) (hO : ∀ {code vm t}, O' code vm t → O code vm t) : Headed O ir plan H base sp ra fb isl i t k st m := by
  obtain ⟨n, u, run, h | h | ⟨code, vm, hd, n', v, h1, h2, h3⟩⟩ := h
  · exact ⟨n, u, run, .inl h⟩
  · exact ⟨n, u, run, .inr (.inl h)⟩
  · exact ⟨n, u, run, .inr (.inr ⟨code, vm, hd, n', v, h1, h2, hO h3⟩)⟩

/-- **A program that passes gets all it asks of the stepper.** -/
theorem cold_of_check (X : Setting ir plan H base fb) (hO : Ends O ir plan env sys base sp ra fb) (h : stepperB ir plan = true) : ColdTo O ir plan H base sp ra fb (InText ir plan env base sp ra fb) := by
  simp only [stepperB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact cold_of X hO (fun i hi => (failed_all X hi (h.1 i hi)).mono fun h => hO.failed h.1 h.2)
    (fun G A hc => (headed X G A hc).mono fun h => hO.failed h.1 h.2) (middleB_sound h.2)

#trjitt_verify_axioms failed_all
#trjitt_verify_axioms middleB_sound
#trjitt_verify_axioms cold_of_check

end Trjitt.Backend.Arm64Cold
