import Trjitt.Backend.Arm64Cover
import Trjitt.Backend.Arm64PureOoc
import Trjitt.Backend.X64CoverCheck
import Trjitt.Backend.X64ColdSliceGuest

/-!
# Slots of the ARM64 simulation, as a computation

`slotB` decides which slots the simulation runs (`slotB_sound`), and `outputOk` what `Covered` asks of the image: its size, and that every branch reaches its target.
-/

namespace Trjitt.Backend.Arm64CoverCheck
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.PlanFlow Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64ProgramSim
open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSimBranch Trjitt.Backend.Arm64OpSimDiv
open Trjitt.Backend.X64CoverCheck (rangeAll rangeAll_sound)
open Trjitt.Backend.Reach (Strides)
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.X64ColdOoc
open Trjitt.Backend.Arm64OpSimFrame (frameSlot bumpOf)
open Trjitt.Backend.Arm64OpSimMacro (macroSlot condSlot wideSlot)

/-! ## Slots -/

theorem slotB_sound {F : Nat} {op : IrOpView} (h : slotB F op = true) : SlotOk F op := by
  simp only [slotB, Bool.or_eq_true] at h
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (Option.isSome_iff_exists.mp h)))))))))))))
  · cases op <;> simp only [Bool.false_eq_true] at h
    · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))))))))
    · exact .inr (.inr (.inr (.inr (.inl rfl))))

/-- What the production driver writes is what the phases write. -/
theorem output_eq (ir : PackedIrProg) (plan : MachPlan) : outputB ir plan = outputOk ir plan (fin ir plan) := by
  unfold outputB
  rw [body_phases]

/-- No slot is an unchecked frame access. -/
def framelessB (ir : PackedIrProg) : Bool := rangeAll ir (fun op => !frameSlot ir.cfg.stackFrameSize op) ir.numSlots 0

theorem framelessB_sound {ir : PackedIrProg} (h : framelessB ir = true) : ¬ HasFrames ir := fun ⟨pc, hpc, hf⟩ => by
  have := rangeAll_sound _ _ h pc (Nat.zero_le _) (by omega)
  rw [hf] at this
  cases this

#trjitt_verify_axioms slotB_sound

end Trjitt.Backend.Arm64CoverCheck
