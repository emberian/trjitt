import Trjitt.Backend.X64PlainCover
import Trjitt.VerifierPasses

/-!
# Verified programs are plain

Every slot of a lifted verified program holds the instruction its text decodes to, or is the second one of an `lddw` (`lifted_plain`).
-/

namespace Trjitt.Backend.X64PlannerCover

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64ReturnSites

section
variable {ver : Version} {text : ByteArray} {entry : Nat} {cfg : AgaveConfig} {prog : VerifiedProgram}

/-- **A verified program is plain.** -/
theorem lifted_plain (h : verifyProgramWithConfig ver text entry cfg = .ok prog) : Plain (liftVerifiedProgramWithRaw prog text) := by
  obtain ⟨-, hn, hdec, -⟩ := verifyProgramWithConfig_passes h
  refine ⟨fun pc hpc => ?_, fun pc hpc hs => lift_walk hn hdec hpc hs⟩
  rw [liftVerifiedProgramWithRaw_getSlot prog text pc hpc]
  cases prog.insns[pc]! with
  | none => exact .inl rfl
  | some i => exact .inr ⟨i, rfl⟩

end

#trjitt_verify_axioms lifted_plain

end Trjitt.Backend.X64PlannerCover
