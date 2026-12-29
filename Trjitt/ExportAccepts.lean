-- SPDX-License-Identifier: Apache-2.0
import Trjitt.ElfExportsProved
import Trjitt.Backend.X64FrontImage

/-!
# When the C exports answer with an image

`ExportsProved` and `ElfExportsProved` say what a status of 0 means. This module is about the other direction: when the status is 0.

`config_answers`, `registries_answers` and `elf_answers` are equivalences. An export returns status 0 exactly for a known version, a text that verifies, and an image that
`rejectImage` lets through. No other refusal is behind the verifier: not in the pipelines, not in the planner, not in the emitters. What the last condition asks is
`fits_x64` and `fits_arm64`: on x86-64 that three times the image is under 2 GiB, on ARM64 that every branch reaches its target, which every image under 1 MiB does
(`fits_arm64_of_small`).
-/

set_option autoImplicit false

namespace Trjitt.ExportAccepts

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.CAbiExports Trjitt.ExportsProved Trjitt.ElfReloc
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64CoverCheck Trjitt.Backend.X64DriverTotal

/-! ## The exports -/

section Exports
variable {workers : UInt32} {o : OptPreset} {code : ByteArray} {startPc : UInt64} {sbpfVer arch : UInt32} {textVaddr : UInt64}
  {maxCallDepth stackFrameSize : UInt32} {gaps : UInt8} {syscallKeys funcKeysAndPcs order : ByteArray}

/-- The image of a verified text under pipeline `o`, for the layout hint `order`. -/
abbrev imageOfText (arch : UInt32) (o : OptPreset) (order : ByteArray) (prog : VerifiedProgram) (text : ByteArray) : ByteArray :=
  (compileFor arch (orderOf order) (o.pass.run (liftVerifiedProgramWithRaw prog text)) (planFor (o.pass.run (liftVerifiedProgramWithRaw prog text)))).code

/-- What the export with an explicit configuration answers for a text that verifies. -/
theorem config_verified {ver : Version} {prog : VerifiedProgram} (hv : Version.ofFlags sbpfVer = some ver)
    (hp : verifyProgramWithConfig ver code startPc.toNat (mkAgaveConfig textVaddr maxCallDepth stackFrameSize gaps) = .ok prog) :
    compileCodeWithConfigCAbiPresetWorkers workers o code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize gaps order =
      if rejectImage arch (imageOfText arch o order prog code) then ((-7 : Int64).toUInt64, ByteArray.empty) else (0, imageOfText arch o order prog code) := by
  unfold compileCodeWithConfigCAbiPresetWorkers
  simp only [hv, verifyAndCompilePackedWithWorkers, imageFor_eq]
  rw [imageOf_of_verified hp]

/-- **Status 0, exactly.** -/
theorem config_answers :
    (compileCodeWithConfigCAbiPresetWorkers workers o code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize gaps order).1 = 0 ↔
      ∃ ver prog, Version.ofFlags sbpfVer = some ver ∧
        verifyProgramWithConfig ver code startPc.toNat (mkAgaveConfig textVaddr maxCallDepth stackFrameSize gaps) = .ok prog ∧
        rejectImage arch (imageOfText arch o order prog code) = false := by
  constructor
  · intro h
    obtain ⟨ver, prog, hv, hp, -⟩ := compileCodeWithConfigCAbiPresetWorkers_image h
    rw [config_verified hv hp] at h
    refine ⟨ver, prog, hv, hp, Bool.eq_false_iff.mpr fun hr => ?_⟩
    rw [ite_eq_left hr] at h
    exact absurd (show (-7 : Int64).toUInt64 = 0 from h) (by decide)
  · rintro ⟨ver, prog, hv, hp, hr⟩
    rw [config_verified hv hp, hr]
    rfl

/-- The same for the export that resolves the calls of a legacy text first. `trjitt_host_compile_with_registries` calls it. -/
theorem registries_answers :
    (compileCodeWithRegistriesCAbiPresetWorkers workers o code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize gaps syscallKeys funcKeysAndPcs order).1 = 0 ↔
      ∃ ver prog, Version.ofFlags sbpfVer = some ver ∧
        verifyProgramWithConfig ver (LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code) startPc.toNat
          (mkAgaveConfig textVaddr maxCallDepth stackFrameSize gaps) = .ok prog ∧
        rejectImage arch (imageOfText arch o order prog (LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code)) = false := by
  rw [compileCodeWithRegistriesCAbiPresetWorkers_def]
  cases hv : Version.ofFlags sbpfVer with
  | none => exact ⟨fun h => absurd (show (-2 : Int64).toUInt64 = 0 from h) (by decide), fun ⟨_, _, h, _⟩ => nomatch h⟩
  | some ver =>
    dsimp only
    rw [config_answers, hv]
    constructor <;> rintro ⟨v, prog, e, h⟩ <;> cases e <;> exact ⟨ver, prog, rfl, h⟩

/-- The same for a relocated ELF: it loads, its version is known, its text verifies (`ElfImage`), and the image is let through. -/
theorem elf_answers {elf : ByteArray} :
    (compileElfCAbiPresetWorkers workers o elf arch).1[0]! = 0 ↔ ∃ i : ElfImage elf arch, rejectImage arch (i.artifact o).code = false := by
  constructor
  · intro h
    obtain ⟨i, -, h⟩ := elf_export_tested h
    exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    rw [compileElfCAbiPresetWorkers_eq]
    generalize hr : compileElfCAbiPreset o elf arch = result
    conv at hr => lhs; whnf
    simp only [i.relocated, i.version, verifyAndCompilePackedFast_eq, verifyAndCompilePackedWithPreset_eq] at hr
    rw [imageOf_of_verified i.verified] at hr
    dsimp only at hr
    split at hr
    · rename_i hc
      exact absurd hc (Bool.eq_false_iff.mp h)
    · rw [← hr]
      rfl

end Exports

/-! ## The images -/

section Images
variable (T : Text) (o : OptPreset) (order : Array UInt32)

/-- **On x86-64 only the size counts.** -/
theorem fits_x64 : rejectImage 2 (compileFor 2 order (T.ir o) (planFor (T.ir o))).code = false ↔
    3 * (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size < 2 ^ 31 := by
  refine ⟨fun h => (rejectImage_false h).2 rfl, fun h => ?_⟩
  have pos : 0 < (compileFor 2 order (T.ir o) (planFor (T.ir o))).code.size := by
    have e : compileFor 2 order (T.ir o) (planFor (T.ir o)) = X64Emit.compileX64 (T.ir o) (X64PlannerCover.planIn order (T.ir o)) := X64Safe.compileIn_eq order _
    rw [e] at h ⊢
    have fits : DriverFits (T.ir o) (X64PlannerCover.planIn order (T.ir o)) :=
      .of_planned_code _ _ (T.wf o).toPackedIrWf (by have := (T.wf o).slots_lt; omega) h
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (compiled_translateLoad fits).inside
  simp only [rejectImage, ByteArray.isEmpty, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  exact ⟨by omega, .inr (by omega)⟩

/-- **On ARM64 only the branches count.** `outputB` is computed from the image: no recorded branch was truncated. -/
theorem fits_arm64 : rejectImage 1 (compileFor 1 order (T.ir o) (planFor (T.ir o))).code = false ↔
    outputB (T.ir o) (X64Safe.laid order (T.ir o) (planFor (T.ir o))) = true := by
  have e : compileFor 1 order (T.ir o) (planFor (T.ir o)) = Arm64TargetCompile.compileLaid (T.ir o) (X64Safe.laid order (T.ir o) (planFor (T.ir o))) := rfl
  have r : ∀ b : ByteArray, rejectImage 1 b = false ↔ b.size ≠ 0 := fun b => by simp [rejectImage, ByteArray.isEmpty]
  rw [r, e]
  refine ⟨Arm64TargetCompile.compiled_reach, fun h => ?_⟩
  rw [Arm64TargetCompile.compile_fast h, code_size]
  have L := Arm64Safe.laidIn order (T.wf o) (T.canon o)
  generalize X64Safe.laid order (T.ir o) (planFor (T.ir o)) = plan at h L ⊢
  obtain ⟨cfgS, -, hp⟩ := L.laid_eq
  have small : (fin (T.ir o) plan).1.bytes.size < 2 ^ 32 := by
    unfold outputB at h
    rw [body_phases] at h
    simp only [outputOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Nat.lt_trans h.1.1.1.1 (by decide)
  have F := fits_of_code (T.wf o) hp small
  have h1 := (cold_goes (T.ir o) plan (Nat.le_of_lt F.base)).keeps.buf.le
  have h2 := (finish_le (T.ir o) plan (cold (T.ir o) plan)).1
  have h3 : 0 < (start (T.ir o) plan).buf.bytes.size := by
    show 0 < (emitPrologueToBuf _ _ _ _ _).bytes.size
    unfold emitPrologueToBuf
    rw [emitBToTarget_size]
    omega
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h3 (Nat.le_trans h1 h2))

/-- An ARM64 image under 1 MiB is always let through. -/
theorem fits_arm64_of_small (h : (compileArm64 (T.ir o) (X64Safe.laid order (T.ir o) (planFor (T.ir o)))).code.size < 2 ^ 20) :
    rejectImage 1 (compileFor 1 order (T.ir o) (planFor (T.ir o))).code = false :=
  (fits_arm64 T o order).mpr (outputB_of_small (T.wf o) (Arm64Safe.laidIn order (T.wf o) (T.canon o)) h)

end Images

#trjitt_verify_axioms config_answers
#trjitt_verify_axioms registries_answers
#trjitt_verify_axioms elf_answers
#trjitt_verify_axioms fits_x64
#trjitt_verify_axioms fits_arm64
#trjitt_verify_axioms fits_arm64_of_small

end Trjitt.ExportAccepts
