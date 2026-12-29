-- SPDX-License-Identifier: Apache-2.0
import Trjitt.CAbiExports
import Trjitt.Ir.OptPresetProofs
import Trjitt.Backend.TargetBytesProofs

/-!
# Soundness & Equivalence Theorems for `Trjitt.CAbiExports`
-/

namespace Trjitt.CAbiExports

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend

theorem verifyErrorToCode_ne_zero (e : VerifyError) :
    (verifyErrorToCode e).toUInt64 ≠ 0 := by
  cases e <;> simp only [verifyErrorToCode] <;> decide

/-- Verify, run a pipeline, plan, and compile with the proved compiler of the host architecture (`compileFor`). -/
def verifyAndCompilePackedWithPreset (preset : OptPreset)
    (ver : Version) (cfg : AgaveConfig) (code : ByteArray)
    (entryPc : Nat) (arch : UInt32) : Except VerifyError ByteArray := do
  let ir0 ← FastFrontend.verifyAndLiftPacked ver cfg code entryPc
  let irOpt := preset.pass.run ir0
  return codeFor arch #[] irOpt (buildMachPlan irOpt (FastFrontend.buildBlockBoundsCfg irOpt))

def verifyAndCompilePacked := verifyAndCompilePackedWithPreset .full
def verifyAndCompilePackedQuick := verifyAndCompilePackedWithPreset .quick

theorem verifyAndCompilePackedFast_eq : @verifyAndCompilePackedFast = @verifyAndCompilePackedWithPreset := by
  funext preset ver cfg code entryPc arch
  exact imageFor_eq 1 arch #[] preset ver cfg code entryPc

theorem verifyAndCompilePackedWithPreset_eq_fast : @verifyAndCompilePackedWithPreset = @verifyAndCompilePackedFast :=
  verifyAndCompilePackedFast_eq.symm

theorem rejectImage_false {arch : UInt32} {b : ByteArray} (h : rejectImage arch b = false) :
    b.size ≠ 0 ∧ (arch = 2 → 3 * b.size < 2 ^ 31) := by
  refine ⟨fun hz => ?_, fun ha => ?_⟩
  · have he : b.isEmpty = true := by simp [ByteArray.isEmpty, hz]
    simp [rejectImage, he] at h
  · subst ha
    have key : rejectImage 2 b = false ↔ b.size ≠ 0 ∧ 3 * b.size < 2 ^ 31 := by
      simp [rejectImage, ByteArray.isEmpty, Nat.not_le]
    exact (key.mp h).2

theorem orderOf_empty : orderOf ByteArray.empty = #[] := rfl

theorem verifyAndCompileCalls_eq (workers : Nat) (order : Array UInt32) (preset : OptPreset) (ver : Version) (cfg : AgaveConfig) (syscallKeys funcKeysAndPcs code : ByteArray)
    (entryPc : Nat) (arch : UInt32) :
    verifyAndCompileCalls workers order preset ver cfg syscallKeys funcKeysAndPcs code entryPc arch =
      verifyAndCompilePackedWithWorkers workers order preset ver cfg (Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code) entryPc arch := by
  unfold verifyAndCompileCalls verifyAndCompilePackedWithWorkers
  rw [imageForCalls_eq, imageFor_eq]; rfl

theorem verifyAndCompilePackedWithPreset_eq (preset : OptPreset) (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) (arch : UInt32) :
    verifyAndCompilePackedWithPreset preset ver cfg code entryPc arch = imageOf (compileFor arch #[]) preset ver cfg code entryPc := rfl

theorem verifyAndCompilePackedWithWorkers_eq (workers : Nat) : verifyAndCompilePackedWithWorkers workers #[] = verifyAndCompilePackedWithPreset := by
  funext preset ver cfg code entryPc arch
  exact imageFor_eq _ _ _ _ _ _ _ _

/-- The export resolves the calls and compiles as the export for a resolved text does. -/
theorem compileCodeWithRegistriesCAbiPresetWorkers_def (workers : UInt32) (preset : OptPreset) (code : ByteArray) (startPc : UInt64) (sbpfVer arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8) (syscallKeys funcKeysAndPcs order : ByteArray) :
    compileCodeWithRegistriesCAbiPresetWorkers workers preset code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize enableStackFrameGaps syscallKeys funcKeysAndPcs order =
      match Version.ofFlags sbpfVer with
      | none => (((-2 : Int64)).toUInt64, ByteArray.empty)
      | some ver =>
        let resolved := Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code
        compileCodeWithConfigCAbiPresetWorkers workers preset resolved startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize enableStackFrameGaps order := by
  unfold compileCodeWithRegistriesCAbiPresetWorkers compileCodeWithConfigCAbiPresetWorkers
  cases hv : Version.ofFlags sbpfVer with
  | none => rfl
  | some ver => dsimp only; rw [verifyAndCompileCalls_eq]

/-- **The exports the C interface calls are the ones the theorems below speak of**, for every number of threads. -/
theorem compileCodeCAbiPresetWorkers_eq (workers : UInt32) : compileCodeCAbiPresetWorkers workers = compileCodeCAbiPreset := by
  funext preset code startPc sbpfVer arch
  unfold compileCodeCAbiPresetWorkers compileCodeCAbiPreset
  rw [verifyAndCompilePackedWithWorkers_eq, ← verifyAndCompilePackedFast_eq]

theorem compileCodeWithConfigCAbiPresetWorkers_eq (workers : UInt32) (preset : OptPreset) (code : ByteArray) (startPc : UInt64) (sbpfVer arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (gaps : UInt8) :
    compileCodeWithConfigCAbiPresetWorkers workers preset code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize gaps ByteArray.empty =
      compileCodeWithConfigCAbiPreset preset code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize gaps := by
  unfold compileCodeWithConfigCAbiPresetWorkers compileCodeWithConfigCAbiPreset
  rw [orderOf_empty, verifyAndCompilePackedWithWorkers_eq, ← verifyAndCompilePackedFast_eq]

theorem compileCodeWithRegistriesCAbiPresetWorkers_eq (workers : UInt32) (preset : OptPreset) (code : ByteArray) (startPc : UInt64) (sbpfVer arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (gaps : UInt8) (syscallKeys funcKeysAndPcs : ByteArray) :
    compileCodeWithRegistriesCAbiPresetWorkers workers preset code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize gaps syscallKeys funcKeysAndPcs
        ByteArray.empty =
      compileCodeWithRegistriesCAbiPreset preset code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize gaps syscallKeys funcKeysAndPcs := by
  rw [compileCodeWithRegistriesCAbiPresetWorkers_def]
  unfold compileCodeWithRegistriesCAbiPreset
  cases Version.ofFlags sbpfVer with
  | none => rfl
  | some ver => exact compileCodeWithConfigCAbiPresetWorkers_eq _ _ _ _ _ _ _ _ _ _

/-- **What a status of 0 means, with any layout hint**: the text verifies, and the bytes are the image `compileFor` makes with that hint of the
    program a pipeline makes of it. -/
theorem compileCodeWithConfigCAbiPresetWorkers_image {workers : UInt32} {preset : OptPreset} {code : ByteArray} {startPc : UInt64} {sbpfVer arch : UInt32}
    {textVaddr : UInt64} {maxCallDepth stackFrameSize : UInt32} {gaps : UInt8} {order : ByteArray}
    (hOk : (compileCodeWithConfigCAbiPresetWorkers workers preset code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize gaps order).1 = 0) :
    ∃ ver prog, Version.ofFlags sbpfVer = some ver ∧
      verifyProgramWithConfig ver code startPc.toNat (mkAgaveConfig textVaddr maxCallDepth stackFrameSize gaps) = .ok prog ∧
      let ir := preset.pass.run (liftVerifiedProgramWithRaw prog code)
      (compileCodeWithConfigCAbiPresetWorkers workers preset code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize gaps order).2 =
        (compileFor arch (orderOf order) ir (buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir))).code ∧
      (compileFor arch (orderOf order) ir (buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir))).code.size ≠ 0 := by
  unfold compileCodeWithConfigCAbiPresetWorkers at hOk ⊢
  cases hv : Version.ofFlags sbpfVer with
  | none => simp [hv] at hOk; exact absurd hOk (by decide)
  | some ver =>
    simp only [hv, verifyAndCompilePackedWithWorkers, imageFor_eq] at hOk ⊢
    cases hp : verifyProgramWithConfig ver code startPc.toNat (mkAgaveConfig textVaddr maxCallDepth stackFrameSize gaps) with
    | error e =>
      simp only [imageOf, FastFrontend.verifyAndLiftPacked, hp, Functor.map, Except.map, bind, Except.bind] at hOk
      exact absurd hOk (verifyErrorToCode_ne_zero e)
    | ok prog =>
      rw [imageOf_of_verified hp] at hOk ⊢
      dsimp only at hOk ⊢
      refine ⟨ver, prog, rfl, hp, ?_⟩
      split
      · rename_i he; rw [ite_eq_left he] at hOk; exact absurd hOk (by decide)
      · rename_i he; exact ⟨rfl, fun h => he (by simp [rejectImage, ByteArray.isEmpty, h])⟩

#trjitt_verify_axioms rejectImage_false
#trjitt_verify_axioms compileCodeCAbiPresetWorkers_eq
#trjitt_verify_axioms compileCodeWithConfigCAbiPresetWorkers_eq
#trjitt_verify_axioms compileCodeWithRegistriesCAbiPresetWorkers_eq
#trjitt_verify_axioms compileCodeWithConfigCAbiPresetWorkers_image

theorem compileElfParallel_eq (workers : Nat) : compileElfParallel workers = compileElfCAbiPreset := by
  funext preset elf arch
  unfold compileElfParallel
  split
  · rfl
  · rw [verifyAndCompilePackedWithWorkers_eq, ← verifyAndCompilePackedFast_eq]; rfl

theorem compileBatch_eq (items : Array CompileItem) (arch : UInt32) (totalWorkers : Nat) :
    compileBatch items arch totalWorkers =
      items.map (fun (elf, preset) =>
        compileElfParallel (batchPerItemWorkers items.size totalWorkers) preset elf arch) := by
  unfold compileBatch
  by_cases hw : totalWorkers ≤ 1
  · simp only [hw, ↓reduceIte, batchPerItemWorkers, Bool.true_or]
    rfl
  · simp only [hw, ↓reduceIte]
    by_cases h1 : items.size = 1
    · simp only [h1, ↓reduceDIte]
      have hbp : batchPerItemWorkers 1 totalWorkers = totalWorkers := by
        unfold batchPerItemWorkers
        have hle : ¬ (totalWorkers ≤ 1) := hw
        simp only [hle, decide_false, Bool.false_or]
        have hb0 : (1 == 0) = false := rfl
        rw [hb0]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.div_one]
        omega
      rw [hbp]
      apply Array.ext
      · simp [h1]
      · intro i hi1 hi2
        have hi0 : i = 0 := by simp at hi1; omega
        subst hi0
        simp
    · simp only [h1, ↓reduceDIte, ParallelEmit.orderedMap_eq]
      rw [← Array.toList_map, Array.toArray_toList]

/-- A batch is the images one by one. -/
theorem compileBatch_ordered (items : Array CompileItem) (arch : UInt32) (totalWorkers : Nat) :
    compileBatch items arch totalWorkers = items.map (fun (elf, preset) => compileElfCAbiPreset preset elf arch) := by
  rw [compileBatch_eq]
  simp only [compileElfParallel_eq]

#trjitt_verify_axioms compileBatch_eq
#trjitt_verify_axioms compileBatch_ordered

/-! ## 4. Kernel-Verified C ABI Soundness & Contract Theorems -/

/-- The exported ABI version constant matches `include/lean_svm_jit.h` (`0x0001_0000_0000_000F`). -/
theorem abiVersion_exact (u : UInt32) :
    abiVersion u = 0x000100000000000F := rfl

/-- Every `VerifyError` maps to a negative `Int64` (`< 0`). -/
theorem verifyErrorToCode_lt_zero (e : VerifyError) :
    verifyErrorToCode e < 0 := by
  cases e <;> simp only [verifyErrorToCode] <;> decide

/-- `verifySbpfCAbi` returns `0` iff `sbpfVer` is a valid sBPF version (`0..3`) and
    `Trjitt.Sbpf.verifyProgram` accepts `code` at entry PC `0`. -/
theorem verifySbpfCAbi_zero_iff (code : ByteArray) (sbpfVer : UInt32) :
    verifySbpfCAbi code sbpfVer = 0 ↔
      ∃ ver prog, Version.ofFlags sbpfVer = some ver ∧ verifyProgram ver code 0 = .ok prog := by
  unfold verifySbpfCAbi
  cases hv : Version.ofFlags sbpfVer with
  | none =>
    simp only
    constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨_, _, h, _⟩; cases h
  | some ver =>
    simp only
    cases hp : verifyProgram ver code 0 with
    | error e =>
      simp only
      constructor
      · intro h; exact absurd h (verifyErrorToCode_ne_zero e)
      · rintro ⟨ver', prog, h1, h2⟩
        cases h1
        rw [hp] at h2
        cases h2
    | ok prog =>
      simp only
      constructor
      · intro _; exact ⟨ver, prog, rfl, hp⟩
      · intro _; trivial

/-- Successful compilation identifies the verified program, well-formed
    optimized IR and machine plan, and exact bytes for the chosen policy.
    The packed execution agrees with sBPF for every well-formed syscall
    handler. Host-machine simulation is treated separately in EndToEnd. -/
theorem verifyAndCompilePackedWithPreset_ok_preserves_sbpf (preset : OptPreset)
    (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) (arch : UInt32)
    (bytes : ByteArray)
    (hslots : code.size / 8 + 1 < 2 ^ 32)
    (hOk : verifyAndCompilePackedWithPreset preset ver cfg code entryPc arch = .ok bytes) :
    ∃ prog,
      verifyProgramWithConfig ver code entryPc cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog code
      let irOpt := preset.pass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      PackedIrWf irOpt ∧
      MachPlanWf irOpt plan ∧
      bytes = codeFor arch #[] irOpt plan ∧
      (∀ (sys : SyscallHandler), SyscallPcWf sys →
        ∀ (fuel : Nat) (st : VmState), EntryState ir0 st →
          OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel st)
            (Sbpf.runFuel prog sys fuel st)) := by
  unfold verifyAndCompilePackedWithPreset Trjitt.Ir.FastFrontend.verifyAndLiftPacked at hOk
  cases hp : verifyProgramWithConfig ver code entryPc cfg with
  | error e =>
    simp only [hp, Functor.map, Except.map, bind, Except.bind] at hOk
    cases hOk
  | ok prog =>
    simp only [hp, Functor.map, Except.map, bind, Except.bind, pure, Except.pure] at hOk
    injection hOk with hbytes
    let ir0 := liftVerifiedProgramWithRaw prog code
    let irOpt := preset.pass.run ir0
    have hwf0 : PackedIrWf ir0 := verifyProgramWithConfig_liftWithRaw_wf ver code entryPc cfg prog hp
    have hwfOpt : PackedIrWf irOpt := preset.pass.wf ir0 hwf0
    have hnumOpt : irOpt.numSlots < 2 ^ 32 := by
      change (preset.pass.run ir0).numSlots < 2 ^ 32
      rw [preset.numSlots_eq ir0]
      change prog.numSlots < 2 ^ 32
      rw [verifyProgramWithConfig_numSlots_eq ver code entryPc cfg prog hp]
      omega
    refine ⟨prog, rfl, hwfOpt,
      buildMachPlan_wf irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt) hwfOpt hnumOpt,
      hbytes.symm, ?_⟩
    intro sys hsys fuel st hentry
    have hopt := preset.pass.sound ir0 sys hsys fuel st hentry
    have hlift := verifyProgramWithConfig_liftWithRaw_eq_sbpf ver code entryPc cfg prog hp hslots sys fuel st
    rw [hlift] at hopt
    exact hopt

theorem verifyAndCompilePacked_ok_preserves_sbpf
    (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) (arch : UInt32)
    (bytes : ByteArray)
    (hslots : code.size / 8 + 1 < 2 ^ 32)
    (hOk : verifyAndCompilePacked ver cfg code entryPc arch = .ok bytes) :
    ∃ prog,
      verifyProgramWithConfig ver code entryPc cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog code
      let irOpt := cabiOptPass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      PackedIrWf irOpt ∧
      MachPlanWf irOpt plan ∧
      bytes = codeFor arch #[] irOpt plan ∧
      (∀ (sys : SyscallHandler), SyscallPcWf sys →
        ∀ (fuel : Nat) (st : VmState), EntryState ir0 st →
          OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel st)
            (Sbpf.runFuel prog sys fuel st)) :=
  verifyAndCompilePackedWithPreset_ok_preserves_sbpf .full ver cfg code entryPc arch bytes hslots hOk

theorem verifyAndCompilePackedQuick_ok_preserves_sbpf
    (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) (arch : UInt32)
    (bytes : ByteArray)
    (hslots : code.size / 8 + 1 < 2 ^ 32)
    (hOk : verifyAndCompilePackedQuick ver cfg code entryPc arch = .ok bytes) :
    ∃ prog,
      verifyProgramWithConfig ver code entryPc cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog code
      let irOpt := OptPreset.quick.pass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      PackedIrWf irOpt ∧
      MachPlanWf irOpt plan ∧
      bytes = codeFor arch #[] irOpt plan ∧
      (∀ (sys : SyscallHandler), SyscallPcWf sys →
        ∀ (fuel : Nat) (st : VmState), EntryState ir0 st →
          OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel st)
            (Sbpf.runFuel prog sys fuel st)) :=
  verifyAndCompilePackedWithPreset_ok_preserves_sbpf .quick ver cfg code entryPc arch bytes hslots hOk

/-- **C ABI Compilation & Consensus Semantics Bridge (`compileCodeCAbiPreset` → `Sbpf.runFuel`):** -/
theorem compileCodeCAbiPreset_ok_preserves_semantics (preset : OptPreset)
    (code : ByteArray) (startPc : UInt64) (sbpfVer arch : UInt32)
    (hslots : code.size / 8 + 1 < 2 ^ 32)
    (hOk : (compileCodeCAbiPreset preset code startPc sbpfVer arch).1 = 0) :
    ∃ ver prog,
      Version.ofFlags sbpfVer = some ver ∧
      verifyProgramWithConfig ver code startPc.toNat (AgaveConfig.forVersion ver) = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog code
      let irOpt := preset.pass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      PackedIrWf irOpt ∧
      MachPlanWf irOpt plan ∧
      (compileCodeCAbiPreset preset code startPc sbpfVer arch).2 =
        codeFor arch #[] irOpt plan ∧
      (∀ (sys : SyscallHandler), SyscallPcWf sys →
        ∀ (fuel : Nat) (st : VmState), EntryState ir0 st →
          OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel st)
            (Sbpf.runFuel prog sys fuel st)) := by
  unfold compileCodeCAbiPreset at hOk ⊢
  simp only [verifyAndCompilePackedFast_eq] at hOk ⊢
  cases hv : Version.ofFlags sbpfVer with
  | none =>
    simp [hv] at hOk
    exact absurd hOk (by decide)
  | some ver =>
    simp only [hv] at hOk ⊢
    cases hc : verifyAndCompilePackedWithPreset preset ver (AgaveConfig.forVersion ver) code startPc.toNat arch with
    | error e =>
      simp only [hc] at hOk
      exact absurd hOk (verifyErrorToCode_ne_zero e)
    | ok bytes =>
      simp only [hc] at hOk ⊢
      have hne : rejectImage arch bytes = false := by
        cases hem : rejectImage arch bytes with
        | false => rfl
        | true =>
          simp only [hem, ↓reduceIte] at hOk
          exact absurd hOk (by decide)
      obtain ⟨prog, hp, hwfOpt, hplanWf, hbytes, hsound⟩ :=
        verifyAndCompilePackedWithPreset_ok_preserves_sbpf preset ver (AgaveConfig.forVersion ver) code startPc.toNat
          arch bytes hslots hc
      refine ⟨ver, prog, rfl, hp, hwfOpt, hplanWf, ?_, hsound⟩
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hbytes

/-- **Host-Config C ABI Compilation & Consensus Semantics Bridge (`compileCodeWithConfigCAbi` → `Sbpf.runFuel`):** -/
theorem compileCodeWithConfigCAbiPreset_ok_preserves_semantics (preset : OptPreset)
    (code : ByteArray) (startPc : UInt64) (sbpfVer arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (hslots : code.size / 8 + 1 < 2 ^ 32)
    (hOk : (compileCodeWithConfigCAbiPreset preset code startPc sbpfVer arch
              textVaddr maxCallDepth stackFrameSize enableStackFrameGaps).1 = 0) :
    let cfg := mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
    ∃ ver prog,
      Version.ofFlags sbpfVer = some ver ∧
      verifyProgramWithConfig ver code startPc.toNat cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog code
      let irOpt := preset.pass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      PackedIrWf irOpt ∧
      MachPlanWf irOpt plan ∧
      (compileCodeWithConfigCAbiPreset preset code startPc sbpfVer arch
        textVaddr maxCallDepth stackFrameSize enableStackFrameGaps).2 =
        codeFor arch #[] irOpt plan ∧
      (∀ (sys : SyscallHandler), SyscallPcWf sys →
        ∀ (fuel : Nat) (st : VmState), EntryState ir0 st →
          OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel st)
            (Sbpf.runFuel prog sys fuel st)) := by
  intro cfg
  unfold compileCodeWithConfigCAbiPreset at hOk ⊢
  simp only [verifyAndCompilePackedFast_eq] at hOk ⊢
  cases hv : Version.ofFlags sbpfVer with
  | none =>
    simp [hv] at hOk
    exact absurd hOk (by decide)
  | some ver =>
    simp only [hv] at hOk ⊢
    cases hc : verifyAndCompilePackedWithPreset preset ver
        (mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps)
        code startPc.toNat arch with
    | error e =>
      simp only [hc] at hOk
      exact absurd hOk (verifyErrorToCode_ne_zero e)
    | ok bytes =>
      simp only [hc] at hOk ⊢
      have hne : rejectImage arch bytes = false := by
        cases hem : rejectImage arch bytes with
        | false => rfl
        | true =>
          simp only [hem, ↓reduceIte] at hOk
          exact absurd hOk (by decide)
      obtain ⟨prog, hp, hwfOpt, hplanWf, hbytes, hsound⟩ :=
        verifyAndCompilePackedWithPreset_ok_preserves_sbpf preset ver cfg code startPc.toNat arch bytes hslots hc
      refine ⟨ver, prog, rfl, hp, hwfOpt, hplanWf, ?_, hsound⟩
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hbytes

/-- **Dual-Registry C ABI Compilation & Consensus Semantics Bridge (`compileCodeWithRegistriesCAbiPreset` → `Sbpf.runFuel`):** -/
theorem compileCodeWithRegistriesCAbiPreset_ok_preserves_semantics (preset : OptPreset)
    (code : ByteArray) (startPc : UInt64) (sbpfVer arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (syscallKeys funcKeysAndPcs : ByteArray)
    (hslots : code.size / 8 + 1 < 2 ^ 32)
    (hOk : (compileCodeWithRegistriesCAbiPreset preset code startPc sbpfVer arch
              textVaddr maxCallDepth stackFrameSize enableStackFrameGaps syscallKeys funcKeysAndPcs).1 = 0) :
    let cfg := mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
    ∃ ver prog,
      Version.ofFlags sbpfVer = some ver ∧
      let resolved := Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code
      verifyProgramWithConfig ver resolved startPc.toNat cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog resolved
      let irOpt := preset.pass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      PackedIrWf irOpt ∧
      MachPlanWf irOpt plan ∧
      (compileCodeWithRegistriesCAbiPreset preset code startPc sbpfVer arch
        textVaddr maxCallDepth stackFrameSize enableStackFrameGaps syscallKeys funcKeysAndPcs).2 =
        codeFor arch #[] irOpt plan ∧
      (∀ (sys : SyscallHandler), SyscallPcWf sys →
        ∀ (fuel : Nat) (st : VmState), EntryState ir0 st →
          OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel st)
            (Sbpf.runFuel prog sys fuel st)) := by
  intro cfg
  unfold compileCodeWithRegistriesCAbiPreset at hOk ⊢
  cases hv : Version.ofFlags sbpfVer with
  | none =>
    simp [hv] at hOk
    exact absurd hOk (by decide)
  | some ver =>
    simp only [hv] at hOk ⊢
    have hsz : (Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code).size / 8 + 1 < 2 ^ 32 := by
      rw [Trjitt.LegacyRegistry.resolveLegacyCalls_size]
      exact hslots
    obtain ⟨ver', prog, hv', hp, hwfOpt, hplanWf, hbytes, hsound⟩ :=
      compileCodeWithConfigCAbiPreset_ok_preserves_semantics preset
        (Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code)
        startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize enableStackFrameGaps hsz hOk
    rw [hv] at hv'
    injection hv' with hveq
    subst hveq
    exact ⟨ver, prog, rfl, hp, hwfOpt, hplanWf, hbytes, hsound⟩

/-- **ELF64 `.so` C ABI Compilation & Consensus Semantics Bridge (`compileElfCAbi` → `Sbpf.runFuel`):** -/
theorem compileElfCAbiPreset_ok_preserves_semantics (preset : OptPreset)
    (elf : ByteArray) (arch : UInt32)
    (hslots : ∀ rel, Trjitt.ElfReloc.loadRelocatedElf elf = .ok rel → rel.text.size / 8 + 1 < 2 ^ 32)
    (hOk : (compileElfCAbiPreset preset elf arch).1[0]! = 0) :
    ∃ rel ver prog,
      Trjitt.ElfReloc.loadRelocatedElf elf = .ok rel ∧
      Version.ofFlags rel.eFlags = some ver ∧
      let cfg : AgaveConfig := { textVaddr := rel.textVaddr }
      verifyProgramWithConfig ver rel.text rel.entryPc cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog rel.text
      let irOpt := preset.pass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      PackedIrWf irOpt ∧
      MachPlanWf irOpt plan ∧
      (compileElfCAbiPreset preset elf arch).2.1 = codeFor arch #[] irOpt plan ∧
      (∀ (sys : SyscallHandler), SyscallPcWf sys →
        ∀ (fuel : Nat) (st : VmState), EntryState ir0 st →
          OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel st)
            (Sbpf.runFuel prog sys fuel st)) := by
  unfold compileElfCAbiPreset compileElfUsing at hOk ⊢
  simp only [verifyAndCompilePackedFast_eq] at hOk ⊢
  cases hrel : Trjitt.ElfReloc.loadRelocatedElf elf with
  | error msg =>
    simp only [hrel] at hOk
    have hne : (elfErrorMsgToCode msg).toUInt64 ≠ 0 := by
      unfold elfErrorMsgToCode
      split <;> first | decide | (split <;> first | decide | (split <;> decide))
    exact absurd hOk hne
  | ok rel =>
    simp only [hrel] at hOk ⊢
    cases hv : Version.ofFlags rel.eFlags with
    | none =>
      simp only [hv] at hOk
      exact absurd hOk (by decide)
    | some ver =>
      simp only [hv] at hOk ⊢
      cases hc : verifyAndCompilePackedWithPreset preset ver
          { textVaddr := rel.textVaddr }
          rel.text rel.entryPc arch with
      | error e =>
        simp only [hc] at hOk
        exact absurd hOk (verifyErrorToCode_ne_zero e)
      | ok bytes =>
        simp only [hc] at hOk ⊢
        have hne : rejectImage arch bytes = false := by
          cases hem : rejectImage arch bytes with
          | false => rfl
          | true =>
            simp only [hem, ↓reduceIte] at hOk
            exact absurd hOk (by decide)
        obtain ⟨prog, hp, hwfOpt, hplanWf, hbytes, hsound⟩ :=
          verifyAndCompilePackedWithPreset_ok_preserves_sbpf preset ver
            { textVaddr := rel.textVaddr }
            rel.text rel.entryPc arch bytes (hslots rel hrel) hc
        refine ⟨rel, ver, prog, rfl, hv, hp, hwfOpt, hplanWf, ?_, hsound⟩
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact hbytes

/-- An x86-64 image without room for every displacement is refused, whatever the ELF: status -7 and no bytes. -/
theorem compileElfCAbiPreset_x64_oversize {preset : OptPreset} {elf : ByteArray} {rel : Trjitt.ElfReloc.RelocatedElf}
    {ver : Version} {b : ByteArray} (hl : Trjitt.ElfReloc.loadRelocatedElf elf = .ok rel)
    (hv : Version.ofFlags rel.eFlags = some ver)
    (hb : verifyAndCompilePackedWithPreset preset ver { textVaddr := rel.textVaddr } rel.text rel.entryPc 2 = .ok b)
    (h : 2 ^ 31 ≤ 3 * b.size) :
    compileElfCAbiPreset preset elf 2 = (#[((-7 : Int64)).toUInt64, 0, 0, 0], (ByteArray.empty, ByteArray.empty)) := by
  simp [compileElfCAbiPreset, compileElfUsing, verifyAndCompilePackedFast_eq, hl, hv, hb, rejectImage, h]

theorem compileElfCAbi_ok_preserves_semantics
    (elf : ByteArray) (arch : UInt32)
    (hslots : ∀ rel, Trjitt.ElfReloc.loadRelocatedElf elf = .ok rel → rel.text.size / 8 + 1 < 2 ^ 32)
    (hOk : (compileElfCAbi elf arch).1[0]! = 0) :
    ∃ rel ver prog,
      Trjitt.ElfReloc.loadRelocatedElf elf = .ok rel ∧
      Version.ofFlags rel.eFlags = some ver ∧
      let cfg : AgaveConfig := { textVaddr := rel.textVaddr }
      verifyProgramWithConfig ver rel.text rel.entryPc cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog rel.text
      let irOpt := cabiOptPass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      PackedIrWf irOpt ∧
      MachPlanWf irOpt plan ∧
      (compileElfCAbi elf arch).2.1 = codeFor arch #[] irOpt plan ∧
      (∀ (sys : SyscallHandler), SyscallPcWf sys →
        ∀ (fuel : Nat) (st : VmState), EntryState ir0 st →
          OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel st)
            (Sbpf.runFuel prog sys fuel st)) :=
  compileElfCAbiPreset_ok_preserves_semantics .full elf arch hslots hOk



theorem resumeStream_eq (ir : PackedIrProg) (order : Array UInt32) : resumeStream ir (FastFrontend.buildCallFlagsCfg ir) order =
    (let inp := X64Stream.build ir { FastFrontend.buildBlockBoundsCfg ir with rpoOrder := order }; (inp, X64Emit.layoutWithMeter 1 ir inp)) := by
  unfold resumeStream
  rw [X64Laid.laid_eq, X64Stream.build_flags]

#trjitt_verify_axioms resumeStream_eq

/-- What it compiles is the verified text with its calls resolved, behind the passes of the preset. -/
theorem compileResumable_eq (workers : UInt32) (preset : OptPreset) (code : ByteArray) (startPc : UInt64) (sbpfVer arch : UInt32) (textVaddr : UInt64)
    (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8) (syscallKeys funcKeysAndPcs order : ByteArray) :
    compileResumable workers preset code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize enableStackFrameGaps syscallKeys funcKeysAndPcs order =
      match Version.ofFlags sbpfVer with
      | none => (((-2 : Int64)).toUInt64, .empty)
      | some ver =>
        match FastFrontend.verifyAndLiftPacked ver (mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps)
            (Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code) startPc.toNat with
        | .error e => ((verifyErrorToCode e).toUInt64, .empty)
        | .ok p =>
          let ir := preset.pass.run p
          let bytes := if arch == 2 then resumableX64 ir (resumeStream ir (FastFrontend.buildCallFlagsCfg ir) (orderOf order)) else .empty
          if bytes.isEmpty then (((-7 : Int64)).toUInt64, .empty) else (0, bytes) := by
  unfold compileResumable
  cases Version.ofFlags sbpfVer with
  | none => rfl
  | some ver =>
    dsimp only
    cases preset with
    | quick =>
      dsimp only
      rw [QuickFront.front_eq, show QuickFront.callsOf ver (some (syscallKeys, funcKeysAndPcs)) code = Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code from rfl]
      cases FastFrontend.verifyAndLiftPacked ver (mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps)
        (Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code) startPc.toNat <;> rfl
    | full =>
      refine (congrArg (fun r : Except VerifyError (PackedIrProg × CfgSummary) => match r with
        | .error e => ((verifyErrorToCode e).toUInt64, ByteArray.empty)
        | .ok (ir, flags) =>
          let bytes := if arch == 2 then resumableX64 ir (resumeStream ir flags (orderOf order)) else .empty
          if bytes.isEmpty then (((-7 : Int64)).toUInt64, .empty) else (0, bytes))
        (FlatOptimizer.bind_run (fun ir => (ir, FastFrontend.buildCallFlagsCfg ir)) ver _ _ _)).trans ?_
      cases FastFrontend.verifyAndLiftPacked ver (mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps)
        (Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code) startPc.toNat <;> rfl

#trjitt_verify_axioms compileResumable_eq

#trjitt_verify_axioms verifyAndCompilePackedWithPreset_eq
#trjitt_verify_axioms verifyAndCompilePackedWithWorkers_eq
#trjitt_verify_axioms verifyAndCompilePackedWithPreset_eq_fast
#trjitt_verify_axioms verifyAndCompilePackedWithPreset_ok_preserves_sbpf
#trjitt_verify_axioms verifyAndCompilePackedQuick_ok_preserves_sbpf
#trjitt_verify_axioms compileCodeCAbiPreset_ok_preserves_semantics
#trjitt_verify_axioms compileCodeWithConfigCAbiPreset_ok_preserves_semantics
#trjitt_verify_axioms compileCodeWithRegistriesCAbiPreset_ok_preserves_semantics
#trjitt_verify_axioms compileElfCAbiPreset_ok_preserves_semantics
#trjitt_verify_axioms compileElfCAbiPreset_x64_oversize
#trjitt_verify_axioms abiVersion_exact
#trjitt_verify_axioms verifyErrorToCode_ne_zero
#trjitt_verify_axioms verifyErrorToCode_lt_zero
#trjitt_verify_axioms verifySbpfCAbi_zero_iff
#trjitt_verify_axioms verifyAndCompilePacked_ok_preserves_sbpf
#trjitt_verify_axioms compileElfCAbi_ok_preserves_semantics

end Trjitt.CAbiExports
