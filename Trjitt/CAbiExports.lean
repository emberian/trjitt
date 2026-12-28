import Trjitt.AxiomGate
import Trjitt.ArenaSlabs
import Trjitt.ElfReloc
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.LegacyRegistry
import Trjitt.FrameUse
import Trjitt.ExecSemHost
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedSem
import Trjitt.Ir.CfgSummary
import Trjitt.Ir.FastLiveness
import Trjitt.Ir.FastFrontend
import Trjitt.Ir.FrontWalk
import Trjitt.Ir.DomWindowHoist
import Trjitt.Ir.DeadStoreAndCopyDce
import Trjitt.Ir.OptPreset
import Trjitt.Backend.TargetBytes
import Trjitt.Backend.MachPlan
import Trjitt.Backend.HostSim
import Trjitt.Backend.Arm64Emit
import Trjitt.Backend.X64Emit
import Trjitt.Backend.FastFinalize
import Trjitt.Backend.Arm64FastFinalize
import Trjitt.Backend.X64Lazy
import Trjitt.Backend.ArenaFinalize
import Trjitt.Backend.X64Simd8Emit
import Trjitt.Ir.SlotSpecialize
import Trjitt.Ir.SlotSpecBehind
import Trjitt.Ir.SlotSpecPhaseBehind
import Trjitt.Ir.SlotSpecFast
import Trjitt.Analysis.CAbi
import Trjitt.Decompile.ShiftTape
import Trjitt.Decompile.TapeKeep
import Trjitt.Decompile.TapeNative
import Trjitt.Decompile.Udiv128Code
import Trjitt.Decompile.KindKeep
import Trjitt.Decompile.KindBehind
import Trjitt.Decompile.TokenKernel
import Trjitt.Decompile.PathTake
import Trjitt.Decompile.DeltaLensExport

/-!
# Verified Lean 4 C ABI Exports (`Trjitt.CAbiExports`)

Exports all verified `Trjitt` compiler entrypoints (`@[export trjitt_cabi_*]`) consumed by
`ffi/lean_svm_jit_cabi.c` to implement every `include/lean_svm_jit.h` and `include/trjitt_host.h`
entrypoint behind `libleansvm_jit.{dylib,so}`:

- `trjitt_cabi_abi_version`: ABI version & feature bitmask (`0x0001_0000_0000_000F`).
- `trjitt_cabi_parse_elf`: single-pass strict sBPF `v0..v3` ELF64 `.so` parsing & relocation
  validation backed by `Trjitt.Sbpf.parseElf` (`Trjitt.ElfReloc.loadRelocatedElf`).
- `trjitt_cabi_verify_sbpf`: static sBPF `v0..v3` verifier backed by `Trjitt.Sbpf.verifyProgram`.
- `trjitt_cabi_compile_code`: single-source `verifyProgramWithConfig` → `liftVerifiedProgramWithRaw` →
  verified `PackedIr` optimizer → `buildMachPlan` → `compileFor`: `Arm64TargetCompile.compileArm64Target` / `X64Safe.compileIn`,
  the compilers of the target theorems.
- `trjitt_cabi_compile_code_with_config`: explicit `AgaveConfig` (`textVaddr`, `maxCallDepth`,
  `stackFrameSize`, `enableStackFrameGaps`) compilation matching `include/trjitt_host.h`.
- `trjitt_cabi_compile_code_with_registries`: raw un-mutated `.text` + verified `v0..v2`
  dual-registry resolution via `Trjitt.LegacyRegistry.resolveLegacyCalls` (`O(1)` identity on v3).
- `trjitt_cabi_compile_elf`: full ELF parse + relocation + verify + optimize + native codegen.
- Plus `Trjitt.ExecSemHost` (`trjitt_cabi_sem_prepare` & `trjitt_cabi_sem_exec`) for
  `TRJITT_HOST_FLAG_EXEC_SEMANTICS` / `SBPF_JIT_BACKEND=trjitt-sem`.

The four `*_preset` compilation exports take an additional leading policy byte.
The original exports select full optimization, preserving their signatures.
Single-source frontend invariant: `verifyAndCompilePackedWithPreset` routes through the proved
`verifyProgramWithConfig` + `liftVerifiedProgramWithRaw` path (`verifyProgramWithConfig_liftWithRaw_eq_sbpf`),
eliminating any unproved verifier twin between C-ABI compilation and `Sbpf.runFuel` consensus semantics.
-/

namespace Trjitt.CAbiExports

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Backend

/-! ## 1. ABI Constants, Error Mapping & `AgaveConfig` Builder -/

/-- Exact ABI version & feature bitmask:
    `v1.0 | EAGER(1) | ON_THE_FLY(2) | WX_STRICT(4) | SBPF_V0_V3(8)`. -/
def cabiAbiVersionConst : UInt64 := 0x000100000000000F

/-- Convert `Sbpf.Version` back to its canonical ELF `e_flags` / C-ABI version number (`0..3`). -/
def versionToUInt64 : Version → UInt64
  | .v0 => 0
  | .v1 => 1
  | .v2 => 2
  | .v3 => 3

/-- Map `VerifyError` to stable negative C ABI error codes (`-1..-6`). -/
def verifyErrorToCode : VerifyError → Int64
  | .emptyProgram             => -1
  | .unalignedText            => -1
  | .invalidOpcode _ _        => -2
  | .invalidEndianImm _ _     => -2
  | .divByZeroImm _           => -2
  | .shiftOverflowImm _ _     => -2
  | .invalidRegister _ _      => -3
  | .writeToR10 _             => -4
  | .unalignedStackBump _ _   => -4
  | .truncatedLddw _          => -5
  | .invalidLddwSecondSlot _  => -5
  | .jumpOutOfBounds _ _      => -6
  | .jumpIntoLddwMiddle _ _   => -6
  | .callOutOfBounds _ _      => -6
  | .invalidElf _             => -2

/-- Every `VerifyError` maps to a strictly negative signed 64-bit C ABI status code (`≠ 0`). -/
theorem verifyErrorToCode_ne_zero (e : VerifyError) :
    (verifyErrorToCode e).toUInt64 ≠ 0 := by
  cases e <;> simp only [verifyErrorToCode] <;> decide

/-- Classify an ELF loader error message into `lean_svm_jit_parse_elf`'s negative codes (`-1..-4`). -/
def elfErrorMsgToCode (msg : String) : Int64 :=
  if msg == "ELF header < 64 bytes" then -1
  else if msg == "no executable PT_LOAD segment" || msg == "missing .text section" then -4
  else if msg == "bad ELF magic" || msg == "expected ELF64 little-endian" ||
          msg.startsWith "unsupported e_machine" || msg.startsWith "unsupported sBPF e_flags" then -2
  else -3

/-- Build an `AgaveConfig` from raw C-ABI parameters, matching `include/trjitt_host.h` and
    `Trjitt.ExecSemHost`: `textVaddr`, `maxCallDepth` (including `0`), and `enableStackFrameGaps`
    are honored verbatim, while `stackFrameSize == 0` selects the default `4096` bytes. -/
@[inline] def mkAgaveConfig (textVaddr : UInt64)
    (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8) : AgaveConfig :=
  { textVaddr            := textVaddr
    maxCallDepth         := maxCallDepth.toNat
    stackFrameSize       := if stackFrameSize == 0 then 4096 else stackFrameSize.toNat
    enableStackFrameGaps := enableStackFrameGaps != 0 }

/-! ## 2. Single-Source `verifyProgramWithConfig` → `PackedIr` → `MachPlan` → Native Target Dispatch -/

/-- Verify, run a pipeline, plan, and compile with the proved compiler of the host architecture (`compileFor`). -/
def verifyAndCompilePackedWithPreset (preset : OptPreset)
    (ver : Version) (cfg : AgaveConfig) (code : ByteArray)
    (entryPc : Nat) (arch : UInt32) : Except VerifyError ByteArray := do
  let ir0 ← FastFrontend.verifyAndLiftPacked ver cfg code entryPc
  let irOpt := preset.pass.run ir0
  return codeFor arch #[] irOpt (buildMachPlan irOpt (FastFrontend.buildBlockBoundsCfg irOpt))

/-- The same image without the maps beside it, which none of the exports hands out. -/
def verifyAndCompilePackedFast (preset : OptPreset) (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) (arch : UInt32) :
    Except VerifyError ByteArray := imageFor 1 arch #[] preset ver cfg code entryPc

@[csimp] theorem verifyAndCompilePackedWithPreset_eq_fast : @verifyAndCompilePackedWithPreset = @verifyAndCompilePackedFast := by
  funext preset ver cfg code entryPc arch
  exact (imageFor_eq 1 arch #[] preset ver cfg code entryPc).symm

def verifyAndCompilePacked := verifyAndCompilePackedWithPreset .full
def verifyAndCompilePackedQuick := verifyAndCompilePackedWithPreset .quick

/-! ## 3. `@[export trjitt_cabi_*]` Lean 4 FFI Entrypoints -/

/-- `lean_svm_jit_abi_version()` backing export. -/
@[export trjitt_cabi_abi_version]
def abiVersion (_unused : UInt32) : UInt64 :=
  cabiAbiVersionConst

/-- `lean_svm_jit_parse_elf()` backing export.
    Returns `#[status_u64, version, text_off, text_len, rodata_off, rodata_len,
               entry_pc, text_vaddr, rodata_vaddr]` matching `ffi/lean_svm_jit_cabi.c`. -/
@[export trjitt_cabi_parse_elf]
def parseElfCAbi (elf : ByteArray) : Array UInt64 :=
  match Trjitt.ElfReloc.loadRelocatedElf elf with
  | .error msg =>
    #[(elfErrorMsgToCode msg).toUInt64, 0, 0, 0, 0, 0, 0, 0, 0]
  | .ok rel =>
    match Version.ofFlags rel.eFlags with
    | none =>
      #[((-2 : Int64)).toUInt64, 0, 0, 0, 0, 0, 0, 0, 0]
    | some ver =>
      match verifyProgram ver rel.text rel.entryPc with
      | .error _ =>
        #[((-3 : Int64)).toUInt64, 0, 0, 0, 0, 0, 0, 0, 0]
      | .ok _ =>
        #[0,
          versionToUInt64 ver,
          rel.textFileOff.toUInt64,
          rel.text.size.toUInt64,
          rel.rodataFileOff.toUInt64,
          rel.rodata.size.toUInt64,
          rel.entryPc.toUInt64,
          rel.textVaddr,
          rel.rodataVaddr]

/-- `lean_svm_jit_verify_sbpf()` backing export.
    Returns `0` on success, or negative `VerifyError` code cast to `UInt64`. -/
@[export trjitt_cabi_verify_sbpf]
def verifySbpfCAbi (code : ByteArray) (sbpfVer : UInt32) : UInt64 :=
  match Version.ofFlags sbpfVer with
  | none => ((-2 : Int64)).toUInt64
  | some ver =>
    match verifyProgram ver code 0 with
    | .ok _ => 0
    | .error e => (verifyErrorToCode e).toUInt64

/-- x86-64 needs room for every displacement (`X64AdequacyBundle.codeFits`).
    Check the emitted byte count in Nat before returning the image. -/
@[inline] def rejectImage (arch : UInt32) (bytes : ByteArray) : Bool :=
  bytes.isEmpty || (arch == 2 && decide (2 ^ 31 ≤ 3 * bytes.size))

/-- What `rejectImage` lets through: some bytes, and on x86-64 room for every displacement. -/
theorem rejectImage_false {arch : UInt32} {b : ByteArray} (h : rejectImage arch b = false) :
    b.size ≠ 0 ∧ (arch = 2 → 3 * b.size < 2 ^ 31) := by
  refine ⟨fun hz => ?_, fun ha => ?_⟩
  · have he : b.isEmpty = true := by simp [ByteArray.isEmpty, hz]
    simp [rejectImage, he] at h
  · subst ha
    have key : rejectImage 2 b = false ↔ b.size ≠ 0 ∧ 3 * b.size < 2 ^ 31 := by
      simp [rejectImage, ByteArray.isEmpty, Nat.not_le]
    exact (key.mp h).2

/-- `lean_svm_jit_compile_code()` backing export.
    `arch = 1` → ARMv8-A, `arch = 2` → SysV x86-64 (`compileFor`).
    Returns `(status_u64, machine_code_bytes)`. -/
@[export trjitt_cabi_compile_code_preset]
def compileCodeCAbiPreset (preset : OptPreset) (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32) (arch : UInt32) :
    UInt64 × ByteArray :=
  match Version.ofFlags sbpfVer with
  | none => (((-2 : Int64)).toUInt64, ByteArray.empty)
  | some ver =>
    match verifyAndCompilePackedWithPreset preset ver (AgaveConfig.forVersion ver) code startPc.toNat arch with
    | .error e => ((verifyErrorToCode e).toUInt64, ByteArray.empty)
    | .ok bytes =>
      if rejectImage arch bytes then (((-7 : Int64)).toUInt64, ByteArray.empty)
      else (0, bytes)

@[export trjitt_cabi_compile_code]
def compileCodeCAbi (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32) (arch : UInt32) :
    UInt64 × ByteArray :=
  compileCodeCAbiPreset .full code startPc sbpfVer arch

/-- Host-configurable compilation export (`include/trjitt_host.h` `trjitt_host_compile_sbpf`):
    passes explicit `AgaveConfig` (`textVaddr`, `maxCallDepth`, `stackFrameSize`,
    `enableStackFrameGaps`) into `verifyAndCompilePacked`. -/
@[export trjitt_cabi_compile_code_with_config_preset]
def compileCodeWithConfigCAbiPreset (preset : OptPreset)
    (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32) (arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8) :
    UInt64 × ByteArray :=
  match Version.ofFlags sbpfVer with
  | none => (((-2 : Int64)).toUInt64, ByteArray.empty)
  | some ver =>
    let cfg := mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
    match verifyAndCompilePackedWithPreset preset ver cfg code startPc.toNat arch with
    | .error e => ((verifyErrorToCode e).toUInt64, ByteArray.empty)
    | .ok bytes =>
      if rejectImage arch bytes then (((-7 : Int64)).toUInt64, ByteArray.empty)
      else (0, bytes)

@[export trjitt_cabi_compile_code_with_config]
def compileCodeWithConfigCAbi
    (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32) (arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8) :
    UInt64 × ByteArray :=
  compileCodeWithConfigCAbiPreset .full code startPc sbpfVer arch
    textVaddr maxCallDepth stackFrameSize enableStackFrameGaps

/-- Host-configurable dual-registry compilation export (`trjitt_host_compile_sbpf_with_registries`):
    accepts raw, un-mutated `.text` bytes plus sorted little-endian `syscallKeys` (`4B` entries)
    and `funcKeysAndPcs` (`8B` `(hash, target_pc)` pairs), resolves legacy `v0..v2` `0x85` calls
    in verified Lean (`Trjitt.LegacyRegistry.resolveLegacyCalls`, `O(1)` identity on `v3`),
    then runs `compileCodeWithConfigCAbi`. -/
@[export trjitt_cabi_compile_code_with_registries_preset]
def compileCodeWithRegistriesCAbiPreset (preset : OptPreset)
    (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32) (arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (syscallKeys funcKeysAndPcs : ByteArray) :
    UInt64 × ByteArray :=
  match Version.ofFlags sbpfVer with
  | none => (((-2 : Int64)).toUInt64, ByteArray.empty)
  | some ver =>
    let resolved := Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code
    compileCodeWithConfigCAbiPreset preset resolved startPc sbpfVer arch
      textVaddr maxCallDepth stackFrameSize enableStackFrameGaps

@[export trjitt_cabi_compile_code_with_registries]
def compileCodeWithRegistriesCAbi
    (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32) (arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (syscallKeys funcKeysAndPcs : ByteArray) :
    UInt64 × ByteArray :=
  compileCodeWithRegistriesCAbiPreset .full code startPc sbpfVer arch
    textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
    syscallKeys funcKeysAndPcs

/-- Verify once. Keep only relocated text and the leader bitset, releasing
    any expanded IR slots before the first invocation. -/
@[export trjitt_lazy_prepare]
def prepareLazy (bytes : ByteArray) (elf : UInt8) (entry : UInt64) (version : UInt32) :
    Array UInt64 × PackedIrProg × ByteArray :=
  let fail := fun (rc : Int64) => (#[rc.toUInt64], (default : PackedIrProg), ByteArray.empty)
  let prepare := fun (code : ByteArray) (pc : Nat) (ver : Version) (cfg : AgaveConfig)
      (ro : ByteArray) (va : UInt64) =>
    match X64Lazy.verify ver cfg code pc with
    | .error e => fail (verifyErrorToCode e)
    | .ok ir =>
      if ir.numSlots >= 0xffffff00 then fail (-8)
      else (#[0, versionToUInt64 ver, pc.toUInt64, va, ir.numSlots.toUInt64,
          (Trjitt.FrameUse.frameUse ver code).toUInt64],
        ir, ro)
  if elf == 0 then
    match Version.ofFlags version with
    | none => fail (-2)
    | some v => prepare bytes entry.toNat v (AgaveConfig.forVersion v) ByteArray.empty 0
  else
    match Trjitt.ElfReloc.loadRelocatedElf bytes with
    | .error msg => fail (elfErrorMsgToCode msg)
    | .ok rel =>
      match Version.ofFlags rel.eFlags with
      | none => fail (-2)
      | some v => prepare rel.text rel.entryPc v { textVaddr := rel.textVaddr }
          rel.rodata (if v.lowerRodataVaddr then 0 else rel.rodataVaddr)

private def compileElfUsing
    (compile : Version → AgaveConfig → ByteArray → Nat → UInt32 → Except VerifyError ByteArray)
    (elf : ByteArray) (arch : UInt32) : Array UInt64 × (ByteArray × ByteArray) :=
  match Trjitt.ElfReloc.loadRelocatedElf elf with
  | .error msg =>
    (#[(elfErrorMsgToCode msg).toUInt64, 0, 0, 0], (ByteArray.empty, ByteArray.empty))
  | .ok rel =>
    match Version.ofFlags rel.eFlags with
    | none =>
      (#[((-2 : Int64)).toUInt64, 0, 0, 0], (ByteArray.empty, ByteArray.empty))
    | some ver =>
      let cfg : AgaveConfig := {
        textVaddr := rel.textVaddr
      }
      match compile ver cfg rel.text rel.entryPc arch with
      | .error e =>
        (#[(verifyErrorToCode e).toUInt64, 0, 0, 0], (ByteArray.empty, ByteArray.empty))
      | .ok bytes =>
        if rejectImage arch bytes then
          (#[((-7 : Int64)).toUInt64, 0, 0, 0], (ByteArray.empty, ByteArray.empty))
        else
          let roVaddr := if ver.lowerRodataVaddr then 0 else rel.rodataVaddr
          (#[0, versionToUInt64 ver, rel.entryPc.toUInt64, roVaddr,
             (Trjitt.FrameUse.frameUse ver rel.text).toUInt64], (bytes, rel.rodata))

/-- `lean_svm_jit_compile_elf()` backing export.
    Parses + relocates ELF64 `.so`, verifies `.text` under `verifyProgramWithConfig`, optimizes
    via `cabiOptPass`, builds `MachPlan`, and emits native ARM64 (`arch=1`) or x86-64 (`arch=2`)
    code alongside relocated `.rodata` and metadata (`#[status, version, entry_pc, rodata_vaddr]`). -/
@[export trjitt_cabi_compile_elf_preset]
def compileElfCAbiPreset (preset : OptPreset) (elf : ByteArray) (arch : UInt32) :
    Array UInt64 × (ByteArray × ByteArray) :=
  compileElfUsing (verifyAndCompilePackedWithPreset preset) elf arch

/-- The slots of a layout hint from the C interface, 32-bit little-endian numbers. -/
def orderOf (bytes : ByteArray) : Array UInt32 :=
  Array.ofFn (n := bytes.size / 4) fun i => Trjitt.FastByteSlab.baReadU32LE bytes (4 * i.val)

theorem orderOf_empty : orderOf ByteArray.empty = #[] := rfl

/-- The same with the plan made by `workers` threads, and the blocks that start at the slots `order` first in the image. -/
def verifyAndCompilePackedWithWorkers (workers : Nat) (order : Array UInt32) (preset : OptPreset)
    (ver : Version) (cfg : AgaveConfig) (code : ByteArray)
    (entryPc : Nat) (arch : UInt32) : Except VerifyError ByteArray :=
  imageFor (if code.size < 2048 * 8 then 1 else workers) arch order preset ver cfg code entryPc

theorem verifyAndCompilePackedWithPreset_eq (preset : OptPreset) (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) (arch : UInt32) :
    verifyAndCompilePackedWithPreset preset ver cfg code entryPc arch = imageOf (compileFor arch #[]) preset ver cfg code entryPc := rfl

/-- The number of threads does not show in the image. -/
theorem verifyAndCompilePackedWithWorkers_eq (workers : Nat) : verifyAndCompilePackedWithWorkers workers #[] = verifyAndCompilePackedWithPreset := by
  funext preset ver cfg code entryPc arch
  exact imageFor_eq _ _ _ _ _ _ _ _

@[export trjitt_cabi_compile_code_preset_workers]
def compileCodeCAbiPresetWorkers (workers : UInt32) (preset : OptPreset)
    (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32) (arch : UInt32) :
    UInt64 × ByteArray :=
  match Version.ofFlags sbpfVer with
  | none => (((-2 : Int64)).toUInt64, ByteArray.empty)
  | some ver =>
    match verifyAndCompilePackedWithWorkers workers.toNat #[] preset ver (AgaveConfig.forVersion ver)
        code startPc.toNat arch with
    | .error e => ((verifyErrorToCode e).toUInt64, ByteArray.empty)
    | .ok bytes =>
      if rejectImage arch bytes then (((-7 : Int64)).toUInt64, ByteArray.empty)
      else (0, bytes)

@[export trjitt_cabi_compile_code_with_config_preset_workers]
def compileCodeWithConfigCAbiPresetWorkers (workers : UInt32) (preset : OptPreset)
    (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32) (arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8) (order : ByteArray) :
    UInt64 × ByteArray :=
  match Version.ofFlags sbpfVer with
  | none => (((-2 : Int64)).toUInt64, ByteArray.empty)
  | some ver =>
    let cfg := mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
    match verifyAndCompilePackedWithWorkers workers.toNat (orderOf order) preset ver cfg code startPc.toNat arch with
    | .error e => ((verifyErrorToCode e).toUInt64, ByteArray.empty)
    | .ok bytes =>
      if rejectImage arch bytes then (((-7 : Int64)).toUInt64, ByteArray.empty)
      else (0, bytes)

@[export trjitt_cabi_compile_code_with_registries_preset_workers]
def compileCodeWithRegistriesCAbiPresetWorkers (workers : UInt32) (preset : OptPreset)
    (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32) (arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (syscallKeys funcKeysAndPcs order : ByteArray) :
    UInt64 × ByteArray :=
  match Version.ofFlags sbpfVer with
  | none => (((-2 : Int64)).toUInt64, ByteArray.empty)
  | some ver =>
    let resolved := Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code
    compileCodeWithConfigCAbiPresetWorkers workers preset resolved startPc sbpfVer arch
      textVaddr maxCallDepth stackFrameSize enableStackFrameGaps order

/-- What `Lazy` and `Compact` start from: the text `text`, whose calls are resolved, verified under the host's configuration. -/
def prepareLazyText (ver : Version) (text : ByteArray) (startPc textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8) :
    Array UInt64 × PackedIrProg × ByteArray :=
  let fail := fun (rc : Int64) => (#[rc.toUInt64], (default : PackedIrProg), ByteArray.empty)
  match X64Lazy.verify ver (mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps) text startPc.toNat with
  | .error e => fail (verifyErrorToCode e)
  | .ok ir =>
    if ir.numSlots >= 0xffffff00 then fail (-8)
    else (#[0, versionToUInt64 ver, startPc, 0, ir.numSlots.toUInt64,
        (Trjitt.FrameUse.frameUse ver text).toUInt64],
      ir, ByteArray.empty)

/-- `trjitt_host_compile_with_config` for `Lazy`, `Compact` and the first version of `Tiered`. The calls of this text are resolved already, as for
    `compileCodeWithConfigCAbiPresetWorkers`: looking them up again, in tables the host did not give, would make system calls of them. -/
@[export trjitt_lazy_prepare_config]
def prepareLazyConfig (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8) :
    Array UInt64 × PackedIrProg × ByteArray :=
  match Version.ofFlags sbpfVer with
  | none => (#[((-2 : Int64)).toUInt64], default, ByteArray.empty)
  | some ver => prepareLazyText ver code startPc textVaddr maxCallDepth stackFrameSize enableStackFrameGaps

/-- `trjitt_host_compile_with_registries` for the same modes: the calls of `v0..v2` are resolved by `Trjitt.LegacyRegistry.resolveLegacyCalls` first. -/
@[export trjitt_lazy_prepare_host]
def prepareLazyHost
    (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (syscallKeys funcKeysAndPcs : ByteArray) :
    Array UInt64 × PackedIrProg × ByteArray :=
  match Version.ofFlags sbpfVer with
  | none => (#[((-2 : Int64)).toUInt64], default, ByteArray.empty)
  | some ver => prepareLazyText ver (Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code) startPc
      textVaddr maxCallDepth stackFrameSize enableStackFrameGaps

/-- **The exports the C interface calls are the ones the theorems below speak of**, for every number of threads. -/
theorem compileCodeCAbiPresetWorkers_eq (workers : UInt32) : compileCodeCAbiPresetWorkers workers = compileCodeCAbiPreset := by
  funext preset code startPc sbpfVer arch
  unfold compileCodeCAbiPresetWorkers compileCodeCAbiPreset
  rw [verifyAndCompilePackedWithWorkers_eq]

theorem compileCodeWithConfigCAbiPresetWorkers_eq (workers : UInt32) (preset : OptPreset) (code : ByteArray) (startPc : UInt64) (sbpfVer arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (gaps : UInt8) :
    compileCodeWithConfigCAbiPresetWorkers workers preset code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize gaps ByteArray.empty =
      compileCodeWithConfigCAbiPreset preset code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize gaps := by
  unfold compileCodeWithConfigCAbiPresetWorkers compileCodeWithConfigCAbiPreset
  rw [orderOf_empty, verifyAndCompilePackedWithWorkers_eq]

theorem compileCodeWithRegistriesCAbiPresetWorkers_eq (workers : UInt32) (preset : OptPreset) (code : ByteArray) (startPc : UInt64) (sbpfVer arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (gaps : UInt8) (syscallKeys funcKeysAndPcs : ByteArray) :
    compileCodeWithRegistriesCAbiPresetWorkers workers preset code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize gaps syscallKeys funcKeysAndPcs
        ByteArray.empty =
      compileCodeWithRegistriesCAbiPreset preset code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize gaps syscallKeys funcKeysAndPcs := by
  unfold compileCodeWithRegistriesCAbiPresetWorkers compileCodeWithRegistriesCAbiPreset
  simp only [compileCodeWithConfigCAbiPresetWorkers_eq]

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

abbrev ElfResult := Array UInt64 × ByteArray × ByteArray
abbrev CompileItem := ByteArray × OptPreset

def compileElfParallel (workers : Nat) (preset : OptPreset) (elf : ByteArray)
    (arch : UInt32) : ElfResult :=
  if workers ≤ 1 then compileElfCAbiPreset preset elf arch
  else compileElfUsing (verifyAndCompilePackedWithWorkers workers #[] preset) elf arch

@[export trjitt_cabi_compile_elf_preset_workers]
def compileElfCAbiPresetWorkers (workers : UInt32) (preset : OptPreset)
    (elf : ByteArray) (arch : UInt32) : Array UInt64 × (ByteArray × ByteArray) :=
  compileElfParallel workers.toNat preset elf arch

/-- Intra-item worker budget avoiding nested `P × P` task oversubscription:
    - `numItems = 1` uses all `totalWorkers` intra-contract;
    - `numItems = 4` on `totalWorkers = 16` uses `4 × 4 = 16`;
    - `numItems ≥ totalWorkers` (e.g. `106` ELFs on `16` threads) uses `1` inner worker per item. -/
@[inline] def batchPerItemWorkers (numItems totalWorkers : Nat) : Nat :=
  if totalWorkers ≤ 1 || numItems == 0 then 1
  else max 1 (totalWorkers / numItems)

/-- Bounded two-level batch scheduler with zero nested `P × P` task oversubscription
    and zero task-spawning overhead when `totalWorkers ≤ 1`. -/
def compileBatch (items : Array CompileItem) (arch : UInt32) (totalWorkers : Nat := 8) :
    Array ElfResult :=
  if totalWorkers ≤ 1 then
    items.map (fun (elf, preset) => compileElfCAbiPreset preset elf arch)
  else if h : items.size = 1 then
    let (elf, preset) := items[0]
    #[compileElfParallel totalWorkers preset elf arch]
  else
    let perItem := batchPerItemWorkers items.size totalWorkers
    (ParallelEmit.orderedMap (fun (elf, preset) => compileElfParallel perItem preset elf arch)
      items.toList).toArray

theorem compileElfParallel_eq (workers : Nat) : compileElfParallel workers = compileElfCAbiPreset := by
  funext preset elf arch
  unfold compileElfParallel
  split
  · rfl
  · rw [verifyAndCompilePackedWithWorkers_eq]; rfl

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

@[export trjitt_cabi_compile_batch]
def compileBatchCAbi (items : Array CompileItem) (arch : UInt32) : Array ElfResult :=
  compileBatch items arch

@[export trjitt_cabi_compile_batch_workers]
def compileBatchCAbiWorkers (items : Array CompileItem) (arch : UInt32) (totalWorkers : UInt32) :
    Array ElfResult :=
  compileBatch items arch totalWorkers.toNat

@[export trjitt_cabi_compile_elf]
def compileElfCAbi (elf : ByteArray) (arch : UInt32) :
    Array UInt64 × (ByteArray × ByteArray) :=
  compileElfCAbiPreset .full elf arch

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

/-- On sBPF `v3` (`sbpfVer = 3`), `compileCodeWithRegistriesCAbi` is bit-for-bit identical to
    `compileCodeWithConfigCAbi` (zero bytecode scanning or mutation; `resolveLegacyCalls_staticSyscalls_id`). -/
theorem compileCodeWithRegistriesCAbi_v3_eq
    (code : ByteArray) (startPc : UInt64) (arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (syscallKeys funcKeysAndPcs : ByteArray) :
    compileCodeWithRegistriesCAbi code startPc 3 arch
      textVaddr maxCallDepth stackFrameSize enableStackFrameGaps syscallKeys funcKeysAndPcs =
    compileCodeWithConfigCAbi code startPc 3 arch
      textVaddr maxCallDepth stackFrameSize enableStackFrameGaps := by
  unfold compileCodeWithRegistriesCAbi compileCodeWithRegistriesCAbiPreset compileCodeWithConfigCAbi
  have hv : Version.ofFlags 3 = some .v3 := rfl
  rw [hv]
  dsimp only
  rw [Trjitt.LegacyRegistry.resolveLegacyCalls_staticSyscalls_id .v3 syscallKeys funcKeysAndPcs code rfl]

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

/-- **C ABI Compilation & Consensus Semantics Bridge (`compileCodeCAbi` → `Sbpf.runFuel`):** -/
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

theorem compileCodeCAbi_ok_preserves_semantics
    (code : ByteArray) (startPc : UInt64) (sbpfVer arch : UInt32)
    (hslots : code.size / 8 + 1 < 2 ^ 32)
    (hOk : (compileCodeCAbi code startPc sbpfVer arch).1 = 0) :
    ∃ ver prog,
      Version.ofFlags sbpfVer = some ver ∧
      verifyProgramWithConfig ver code startPc.toNat (AgaveConfig.forVersion ver) = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog code
      let irOpt := cabiOptPass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      PackedIrWf irOpt ∧
      MachPlanWf irOpt plan ∧
      (compileCodeCAbi code startPc sbpfVer arch).2 =
        codeFor arch #[] irOpt plan ∧
      (∀ (sys : SyscallHandler), SyscallPcWf sys →
        ∀ (fuel : Nat) (st : VmState), EntryState ir0 st →
          OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel st)
            (Sbpf.runFuel prog sys fuel st)) :=
  compileCodeCAbiPreset_ok_preserves_semantics .full code startPc sbpfVer arch hslots hOk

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

theorem compileCodeWithConfigCAbi_ok_preserves_semantics
    (code : ByteArray) (startPc : UInt64) (sbpfVer arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (hslots : code.size / 8 + 1 < 2 ^ 32)
    (hOk : (compileCodeWithConfigCAbi code startPc sbpfVer arch
              textVaddr maxCallDepth stackFrameSize enableStackFrameGaps).1 = 0) :
    let cfg := mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
    ∃ ver prog,
      Version.ofFlags sbpfVer = some ver ∧
      verifyProgramWithConfig ver code startPc.toNat cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog code
      let irOpt := cabiOptPass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      PackedIrWf irOpt ∧
      MachPlanWf irOpt plan ∧
      (compileCodeWithConfigCAbi code startPc sbpfVer arch
        textVaddr maxCallDepth stackFrameSize enableStackFrameGaps).2 =
        codeFor arch #[] irOpt plan ∧
      (∀ (sys : SyscallHandler), SyscallPcWf sys →
        ∀ (fuel : Nat) (st : VmState), EntryState ir0 st →
          OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel st)
            (Sbpf.runFuel prog sys fuel st)) :=
  compileCodeWithConfigCAbiPreset_ok_preserves_semantics .full code startPc sbpfVer arch
    textVaddr maxCallDepth stackFrameSize enableStackFrameGaps hslots hOk

/-- **Dual-Registry C ABI Compilation & Consensus Semantics Bridge (`compileCodeWithRegistriesCAbi` → `Sbpf.runFuel`):** -/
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

theorem compileCodeWithRegistriesCAbi_ok_preserves_semantics
    (code : ByteArray) (startPc : UInt64) (sbpfVer arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (syscallKeys funcKeysAndPcs : ByteArray)
    (hslots : code.size / 8 + 1 < 2 ^ 32)
    (hOk : (compileCodeWithRegistriesCAbi code startPc sbpfVer arch
              textVaddr maxCallDepth stackFrameSize enableStackFrameGaps syscallKeys funcKeysAndPcs).1 = 0) :
    let cfg := mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
    ∃ ver prog,
      Version.ofFlags sbpfVer = some ver ∧
      let resolved := Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code
      verifyProgramWithConfig ver resolved startPc.toNat cfg = .ok prog ∧
      let ir0 := liftVerifiedProgramWithRaw prog resolved
      let irOpt := cabiOptPass.run ir0
      let plan := buildMachPlan irOpt (Trjitt.Ir.FastFrontend.buildBlockBoundsCfg irOpt)
      PackedIrWf irOpt ∧
      MachPlanWf irOpt plan ∧
      (compileCodeWithRegistriesCAbi code startPc sbpfVer arch
        textVaddr maxCallDepth stackFrameSize enableStackFrameGaps syscallKeys funcKeysAndPcs).2 =
        codeFor arch #[] irOpt plan ∧
      (∀ (sys : SyscallHandler), SyscallPcWf sys →
        ∀ (fuel : Nat) (st : VmState), EntryState ir0 st →
          OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel st)
            (Sbpf.runFuel prog sys fuel st)) :=
  compileCodeWithRegistriesCAbiPreset_ok_preserves_semantics .full code startPc sbpfVer arch
    textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
    syscallKeys funcKeysAndPcs hslots hOk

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
  simp [compileElfCAbiPreset, compileElfUsing, hl, hv, hb, rejectImage, h]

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

/-! ## Per-slot partial evaluation (`trjitt_host_specialize_slot`) -/

/-- Template state of a slot environment from host buffers. `regs` holds 11 little-endian
    words; bits 0, 1, 2 of `writable` are the stack, heap and input permissions. -/
def slotTemplate (startPc : Nat) (regs rodata stack heap input : ByteArray)
    (rodataVaddr : UInt64) (writable : UInt8) : VmState :=
  { regs := (Array.range 11).map (fun i => readU64LE regs (8 * i))
    pc := startPc
    cu := 0x3FFFFFFFFFFFFFFF
    frames := #[]
    mem := {
      rodata := { vaddr := rodataVaddr, data := rodata, writable := false }
      stack  := { vaddr := 0x200000000, data := stack, writable := writable &&& 1 != 0 }
      heap   := { vaddr := 0x300000000, data := heap, writable := writable &&& 2 != 0 }
      input  := { vaddr := 0x400000000, data := input, writable := writable &&& 4 != 0 } } }

private def countKept (bs : BitSet) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => countKept bs n (if bs.test n then acc + 1 else acc)

/-- The slot's sysvars from a host: entries of a 32-byte id, a little-endian `u64` length and that many
    bytes of account data. A malformed tail is dropped. -/
def parseSysvars (b : ByteArray) : Nat → Nat → SvmSyscalls.SysvarTable → SvmSyscalls.SysvarTable
  | 0, _, acc => acc.reverse
  | n + 1, o, acc =>
    if o + 40 > b.size then acc.reverse
    else
      let len := (readU64LE b (o + 32)).toNat
      if o + 40 + len > b.size then acc.reverse
      else parseSysvars b n (o + 40 + len) ((b.extract o (o + 32), b.extract (o + 40) (o + 40 + len)) :: acc)

/-- The system calls a host vouches for (`SlotSpec.HostSyscalls`): bit 0 of `flags` the memory and plain
    logging calls, bit 1 every call `builtinModel` covers; invocations when it says what they write. -/
def slotAllow (flags : UInt32) (cpi : Bool) (h : UInt32) : Bool :=
  if Trjitt.Ir.SlotSpec.isCpiHash h then cpi
  else (flags &&& 2 != 0 && Trjitt.Ir.SlotSpec.isStdCall h) ||
    (flags &&& 1 != 0 && Trjitt.Ir.SlotSpec.isMemOrLog h)

/-- Backing export of `trjitt_host_specialize_slot`, `trjitt_host_specialize_resume` and
    `trjitt_host_specialize_for_slot`: verify and lift `code`, specialize it for the slot environment,
    run the full verified pipeline on the residual and emit native code.

    `mask` marks the per-call input bytes and is as long as `input`; `cpiMask` marks the bytes an
    invocation may write (empty: an invocation ends the prefix). Bits of `flags`: 0 and 1 see
    `slotAllow`; 2 the host vouches for `SlotSpecialize.CallsLand`, so a residual that keeps an
    indirect call may be used; 3 skip the part that is the same for every matching call
    (`specializeResume`); 4 with its calls and system calls, which the host lets the reference handler
    stand for (`SlotSpec.Exact`, `specializeBehind`); 5 with phases and bail-outs (`specializePhases`).

    Result: `(info, (stack, heap, callees), (status, code))` with `info = #[ok, skippedSteps, resumePc,
    residualPrefixSteps, keptSlots, totalSlots, cpiFree, syscallFree, pathSlots, keptIndirectCalls,
    openCpi, callees, syscalls, r0 .. r10, syscall hashes .., least budget, skipped system calls]`; the skipped log
    lines follow the callees. When `ok = 0` the code is the
    unspecialized program entered at `startPc`, the snapshot is the template's and no fact is given. -/
@[export trjitt_cabi_specialize_slot]
def specializeSlotCAbi (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32) (arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (regs rodata stack heap input mask cpiMask sysvars : ByteArray) (rodataVaddr : UInt64)
    (writable : UInt8) (maxSteps maxForks flags : UInt32) :
    Array UInt64 × (ByteArray × ByteArray × ByteArray) × (UInt64 × ByteArray) :=
  let fail := fun (rc : Int64) =>
    ((#[] : Array UInt64), (ByteArray.empty, ByteArray.empty, ByteArray.empty), (rc.toUInt64, ByteArray.empty))
  match Version.ofFlags sbpfVer with
  | none => fail (-2)
  | some ver =>
    if mask.size != input.size || regs.size != 88 || !(cpiMask.isEmpty || cpiMask.size == input.size) then
      fail (-1)
    else
      let cfg := mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
      match FastFrontend.verifyAndLiftPacked ver cfg code startPc.toNat with
      | .error e => fail (verifyErrorToCode e)
      | .ok ir0 =>
        let template := slotTemplate startPc.toNat regs rodata stack heap input rodataVaddr writable
        let env : Trjitt.Ir.SlotSpecialize.SlotEnv := {
          template
          marks := { regs := zeroByteArray 16, stack := zeroByteArray stack.size,
                     heap := zeroByteArray heap.size, input := mask }
          maxSteps := maxSteps.toNat
          maxForks := maxForks.toNat }
        let host : SvmSyscalls.SyscallCfg :=
          { vm := cfg, sysvars := parseSysvars sysvars sysvars.size 0 [] }
        let M := Trjitt.Ir.SlotSpec.SysModel.only (slotAllow flags (!cpiMask.isEmpty))
          (Trjitt.Ir.SlotSpec.hostModel host cpiMask)
        -- Reduce the landing set first, on the unmodified program where that pass applies.
        let ir1 := DirectEntries.specialize.run ir0
        let allow := slotAllow flags false
        -- `(least budget, skipped system calls, skipped log)` go with the first of the three.
        let phased := if flags &&& 32 == 0 then none
          else (Trjitt.Ir.SlotSpecialize.specializePhases (Trjitt.Ir.SlotSpecialize.quietHost host) host allow M env ir1).toOption
        let behind := if flags &&& 16 == 0 || phased.isSome then none
          else (Trjitt.Ir.SlotSpecialize.specializeBehind host allow M env ir1).filter fun r => r.extra < r.steps
        let (rs, least, calls, log) : Trjitt.Ir.SlotSpecialize.ResumeSpec × Nat × Nat × ByteArray :=
          if let some r := phased then
            let (log, calls) := Trjitt.Ir.SlotSpecialize.skippedCalls host allow M (Trjitt.Ir.SlotSpecialize.openBase ir1) r.steps
              ⟨template, env.marks, .start template env.marks, 0⟩ (ByteArray.empty, 0)
            (⟨true, r.debit, r.state, env.marks, r.spec ir1⟩, r.needs, calls, log)
          else match behind with
          | some r =>
            let (log, calls) := Trjitt.Ir.SlotSpecialize.skippedCalls host allow M (Trjitt.Ir.SlotSpecialize.openBase ir1) r.steps
              ⟨template, env.marks, .start template env.marks, 0⟩ (ByteArray.empty, 0)
            (⟨r.ok, r.debit, r.state, env.marks, r.spec⟩, r.needs, calls, log)
          | none =>
            if flags &&& 8 != 0 then
              let r := Trjitt.Ir.SlotSpecialize.specializeResume M env ir1
              (r, r.steps, 0, ByteArray.empty)
            else
              let spec := Trjitt.Ir.SlotSpecialize.specialize M env ir1
              (⟨spec.certified, 0, template, env.marks, spec⟩, 0, 0, ByteArray.empty)
        let spec := rs.spec
        let ok := rs.ok && (spec.callxFree || flags &&& 4 != 0)
        let prog := if ok then spec.prog else ir1
        let snap := if ok then rs.state else template
        let irOpt := OptPreset.full.pass.run prog
        let bytes := codeFor arch #[] irOpt
          (buildMachPlan irOpt (FastFrontend.buildBlockBoundsCfg irOpt))
        let b (x : Bool) : UInt64 := if ok && x then 1 else 0
        let n (x : Nat) : UInt64 := if ok then x.toUInt64 else 0
        let use : Trjitt.Ir.SlotSpec.SysUse := if ok then spec.use else {}
        let info : Array UInt64 := #[
          b true, n rs.steps, snap.pc.toUInt64, n spec.steps,
          (countKept spec.keep prog.numSlots 0).toUInt64, prog.numSlots.toUInt64,
          b use.cpiFree, b use.syscallFree, (countKept spec.path ir0.numSlots 0).toUInt64,
          b (!spec.callxFree), b use.openCpi, use.callees.size.toUInt64, use.hashes.size.toUInt64] ++
          (Array.range 11).map (fun i => snap.regs[i]!) ++ use.hashes.map (·.toUInt64) ++ #[n least, n calls]
        let out := (snap.mem.stack.data, snap.mem.heap.data, use.callees.foldl (· ++ ·) ByteArray.empty ++ (if ok then log else ByteArray.empty))
        if bytes.isEmpty then (info, out, (((-7 : Int64)).toUInt64, ByteArray.empty))
        else (info, out, (0, bytes))

/-- Decode packed direct-mapped external subregions from `b`:
    each record is `[vaddr : u64 LE, len : u64 LE, writable : u8, pad : 7B, data : len B, mask : len B]`.
    Returns `none` if any record header or payload is truncated. -/
def parseExtRegions (b : ByteArray) : Nat → Nat → Array MemRegion → Array ByteArray →
    Option (Array MemRegion × Array ByteArray)
  | 0, o, regs, masks => if o == b.size then some (regs, masks) else none
  | n + 1, o, regs, masks =>
    if o == b.size then some (regs, masks)
    else if o + 24 > b.size then none
    else
      let vaddr := readU64LE b o
      let len := (readU64LE b (o + 8)).toNat
      let wr := b.get! (o + 16) != 0
      if o + 24 + 2 * len > b.size then none
      else
        let data := b.extract (o + 24) (o + 24 + len)
        let mask := b.extract (o + 24 + len) (o + 24 + 2 * len)
        parseExtRegions b n (o + 24 + 2 * len)
          (regs.push { vaddr, data, writable := wr })
          (masks.push mask)

/-- Where each mapped region starts on the host, modulo 16: where it starts for the guest. Agave (`Serializer::write_account`) and
    Firedancer start the region behind an account's data in the padding, so that aligned guest addresses are aligned on the host.
    A region of its own does not start at a multiple of 16, and a system call with an array of seeds asks for one of 8. -/
def hostBases (exts : Array MemRegion) : Array Nat := exts.map fun r => r.vaddr.toNat % 16

/-- Direct-mapped `extRegions` variant of `trjitt_cabi_specialize_slot`: specializes `code` directly
    over non-contiguous external account subregions (`extBlob`, preserving 10,240-byte growth gaps
    and per-subregion `writable` permissions) without serializing accounts into a flat input buffer. -/
@[export trjitt_cabi_specialize_slot_ext]
def specializeSlotExtCAbi (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32) (arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (regs rodata stack heap input mask extBlob cpiMask sysvars : ByteArray) (rodataVaddr : UInt64)
    (writable : UInt8) (maxSteps maxForks flags : UInt32) :
    Array UInt64 × (ByteArray × ByteArray × ByteArray) × (UInt64 × ByteArray) :=
  let fail := fun (rc : Int64) =>
    ((#[] : Array UInt64), (ByteArray.empty, ByteArray.empty, ByteArray.empty), (rc.toUInt64, ByteArray.empty))
  match Version.ofFlags sbpfVer with
  | none => fail (-2)
  | some ver =>
    if mask.size != input.size || regs.size != 88 || !(cpiMask.isEmpty || cpiMask.size == input.size) then
      fail (-1)
    else
      match parseExtRegions extBlob (extBlob.size / 24 + 1) 0 #[] #[] with
      | none => fail (-1)
      | some (exts, extMasks) =>
        let cfg := mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
        match FastFrontend.verifyAndLiftPacked ver cfg code startPc.toNat with
        | .error e => fail (verifyErrorToCode e)
        | .ok ir0 =>
          let baseTmpl := slotTemplate startPc.toNat regs rodata stack heap input rodataVaddr writable
          let template := { baseTmpl with mem := { baseTmpl.mem with extRegions := exts } }
          let env : Trjitt.Ir.SlotSpecialize.SlotEnv := {
            template
            marks := { regs := zeroByteArray 16, stack := zeroByteArray stack.size,
                       heap := zeroByteArray heap.size, input := mask, ext := extMasks }
            maxSteps := maxSteps.toNat
            maxForks := maxForks.toNat }
          let host : SvmSyscalls.SyscallCfg :=
            { vm := cfg, extHostBase := hostBases exts, sysvars := parseSysvars sysvars sysvars.size 0 [] }
          let M := Trjitt.Ir.SlotSpec.SysModel.only (slotAllow flags (!cpiMask.isEmpty))
            (Trjitt.Ir.SlotSpec.hostModel host cpiMask)
          let ir1 := DirectEntries.specialize.run ir0
          let rs : Trjitt.Ir.SlotSpecialize.ResumeSpec :=
            if flags &&& 8 != 0 then
              Trjitt.Ir.SlotSpecialize.specializeResume M env ir1
            else
              let spec := Trjitt.Ir.SlotSpecialize.specialize M env ir1
              ⟨spec.certified, 0, template, env.marks, spec⟩
          let spec := rs.spec
          let ok := rs.ok && (spec.callxFree || flags &&& 4 != 0)
          let prog := if ok then spec.prog else ir1
          let snap := if ok then rs.state else template
          let irOpt := OptPreset.full.pass.run prog
          let bytes := codeFor arch #[] irOpt
            (buildMachPlan irOpt (FastFrontend.buildBlockBoundsCfg irOpt))
          let b (x : Bool) : UInt64 := if ok && x then 1 else 0
          let n (x : Nat) : UInt64 := if ok then x.toUInt64 else 0
          let use : Trjitt.Ir.SlotSpec.SysUse := if ok then spec.use else {}
          let info : Array UInt64 := #[
            b true, n rs.steps, snap.pc.toUInt64, n spec.steps,
            (countKept spec.keep prog.numSlots 0).toUInt64, prog.numSlots.toUInt64,
            b use.cpiFree, b use.syscallFree, (countKept spec.path ir0.numSlots 0).toUInt64,
            b (!spec.callxFree), b use.openCpi, use.callees.size.toUInt64, use.hashes.size.toUInt64] ++
            (Array.range 11).map (fun i => snap.regs[i]!) ++ use.hashes.map (·.toUInt64) ++ #[0, 0]
          let out := (snap.mem.stack.data, snap.mem.heap.data, use.callees.foldl (· ++ ·) ByteArray.empty)
          if bytes.isEmpty then (info, out, (((-7 : Int64)).toUInt64, ByteArray.empty))
          else (info, out, (0, bytes))

/-! ## Prepared pool- & user-general prefix specializer (`Trjitt.Ir.SlotSpecFast`) -/

/-- Lifted program and checked prefix data cached once per program load. -/
structure PreppedSlotProg where
  ir1      : PackedIrProg
  prepared : Option (Trjitt.Ir.SlotSpecFast.PreparedPrefix ir1)
  lazyIr   : PackedIrProg
  frameUse : UInt32
  sbpfVer  : UInt32

@[inline] private def pushU32LE (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

@[inline] private def pushU64LE (b : ByteArray) (v : UInt64) : ByteArray :=
  pushU32LE (pushU32LE b v.toUInt32) (v >>> 32).toUInt32

/-! A root entry to the same hot blocks. There is no CALLX frame, mid-block
    decoder, or second copy of the body. Only planner headers are leaders.
    In particular a nonzero target offset is *not* a test for a leader:
    layout fills dead labels with the overrun stub when there is no CALLX. -/
open X64Emit X64EmitOps X64CodeBuf Trjitt.Emit.X64Encoder in
private def resumableX64 (ir : PackedIrProg) (made : X64Stream.Input × X64Laid.Laid) : ByteArray := Id.run do
  let (inp, laid) := made
  let hs := inp.headers
  let targets := mkFixedTargets ir.numSlots
  let (((cb, offs), _), meter, bias) := laid
  -- Append a second invocation of the regular entry sequence, including
  -- the very same refresh routine, r10 bias and depth-zero frame. The
  -- host passes the selected label in fault_vaddr only at this entry.
  let gate := cb.bytes.size
  let cb := emitX64Prologue cb 0 targets.refreshWinTables true bias
  let cb := emitMov64rm cb rax rsp frameOffCtx
  let cb := emitMov64rm cb rdx rax ctxOffFaultVaddr
  let cb := emitAlu32rr cb .xor rcx rcx
  let cb := emitMov64mr cb rax ctxOffFaultVaddr rcx
  let cb := emitJmpReg cb rdx
  if 3 * (cb.bytes.size + 16 + hs.size * 12) >= 2^31 then return .empty
  -- Finalization relaxes branches. Remap the gate and only real labels.
  let idx := Nat.fold hs.size (fun i _ a => a.set! hs[i]!.startPc.toNat i) (Array.replicate ir.numSlots hs.size)
  let mut pcs := Array.emptyWithCapacity hs.size
  let mut labels := Array.emptyWithCapacity (hs.size + 1)
  for pc in [:ir.numSlots] do
    if idx[pc]! < hs.size then
      pcs := pcs.push pc
      labels := labels.push offs[pc]!
  let (text, mapped) := finalizeX64CodeBuf { cb with pcOffs := labels.push gate.toUInt32 } offs targets.pcTable
  -- Short jump over the versioned directory descriptor. Offsets are
  -- image-relative, also after copying to the validator's executable pool.
  let mut out := ByteArray.emptyWithCapacity (16 + text.size + 12 * pcs.size)
  out := pushU32LE out 0x31520eeb
  out := pushU32LE out (16 + mapped.back!)
  out := pushU32LE out (16 + text.size.toUInt32)
  out := pushU32LE out pcs.size.toUInt32 ++ text
  for i in [:pcs.size] do
    let pc := pcs[i]!
    out := pushU32LE out pc.toUInt32
    out := pushU32LE out (16 + mapped[i]!)
    out := pushU32LE out (Int32.ofInt meter[idx[pc]!]!.phi).toUInt32
  return out

/-- The resume directory uses the same stream as ordinary x86-64 code.
    Preserve the requested order, but let the stream cut its own blocks. -/
private def resumeStream (ir : PackedIrProg) (order : Array UInt32) : X64Stream.Input × X64Laid.Laid :=
  let inp := X64Stream.build ir { FastFrontend.buildBlockBoundsCfg ir with rpoOrder := order }
  (inp, X64Emit.layoutWithMeter 1 ir inp)

private def resumeStreamFast (ir : PackedIrProg) (order : Array UInt32) : X64Stream.Input × X64Laid.Laid :=
  X64Laid.laid ir { FastFrontend.buildCallFlagsCfg ir with rpoOrder := order }

@[csimp] private theorem resumeStream_eq : resumeStream = resumeStreamFast := by
  funext ir order
  unfold resumeStream resumeStreamFast
  rw [X64Laid.laid_eq, X64Stream.build_flags]

#trjitt_verify_axioms resumeStream_eq

@[export trjitt_cabi_compile_resumable]
def compileResumable (workers : UInt32) (preset : OptPreset)
    (code : ByteArray) (startPc : UInt64) (sbpfVer arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (syscallKeys funcKeysAndPcs order : ByteArray) : UInt64 × ByteArray :=
  match Version.ofFlags sbpfVer with
  | none => (((-2 : Int64)).toUInt64, .empty)
  | some ver =>
    let cfg := mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
    let resolved := Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code
    match FastFrontend.verifyAndLiftPacked ver cfg resolved startPc.toNat with
    | .error e => ((verifyErrorToCode e).toUInt64, .empty)
    | .ok ir =>
      let ir := preset.pass.run ir
      let bytes := if arch == 2 then
          resumableX64 ir (resumeStream ir (orderOf order))
        else .empty
      if bytes.isEmpty then (((-7 : Int64)).toUInt64, .empty) else (0, bytes)

@[inline] private def srcLocTag : Trjitt.Ir.SlotSpecFast.SrcLoc → UInt32
  | .input   => 0xFFFF_FFFF
  | .ext idx => idx.toUInt32

private def encodeRegionPatches (dstTag : UInt32) (ps : Array Trjitt.Ir.SlotSpecFast.RegionPatch)
    (b : ByteArray) : ByteArray :=
  ps.foldl (init := b) fun acc p =>
    match p with
    | .constRun dstOff bs =>
      let hdr := pushU64LE (pushU32LE (pushU32LE (pushU64LE (pushU32LE (((acc.push 1).push 0).push 0 |>.push 0) dstTag) dstOff.toUInt64) 0) bs.size.toUInt32) 0
      hdr ++ bs
    | .copyRun dstOff sl so len =>
      pushU64LE (pushU32LE (pushU32LE (pushU64LE (pushU32LE (((acc.push 2).push 0).push 0 |>.push 0) dstTag) dstOff.toUInt64) (srcLocTag sl)) len.toUInt32) so.toUInt64

private def encodeSparseFastPlan (sp : Trjitt.Ir.SlotSpecFast.SparseFastPlan) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for rp in sp.regPatches do
    b := pushU64LE (pushU32LE (((b.push rp.reg).push rp.byte).push 0 |>.push 0) (srcLocTag rp.srcLoc)) rp.srcOff.toUInt64
  b := encodeRegionPatches 0xFFFF_FFFD sp.stackPatches b
  b := encodeRegionPatches 0xFFFF_FFFE sp.heapPatches b
  b := encodeRegionPatches 0xFFFF_FFFF sp.inputPatches b
  for idx in [:sp.extPatches.size] do
    b := encodeRegionPatches idx.toUInt32 (sp.extPatches[idx]!) b
  return b

/-- Verify and lift `code` once per ELF/bytecode load for repeated `fastPrefixCAbi` calls. -/
@[export trjitt_cabi_prepare_slot_prog]
def prepareSlotProgCAbi (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8) :
    UInt64 × Option PreppedSlotProg :=
  match Version.ofFlags sbpfVer with
  | none => (((-2 : Int64)).toUInt64, none)
  | some ver =>
    let cfg := mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
    match FastFrontend.verifyAndLiftPacked ver cfg code startPc.toNat,
          X64Lazy.verify ver cfg code startPc.toNat with
    | .ok ir0, .ok lazyIr =>
      if lazyIr.numSlots >= 0xffffff00 then (((-8 : Int64)).toUInt64, none)
      else
        let ir1 := DirectEntries.specialize.run ir0
        let fu := Trjitt.FrameUse.frameUse ver code
        (0, some ⟨ir1, Trjitt.Ir.SlotSpecFast.preparePrefix ir1, lazyIr, fu, sbpfVer⟩)
    | .error e, _ => ((verifyErrorToCode e).toUInt64, none)
    | _, .error e => ((verifyErrorToCode e).toUInt64, none)

/-- Registry-aware variant of `prepareSlotProgCAbi` resolving sBPF v0..v2 dual registries first. -/
@[export trjitt_cabi_prepare_slot_prog_with_registries]
def prepareSlotProgWithRegistriesCAbi (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (syscallKeys funcKeysAndPcs : ByteArray) :
    UInt64 × Option PreppedSlotProg :=
  match Version.ofFlags sbpfVer with
  | none => (((-2 : Int64)).toUInt64, none)
  | some ver =>
    let resolved := Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code
    prepareSlotProgCAbi resolved startPc sbpfVer textVaddr maxCallDepth stackFrameSize enableStackFrameGaps

/-- The x86 tier starts with exactly the lazy program already checked during preparation.
    Return its *resolved* frame use without exposing the layout of `PreppedSlotProg` to C.
    A registry-aware resume still uses the conservative analysis of the original text. -/
@[export trjitt_cabi_slot_lazy]
def slotLazyCAbi (prog : PreppedSlotProg) : PackedIrProg × UInt32 :=
  (prog.lazyIr, prog.frameUse)

/-- Compile contiguous position-independent native machine code for `pruneResumeBase prog.ir1 resumePc`
    (overwriting unreachable non-`.empty`/non-`.lddw` slots with `.exit` whenever no indirect `callReg`
    is reachable from `resumePc`, otherwise
    falling back to `resumeBase prog.ir1 resumePc` with full `.pc_table`). -/
@[export trjitt_cabi_fast_prefix_resume_code]
def fastPrefixResumeCodeCAbi (prog : PreppedSlotProg) (resumePc : UInt64)
    (arch : UInt32) (quick : UInt8) : UInt64 × ByteArray :=
  if resumePc.toNat ≥ prog.ir1.numSlots then (((-1 : Int64)).toUInt64, ByteArray.empty) else
  let r0 := Trjitt.Ir.SlotSpecFast.pruneResumeBase prog.ir1 resumePc.toNat
  let preset : OptPreset := if quick != 0 then .quick else .full
  let rOpt := preset.pass.run r0
  let bytes := codeFor arch #[] rOpt (buildMachPlan rOpt (FastFrontend.buildBlockBoundsCfg rOpt))
  if rejectImage arch bytes then (((-7 : Int64)).toUInt64, ByteArray.empty)
  else (0, bytes)

/-- A bounded alternative to a mid-block residual. A slot count is
    advice only (a wide instruction or an indirect landing can spoil the
    guess). Replan with the shorter budget and keep only a checked result
    ending at a leader. The host still checks the actual compiled label. -/
private def nearLeader (ir : PackedIrProg) (pc steps : Nat) : Option Nat := Id.run do
  if ir.isLeader pc then return none
  let mut n := 0
  for d in [1 : min pc 32 + 1] do
    let atPc := pc - d
    if ir.getSlot atPc != .empty then n := n + 1
    if n > 16 || steps < 16 + n || 4 * n > steps then return none
    if ir.isLeader atPc then return some (steps - n)
  return none

/-- Pool- & user-general sparse prefix specializer over a pre-lifted `PreppedSlotProg`
    (supporting both flat `input` and direct-mapped `extBlob`, with zero `OptPreset.full` / `codeFor`
    whole-program re-compilation and zero `CallsLand` premise). -/
@[export trjitt_cabi_fast_prefix]
def fastPrefixCAbi (prog : PreppedSlotProg)
    (regs rodata stack heap input mask extBlob cpiMask sysvars : ByteArray) (rodataVaddr : UInt64)
    (writable : UInt8) (maxSteps flags maxLog : UInt32) :
    Array UInt64 × (ByteArray × ByteArray) × PackedIrProg :=
  let fail := fun (rc : Int64) =>
    (#[0, rc.toUInt64], (ByteArray.empty, ByteArray.empty), prog.lazyIr)
  if mask.size != input.size || regs.size != 88 || !(cpiMask.isEmpty || cpiMask.size == input.size) then
    fail (-1)
  else
    match parseExtRegions extBlob (extBlob.size / 24 + 1) 0 #[] #[] with
    | none => fail (-1)
    | some (exts, extMasks) =>
      let ir1 := prog.ir1
      let baseTmpl := slotTemplate ir1.entryPc regs rodata stack heap input rodataVaddr writable
      let template := { baseTmpl with mem := { baseTmpl.mem with extRegions := exts } }
      let env : Trjitt.Ir.SlotSpecialize.SlotEnv := {
        template
        marks := { regs := zeroByteArray 16, stack := zeroByteArray stack.size,
                   heap := zeroByteArray heap.size, input := mask, ext := extMasks }
        maxSteps := maxSteps.toNat
        maxForks := 0 }
      let host : SvmSyscalls.SyscallCfg :=
        { vm := ir1.cfg, extHostBase := hostBases exts, sysvars := parseSysvars sysvars sysvars.size 0 [] }
      let M := Trjitt.Ir.SlotSpec.SysModel.only (slotAllow flags (!cpiMask.isEmpty))
        (Trjitt.Ir.SlotSpec.hostModel host cpiMask)
      let allow := if flags &&& 16 != 0 then slotAllow flags false else fun _ => false
      let plans := prog.prepared.bind fun pp => do
        let plan := Trjitt.Ir.SlotSpecFast.planPrepared pp host allow M
        let first ← plan env maxLog.toNat
        if flags &&& 128 != 0 then
          if let some limit := nearLeader ir1 first.1.resumePc first.1.steps then
            if let some alt := plan { env with maxSteps := limit } maxLog.toNat then
              if alt.1.steps == limit && ir1.isLeader alt.1.resumePc then return alt
        return first
      match plans with
      | none =>
        let info : Array UInt64 := #[
          0, 0, ir1.entryPc.toUInt64, 0, ir1.numSlots.toUInt64, 0, 0] ++
          (Array.range 11).map (fun i => template.regs[i]!)
        (info, (ByteArray.empty, ByteArray.empty), prog.lazyIr)
      | some (sp, log, nCalls) =>
        let patchBlob := encodeSparseFastPlan sp
        let resumeLazy : PackedIrProg :=
          { prog.lazyIr with entryPc := sp.resumePc, leaders := prog.lazyIr.leaders.set sp.resumePc }
        let info : Array UInt64 := #[
          1, sp.steps.toUInt64, sp.resumePc.toUInt64, sp.cuCost.toUInt64,
          ir1.numSlots.toUInt64, nCalls.toUInt64, sp.regPatches.size.toUInt64] ++ sp.baseRegs
        (info, (patchBlob, log), resumeLazy)

/-! ## 8-lane AVX-512 lockstep backend (`Trjitt.Backend.X64Simd8Emit`) -/

/-- `trjitt_host_compile_simd8` backing export: verify `code` under the given `AgaveConfig` and
    compile it to the 8-lane image. Empty registry tables leave `code` as given; otherwise
    `v0..v2` calls are resolved first, as in `compileCodeWithRegistriesCAbiPreset`.
    Returns `(status, image)`. -/
@[export trjitt_cabi_compile_simd8]
def compileSimd8CAbi (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (syscallKeys funcKeysAndPcs : ByteArray) : UInt64 × ByteArray :=
  match Version.ofFlags sbpfVer with
  | none => (((-2 : Int64)).toUInt64, ByteArray.empty)
  | some ver =>
    let text :=
      if syscallKeys.isEmpty && funcKeysAndPcs.isEmpty then code
      else Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code
    let cfg := mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
    match verifyProgramWithConfig ver text startPc.toNat cfg with
    | .error e => ((verifyErrorToCode e).toUInt64, ByteArray.empty)
    | .ok p => (0, Trjitt.Backend.X64Simd8Emit.compile p)

/-- `trjitt_host_compile_simd8_elf` backing export: parse and relocate the ELF, verify `.text`
    and compile it to the 8-lane image. Returns `#[status, version, entry_pc, rodata_vaddr]`,
    the image and the relocated read-only data. -/
@[export trjitt_cabi_compile_simd8_elf]
def compileSimd8ElfCAbi (elf : ByteArray) : Array UInt64 × (ByteArray × ByteArray) :=
  compileElfUsing
    (fun ver cfg text entry _ =>
      (verifyProgramWithConfig ver text entry cfg).map Trjitt.Backend.X64Simd8Emit.compile)
    elf 2

/-! ## Kept paths (`Trjitt.Decompile.FissionTapeCheck`) -/

/-- `trjitt_certify_program` backing export: a program as the certificate checker has it. -/
@[export trjitt_cabi_certify_program]
def certifyProgramCAbi (elf : ByteArray) : Option Trjitt.Decompile.FissionCert.Prog :=
  (Trjitt.Decompile.FissionCert.progOf elf).toOption

/-- `trjitt_certify_fission_tape` backing export. What a 1 means is `certifyWords_sound`
    (`Trjitt/Decompile/FissionTapeSound.lean`). -/
@[export trjitt_cabi_certify_fission_tape]
def certifyFissionTapeCAbi (programs : Array Trjitt.Decompile.FissionCert.Prog) (words : ByteArray) : UInt32 :=
  Trjitt.Decompile.FissionCert.certifyWords programs words

/-- `trjitt_lower_tapes` backing export: tapes as checked code, compiled without the optimizer. What the code does is `x64_paths_run` and
    `arm64_paths_run` (`Trjitt/Decompile/TapeMachine.lean`). -/
@[export trjitt_cabi_lower_tapes]
def lowerTapesCAbi (programs : Array Trjitt.Decompile.FissionCert.Prog) (words : ByteArray) (arch : UInt32) : ByteArray :=
  Trjitt.Decompile.TapeCode.lowerTapesWords (Trjitt.Decompile.TapeCode.nativeOf .full arch) programs words

/-- `trjitt_certify_account_roles` backing export. What the roles mean is `certified_shift` and
    `accountRole_sound` (`Trjitt/Decompile/ShiftCert.lean`). -/
@[export trjitt_cabi_certify_account_roles]
def certifyAccountRolesCAbi (programs : Array Trjitt.Decompile.FissionCert.Prog) (words : ByteArray) : ByteArray :=
  Trjitt.Decompile.FissionCert.accountRolesWords programs words

/-- `trjitt_certify_footprint` backing export: what an accepted tape reads, and which words it follows. What that is good for is `take_sound` and
    `certified_take` (`Trjitt/Decompile/PathTakeSound.lean`). -/
@[export trjitt_cabi_certify_footprint]
def certifyFootprintCAbi (programs : Array Trjitt.Decompile.FissionCert.Prog) (words : ByteArray) : ByteArray :=
  Trjitt.Decompile.FissionCert.footprintWords programs words

/-- `trjitt_certify_delta_lens` backing export: proved per-account `[lam_lo, lam_hi]`,
    arbitrary-offset `u64` data rooms `[(off, lo, hi)]`, and 64-bit `(reads, writes)` chunk masks
    (`Trjitt/Decompile/DeltaLensExtract.lean` & `DeltaLensExport.lean`:
    `decodeAcctLens_ok_hostTake_sound`, `certifyDeltaLensWords_sound`). -/
@[export trjitt_cabi_certify_delta_lens]
def certifyDeltaLensCAbi (programs : Array Trjitt.Decompile.FissionCert.Prog)
    (words : ByteArray) (runWords : ByteArray) : ByteArray :=
  Trjitt.Decompile.DeltaLens.certifyDeltaLensWords programs words runWords

/-! ## 128-bit helpers (`Trjitt.Decompile.Udiv128Host`, `Trjitt.Decompile.Udiv128Code`) -/

/-- `trjitt_host_scan_intrinsics` backing export. What a record means is `intrinsics_sound`. -/
@[export trjitt_cabi_scan_intrinsics]
def scanIntrinsicsCAbi (program : Trjitt.Decompile.FissionCert.Prog) : ByteArray :=
  Trjitt.Decompile.Udiv128.intrinsicsWords program.p

/-- `trjitt_certify_intrinsic` and `trjitt_certify_intrinsic_cost` backing export: a record, which means `intrinsicAt_sound`, and the words of its
cost (`codeOf_sound`, `replay_intrinsic`). -/
@[export trjitt_cabi_certify_intrinsic]
def certifyIntrinsicCAbi (program : Trjitt.Decompile.FissionCert.Prog) (entry : UInt64) : ByteArray :=
  Trjitt.Decompile.Udiv128.intrinsicWords program.p entry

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
#trjitt_verify_axioms compileCodeWithRegistriesCAbi_v3_eq
#trjitt_verify_axioms verifyAndCompilePacked_ok_preserves_sbpf
#trjitt_verify_axioms compileCodeCAbi_ok_preserves_semantics
#trjitt_verify_axioms compileCodeWithConfigCAbi_ok_preserves_semantics
#trjitt_verify_axioms compileCodeWithRegistriesCAbi_ok_preserves_semantics
#trjitt_verify_axioms compileElfCAbi_ok_preserves_semantics

end Trjitt.CAbiExports
