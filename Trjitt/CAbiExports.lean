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
import Trjitt.Ir.DomWindowHoist
import Trjitt.Ir.DeadStoreAndCopyDce
import Trjitt.Ir.FusedPipeline
import Trjitt.Backend.MachPlan
import Trjitt.Backend.HostSim
import Trjitt.Backend.Arm64Emit
import Trjitt.Backend.X64Emit
import Trjitt.Backend.FastFinalize
import Trjitt.Backend.X64Lazy
import Trjitt.Backend.ArenaFinalize
import Trjitt.Backend.X64Simd8Emit
import Trjitt.Ir.SlotSpecialize
import Trjitt.Analysis.CAbi
import Trjitt.Decompile.FissionTapeCheck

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
  verified `PackedIr` optimizer → `buildMachPlan` → `Arm64Emit.compileArm64` / `X64Emit.compileX64`.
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

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO `bv_decide`,
ZERO `native_decide`.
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

/-- The host can choose either compilation policy on any invocation. Heat counts
    and other profile data never enter verification, optimization or execution. -/
inductive OptPreset where
  | full
  | quick
  deriving DecidableEq, Repr

def OptPreset.pass : OptPreset → VerifiedPackedPass packedSemantics.runFuel
  | .full => FusedPipeline.optimizePackedFusedFull
  | .quick => FusedPipeline.optimizePackedQuick

theorem OptPreset.numSlots_eq (preset : OptPreset) (p : PackedIrProg) :
    (preset.pass.run p).numSlots = p.numSlots := by
  cases preset
  · exact FusedPipeline.optimizePackedFusedFull_numSlots_eq p
  · exact FusedPipeline.optimizePackedQuick_numSlots_eq p

/-- The original C ABI defaults to full optimization. -/
abbrev cabiOptPass : VerifiedPackedPass packedSemantics.runFuel :=
  Trjitt.Ir.FusedPipeline.optimizePackedFusedFull

theorem cabiOptPass_numSlots_eq (p : PackedIrProg) :
    (cabiOptPass.run p).numSlots = p.numSlots :=
  Trjitt.Ir.FusedPipeline.optimizePackedFusedFull_numSlots_eq p

/-- Compile an optimized `PackedIrProg` + `MachPlan` to host native machine code
    (`1` = ARMv8-A via `Arm64Emit.compileArm64`, `2` = x86-64 via `X64Emit.compileX64`). -/
def compilePackedForArch (arch : UInt32) (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  if arch == 1 then (Arm64Emit.compileArm64 ir plan).code
  else if arch == 2 then (X64Emit.compileX64 ir plan).code
  else ByteArray.empty

/-- Native hosts consume only code. Do not allocate an artifact's PC offset map. -/
def compileBytesForArch (arch : UInt32) (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  if arch == 1 then FastFinalize.compileArm64BytesFast ir plan
  else if arch == 2 then FastFinalize.compileX64BytesFast ir plan
  else ByteArray.empty

@[csimp] theorem compilePackedForArch_eq_bytes :
    @compilePackedForArch = @compileBytesForArch := by
  funext arch ir plan
  unfold compilePackedForArch compileBytesForArch
  rw [FastFinalize.compileArm64Bytes_eq_fast, ← FastFinalize.compileX64Bytes_eq_fast]
  rfl

#trjitt_verify_axioms compilePackedForArch_eq_bytes

/-- Both policies share the ABI, emitter and PC-relative table convention.
    Quick x64 keeps long branches. The rel32 resolver has a proved fast implementation. -/
def compilePackedForArchWithPreset (preset : OptPreset) (arch : UInt32)
    (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  match preset with
  | .full => compilePackedForArch arch ir plan
  | .quick =>
    if arch == 2 then
      let (cb, offs) := X64Emit.compileX64Body ir plan
      X64Emit.applyX64Rel32Fixups cb offs (X64Emit.mkFixedTargets ir.numSlots).pcTable
    else compilePackedForArch arch ir plan

theorem quick_x64_eq_fast (ir : PackedIrProg) (plan : MachPlan) :
    compilePackedForArchWithPreset .quick 2 ir plan =
      let (cb, offs) := X64Emit.compileX64Body ir plan
      FastFinalize.applyX64Rel32FixupsFast cb offs (X64Emit.mkFixedTargets ir.numSlots).pcTable := by
  rw [← FastFinalize.applyX64Rel32Fixups_eq_fast]
  rfl

private def verifyAndCompileUsing
    (emit : OptPreset → UInt32 → PackedIrProg → MachPlan → ByteArray) (preset : OptPreset)
    (ver : Version) (cfg : AgaveConfig) (code : ByteArray)
    (entryPc : Nat) (arch : UInt32) : Except VerifyError ByteArray := do
  let ir0 ← FastFrontend.verifyAndLiftPacked ver cfg code entryPc
  let irOpt := preset.pass.run ir0
  let plan := buildMachPlan irOpt (FastFrontend.buildBlockBoundsCfg irOpt)
  return emit preset arch irOpt plan

/-- The hot partition is rebuilt from direct leaders. Keep just the
    three flags from the frontend partition and avoid its two arrays. -/
private def flagsLoop (ir : PackedIrProg) : Nat → Nat → Bool → Bool → Bool → Bool × Bool × Bool
  | 0, _, internal, sys, indirect => (internal, sys, indirect)
  | n+1, pc, internal, sys, indirect =>
    let tag := machSlotTag ir pc
    flagsLoop ir n (pc+1) (internal || tag == 15 || tag == 17)
      (sys || tag == 16) (indirect || tag == 17)

private theorem flagsLoop_eq (ir : PackedIrProg) :
    ∀ n pc starts ends a b c, flagsLoop ir n pc a b c =
      (FastFrontend.partitionBlocksAndFlagsLoop ir n pc starts ends a b c).2.2
  | 0, _, _, _, _, _, _ => rfl
  | n+1, pc, starts, ends, a, b, c => by
    rw [flagsLoop, FastFrontend.partitionBlocksAndFlagsLoop]
    dsimp only
    split
    all_goals exact flagsLoop_eq ir n (pc+1) _ _ _ _ _

private def x64Flags (ir : PackedIrProg) : CfgSummary :=
  let (internal, sys, indirect) := flagsLoop ir ir.numSlots 0 false false false
  { (default : CfgSummary) with
    hasInternalCalls := internal, hasSyscalls := sys, hasCallReg := indirect }

private theorem x64Flags_eq (ir : PackedIrProg) :
    buildMachPlan ir (x64Flags ir) = buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir) := by
  unfold x64Flags
  rw [flagsLoop_eq ir _ _ #[] #[]]
  rfl

private def emitFusedX64 (workers : Nat) (preset : OptPreset) (ir : PackedIrProg)
    (cfg : CfgSummary) : ByteArray :=
  let ((cb, offs), _) := X64Emit.compileX64FusedWithWorkers workers ir cfg
  let tid := (X64Emit.mkFixedTargets ir.numSlots).pcTable
  match preset with
  | .quick => X64Emit.applyX64Rel32Fixups cb offs tid
  | .full => FastFinalize.finalizeX64BytesFast cb offs tid

private def emitOptimized (preset : OptPreset) (arch : UInt32) (ir : PackedIrProg) : ByteArray :=
  compilePackedForArchWithPreset preset arch ir
    (buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir))

private def emitOptimizedFast (preset : OptPreset) (arch : UInt32) (ir : PackedIrProg) : ByteArray :=
  if arch == 2 then emitFusedX64 1 preset ir (x64Flags ir)
  else compilePackedForArchWithPreset preset arch ir (buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir))

@[csimp] private theorem emitOptimized_eq : @emitOptimized = @emitOptimizedFast := by
  funext preset arch ir
  unfold emitOptimized emitOptimizedFast
  split
  · rename_i h
    have ha : arch = 2 := beq_iff_eq.mp h
    subst arch
    unfold emitFusedX64
    rw [X64Emit.compileX64FusedWithWorkers_eq, x64Flags_eq]
    cases preset with
    | quick => rfl
    | full =>
      change X64Emit.compileX64Bytes ir (buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)) = _
      rw [FastFinalize.compileX64Bytes_eq_fast]
      rfl
  · rfl

#trjitt_verify_axioms emitOptimized_eq

def verifyAndCompilePackedWithPreset (preset : OptPreset)
    (ver : Version) (cfg : AgaveConfig) (code : ByteArray)
    (entryPc : Nat) (arch : UInt32) : Except VerifyError ByteArray := do
  let ir0 ← FastFrontend.verifyAndLiftPacked ver cfg code entryPc
  let irOpt := preset.pass.run ir0
  return emitOptimized preset arch irOpt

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

/-- `lean_svm_jit_compile_code()` backing export.
    `arch = 1` → ARMv8-A (`Arm64Emit.compileArm64`), `arch = 2` → SysV x86-64 (`X64Emit.compileX64`).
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
      if bytes.isEmpty then (((-7 : Int64)).toUInt64, ByteArray.empty)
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
      if bytes.isEmpty then (((-7 : Int64)).toUInt64, ByteArray.empty)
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
        if bytes.isEmpty then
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

/-- Keep the normal single-image compiler as the serial reference.
Only the hot layout changes. Both finalizers use the existing fixups. -/
def compileParallel (workers : Nat) (preset : OptPreset) (arch : UInt32)
    (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  if arch == 1 then
    let (cb, offs) := Arm64Emit.compileArm64BodyWithWorkers workers ir plan
    Arm64Emit.applyArm64Fixups cb offs
  else if arch == 2 then
    let ((cb, offs), _) := X64Emit.compileX64LayoutWithWorkers workers ir plan
    let tid := (X64Emit.mkFixedTargets ir.numSlots).pcTable
    match preset with
    | .quick => X64Emit.applyX64Rel32Fixups cb offs tid
    | .full => FastFinalize.finalizeX64BytesFast cb offs tid
  else ByteArray.empty

theorem emitFusedX64_eq_parallel (workers : Nat) (preset : OptPreset) (ir : PackedIrProg) :
    emitFusedX64 workers preset ir (x64Flags ir) =
      compileParallel workers preset 2 ir
        (buildMachPlanWithWorkers workers ir (FastFrontend.buildBlockBoundsCfg ir)) := by
  unfold emitFusedX64
  rw [X64Emit.compileX64FusedWithWorkers_eq, x64Flags_eq, buildMachPlanWithWorkers_eq]
  rfl

#trjitt_verify_axioms emitFusedX64_eq_parallel

/-- Small inputs use the serial entry point. Larger x86 contracts stream
    slices in the emission workers. ARM retains its shared machine plan. -/
def verifyAndCompilePackedWithWorkers (workers : Nat) (preset : OptPreset)
    (ver : Version) (cfg : AgaveConfig) (code : ByteArray)
    (entryPc : Nat) (arch : UInt32) : Except VerifyError ByteArray := do
  if workers ≤ 1 || code.size < 2048 * 8 then
    verifyAndCompilePackedWithPreset preset ver cfg code entryPc arch
  else
    let ir0 ← FastFrontend.verifyAndLiftPacked ver cfg code entryPc
    let irOpt := preset.pass.run ir0
    if irOpt.numSlots < 2048 then
      return emitOptimized preset arch irOpt
    else if arch == 2 then
      return emitFusedX64 workers preset irOpt (x64Flags irOpt)
    else
      let plan := buildMachPlanWithWorkers workers irOpt (FastFrontend.buildBlockBoundsCfg irOpt)
      return compileParallel workers preset arch irOpt plan

@[export trjitt_cabi_compile_code_preset_workers]
def compileCodeCAbiPresetWorkers (workers : UInt32) (preset : OptPreset)
    (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32) (arch : UInt32) :
    UInt64 × ByteArray :=
  match Version.ofFlags sbpfVer with
  | none => (((-2 : Int64)).toUInt64, ByteArray.empty)
  | some ver =>
    match verifyAndCompilePackedWithWorkers workers.toNat preset ver (AgaveConfig.forVersion ver)
        code startPc.toNat arch with
    | .error e => ((verifyErrorToCode e).toUInt64, ByteArray.empty)
    | .ok bytes =>
      if bytes.isEmpty then (((-7 : Int64)).toUInt64, ByteArray.empty)
      else (0, bytes)

@[export trjitt_cabi_compile_code_with_config_preset_workers]
def compileCodeWithConfigCAbiPresetWorkers (workers : UInt32) (preset : OptPreset)
    (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32) (arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8) :
    UInt64 × ByteArray :=
  match Version.ofFlags sbpfVer with
  | none => (((-2 : Int64)).toUInt64, ByteArray.empty)
  | some ver =>
    let cfg := mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
    match verifyAndCompilePackedWithWorkers workers.toNat preset ver cfg code startPc.toNat arch with
    | .error e => ((verifyErrorToCode e).toUInt64, ByteArray.empty)
    | .ok bytes =>
      if bytes.isEmpty then (((-7 : Int64)).toUInt64, ByteArray.empty)
      else (0, bytes)

@[export trjitt_cabi_compile_code_with_registries_preset_workers]
def compileCodeWithRegistriesCAbiPresetWorkers (workers : UInt32) (preset : OptPreset)
    (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32) (arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (syscallKeys funcKeysAndPcs : ByteArray) :
    UInt64 × ByteArray :=
  match Version.ofFlags sbpfVer with
  | none => (((-2 : Int64)).toUInt64, ByteArray.empty)
  | some ver =>
    let resolved := Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code
    compileCodeWithConfigCAbiPresetWorkers workers preset resolved startPc sbpfVer arch
      textVaddr maxCallDepth stackFrameSize enableStackFrameGaps

/-- Host-configurable dual-registry `Lazy`/`Compact` preparation (`trjitt_host_compile_with_registries`
    with `TRJITT_HOST_FLAG_LAZY` / `TRJITT_HOST_FLAG_COMPACT`), resolving `v0..v2` calls via
    `Trjitt.LegacyRegistry.resolveLegacyCalls` and honoring explicit `AgaveConfig`. -/
@[export trjitt_lazy_prepare_host]
def prepareLazyHost
    (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (syscallKeys funcKeysAndPcs : ByteArray) :
    Array UInt64 × PackedIrProg × ByteArray :=
  let fail := fun (rc : Int64) => (#[rc.toUInt64], (default : PackedIrProg), ByteArray.empty)
  match Version.ofFlags sbpfVer with
  | none => fail (-2)
  | some ver =>
    let resolved := Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code
    let cfg := mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
    match X64Lazy.verify ver cfg resolved startPc.toNat with
    | .error e => fail (verifyErrorToCode e)
    | .ok ir =>
      if ir.numSlots >= 0xffffff00 then fail (-8)
      else (#[0, versionToUInt64 ver, startPc, 0, ir.numSlots.toUInt64,
          (Trjitt.FrameUse.frameUse ver resolved).toUInt64],
        ir, ByteArray.empty)

abbrev ElfResult := Array UInt64 × ByteArray × ByteArray
abbrev CompileItem := ByteArray × OptPreset

def compileElfParallel (workers : Nat) (preset : OptPreset) (elf : ByteArray)
    (arch : UInt32) : ElfResult :=
  if workers ≤ 1 then compileElfCAbiPreset preset elf arch
  else compileElfUsing (verifyAndCompilePackedWithWorkers workers preset) elf arch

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

private theorem compileElfParallel_one (preset : OptPreset) (elf : ByteArray) (arch : UInt32) :
    compileElfParallel 1 preset elf arch = compileElfCAbiPreset preset elf arch := rfl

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

theorem compileBatch_ordered (items : Array CompileItem) (arch : UInt32) (totalWorkers : Nat)
    (h : items.size ≠ 1) (hle : totalWorkers < items.size ∨ items.size = 0 ∨ totalWorkers ≤ 1) :
    compileBatch items arch totalWorkers =
      items.map (fun (elf, preset) => compileElfCAbiPreset preset elf arch) := by
  rw [compileBatch_eq]
  have hbp : batchPerItemWorkers items.size totalWorkers = 1 := by
    unfold batchPerItemWorkers
    rcases hle with hlt | h0 | hw1
    · by_cases hw : totalWorkers ≤ 1
      · simp [hw]
      · have hb : (decide (totalWorkers ≤ 1) || items.size == 0) = false := by
          have hz : items.size ≠ 0 := by omega
          simp [hw, beq_false_of_ne hz]
        rw [hb]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.div_eq_of_lt hlt]
        rfl
    · simp [h0]
    · simp [hw1]
  rw [hbp]
  rfl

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

/-- Every `VerifyError` maps to a strictly negative signed 64-bit C ABI status code (`≠ 0`). -/
theorem verifyErrorToCode_ne_zero (e : VerifyError) :
    (verifyErrorToCode e).toUInt64 ≠ 0 := by
  cases e <;> simp only [verifyErrorToCode] <;> decide

/-- Every `VerifyError` maps to a negative `Int64` (`< 0`). -/
theorem verifyErrorToCode_lt_zero (e : VerifyError) :
    verifyErrorToCode e < 0 := by
  cases e <;> simp only [verifyErrorToCode] <;> decide

/-- Exact `numSlots` equality for `verifyProgramWithConfig`. -/
theorem verifyProgramWithConfig_numSlots_eq (ver : Version) (text : ByteArray) (entryPc : Nat)
    (cfg : AgaveConfig) (prog : VerifiedProgram)
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog) :
    prog.numSlots = text.size / 8 := by
  dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoopWithMode ver text (text.size / 8) 0
      (Array.replicate (text.size / 8) none) ver.staticSyscalls with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    cases hmk : verifyMarkLeadersLoopWithMode (text.size / 8) insns ver.staticSyscalls (text.size / 8) 0
        (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp; rfl

/-- Exact `entryPc` equality for `verifyProgramWithConfig`. -/
theorem verifyProgramWithConfig_entryPc_eq (ver : Version) (text : ByteArray) (entryPc : Nat)
    (cfg : AgaveConfig) (prog : VerifiedProgram)
    (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog) :
    prog.entryPc = entryPc := by
  dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoopWithMode ver text (text.size / 8) 0
      (Array.replicate (text.size / 8) none) ver.staticSyscalls with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    cases hmk : verifyMarkLeadersLoopWithMode (text.size / 8) insns ver.staticSyscalls (text.size / 8) 0
        (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp; rfl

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
      bytes = compilePackedForArchWithPreset preset arch irOpt plan ∧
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
      bytes = compilePackedForArch arch irOpt plan ∧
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
      bytes = compilePackedForArchWithPreset .quick arch irOpt plan ∧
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
        compilePackedForArchWithPreset preset arch irOpt plan ∧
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
      have hne : bytes.isEmpty = false := by
        cases hem : bytes.isEmpty with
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
        compilePackedForArch arch irOpt plan ∧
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
        compilePackedForArchWithPreset preset arch irOpt plan ∧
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
      have hne : bytes.isEmpty = false := by
        cases hem : bytes.isEmpty with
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
        compilePackedForArch arch irOpt plan ∧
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
        compilePackedForArchWithPreset preset arch irOpt plan ∧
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
        compilePackedForArch arch irOpt plan ∧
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
      (compileElfCAbiPreset preset elf arch).2.1 = compilePackedForArchWithPreset preset arch irOpt plan ∧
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
        have hne : bytes.isEmpty = false := by
          cases hem : bytes.isEmpty with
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
      (compileElfCAbi elf arch).2.1 = compilePackedForArch arch irOpt plan ∧
      (∀ (sys : SyscallHandler), SyscallPcWf sys →
        ∀ (fuel : Nat) (st : VmState), EntryState ir0 st →
          OutcomeObsEq (packedSemantics.runFuel irOpt sys fuel st)
            (Sbpf.runFuel prog sys fuel st)) :=
  compileElfCAbiPreset_ok_preserves_semantics .full elf arch hslots hOk

/-! ## Per-slot partial evaluation (`trjitt_host_specialize_for_slot`) -/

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

/-- Verify and lift `code`, specialize it for the slot environment, run the full verified
    pipeline on the residual and emit native code.
    Result: `(#[certified, prefixSteps, keptSlots, pathSlots, numSlots], (status, code))`.
    `mask` marks the per-call input bytes (non-zero = unknown) and must be as long as `input`. -/
@[export trjitt_cabi_specialize_for_slot]
def specializeForSlotCAbi (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32) (arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (regs rodata stack heap input mask : ByteArray) (rodataVaddr : UInt64) (writable : UInt8)
    (maxSteps : UInt32) : Array UInt64 × (UInt64 × ByteArray) :=
  let fail := fun (rc : Int64) => ((#[] : Array UInt64), (rc.toUInt64, ByteArray.empty))
  match Version.ofFlags sbpfVer with
  | none => fail (-2)
  | some ver =>
    if mask.size != input.size || regs.size != 88 then fail (-1)
    else
      let cfg := mkAgaveConfig textVaddr maxCallDepth stackFrameSize enableStackFrameGaps
      match FastFrontend.verifyAndLiftPacked ver cfg code startPc.toNat with
      | .error e => fail (verifyErrorToCode e)
      | .ok ir0 =>
        let env : Trjitt.Ir.SlotSpecialize.SlotEnv := {
          template := slotTemplate startPc.toNat regs rodata stack heap input rodataVaddr writable
          marks := { regs := zeroByteArray 16, stack := zeroByteArray stack.size,
                     heap := zeroByteArray heap.size, input := mask }
          maxSteps := maxSteps.toNat }
        -- Reduce the landing set first, on the unmodified program where that pass applies:
        -- the residual no longer agrees with its raw text, so the pass would skip it later
        -- and the optimizer would treat every block start as an indirect landing.
        let ir1 := DirectEntries.specialize.run ir0
        let res := Trjitt.Ir.SlotSpecialize.specialize Trjitt.Ir.SlotSpec.SysModel.stop env ir1
        -- Native code needs the standard landing set: use the residual only when it keeps no
        -- indirect call, otherwise compile the unspecialized program.
        let res := if res.callxFree then res else { res with prog := ir1, certified := false }
        let irOpt := OptPreset.full.pass.run res.prog
        let bytes := compilePackedForArchWithPreset .full arch irOpt
          (buildMachPlan irOpt (FastFrontend.buildBlockBoundsCfg irOpt))
        let info : Array UInt64 := #[
          (if res.certified then 1 else 0), res.steps.toUInt64,
          (countKept res.keep ir0.numSlots 0).toUInt64, (countKept res.path ir0.numSlots 0).toUInt64,
          ir0.numSlots.toUInt64]
        if bytes.isEmpty then (info, (((-7 : Int64)).toUInt64, ByteArray.empty))
        else (info, (0, bytes))

/-- Snapshot-resume specialization (`trjitt_host_specialize_resume`). Bit 0 of `flags` says the
    host's `sol_memcpy_`, `sol_memmove_`, `sol_memset_`, `sol_memcmp_` and logging syscalls
    behave as `solanaBuiltinSyscallHandler` does when they continue; the prefix then steps
    through them. Result: `(info, (stack, heap), (status, code))` with
    `info = #[ok, skippedSteps, resumePc, residualPrefixSteps, keptSlots, totalSlots, cpiFree,
    syscallFree, r0 .. r10]`. When `ok = 0` the code is the unspecialized program entered at
    `startPc` and the snapshot is the template's. -/
@[export trjitt_cabi_specialize_resume]
def specializeResumeCAbi (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32) (arch : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32) (enableStackFrameGaps : UInt8)
    (regs rodata stack heap input mask : ByteArray) (rodataVaddr : UInt64) (writable : UInt8)
    (maxSteps : UInt32) (flags : UInt32) :
    Array UInt64 × (ByteArray × ByteArray) × (UInt64 × ByteArray) :=
  let fail := fun (rc : Int64) =>
    ((#[] : Array UInt64), (ByteArray.empty, ByteArray.empty), (rc.toUInt64, ByteArray.empty))
  match Version.ofFlags sbpfVer with
  | none => fail (-2)
  | some ver =>
    if mask.size != input.size || regs.size != 88 then fail (-1)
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
          maxForks := 1024 }
        let M : Trjitt.Ir.SlotSpec.SysModel :=
          if flags &&& 1 != 0 then Trjitt.Ir.SlotSpec.builtinModel { vm := cfg }
          else Trjitt.Ir.SlotSpec.SysModel.stop
        let ir1 := DirectEntries.specialize.run ir0
        let rs := Trjitt.Ir.SlotSpecialize.specializeResume M env ir1
        let prog := if rs.ok then rs.spec.prog else ir1
        let snap := if rs.ok then rs.state else template
        let facts := Trjitt.Ir.SlotSpecialize.residualFacts rs.spec rs.steps
        let irOpt := OptPreset.full.pass.run prog
        let bytes := compilePackedForArchWithPreset .full arch irOpt
          (buildMachPlan irOpt (FastFrontend.buildBlockBoundsCfg irOpt))
        let b (x : Bool) : UInt64 := if x then 1 else 0
        let info : Array UInt64 := #[
          b rs.ok, (if rs.ok then rs.steps else 0).toUInt64, snap.pc.toUInt64,
          (if rs.ok then rs.spec.steps else 0).toUInt64,
          (countKept rs.spec.keep ir0.numSlots 0).toUInt64, ir0.numSlots.toUInt64,
          b (rs.ok && facts.cpiFree), b (rs.ok && facts.syscallFree)] ++
          (Array.range 11).map (fun i => snap.regs[i]!)
        if bytes.isEmpty then
          (info, (snap.mem.stack.data, snap.mem.heap.data), (((-7 : Int64)).toUInt64, ByteArray.empty))
        else (info, (snap.mem.stack.data, snap.mem.heap.data), (0, bytes))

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

/-- `trjitt_certify_fission_tape` backing export. What a 1 means is `certifyWords_sound`
    (`Trjitt/Decompile/FissionTapeSound.lean`). -/
@[export trjitt_cabi_certify_fission_tape]
def certifyFissionTapeCAbi (elfs : Array ByteArray) (words : ByteArray) : UInt32 :=
  Trjitt.Decompile.FissionCert.certifyWords elfs words

#trjitt_verify_axioms OptPreset.numSlots_eq
#trjitt_verify_axioms quick_x64_eq_fast
#trjitt_verify_axioms verifyAndCompilePackedWithPreset_ok_preserves_sbpf
#trjitt_verify_axioms verifyAndCompilePackedQuick_ok_preserves_sbpf
#trjitt_verify_axioms compileCodeCAbiPreset_ok_preserves_semantics
#trjitt_verify_axioms compileCodeWithConfigCAbiPreset_ok_preserves_semantics
#trjitt_verify_axioms compileCodeWithRegistriesCAbiPreset_ok_preserves_semantics
#trjitt_verify_axioms compileElfCAbiPreset_ok_preserves_semantics
#trjitt_verify_axioms abiVersion_exact
#trjitt_verify_axioms verifyErrorToCode_ne_zero
#trjitt_verify_axioms verifyErrorToCode_lt_zero
#trjitt_verify_axioms verifyProgramWithConfig_numSlots_eq
#trjitt_verify_axioms verifyProgramWithConfig_entryPc_eq
#trjitt_verify_axioms verifySbpfCAbi_zero_iff
#trjitt_verify_axioms compileCodeWithRegistriesCAbi_v3_eq
#trjitt_verify_axioms verifyAndCompilePacked_ok_preserves_sbpf
#trjitt_verify_axioms compileCodeCAbi_ok_preserves_semantics
#trjitt_verify_axioms compileCodeWithConfigCAbi_ok_preserves_semantics
#trjitt_verify_axioms compileCodeWithRegistriesCAbi_ok_preserves_semantics
#trjitt_verify_axioms compileElfCAbi_ok_preserves_semantics

end Trjitt.CAbiExports
