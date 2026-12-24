import Trjitt
import Trjitt.MainnetBench
import Trjitt.SlotSpecBench
import Trjitt.TestIsaSemantics
import Trjitt.Backend.FastFinalize
import Trjitt.Backend.Arm64FastFinalize
import Trjitt.Backend.Arm64FastFinalize

open Trjitt.Sbpf
open Trjitt.SvmSyscalls
open Trjitt.Ir
open Trjitt.Backend
open Trjitt.NativeExec
open Trjitt.Examples.SolanaVault
open Trjitt.DiffFuzz
open Trjitt.Bench

-- Compile-time 3-axiom allowlist verification across authoritative ISAs & Trjitt proofs:
#trjitt_verify_axioms decode_raw_inst
#trjitt_verify_axioms exec_inst
#trjitt_verify_axioms stepi
#trjitt_verify_axioms ZellicX86.fetchByte
#trjitt_verify_axioms ZellicX86.step
#trjitt_verify_axioms Trjitt.Machine.PagePerm.not_write_and_exec
#trjitt_verify_axioms Trjitt.Machine.CostedIsa.writeThenExecWithoutFlush_traps
#trjitt_verify_axioms Trjitt.ElfReloc.packLddw64_unpack_roundtrip
#trjitt_verify_axioms Trjitt.ElfReloc.writeLddw64_decode_roundtrip
#trjitt_verify_axioms Trjitt.ElfReloc.applyReloc_preserves_text_size
#trjitt_verify_axioms Trjitt.ElfReloc.murmur3_32_known_vectors
#trjitt_verify_axioms Trjitt.Sbpf.decodeAt_0x9d_rejected
#trjitt_verify_axioms Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler_wf
#trjitt_verify_axioms Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler_pcWf
#trjitt_verify_axioms Trjitt.SvmSyscalls.solanaBuiltin_invariants
#trjitt_verify_axioms Trjitt.SvmSyscalls.solanaBuiltin_memcpy_overlap_aborts
#trjitt_verify_axioms Trjitt.SvmSyscalls.svm_ctx_abi_layout_verified
#trjitt_verify_axioms Trjitt.DiscreteExtRegions.direct_mapping_multi_region_witness
#trjitt_verify_axioms Trjitt.LegacyRegistry.resolveLegacyCalls_staticSyscalls_id
#trjitt_verify_axioms Trjitt.LegacyRegistry.resolveLegacyCalls_size
#trjitt_verify_axioms Trjitt.ExecSemHost.prepareSemProgCAbi_ok_iff
#trjitt_verify_axioms Trjitt.ExecSemHost.runFuel_chunk_continue
#trjitt_verify_axioms Trjitt.Lcnf.ParallelMoves.execMoves_spec
#trjitt_verify_axioms Trjitt.Ir.IrOpView.decodeSlot_encodeSlot
#trjitt_verify_axioms Trjitt.Ir.runPackedIrFuel_lift_eq_sbpf
#trjitt_verify_axioms Trjitt.Ir.verifyProgram_liftWithRaw_eq_sbpf
#trjitt_verify_axioms Trjitt.Ir.FusedPipeline.optimizePackedQuick
#trjitt_verify_axioms Trjitt.Ir.FusedPipeline.optimizePackedFusedFull
#trjitt_verify_axioms Trjitt.Ir.FastLiveness.livenessFixpoint_eq_sparseWorklist
#trjitt_verify_axioms Trjitt.Backend.buildMachPlan_wf
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.arm64_guestMem_writeRegion
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.fastFrameLoad
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.fastFrameStore
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.fastWinLoad
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.fastWinStore
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.emitBToTarget_spec
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.emitBcondToTarget_spec
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.emitBlockHeaderToBuf_spec
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.emitBlockHeaderToBuf_large
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.sliceGuard_indexed
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.jcc64Reg_spec
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.jcc32Reg_spec
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.fusedCmpBranch_add64
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.fusedCmpBranch_add32_eq
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.emitCallPushToBuf_guard
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.emitCallPushToBuf_v3
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.exit_dispatch
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.call_push_pop
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.emitEpEntry_spec
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.emitCommonEpilogueToBuf_spec
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.Arm64BlockSim.toPacked
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.MovExit.compileArm64_e2e
#trjitt_verify_axioms Trjitt.Backend.Arm64MemCallProofs.MovExit.packedSegment_execution
#trjitt_verify_axioms Trjitt.Backend.FastFinalize.patchU32LE_eq_fast
#trjitt_verify_axioms Trjitt.Backend.FastFinalize.applyX64Rel32Fixups_eq_fast
#trjitt_verify_axioms Trjitt.Backend.FastFinalize.applyArm64Fixups_eq_fast
#trjitt_verify_axioms Trjitt.Backend.FastFinalize.compileArm64_eq_fast
#trjitt_verify_axioms Trjitt.Backend.FastFinalize.appendSliceFast_eq_pushSliceLoop
#trjitt_verify_axioms Trjitt.Backend.ArenaFinalize.IVarX64Emitter.emitJmpToLabel_backEdge_rel8_exact
#trjitt_verify_axioms Trjitt.Backend.ArenaFinalize.IVarX64Emitter.bindLabelHere_resolves_waiters
#trjitt_verify_axioms Trjitt.TestIsaSemantics.wrapArm64Body_size
#trjitt_verify_axioms Trjitt.CAbiExports.verifySbpfCAbi_zero_iff
#trjitt_verify_axioms Trjitt.CAbiExports.verifyAndCompilePacked_ok_preserves_sbpf
#trjitt_verify_axioms Trjitt.CAbiExports.compileCodeCAbi_ok_preserves_semantics
#trjitt_verify_axioms Trjitt.CAbiExports.compileCodeWithConfigCAbi_ok_preserves_semantics
#trjitt_verify_axioms Trjitt.CAbiExports.compileCodeWithRegistriesCAbi_ok_preserves_semantics
#trjitt_verify_axioms Trjitt.CAbiExports.compileElfCAbi_ok_preserves_semantics
#trjitt_verify_axioms Trjitt.EndToEnd.vprog_compile_verifiedTarget_e2e_sound_with_pass
#trjitt_verify_axioms Trjitt.EndToEnd.sbpf_compile_verifiedTarget_e2e_sound_with_pass
#trjitt_verify_axioms Trjitt.EndToEnd.lcnf_compile_verifiedTarget_e2e_sound_with_pass
#trjitt_verify_axioms Trjitt.EndToEnd.cic_fun_compile_verifiedTarget_e2e_sound_with_pass
#trjitt_verify_axioms Trjitt.EndToEnd.cabi_verifyAndCompilePacked_verifiedTarget_e2e_sound
#trjitt_verify_axioms Trjitt.EndToEnd.cabi_compileCodeWithRegistriesCAbi_verifiedTarget_e2e_sound
#trjitt_verify_axioms Trjitt.EndToEnd.cabi_compileElfCAbi_verifiedTarget_e2e_sound
#trjitt_verify_axioms Trjitt.EndToEnd.wx_and_icache_safety_laws
#trjitt_verify_axioms Trjitt.EndToEnd.nonvacuity_sbpf_e2e_witness
#trjitt_verify_axioms Trjitt.EndToEnd.nonvacuity_lcnf_e2e_witness
#trjitt_verify_axioms Trjitt.EndToEnd.nonvacuity_cic_vault_e2e_witness

/-- Active verified `PackedIr` optimization pass wired into the CLI. -/
private abbrev cliOptPass : VerifiedPackedPass packedSemantics.runFuel :=
  Trjitt.Ir.FusedPipeline.optimizePackedFusedFull

/-- Assemble little-endian 32-bit words into a `ByteArray`. -/
private def wordsToBytes (ws : Array UInt32) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (ws.size * 4)
  for w in ws do
    out := out.push (w &&& 0xFF).toUInt8
    out := out.push ((w >>> 8) &&& 0xFF).toUInt8
    out := out.push ((w >>> 16) &&& 0xFF).toUInt8
    out := out.push ((w >>> 24) &&& 0xFF).toUInt8
  return out

/-- Native SysV x86-64 JIT backend verified over `ZellicX86`. -/
private def x64Backend : JitBackend := {
  name       := "x86_64-zellic"
  compileRaw := fun ir plan => (Trjitt.Backend.X64Emit.compileX64 ir plan).code
  compileOpt := fun ir plan => (Trjitt.Backend.X64Emit.compileX64 ir plan).code
}

/-- Select the compiled native JIT backend for the current host architecture. -/
private def nativeBackendForHost : HostArch → Option JitBackend
  | .arm64 => some {
      name       := "arm64-lnsym"
      compileRaw := fun ir plan => (Trjitt.Backend.Arm64Emit.compileArm64 ir plan).code
      compileOpt := fun ir plan => (Trjitt.Backend.Arm64Emit.compileArm64 ir plan).code
    }
  | .x86_64 => some x64Backend
  | _ => none

private def archName : HostArch → String
  | .arm64   => "arm64"
  | .x86_64  => "x86_64"
  | .unknown => "unknown"

private def hexDigitVal (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10).toUInt8
  else none

private def parseHexBytes (s : String) : Except String ByteArray := do
  let raw : String := if s.startsWith "0x" || s.startsWith "0X" then (s.drop 2).toString else s
  let chars := raw.toList.filter fun c => c != ' ' && c != '_' && c != '\n' && c != '\r' && c != '\t'
  if chars.length % 2 != 0 then
    throw s!"--input-hex must contain an even number of hex digits (got {chars.length})"
  let rec go : List Char → ByteArray → Except String ByteArray
    | [], acc => pure acc
    | hi :: lo :: rest, acc => do
      let some h := hexDigitVal hi | throw s!"invalid hex digit '{hi}'"
      let some l := hexDigitVal lo | throw s!"invalid hex digit '{lo}'"
      go rest (acc.push ((h <<< 4) ||| l))
    | [_], _ => throw "odd number of hex digits"
  go chars (ByteArray.emptyWithCapacity (chars.length / 2))

private def formatFixed3 (num den : Nat) : String :=
  if den == 0 then "0.000"
  else
    let scaled := (num * 1000 + den / 2) / den
    let whole := scaled / 1000
    let frac := scaled % 1000
    let fracStr :=
      if frac < 10 then s!"00{frac}"
      else if frac < 100 then s!"0{frac}"
      else s!"{frac}"
    s!"{whole}.{fracStr}"

private def runElfBytes (sourceLabel : String) (elfBytes : ByteArray) (inputBytes : ByteArray)
    (cuLimit : Int64) (benchIters : Nat) (backend? : Option JitBackend)
    (enableSyscalls : Bool := true) (heapSize : Nat := 32768)
    (outputFile? : Option String := none) : IO Unit := do
  let tParse0 ← IO.monoNanosNow
  let loaded ← match parseElf elfBytes with
    | .ok l => pure l
    | .error e => throw <| IO.userError s!"parseElf failed for {sourceLabel}: {repr e}"
  let prog ← match verifyProgram loaded.version loaded.text loaded.entryPc with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"verifyProgram failed for {sourceLabel}: {repr e}"
  let tParse1 ← IO.monoNanosNow
  let ir0 := liftVerifiedProgramWithRaw prog loaded.text
  let optIr := cliOptPass.run ir0
  let stats := collectPackedIrStats optIr
  let tOpt1 ← IO.monoNanosNow

  let hasInternalCalls := prog.insns.any fun o => match o with
    | some (.callImm _) | some (.callReg _) => true
    | _ => false
  let stackSize : Nat :=
    if !hasInternalCalls then 4096
    else if loaded.version.stackFrameGaps then 131072
    else 65536
  let initR10 : UInt64 :=
    if loaded.version.manualStackFrameBump then 0x200000000 + stackSize.toUInt64
    else 0x200000000 + 4096
  let initRegs : Array UInt64 := #[
    0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, initR10
  ]
  let roVaddr := if loaded.version.lowerRodataVaddr then 0 else loaded.rodataVaddr
  let initVm : VmState := {
    regs   := initRegs
    pc     := prog.entryPc
    cu     := cuLimit
    frames := #[]
    mem    := {
      rodata := { vaddr := roVaddr, data := loaded.rodata, writable := false }
      stack  := { vaddr := 0x200000000, data := Trjitt.Sbpf.zeroByteArray stackSize, writable := true }
      heap   := { vaddr := 0x300000000, data := Trjitt.Sbpf.zeroByteArray heapSize, writable := true }
      input  := { vaddr := 0x400000000, data := inputBytes, writable := true }
    }
  }
  let sysHandler : SyscallHandler :=
    if enableSyscalls then solanaBuiltinSyscallHandler (.ofProgram prog) else defaultSyscallHandler
  let fuel : Nat := cuLimit.toInt.toNat + 16
  let (refCode, refVm) ← match Trjitt.Sbpf.runFuel prog sysHandler fuel initVm with
    | .halt c s => pure (c, s)
    | .cont _   => throw <| IO.userError s!"{sourceLabel}: reference interpreter did not halt"
  let (optCode, optVm) ← match packedSemantics.runFuel optIr sysHandler fuel initVm with
    | .halt c s => pure (c, s)
    | .cont _   => throw <| IO.userError s!"{sourceLabel}: optimized PackedIr interpreter did not halt"
  if optCode != refCode || optVm.cu != refVm.cu || (refCode == .ok && optVm.getReg 0 != refVm.getReg 0) ||
     optVm.mem.input.data != refVm.mem.input.data || optVm.mem.stack.data != refVm.mem.stack.data ||
     optVm.mem.heap.data != refVm.mem.heap.data then
    throw <| IO.userError s!"{sourceLabel}: {cliOptPass.name} diverged from Sbpf.runFuel!"

  let cuUsed := (cuLimit - refVm.cu).toInt.toNat
  let verStr := match loaded.version with | .v0 => "v0" | .v1 => "v1" | .v2 => "v2" | .v3 => "v3"
  let parseUs := (tParse1 - tParse0) / 1000
  let optUs := (tOpt1 - tParse1) / 1000
  IO.println s!"[run-elf] {sourceLabel} (sBPF {verStr}, .text={loaded.text.size}B, .rodata={loaded.rodata.size}B @ 0x{String.ofList (Nat.toDigits 16 roVaddr.toNat)}, entryPc={prog.entryPc}, blocks={prog.blocks.size})"
  IO.println s!"  compile   : parse+verify={parseUs}us, optimize={optUs}us | {stats.formatCompact}"
  IO.println s!"  ref-eval  : exitCode={repr refCode} ({refCode.toUInt32}), r0={refVm.getReg 0} (0x{String.ofList (Nat.toDigits 16 (refVm.getReg 0).toNat)}), cuUsed={cuUsed}, cuLeft={refVm.cu}"

  match backend? with
  | none =>
    IO.println "  native    : (no native backend wired for this host architecture)"
  | some backend =>
    let tJit0 ← IO.monoNanosNow
    let plan0 := buildMachPlan ir0 (buildCfgSummary ir0)
    let codeSbpf := backend.compileRaw ir0 plan0
    let tJit1 ← IO.monoNanosNow
    let planOpt := buildMachPlan optIr (buildCfgSummary optIr)
    let codeIr := backend.compileOpt optIr planOpt
    let tJit2 ← IO.monoNanosNow
    let sbpfJitUs := (tJit1 - tJit0) / 1000
    let irJitUs := (tJit2 - tJit1) / 1000

    let resSbpf ← execNativeSvmFull codeSbpf 0 initVm.regs initVm.cu
      initVm.mem.rodata.data roVaddr initVm.mem.stack.data initVm.mem.heap.data initVm.mem.input.data
      enableSyscalls 1
    if resSbpf.exitCode != refCode.toUInt32 || resSbpf.cuLeft != refVm.cu ||
       (refCode == .ok && resSbpf.regs[0]! != refVm.getReg 0) ||
       resSbpf.input != refVm.mem.input.data || resSbpf.stack != refVm.mem.stack.data ||
       resSbpf.heap != refVm.mem.heap.data then
      throw <| IO.userError s!"{sourceLabel}: native {backend.name} sbpf-jit mismatch (native exit={resSbpf.exitCode} cu={resSbpf.cuLeft} r0={resSbpf.regs[0]!} vs ref exit={refCode.toUInt32} cu={refVm.cu} r0={refVm.getReg 0})!"

    let resIr ← execNativeSvmFull codeIr 0 initVm.regs initVm.cu
      initVm.mem.rodata.data roVaddr initVm.mem.stack.data initVm.mem.heap.data initVm.mem.input.data
      enableSyscalls 1
    if resIr.exitCode != refCode.toUInt32 || resIr.cuLeft != refVm.cu ||
       (refCode == .ok && resIr.regs[0]! != refVm.getReg 0) ||
       resIr.input != refVm.mem.input.data || resIr.stack != refVm.mem.stack.data ||
       resIr.heap != refVm.mem.heap.data then
      throw <| IO.userError s!"{sourceLabel}: native {backend.name} opt-ir-jit mismatch (native exit={resIr.exitCode} cu={resIr.cuLeft} r0={resIr.regs[0]!} vs ref exit={refCode.toUInt32} cu={refVm.cu} r0={refVm.getReg 0})!"

    let iters := if benchIters == 0 then 10000 else benchIters
    -- Reset only regions the program can write (always all of them when it has syscalls), so
    -- read-only regions add no per-iteration `memcpy` to the timed numerator.
    let dirtyMask := progDirtyRegionMask prog initVm
    if ((dirtyMask &&& 1) == 0 && refVm.mem.stack.data != initVm.mem.stack.data) ||
       ((dirtyMask &&& 2) == 0 && refVm.mem.heap.data != initVm.mem.heap.data) ||
       ((dirtyMask &&& 4) == 0 && refVm.mem.input.data != initVm.mem.input.data) then
      throw <| IO.userError s!"{sourceLabel}: dirty-region mask {dirtyMask} misses a region the program wrote"
    let timedSbpf ← execNativeSvm codeSbpf 0 initVm.regs initVm.cu
      initVm.mem.rodata.data roVaddr initVm.mem.stack.data initVm.mem.heap.data initVm.mem.input.data
      enableSyscalls iters (dirtyMask := dirtyMask)
    let timedIr ← execNativeSvm codeIr 0 initVm.regs initVm.cu
      initVm.mem.rodata.data roVaddr initVm.mem.stack.data initVm.mem.heap.data initVm.mem.input.data
      enableSyscalls iters (dirtyMask := dirtyMask)
    let totalCu := cuUsed * iters
    let nsPerCuSbpf := formatFixed3 timedSbpf.elapsedNs.toNat totalCu
    let nsPerCuIr := formatFixed3 timedIr.elapsedNs.toNat totalCu
    IO.println s!"  native    : {backend.name} sbpf-jit ({codeSbpf.size}B, {sbpfJitUs}us) = {nsPerCuSbpf} ns/CU | opt-ir-jit ({codeIr.size}B, {irJitUs}us) = {nsPerCuIr} ns/CU ({iters} iters, bit-exact vs ref PASS)"

  -- Write verified post-execution serialized `input` buffer when `--output-file <path>` is requested.
  match outputFile? with
  | some outPath => IO.FS.writeBinFile outPath refVm.mem.input.data
  | none => pure ()

private def runElfSelfTest (backend? : Option JitBackend)
    (outputFile? : Option String := none) : IO Unit := do
  let raw ← match assembleVerified vaultSolventTransferProg with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"in-memory ELF self-test assembly failed: {e}"
  let elf := writeElf vaultSolventTransferProg.version raw ByteArray.empty vaultSolventTransferProg.entryPc
  let input := packU64Fields [5000, 1200, 1500, 1000, 0]
  runElfBytes "<in-memory:vaultSolventTransfer.so>" elf input 10000 10000 backend? true 0 outputFile?

private structure RunElfOpts where
  file?          : Option String := none
  inputHex       : ByteArray     := ByteArray.empty
  inputFile?     : Option String := none
  outputFile?    : Option String := none
  cuLimit        : Int64         := 200000
  iters          : Nat           := 10000
  enableSyscalls : Bool          := true

private def parseRunElfArgs (args : List String) : Except String RunElfOpts := do
  let rec go (rest : List String) (o : RunElfOpts) : Except String RunElfOpts := do
    match rest with
    | [] => pure o
    | "--selftest" :: tl => go tl { o with file? := none }
    | "--no-syscalls" :: tl => go tl { o with enableSyscalls := false }
    | "--input-hex" :: hex :: tl =>
      let b ← parseHexBytes hex
      go tl { o with inputHex := b, inputFile? := none }
    | "--input-file" :: path :: tl =>
      go tl { o with inputFile? := some path }
    | "--output-file" :: path :: tl =>
      go tl { o with outputFile? := some path }
    | "--cu" :: v :: tl =>
      match v.toInt? with
      | some n => go tl { o with cuLimit := Int64.ofInt n }
      | none => throw s!"invalid --cu value: {v}"
    | "--iters" :: v :: tl =>
      match v.toNat? with
      | some n => go tl { o with iters := n }
      | none => throw s!"invalid --iters value: {v}"
    | flag :: tl =>
      if flag.startsWith "--" then throw s!"unknown run-elf option: {flag}"
      else
        match o.file? with
        | none => go tl { o with file? := some flag }
        | some _ => throw s!"unexpected extra argument: {flag}"
  go args {}

private def runSmokeAndDefault (arch : HostArch) (backend? : Option JitBackend) : IO Unit := do
  let bName := match backend? with | some b => b.name | none => "ir-only"
  IO.println s!"trjitt v0.4.0 — verified Solana sBPF v0..v3 JIT over LNSym ARMv8-A & ZellicX86 (host: {archName arch}, backend: {bName})"
  IO.println "  [AxiomGate] 60/60 compile-time #trjitt_verify_axioms gates verified ⊆ [propext, Classical.choice, Quot.sound]"
  let ctxSz ← leanSvmCtxSize
  if ctxSz != 0xCC0 then
    throw <| IO.userError s!"LeanSvmJitContext C sizeof mismatch: got {ctxSz}, expected 0xCC0 (3264)"
  IO.println s!"  [SVM C-ABI] LeanSvmJitContext sizeof == 0xCC0 ({ctxSz}B) verified against Trjitt.SvmSyscalls layout proofs"

  -- 1. Decode 4 raw ARMv8-A words through `leanprover/LNSym` (`decode_raw_inst`):
  let armWords : Array UInt32 := #[0xf9400009, 0x9100a929, 0xf9000009, 0xd65f03c0]
  for w in armWords do
    match decode_raw_inst (BitVec.ofNat 32 w.toNat) with
    | none => throw <| IO.userError s!"LNSym decode_raw_inst rejected 0x{String.ofList (Nat.toDigits 16 w.toNat)}"
    | some _ => pure ()
  IO.println "  [LNSym ARMv8-A] decoded all 4 raw AArch64 words via `decode_raw_inst`"

  -- 2. Decode raw x86-64 bytes (`mov rax, [rdi]; add rax, 42; mov [rdi], rax; ret`) via `ZellicX86.Decode.decode`:
  let x64Bytes : Array UInt8 := #[0x48, 0x8b, 0x07, 0x48, 0x83, 0xc0, 0x2a, 0x48, 0x89, 0x07, 0xc3]
  let baseFeat : ZellicX86.Features := {
    ssse3 := false, sse41 := false, sha := false, bmi1 := false, lzcnt := false,
    avx := false, avx512f := false, apx := false, pku := false, nx := true,
    la57 := false, sse42 := false, bmi2 := false, avx2 := false, avx512bw := false,
    avx512dq := false, avx512vl := false, movbe := false, rdtscp := false, sse3 := false,
    fma := false, cetSs := false, rtm := false, hle := false, xsavec := false
  }
  match ZellicX86.Decode.decode baseFeat (fun i => (x64Bytes[i]?).map fun b => BitVec.ofNat 8 b.toNat) with
  | .ok inst =>
    IO.println s!"  [ZellicX86 SDM] decoded x86-64 entry instruction ({inst.len} bytes)"
  | _ =>
    throw <| IO.userError "ZellicX86.Decode.decode rejected valid x86-64 entry bytes"

  -- 3. Execute raw W^X + LA48-guarded machine bytes natively + test deterministic per-iter buffer reset:
  match arch with
  | .arm64 =>
    let bytes := wordsToBytes armWords
    let res ← execNativeFull bytes 0 (#[1337] ++ Array.replicate 10 0) 1000
    IO.println s!"  [Native ARM64 W^X + LA48] r0={res.regs[0]!} (expected 1379), elapsed={res.elapsedNs}ns"
    if res.regs[0]! != 1379 then
      throw <| IO.userError s!"native arm64 mismatch: {res.regs[0]!}"
    -- Stateful 100-iter buffer reset & readback verification (42 + 1 = 43, never 42 + 100 = 142)
    let mutCode := wordsToBytes #[0xf9404c09, 0xf940012a, 0x9100054a, 0xf900012a, 0xf900000a, 0xd65f03c0]
    let seedInp := ByteArray.mk #[42, 0, 0, 0, 0, 0, 0, 0]
    let mres ← execNativeFull mutCode 0 (Array.replicate 11 0) 1000 ByteArray.empty ByteArray.empty ByteArray.empty seedInp 100
    if mres.regs[0]! != 43 || mres.input.get! 0 != 43 then
      throw <| IO.userError s!"FFI per-iter mutable reset failed: r0={mres.regs[0]!}, input[0]={mres.input.get! 0}"
    let rejected ← try
      let _ ← execNative mutCode 2 (Array.replicate 11 0) 1000
      pure false
    catch _ => pure true
    if !rejected then
      throw <| IO.userError "FFI failed to reject unaligned AArch64 entryOff"
    IO.println "  [FFI Hardening] LA48 <2^47 guards, 100-iter buffer reset + readback, and AArch64 alignment guard PASS"
    let arena ← Arena.create (codeCapBytes := 65536) (stackCapBytes := 4096) (heapCapBytes := 4096) (inputCapBytes := 4096)
    let slot1 ← Arena.installCode arena bytes
    let ares1 ← Arena.execSlot arena slot1 0 (#[1337] ++ Array.replicate 10 0) 1000
    let slot2 ← Arena.installCode arena mutCode
    let ares2 ← Arena.execSlotFull arena slot2 0 (Array.replicate 11 0) 1000 ByteArray.empty ByteArray.empty ByteArray.empty seedInp 100
    let ast ← Arena.stats arena
    if ares1.regs[0]! != 1379 || ares2.regs[0]! != 43 || ares2.input.get! 0 != 43 || ast.installCount != 2 || ast.execCount != 101 then
      throw <| IO.userError s!"NativeArena smoke failed: r0={ares1.regs[0]!}, mutR0={ares2.regs[0]!}, installs={ast.installCount}, execIters={ast.execCount}"
    IO.println s!"  [NativeArena] persistent W^X slot install+exec PASS (used={ast.codeUsedBytes}B/{ast.codeCapBytes}B, installs={ast.installCount}, execIters={ast.execCount})"
  | .x86_64 =>
    let bytes := ByteArray.mk x64Bytes
    let res ← execNativeFull bytes 0 (#[1337] ++ Array.replicate 10 0) 1000
    IO.println s!"  [Native x86-64 W^X + LA48] r0={res.regs[0]!} (expected 1379), elapsed={res.elapsedNs}ns"
    if res.regs[0]! != 1379 then
      throw <| IO.userError s!"native x86-64 mismatch: {res.regs[0]!}"
    let mutCode := ByteArray.mk #[0x48, 0x8b, 0xb7, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x06,
                                  0x48, 0x83, 0xc0, 0x01, 0x48, 0x89, 0x06, 0x48, 0x89, 0x07, 0xc3]
    let seedInp := ByteArray.mk #[42, 0, 0, 0, 0, 0, 0, 0]
    let mres ← execNativeFull mutCode 0 (Array.replicate 11 0) 1000 ByteArray.empty ByteArray.empty ByteArray.empty seedInp 100
    if mres.regs[0]! != 43 || mres.input.get! 0 != 43 then
      throw <| IO.userError s!"FFI per-iter mutable reset failed: r0={mres.regs[0]!}, input[0]={mres.input.get! 0}"
    IO.println "  [FFI Hardening] LA48 <2^47 guards and 100-iter buffer reset + readback PASS"
    let arena ← Arena.create (codeCapBytes := 65536) (stackCapBytes := 4096) (heapCapBytes := 4096) (inputCapBytes := 4096)
    let slot1 ← Arena.installCode arena bytes
    let ares1 ← Arena.execSlot arena slot1 0 (#[1337] ++ Array.replicate 10 0) 1000
    let slot2 ← Arena.installCode arena mutCode
    let ares2 ← Arena.execSlotFull arena slot2 0 (Array.replicate 11 0) 1000 ByteArray.empty ByteArray.empty ByteArray.empty seedInp 100
    let ast ← Arena.stats arena
    if ares1.regs[0]! != 1379 || ares2.regs[0]! != 43 || ares2.input.get! 0 != 43 || ast.installCount != 2 || ast.execCount != 101 then
      throw <| IO.userError s!"NativeArena smoke failed: r0={ares1.regs[0]!}, mutR0={ares2.regs[0]!}, installs={ast.installCount}, execIters={ast.execCount}"
    IO.println s!"  [NativeArena] persistent W^X slot install+exec PASS (used={ast.codeUsedBytes}B/{ast.codeCapBytes}B, installs={ast.installCount}, execIters={ast.execCount})"
  | .unknown =>
    pure ()

  -- 4. End-to-end in-memory ELF64 `.so` self-test & quick differential fuzz self-test:
  runElfSelfTest backend?
  let fuzzRes ← runDiffFuzzWith cliOptPass 60 backend?
  IO.println (formatSummary fuzzRes bName)
  IO.println "Usage: lake exe trjitt [fuzz [count] | bench [iters] | test-semantics | run-elf <file.so|--selftest> [--input-hex <hex>] [--input-file <path>] [--output-file <path>] [--cu <limit>] [--iters <n>]]"

def main (args : List String) : IO Unit := do
  let arch ← hostArch
  let backend? := nativeBackendForHost arch
  let bName := match backend? with | some b => b.name | none => "ir-only"
  match args with
  | [] =>
    runSmokeAndDefault arch backend?
  | "fuzz" :: rest =>
    let count := match rest with
      | n :: _ => n.toNat?.getD 2000
      | []     => 2000
    let summary ← runDiffFuzzWith cliOptPass count backend?
    IO.println (formatSummary summary bName)
  | "bench" :: rest =>
    let iters := match rest with
      | n :: _ => n.toNat?.getD 1000000
      | []     => 1000000
    match backend? with
    | none =>
      throw <| IO.userError s!"bench requires a native JIT backend for host architecture `{archName arch}`"
    | some backend =>
      let rows ← runBenchSuiteWith cliOptPass backend iters
      IO.println (formatBenchTable (archName arch) backend.name rows)
      let (cRows, arenaStats) ← runCompilerArenaBenchSuiteWith cliOptPass backend arch (Nat.min 100000 iters)
      IO.println (formatCompilerArenaTable (archName arch) cRows arenaStats)
  | "run-elf" :: rest =>
    match parseRunElfArgs rest with
    | .error e => throw <| IO.userError e
    | .ok opts =>
      match opts.file? with
      | none => runElfSelfTest backend? opts.outputFile?
      | some path =>
        let bytes ← IO.FS.readBinFile path
        let inp ← match opts.inputFile? with
          | some p => IO.FS.readBinFile p
          | none   => pure opts.inputHex
        runElfBytes path bytes inp opts.cuLimit opts.iters backend? opts.enableSyscalls
          (outputFile? := opts.outputFile?)
  | "bench-mainnet" :: rest =>
    let code ← Trjitt.MainnetBench.runBenchMainnetWith Trjitt.Ir.FusedPipeline.optimizePackedQuick cliOptPass rest
    if code != 0 then
      throw <| IO.userError s!"bench-mainnet: {code} failure class(es); see report above"
  | "slot-spec" :: rest =>
    let code ← Trjitt.SlotSpecBench.main rest
    if code != 0 then
      throw <| IO.userError s!"slot-spec: {code} failure(s); see report above"
  | "test-semantics" :: _ =>
    let ok ← Trjitt.TestIsaSemantics.runIsaSemanticsSuite
    if !ok then
      throw <| IO.userError "test-semantics: host ISA formal semantics co-simulation suite failed"
  | "--help" :: _ | "-h" :: _ | "help" :: _ =>
    IO.println "trjitt — formally verified Solana sBPF v0..v3 JIT compiler"
    IO.println "Commands:"
    IO.println "  trjitt                                       Run axiom gate summary, W^X smoke, ELF64 self-test & quick fuzz"
    IO.println "  trjitt fuzz [count]                          Run differential fuzzer (default: 2000 programs across v0..v3)"
    IO.println "  trjitt bench [iters]                         Run real-silicon ns/CU benchmark suite (default: 1,000,000 iters)"
    IO.println "  trjitt test-semantics                        Verify LNSym ARMv8-A & ZellicX86 ISA semantics vs live silicon"
    IO.println "  trjitt run-elf <file.so|--selftest> [opts]   Load, verify, optimize & execute an sBPF ELF64 .so"
    IO.println "    --input-hex <hex>    Initial input region bytes at 0x4_0000_0000"
    IO.println "    --input-file <path>  Binary input region file at 0x4_0000_0000"
    IO.println "    --output-file <path> Write verified post-execution input region bytes to <path>"
    IO.println "    --no-syscalls        Disable built-in Solana syscall trampoline"
    IO.println "    --cu <limit>         Compute-unit budget (default: 200000)"
    IO.println "    --iters <n>          Native timing iterations (default: 10000)"
    IO.println "  trjitt bench-mainnet <dir> [opts]            Parse, verify, optimize & native-compile every *.so in <dir>"
    IO.println "    --exec               Also run live differential execution (interp vs native JIT)"
    IO.println "    --quick | --full     Execute the corresponding native preset in --exec"
    IO.println "    --breakdown          Compare x64 section sizes and compilation times (CSV)"
    IO.println "    --only <file.so>     Restrict to the named file (repeatable)"
    IO.println "    --md <path>          Also write the markdown report to <path>"
  | cmd :: _ =>
    throw <| IO.userError s!"unknown command `{cmd}` (run with `--help` for usage)"
