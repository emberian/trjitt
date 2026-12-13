import Trjitt

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Pass.Pipeline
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
#trjitt_verify_axioms Trjitt.Pass.ParallelMoves.execMoves_spec
#trjitt_verify_axioms Trjitt.Pass.Ir.liftSbpf_exact
#trjitt_verify_axioms Trjitt.Pass.WindowedRce.windowedRce_sound
#trjitt_verify_axioms Trjitt.Pass.DynamicFrame.dynamicFrame_sound
#trjitt_verify_axioms Trjitt.Pass.Peephole.peephole_sound
#trjitt_verify_axioms Trjitt.Pass.Pipeline.optimizeSbpf_sound
#trjitt_verify_axioms Trjitt.EndToEnd.sbpf_optimize_to_lnsym_e2e_sound
#trjitt_verify_axioms Trjitt.EndToEnd.sbpf_optimize_to_zellicX86_e2e_sound
#trjitt_verify_axioms Trjitt.Emit.Arm64.compileNonDivAluBlock_pure_lnsym_sound
#trjitt_verify_axioms Trjitt.Emit.Arm64.compileAluBlock_arm64_sound

/-- Assemble little-endian 32-bit words into a `ByteArray`. -/
private def wordsToBytes (ws : Array UInt32) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (ws.size * 4)
  for w in ws do
    out := out.push (w &&& 0xFF).toUInt8
    out := out.push ((w >>> 8) &&& 0xFF).toUInt8
    out := out.push ((w >>> 16) &&& 0xFF).toUInt8
    out := out.push ((w >>> 24) &&& 0xFF).toUInt8
  return out

/-- Select the compiled native JIT backend for the current host architecture. -/
private def nativeBackendForHost : HostArch → Option JitBackend
  | .arm64 => some {
      name        := "arm64-lnsym"
      compileSbpf := Trjitt.Emit.Arm64.compileSbpfArm64
      compileIr   := Trjitt.Emit.Arm64.compileIrArm64
    }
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
    (cuLimit : Int64) (benchIters : Nat) (backend? : Option JitBackend) : IO Unit := do
  let loaded ← match parseElf elfBytes with
    | .ok l => pure l
    | .error e => throw <| IO.userError s!"parseElf failed for {sourceLabel}: {repr e}"
  let prog ← match verifyProgram loaded.version loaded.text loaded.entryPc with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"verifyProgram failed for {sourceLabel}: {repr e}"
  let optIr := optimizeSbpf prog
  let stats := collectPipelineStats optIr

  let stackSize : Nat := 4096
  let initRegs : Array UInt64 := #[
    0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000000 + stackSize.toUInt64
  ]
  let roVaddr := if loaded.version.lowerRodataVaddr then 0 else loaded.rodataVaddr
  let initVm : VmState := {
    regs   := initRegs
    pc     := prog.entryPc
    cu     := cuLimit
    frames := #[]
    mem    := {
      rodata := { vaddr := roVaddr, data := loaded.rodata, writable := false }
      stack  := { vaddr := 0x200000000, data := ByteArray.mk (Array.replicate stackSize 0), writable := true }
      heap   := { vaddr := 0x300000000, data := ByteArray.empty, writable := true }
      input  := { vaddr := 0x400000000, data := inputBytes, writable := true }
    }
  }
  let fuel : Nat := cuLimit.toInt.toNat + 16
  let (refCode, refVm) ← match Trjitt.Sbpf.runFuel prog defaultSyscallHandler fuel initVm with
    | .halt c s => pure (c, s)
    | .cont _   => throw <| IO.userError s!"{sourceLabel}: reference interpreter did not halt"
  let (optCode, optVm) ← match runIrFuel optIr defaultSyscallHandler fuel initVm with
    | .halt c s => pure (c, s)
    | .cont _   => throw <| IO.userError s!"{sourceLabel}: optimized IR interpreter did not halt"
  if optCode != refCode || optVm.cu != refVm.cu || (refCode == .ok && optVm.getReg 0 != refVm.getReg 0) ||
     optVm.mem.input.data != refVm.mem.input.data || optVm.mem.stack.data != refVm.mem.stack.data then
    throw <| IO.userError s!"{sourceLabel}: optimizeSbpf diverged from Sbpf.runFuel!"

  let cuUsed := (cuLimit - refVm.cu).toInt.toNat
  let verStr := match loaded.version with | .v0 => "v0" | .v1 => "v1" | .v2 => "v2" | .v3 => "v3"
  IO.println s!"[run-elf] {sourceLabel} (sBPF {verStr}, .text={loaded.text.size}B, .rodata={loaded.rodata.size}B, blocks={prog.blocks.size})"
  IO.println s!"  optimizer : nops={stats.nopEliminations}, fused={stats.fusedCmpBranches}, windows={stats.checkedWindows}, fastMem={stats.fastMemOps}, frameBumps={stats.frameBumps}, fastStack={stats.fastStackOps}"
  IO.println s!"  ref-eval  : exitCode={repr refCode} ({refCode.toUInt32}), r0={refVm.getReg 0} (0x{String.ofList (Nat.toDigits 16 (refVm.getReg 0).toNat)}), cuUsed={cuUsed}, cuLeft={refVm.cu}"

  match backend? with
  | none =>
    IO.println "  native    : (no native backend wired for this host architecture)"
  | some backend =>
    let codeSbpf := backend.compileSbpf prog
    let resSbpf ← execNativeFull codeSbpf 0 initVm.regs initVm.cu
      initVm.mem.rodata.data initVm.mem.stack.data initVm.mem.heap.data initVm.mem.input.data 1
    if resSbpf.exitCode != refCode.toUInt32 || resSbpf.cuLeft != refVm.cu ||
       (refCode == .ok && resSbpf.regs[0]! != refVm.getReg 0) ||
       resSbpf.input != refVm.mem.input.data || resSbpf.stack != refVm.mem.stack.data then
      throw <| IO.userError s!"{sourceLabel}: native {backend.name} sbpf-jit mismatch!"

    let codeIr := backend.compileIr optIr
    let resIr ← execNativeFull codeIr 0 initVm.regs initVm.cu
      initVm.mem.rodata.data initVm.mem.stack.data initVm.mem.heap.data initVm.mem.input.data 1
    if resIr.exitCode != refCode.toUInt32 || resIr.cuLeft != refVm.cu ||
       (refCode == .ok && resIr.regs[0]! != refVm.getReg 0) ||
       resIr.input != refVm.mem.input.data || resIr.stack != refVm.mem.stack.data then
      throw <| IO.userError s!"{sourceLabel}: native {backend.name} opt-ir-jit mismatch!"

    let iters := if benchIters == 0 then 10000 else benchIters
    let timedSbpf ← execNative codeSbpf 0 initVm.regs initVm.cu
      initVm.mem.rodata.data initVm.mem.stack.data initVm.mem.heap.data initVm.mem.input.data iters
    let timedIr ← execNative codeIr 0 initVm.regs initVm.cu
      initVm.mem.rodata.data initVm.mem.stack.data initVm.mem.heap.data initVm.mem.input.data iters
    let totalCu := cuUsed * iters
    let nsPerCuSbpf := formatFixed3 timedSbpf.elapsedNs.toNat totalCu
    let nsPerCuIr := formatFixed3 timedIr.elapsedNs.toNat totalCu
    IO.println s!"  native    : {backend.name} sbpf-jit ({codeSbpf.size}B) = {nsPerCuSbpf} ns/CU | opt-ir-jit ({codeIr.size}B) = {nsPerCuIr} ns/CU ({iters} iters, bit-exact vs ref PASS)"

private def runElfSelfTest (backend? : Option JitBackend) : IO Unit := do
  let raw ← match assembleVerified vaultSolventTransferProg with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"in-memory ELF self-test assembly failed: {e}"
  let elf := buildElf64 vaultSolventTransferProg.version raw ByteArray.empty vaultSolventTransferProg.entryPc
  let input := packU64Fields [5000, 1200, 1500, 1000, 0]
  runElfBytes "<in-memory:vaultSolventTransfer.so>" elf input 10000 10000 backend?

private def parseRunElfArgs (args : List String) : Except String (Option String × ByteArray × Int64 × Nat) := do
  let rec go (rest : List String) (file? : Option String) (inp : ByteArray) (cu : Int64) (iters : Nat) :
      Except String (Option String × ByteArray × Int64 × Nat) := do
    match rest with
    | [] => pure (file?, inp, cu, iters)
    | "--selftest" :: tl => go tl none inp cu iters
    | "--input-hex" :: hex :: tl =>
      let b ← parseHexBytes hex
      go tl file? b cu iters
    | "--cu" :: v :: tl =>
      match v.toInt? with
      | some n => go tl file? inp (Int64.ofInt n) iters
      | none => throw s!"invalid --cu value: {v}"
    | "--iters" :: v :: tl =>
      match v.toNat? with
      | some n => go tl file? inp cu n
      | none => throw s!"invalid --iters value: {v}"
    | flag :: tl =>
      if flag.startsWith "--" then throw s!"unknown run-elf option: {flag}"
      else
        match file? with
        | none => go tl (some flag) inp cu iters
        | some _ => throw s!"unexpected extra argument: {flag}"
  go args none ByteArray.empty 200000 10000

private def runSmokeAndDefault (arch : HostArch) (backend? : Option JitBackend) : IO Unit := do
  let bName := match backend? with | some b => b.name | none => "ir-only"
  IO.println s!"trjitt v0.3.0 — verified Solana sBPF v0..v3 JIT over LNSym ARMv8-A & ZellicX86 (host: {archName arch}, backend: {bName})"
  IO.println "  [AxiomGate] 17/17 compile-time #trjitt_verify_axioms gates verified ⊆ [propext, Classical.choice, Quot.sound]"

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
  | .unknown =>
    pure ()

  -- 4. End-to-end in-memory ELF64 `.so` self-test & quick differential fuzz self-test:
  runElfSelfTest backend?
  let fuzzRes ← runDiffFuzz 60 backend?
  IO.println (formatSummary fuzzRes bName)
  IO.println "Usage: lake exe trjitt [fuzz [count] | bench [iters] | run-elf <file.so|--selftest> [--input-hex <hex>] [--cu <limit>] [--iters <n>]]"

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
    let summary ← runDiffFuzz count backend?
    IO.println (formatSummary summary bName)
  | "bench" :: rest =>
    let iters := match rest with
      | n :: _ => n.toNat?.getD 1000000
      | []     => 1000000
    match backend? with
    | none =>
      throw <| IO.userError s!"bench requires a native JIT backend for host architecture `{archName arch}`"
    | some backend =>
      let rows ← runBenchSuite backend iters
      IO.println (formatBenchTable (archName arch) backend.name rows)
  | "run-elf" :: rest =>
    match parseRunElfArgs rest with
    | .error e => throw <| IO.userError e
    | .ok (none, _, _, _) =>
      runElfSelfTest backend?
    | .ok (some path, inp, cu, iters) =>
      let bytes ← IO.FS.readBinFile path
      runElfBytes path bytes inp cu iters backend?
  | "--help" :: _ | "-h" :: _ | "help" :: _ =>
    IO.println "trjitt — formally verified Solana sBPF v0..v3 JIT compiler"
    IO.println "Commands:"
    IO.println "  trjitt                                       Run axiom gate summary, W^X smoke, ELF64 self-test & quick fuzz"
    IO.println "  trjitt fuzz [count]                          Run differential fuzzer (default: 2000 programs across v0..v3)"
    IO.println "  trjitt bench [iters]                         Run real-silicon ns/CU benchmark suite (default: 1,000,000 iters)"
    IO.println "  trjitt run-elf <file.so|--selftest> [opts]   Load, verify, optimize & execute an sBPF ELF64 .so"
    IO.println "    --input-hex <hex>   Initial input region bytes at 0x4_0000_0000"
    IO.println "    --cu <limit>        Compute-unit budget (default: 200000)"
    IO.println "    --iters <n>         Native timing iterations (default: 10000)"
  | cmd :: _ =>
    throw <| IO.userError s!"unknown command `{cmd}` (run with `--help` for usage)"
