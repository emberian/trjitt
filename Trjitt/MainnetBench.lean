import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.ElfReloc
import Trjitt.SvmSyscalls
import Trjitt.MainnetInputs
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedSem
import Trjitt.Ir.PackedStats
import Trjitt.Ir.CfgSummary
import Trjitt.Backend.MachPlan
import Trjitt.Backend.Arm64Emit
import Trjitt.Backend.X64Emit
import Trjitt.NativeExec
import Trjitt.Ir.FusedPipeline
import Trjitt.Backend.FastFinalize
import Trjitt.CAbiExports

/-!
# Whole-Corpus Mainnet Benchmark (`Trjitt.MainnetBench`)

Whole-corpus compilation benchmark for real deployed Solana sBPF `.so` monoliths over the
single-source `PackedIr` + `MachPlan` + `Arm64Emit` / `X64Emit` pipeline.

Given a directory (passed at runtime, so no paths are baked into the repository), every `*.so`
file is pushed through the complete pipeline and each stage is timed independently:
1. `Sbpf.parseElf` (`ElfReloc.loadRelocatedElf`): single-pass ELF64 parse + `.rel.dyn` relocation,
2. `Sbpf.verifyProgram` + `liftVerifiedProgramWithRaw`: static verification + `PackedIrProg` slab,
3. `corePass` (`optimizePackedQuick`) & `fullPass` (`optimizePackedFusedFull`) + live `PackedIrStats`,
4. `buildMachPlan`, `Arm64Emit.compileArm64`, and `X64Emit.compileX64`.

Optionally (`--exec`), a live differential smoke test serializes Solana `AccountInfo` input
buffers, runs the reference interpreter `Sbpf.runFuel`, the optimized `PackedIr` interpreter
`packedSemantics.runFuel`, and the host native JIT (both unoptimized `raw-jit` and optimized
`opt-jit`) and compares exit code, remaining CU, `r0`, and all writable guest memory bit-for-bit.
-/

namespace Trjitt.MainnetBench

open Trjitt.Sbpf
open Trjitt.SvmSyscalls
open Trjitt.Ir
open Trjitt.Backend
open Trjitt.NativeExec

/-! ## 1. Timing & Formatting Helpers -/

/-- Evaluate `f ()` between two monotonic clock reads. `force` observes the result before the
    second clock read so the measured interval covers the full strict computation. -/
@[noinline] def timed {α : Type} (f : Unit → α) (force : α → Nat) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := f ()
  let k := force r
  if k == 0xDEADBEEFCAFEF00D then IO.eprint ""
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)

/-- Fixed-point `num / den` with 3 decimals (`den = 0` renders as `-`). -/
def fixed3 (num den : Nat) : String :=
  if den == 0 then "-"
  else
    let scaled := (num * 1000 + den / 2) / den
    let whole := scaled / 1000
    let frac := scaled % 1000
    let fracStr :=
      if frac < 10 then s!"00{frac}"
      else if frac < 100 then s!"0{frac}"
      else s!"{frac}"
    s!"{whole}.{fracStr}"

/-- Fixed-point `num / den` with 1 decimal. -/
def fixed1 (num den : Nat) : String :=
  if den == 0 then "-"
  else
    let scaled := (num * 10 + den / 2) / den
    s!"{scaled / 10}.{scaled % 10}"

/-- Nanoseconds as milliseconds (3 decimals). -/
def msOf (ns : Nat) : String := fixed3 ns 1000000

/-- Throughput in millions of instructions per second. -/
def minsnsPerSec (insns ns : Nat) : String := fixed3 (insns * 1000) ns

/-- Bytes as KiB (1 decimal). -/
def kbOf (b : Nat) : String := fixed1 b 1024

def versionName : Version → String
  | .v0 => "v0" | .v1 => "v1" | .v2 => "v2" | .v3 => "v3"

/-- Count real instruction starts (`LDDW` counts once). -/
def countInsns (prog : VerifiedProgram) : Nat :=
  prog.insns.foldl (fun n o => if o.isSome then n + 1 else n) 0

/-- Right-pad `s` to width `w`. -/
def padR (s : String) (w : Nat) : String :=
  if s.length ≥ w then s else s ++ String.ofList (List.replicate (w - s.length) ' ')

/-! ## 2. Per-Program Benchmark Row -/

structure Row where
  name          : String
  fileBytes     : Nat
  trailingZeros : Nat
  version       : String := "?"
  textBytes     : Nat := 0
  rodataBytes   : Nat := 0
  relocs        : Nat := 0
  parseNs       : Nat := 0
  verifyNs      : Nat := 0
  insns         : Nat := 0
  slots         : Nat := 0
  blocks        : Nat := 0
  coreOptNs     : Nat := 0
  fullOptNs     : Nat := 0
  planNs        : Nat := 0
  stats?        : Option PackedIrStats := none
  armNs         : Nat := 0
  armBytes      : Nat := 0
  x64Ns         : Nat := 0
  x64Bytes      : Nat := 0
  armHash       : UInt64 := 0
  x64Hash       : UInt64 := 0
  errors        : Array String := #[]
  deriving Inhabited

/-- Number of trailing zero bytes (upgradeable `ProgramData` account padding). -/
def trailingZeroBytes (b : ByteArray) : Nat := Id.run do
  let mut i := b.size
  while i > 0 && b.get! (i - 1) == 0 do
    i := i - 1
  return b.size - i

/-- FNV-1a 64-bit digest of emitted machine code (exact-output control across builds). -/
def fnv64 (b : ByteArray) : UInt64 := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for x in b do
    h := (h ^^^ x.toUInt64) * 0x100000001b3
  return h

def hex64 (h : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 h.toNat)
  String.ofList (List.replicate (16 - s.length) '0') ++ s

/-- Log a progress line immediately (stderr, flushed) so stalls are attributable to a stage. -/
def progress (msg : String) : IO Unit := do
  let h ← IO.getStderr
  h.putStrLn msg
  h.flush

/-- Run the complete parse → verify → `PackedIr` optimize → `MachPlan` → native codegen pipeline
    on one ELF image. -/
def benchOneWith (corePass fullPass : VerifiedPackedPass packedSemantics.runFuel)
    (name : String) (elf : ByteArray) : IO Row := do
  let mut row : Row := { name, fileBytes := elf.size, trailingZeros := trailingZeroBytes elf }
  -- 1. Single-pass ELF parse + relocation
  progress s!"[bench-mainnet] {name}: parseElf ({elf.size} bytes)"
  let (parsed, parseNs) ← timed (fun _ => parseElf elf) fun r =>
    match r with | .ok l => l.text.size + l.rodata.size | .error _ => 0
  row := { row with parseNs }
  let loaded ← match parsed with
    | .ok l => pure l
    | .error e =>
      progress s!"[bench-mainnet] {name}: parseElf FAILED: {repr e}"
      return { row with errors := row.errors.push s!"parseElf: {repr e}" }
  row := { row with version := versionName loaded.version, textBytes := loaded.text.size,
                    rodataBytes := loaded.rodata.size, relocs := loaded.relocCount }
  -- 2. Static verification + PackedIr slab lift
  progress s!"[bench-mainnet] {name}: verifyProgram ({loaded.text.size / 8} slots)"
  let (verified, verifyNs) ← timed (fun _ => verifyProgram loaded.version loaded.text loaded.entryPc)
    fun r => match r with | .ok p => p.blocks.size + 1 | .error _ => 0
  row := { row with verifyNs }
  let prog ← match verified with
    | .ok p => pure p
    | .error e =>
      progress s!"[bench-mainnet] {name}: verifyProgram FAILED: {repr e}"
      return { row with errors := row.errors.push s!"verifyProgram: {repr e}" }
  let insns := countInsns prog
  let ir0 := liftVerifiedProgramWithRaw prog loaded.text
  row := { row with insns, slots := prog.numSlots, blocks := prog.blocks.size }
  -- 3. Verified `PackedIr` optimization pipelines (`corePass` & `fullPass`)
  progress s!"[bench-mainnet] {name}: {corePass.name} ({insns} insns, {prog.blocks.size} blocks)"
  let (_, coreOptNs) ← timed (fun _ => corePass.run ir0) fun p => p.slots.size + 1
  progress s!"[bench-mainnet] {name}: {fullPass.name}"
  let (irFull, fullOptNs) ← timed (fun _ => fullPass.run ir0) fun p => p.slots.size + 1
  row := { row with coreOptNs, fullOptNs, stats? := some (collectPackedIrStats irFull) }
  -- 4. Shared `MachPlan` construction
  let (plan, planNs) ← timed (fun _ => buildMachPlan irFull (buildCfgSummary irFull)) fun pl =>
    pl.blocks.size + 1
  row := { row with planNs }
  -- 5. Native ARMv8-A codegen (`Arm64Emit.compileArm64`)
  progress s!"[bench-mainnet] {name}: compileArm64"
  let (armArt, armNs) ← timed (fun _ => Arm64Emit.compileArm64 irFull plan) fun a => a.code.size + 1
  row := { row with armNs, armBytes := armArt.code.size, armHash := fnv64 armArt.code }
  if armArt.code.size == 0 then
    row := { row with errors := row.errors.push "compileArm64: empty code" }
  -- 6. Native x86-64 codegen (`X64Emit.compileX64`)
  progress s!"[bench-mainnet] {name}: compileX64"
  let (x64Art, x64Ns) ← timed (fun _ => X64Emit.compileX64 irFull plan) fun a => a.code.size + 1
  row := { row with x64Ns, x64Bytes := x64Art.code.size, x64Hash := fnv64 x64Art.code }
  if x64Art.code.size == 0 then
    row := { row with errors := row.errors.push "compileX64: empty code" }
  progress s!"[bench-mainnet] {name}: done (errors={row.errors.size})"
  return row

/-! ## 3. Markdown Report Tables -/

def tableHeader (cols : List String) : String :=
  "| " ++ " | ".intercalate cols ++ " |\n|" ++ String.join (cols.map fun _ => "---|") ++ "\n"

def tableRow (cells : List String) : String :=
  "| " ++ " | ".intercalate cells ++ " |\n"

def statusOf (r : Row) : String :=
  if r.errors.isEmpty then "OK" else "FAIL: " ++ "; ".intercalate r.errors.toList

def loaderTable (rows : Array Row) : String := Id.run do
  let mut s := tableHeader ["program", "sBPF", "file KiB", "trailing 0x00 KiB", ".text KiB",
    "ro image KiB", "relocs", "parse ms", "verify ms", "insns", "slots", "blocks", "verify Minsn/s", "status"]
  for r in rows do
    s := s ++ tableRow [r.name, r.version, kbOf r.fileBytes, kbOf r.trailingZeros, kbOf r.textBytes,
      kbOf r.rodataBytes, toString r.relocs, msOf r.parseNs, msOf r.verifyNs, toString r.insns,
      toString r.slots, toString r.blocks, minsnsPerSec r.insns r.verifyNs, statusOf r]
  return s

def passTable (rows : Array Row) : String := Id.run do
  let mut s := tableHeader ["program", "core ms", "Minsn/s", "full ms", "Minsn/s",
    "nopElim", "fusedCmpBr", "frameBump", "fastFrame", "win0", "fastWin0",
    "win1", "fastWin1", "macros", "slotsSaved", "macroBreakdown"]
  for r in rows do
    match r.stats? with
    | some st =>
      s := s ++ tableRow [r.name, msOf r.coreOptNs, minsnsPerSec r.insns r.coreOptNs,
        msOf r.fullOptNs, minsnsPerSec r.insns r.fullOptNs,
        toString st.nopEliminations, toString st.fusedCmpBranches,
        toString st.frameBumps, toString st.fastFrameOps,
        toString st.checkedWin0, toString st.fastWin0Ops,
        toString st.checkedWin1, toString st.fastWin1Ops,
        toString st.macroTotal, toString st.macroSlotsFused, st.formatMacroBreakdown]
    | none =>
      s := s ++ tableRow ([r.name] ++ List.replicate 15 "-")
  return s

def codegenTable (rows : Array Row) : String := Id.run do
  let mut s := tableHeader ["program", "insns", "MachPlan ms",
    "ARM64 ms", "ARM64 Minsn/s", "ARM64 KiB", "B/insn",
    "x86-64 ms", "x86-64 Minsn/s", "x86-64 KiB", "B/insn",
    "ARM64 fnv64", "x86-64 fnv64"]
  for r in rows do
    s := s ++ tableRow [r.name, toString r.insns, msOf r.planNs,
      msOf r.armNs, minsnsPerSec r.insns r.armNs, kbOf r.armBytes, fixed1 r.armBytes r.insns,
      msOf r.x64Ns, minsnsPerSec r.insns r.x64Ns, kbOf r.x64Bytes, fixed1 r.x64Bytes r.insns,
      hex64 r.armHash, hex64 r.x64Hash]
  return s

def totalsLine (rows : Array Row) : String :=
  let ok := rows.filter (·.errors.isEmpty)
  let sum (f : Row → Nat) := rows.foldl (fun a r => a + f r) 0
  let insns := sum (·.insns)
  let tParse := sum (·.parseNs)
  let tVer := sum (·.verifyNs)
  let tCore := sum (·.coreOptNs)
  let tFull := sum (·.fullOptNs)
  let tPlan := sum (·.planNs)
  let tArm := sum (·.armNs)
  let tX64 := sum (·.x64Ns)
  s!"**{ok.size}/{rows.size} programs OK** — {insns} sBPF instructions total; " ++
  s!"parse {msOf tParse} ms, verify {msOf tVer} ms, coreOpt {msOf tCore} ms " ++
  s!"({minsnsPerSec insns tCore} Minsn/s), fullOpt {msOf tFull} ms ({minsnsPerSec insns tFull} Minsn/s), " ++
  s!"MachPlan {msOf tPlan} ms, " ++
  s!"ARM64 codegen {msOf tArm} ms ({minsnsPerSec insns tArm} Minsn/s, {kbOf (sum (·.armBytes))} KiB), " ++
  s!"x86-64 codegen {msOf tX64} ms ({minsnsPerSec insns tX64} Minsn/s, {kbOf (sum (·.x64Bytes))} KiB)."

/-! ## 4. Live Differential Execution Smoke Test -/

def agaveSyscallNames : List String := [
  "abort", "sol_panic_", "sol_log_", "sol_log_64_", "sol_log_compute_units_", "sol_log_pubkey",
  "sol_log_data", "sol_create_program_address", "sol_try_find_program_address", "sol_sha256",
  "sol_keccak256", "sol_blake3", "sol_secp256k1_recover", "sol_poseidon", "sol_curve_validate_point",
  "sol_curve_group_op", "sol_curve_multiscalar_mul", "sol_alt_bn128_group_op",
  "sol_alt_bn128_compression", "sol_big_mod_exp", "sol_get_clock_sysvar",
  "sol_get_epoch_schedule_sysvar", "sol_get_fees_sysvar", "sol_get_rent_sysvar",
  "sol_get_last_restart_slot", "sol_get_epoch_rewards_sysvar", "sol_get_sysvar",
  "sol_get_epoch_stake", "sol_memcpy_", "sol_memmove_", "sol_memset_", "sol_memcmp_",
  "sol_get_processed_sibling_instruction", "sol_get_stack_height", "sol_set_return_data",
  "sol_get_return_data", "sol_invoke_signed_c", "sol_invoke_signed_rust", "sol_alloc_free_",
  "sol_remaining_compute_units"]

def syscallName (hash : UInt32) : String :=
  match agaveSyscallNames.find? (fun n => Trjitt.ElfReloc.murmur3_32_str n == hash) with
  | some n => n
  | none => s!"0x{String.ofList (Nat.toDigits 16 hash.toNat)}"

def handledSyscalls : List UInt32 :=
  [SYS_ABORT, SYS_SOL_PANIC, SYS_SOL_LOG, SYS_SOL_LOG_64, SYS_SOL_LOG_COMPUTE_UNITS, SYS_SOL_MEMCPY,
   SYS_SOL_MEMMOVE, SYS_SOL_MEMSET, SYS_SOL_MEMCMP, SYS_SOL_GET_CLOCK_SYSVAR, SYS_SOL_GET_RENT_SYSVAR,
   SYS_SOL_GET_SYSVAR]

def syscallCoverage (prog : VerifiedProgram) : List UInt32 × List UInt32 := Id.run do
  let mut seen : Array UInt32 := #[]
  for o in prog.insns do
    if let some (.callSyscall h) := o then
      if !seen.contains h then seen := seen.push h
  return seen.toList.partition (handledSyscalls.contains ·)

def haltSite (prog : VerifiedProgram) (code : ExitCode) (vm : VmState) : String :=
  let insnAt (p : Nat) : Option Insn := (prog.insns[p]?).bind id
  let sitePc :=
    if code == .syscallAbort then
      if vm.pc ≥ 1 && (insnAt (vm.pc - 1)).isSome then vm.pc - 1
      else if vm.pc ≥ 2 then vm.pc - 2 else vm.pc
    else vm.pc
  let hex (v : UInt64) : String := s!"0x{String.ofList (Nat.toDigits 16 v.toNat)}"
  let ea (base : Reg) (off : Int16) (w : MemWidth) : String :=
    s!" ea={hex (vm.getReg base + off.toInt64.toUInt64)}/{w.bytes}B"
  let what := match insnAt sitePc with
    | some (.callSyscall h) => s!"call {syscallName h}"
    | some i@(.ldx w _ src off) => (repr i).pretty 120 ++ ea src off w
    | some i@(.stx w dst _ off) => (repr i).pretty 120 ++ ea dst off w
    | some i@(.stImm w dst off _) => (repr i).pretty 120 ++ ea dst off w
    | some i => (repr i).pretty 120
    | none => "?"
  s!" @pc={sitePc} depth={vm.frames.size} r10={hex (vm.getReg 10)} [{what}]"

/-- Execute one scenario on `Sbpf.runFuel`, optimized `packedSemantics.runFuel`, and (if available)
    the host native JIT for both unoptimized (`raw-jit`) and optimized (`opt-jit`) `PackedIr`. -/
def execScenario (name : String) (loaded : LoadedElf) (prog : VerifiedProgram) (optIr : PackedIrProg)
    (nativeCode? : Option (String × ByteArray × ByteArray)) (sc : ExecScenario)
    (cuLimit : Int64 := 200000) : IO String := do
  let initVm := scenarioVm loaded prog sc.input cuLimit
  let roVaddr := initVm.mem.rodata.vaddr
  let fuel : Nat := cuLimit.toInt.toNat + 16
  let (refRes, refNs) ← timed (fun _ => Trjitt.Sbpf.runFuel prog (nativeBuiltinHandler prog) fuel initVm)
    fun r => match r with | .halt _ s => s.pc + 1 | .cont s => s.pc + 1
  let (refCode, refVm) ← match refRes with
    | .halt c s => pure (c, s)
    | .cont _ => throw <| IO.userError s!"{name}/{sc.label}: reference interpreter did not halt"
  let (optCode, optVm) ← match packedSemantics.runFuel optIr (nativeBuiltinHandler prog) fuel initVm with
    | .halt c s => pure (c, s)
    | .cont _ => throw <| IO.userError s!"{name}/{sc.label}: optimized PackedIr interpreter did not halt"
  if optCode != refCode || optVm.cu != refVm.cu || (refCode == .ok && optVm.getReg 0 != refVm.getReg 0) ||
     optVm.mem.input.data != refVm.mem.input.data || optVm.mem.stack.data != refVm.mem.stack.data ||
     optVm.mem.heap.data != refVm.mem.heap.data then
    throw <| IO.userError s!"{name}/{sc.label}: optimized PackedIr diverged from Sbpf.runFuel"
  let cuUsed := (cuLimit - refVm.cu).toInt.toNat
  let semNote ← match sc.check? with
    | none => pure ""
    | some chk =>
      match chk refVm.mem.input.data with
      | .ok note => pure s!"; {note}"
      | .error e => throw <| IO.userError s!"{name}/{sc.label}: semantic check failed at pc {refVm.pc} ({repr refCode}): {e}"
  let site := if refCode == .ok then "" else haltSite prog refCode refVm
  let refLine := s!"exit={repr refCode}{site}, r0=0x{String.ofList (Nat.toDigits 16 (refVm.getReg 0).toNat)}, CU used={cuUsed}, ref-interp {fixed3 refNs 1000} us{semNote}"
  match nativeCode? with
  | none => return s!"{name}/{sc.label}: {refLine}; PackedIr interp bit-exact (no native backend on this host)"
  | some (bName, codeRaw, codeOpt) =>
    let mut nativeNotes : Array String := #[]
    for (kind, code) in [("raw-jit", codeRaw), ("opt-jit", codeOpt)] do
      let res ← execNativeSvmFull code 0 initVm.regs initVm.cu
        initVm.mem.rodata.data roVaddr initVm.mem.stack.data initVm.mem.heap.data initVm.mem.input.data
        true 1
      if res.exitCode != refCode.toUInt32 || res.cuLeft != refVm.cu ||
         (refCode == .ok && res.regs[0]! != refVm.getReg 0) ||
         res.input != refVm.mem.input.data || res.stack != refVm.mem.stack.data ||
         res.heap != refVm.mem.heap.data then
        throw <| IO.userError s!"{name}/{sc.label}: native {bName} {kind} MISMATCH (native exit={res.exitCode} cu={res.cuLeft} r0={res.regs[0]!} vs ref exit={refCode.toUInt32} cu={refVm.cu} r0={refVm.getReg 0})"
      let timedRes ← execNativeSvm code 0 initVm.regs initVm.cu
        initVm.mem.rodata.data roVaddr initVm.mem.stack.data initVm.mem.heap.data initVm.mem.input.data
        true 1000
      nativeNotes := nativeNotes.push s!"{kind} {fixed3 timedRes.elapsedNs.toNat (1000 * 1000)} us/run"
    return s!"{name}/{sc.label}: {refLine}; PackedIr interp + native {bName} [{", ".intercalate nativeNotes.toList}] bit-exact PASS"

/-! ## 5. Driver -/

structure Opts where
  dir      : String
  exec     : Bool := false
  only     : Array String := #[]
  mdPath?  : Option String := none
  full     : Bool := false
  stages   : Bool := false
  breakdown : Bool := false
  parallelCompile : Bool := false
  quick    : Bool := false

def parseOpts (args : List String) : Except String Opts := do
  let rec go (rest : List String) (dir? : Option String) (o : Opts) : Except String Opts := do
    match rest with
    | [] =>
      match dir? with
      | some d => pure { o with dir := d }
      | none => throw "bench-mainnet: missing <dir> argument"
    | "--exec" :: tl => go tl dir? { o with exec := true }
    | "--quick" :: tl => go tl dir? { o with quick := true }
    | "--parallel-compile" :: tl => go tl dir? { o with parallelCompile := true }
    | "--breakdown" :: tl => go tl dir? { o with breakdown := true }
    | "--stages" :: tl => go tl dir? { o with stages := true }
    | "--full" :: tl => go tl dir? { o with full := true }
    | "--only" :: n :: tl => go tl dir? { o with only := o.only.push n }
    | "--md" :: p :: tl => go tl dir? { o with mdPath? := some p }
    | a :: tl =>
      if a.startsWith "--" then throw s!"bench-mainnet: unknown option {a}"
      else match dir? with
        | none => go tl (some a) o
        | some _ => throw s!"bench-mainnet: unexpected extra argument {a}"
  go args none { dir := "" }

/-- Single-source native backend compiler for the host architecture. -/
def hostCompiler (arch : HostArch) :
    Option (String × (PackedIrProg → MachPlan → ByteArray)) :=
  match arch with
  | .arm64 => some ("arm64-lnsym", fun ir pl => (Arm64Emit.compileArm64 ir pl).code)
  | .x86_64 => some ("x86_64-zellic", fun ir pl => (X64Emit.compileX64 ir pl).code)
  | .unknown => none

/-- Measure the packed compiler without the reference verifier, interpreter or statistics
    in the timed intervals. Forward alone is a separate diagnostic, excluded from totals. -/
private def benchStages (name : String) (elf : ByteArray) : IO Unit := do
  let .ok l := parseElf elf | throw <| IO.userError s!"{name} parse failed"
  let (result, front) ← timed
    (fun _ => FastFrontend.verifyAndLiftPacked l.version {} l.text l.entryPc)
    fun r => match r with | .ok p => p.slots.size | .error _ => 0
  let .ok p := result | throw <| IO.userError s!"{name} verification failed"
  let force := fun (q : PackedIrProg) => q.slots.size
  let (pre, forwardWin) ← timed
    (fun _ => FusedPipeline.fullWindows.run (DirectEntries.specialize.run p)) force
  let (first, dce1) ← timed (fun _ => (FusedPipeline.DceState.start pre).sweep) (·.prog.slots.size)
  let nops1 := (collectPackedIrStats first.prog).nopEliminations
  let (dead, dce2) ← timed (fun _ => first.sweep) (·.prog.slots.size)
  let cascading := (collectPackedIrStats dead.prog).nopEliminations - nops1
  let dce := dce1 + dce2
  let (ir, macroNs) ← timed (fun _ => dead.fuse) force
  let (cfg, bounds) ← timed (fun _ => FastFrontend.buildBlockBoundsCfg ir) (·.numBlocks)
  let (pl, plan) ← timed (fun _ => buildMachPlan ir cfg) (·.blocks.size)
  let ((xb, xt), xEmit) ← timed (fun _ => X64Emit.compileX64Body ir pl) (·.1.bytes.size)
  let tid := (X64Emit.mkFixedTargets ir.numSlots).pcTable
  let (xc, xFix) ← timed (fun _ => FastFinalize.finalizeX64BytesFast xb xt tid) (·.size)
  let ((ab, atg), aEmit) ← timed (fun _ => Arm64Emit.compileArm64Body ir pl) (·.1.bytes.size)
  let (ac, aFix) ← timed (fun _ => FastFinalize.applyArm64FixupsFast ab atg) (·.size)
  let (_, forward) ← timed (fun _ => FusedPipeline.fusedForwardPass.run p) force
  let vals := [p.numSlots, pl.blocks.size, pl.callxTable.size, front, forwardWin, dce,
    macroNs, bounds, plan, xEmit, xFix, aEmit, aFix, xc.size, ac.size, forward]
  IO.println <| String.intercalate "," ([name] ++ vals.map toString ++ [hex64 (fnv64 xc), hex64 (fnv64 ac), toString dce2, toString cascading])

/-- x64 layout in final bytes. Hot includes the prologue. Stubs include the
    shared helpers. Pool includes fault descriptors and the cold replay data.
    Ask the relaxer to remap just three section boundaries, never all PCs. -/
private structure Sections where
  hot : Nat
  stubs : Nat
  pool : Nat
  table : Nat
  blocks : Nat
  total : Nat
  callx : Bool

private def measurePreset (preset : CAbiExports.OptPreset) (l : LoadedElf) :
    Except VerifyError Sections := do
  let p ← FastFrontend.verifyAndLiftPacked l.version { textVaddr := l.textVaddr } l.text l.entryPc
  let ir := preset.pass.run p
  let cfg := FastFrontend.buildBlockBoundsCfg ir
  let plan := buildMachPlan ir cfg
  let ((cb, offs), hotEnd) := X64Emit.compileX64Layout ir plan
  let ids := X64Emit.mkFixedTargets ir.numSlots
  let marks := #[hotEnd, offs[ids.faultTable.toNat]!, offs[ids.pcTable.toNat]!]
  let (code, ends) := match preset with
    | .quick => (FastFinalize.applyX64Rel32FixupsFast cb offs ids.pcTable, marks)
    | .full => FastFinalize.finalizeX64CodeBufFast { cb with pcOffs := marks } offs ids.pcTable
  let hot := ends[0]!.toNat
  let dataStart := ends[1]!.toNat
  let tableStart := ends[2]!.toNat
  return {
    hot
    stubs := dataStart - hot
    pool := tableStart - dataStart
    table := code.size - tableStart
    blocks := plan.blocks.size
    total := cfg.numBlocks
    callx := cfg.hasCallReg
  }

private def benchBreakdown (name : String) (elf : ByteArray) : IO Unit := do
  let .ok l := parseElf elf | throw <| IO.userError s!"{name} parse failed"
  let measure := fun preset => timed (fun _ => measurePreset preset l)
    (fun r => match r with | .ok s => s.hot + s.stubs + s.pool + s.table | .error _ => 0)
  let (.ok quick, qns) ← measure .quick | throw <| IO.userError s!"{name} quick failed"
  let (.ok full, fns) ← measure .full | throw <| IO.userError s!"{name} full failed"
  for (kind, s) in [("quick", quick), ("full", full)] do
    let groups := (l.text.size / 8 + 255) / 256
    unless (if s.callx then groups * 516 ≤ s.table && s.table ≤ groups * 1540 &&
        s.table % 4 == 0 else s.table == 0) do
      throw <| IO.userError s!"{name} inconsistent PC table extent"
    IO.println <| String.intercalate "," [name, kind, kbOf s.hot, kbOf s.stubs, kbOf s.pool,
      kbOf s.table, toString (s.hot + s.stubs + s.pool + s.table), toString s.blocks,
      toString s.total, if s.callx then "callx" else "direct", msOf qns, msOf fns]

/-- Compare the complete result, including status, entry, relocated data
and every fixed-up byte. Load input files before either clock starts. -/
def benchParallel (files : Array IO.FS.DirEntry) (preset : CAbiExports.OptPreset)
    (arch : UInt32) : IO Unit := do
  let items : Array CAbiExports.CompileItem ← files.mapM fun f => do
    return (← IO.FS.readBinFile f.path, preset)
  let force := fun (rs : Array CAbiExports.ElfResult) => rs.size
  let (serial, t1) ← timed (fun _ => items.map fun (elf,p) =>
    CAbiExports.compileElfCAbiPreset p elf arch) force
  let (batch, tn) ← timed (fun _ => CAbiExports.compileBatch items arch) force
  unless batch.size == files.size do throw <| IO.userError "missing compilation results"
  let mut total := 0
  for h : i in [:files.size] do
    let expected := serial[i]!
    unless expected.1[0]! == 0 do
      throw <| IO.userError s!"{files[i].fileName} failed with {expected.1[0]!.toInt64}"
    unless expected == batch[i]! do
      throw <| IO.userError s!"{files[i].fileName} differs at index {i}"
    total := total + expected.2.1.size
  IO.println "arch,preset,images,nativeBytes,serialMs,parallelMs,speedup"
  IO.println s!"{arch},{repr preset},{items.size},{total},{msOf t1},{msOf tn},{fixed3 t1 tn}"

/-- `trjitt bench-mainnet <dir> [--stages] [--breakdown] [--parallel-compile] [--exec] [--quick|--full]
    [--only <file.so>] [--md <out.md>]`. -/
def runBenchMainnetWith (corePass fullPass : VerifiedPackedPass packedSemantics.runFuel)
    (args : List String) : IO UInt32 := do
  let opts ← match parseOpts args with
    | .ok o => pure o
    | .error e => throw <| IO.userError e
  let entries ← System.FilePath.readDir opts.dir
  let files := (entries.filter fun e => e.fileName.endsWith ".so" &&
      (opts.only.isEmpty || opts.only.contains e.fileName)).qsort
    (fun a b => a.fileName < b.fileName)
  if files.isEmpty then
    throw <| IO.userError s!"bench-mainnet: no .so files in {opts.dir}"
  if opts.quick && opts.full then throw <| IO.userError "select either --quick or --full"
  if opts.parallelCompile then
    let arch ← hostArch
    benchParallel files (if opts.full then .full else .quick) (if arch == .arm64 then 1 else 2)
    unless opts.exec || opts.stages || opts.breakdown do return 0
  if opts.breakdown then
    IO.println "file,x64Preset,hotCodeKiB,coldStubKiB,coldPoolKiB,pcTableKiB,codeBytes,reachableBlocks,totalBlocks,dispatch,quickCompileMs,fullCompileMs"
    for e in files do benchBreakdown e.fileName (← IO.FS.readBinFile e.path)
    unless opts.exec || opts.stages do return 0
  if opts.stages then
    IO.println "file,slots,blocks,callxEntries,frontNs,forwardWinNs,dceNs,macroNs,boundsNs,planNs,xEmitNs,xFixNs,aEmitNs,aFixNs,xBytes,aBytes,forwardOnlyNs,xHash,aHash,dceSecondNs,dceSecondEliminations"
    for e in files do benchStages e.fileName (← IO.FS.readBinFile e.path)
    unless opts.exec do return 0
  let arch ← hostArch
  let mut rows : Array Row := #[]
  let mut execLines : Array String := #[]
  for e in files do
    let elf ← IO.FS.readBinFile e.path
    let row ← benchOneWith corePass fullPass e.fileName elf
    rows := rows.push row
    if opts.exec && row.errors.isEmpty then
      match parseElf elf with
      | .error _ => pure ()
      | .ok loaded =>
        match verifyProgram loaded.version loaded.text loaded.entryPc with
        | .error _ => pure ()
        | .ok prog =>
          let ir0 := liftVerifiedProgramWithRaw prog loaded.text
          let optIr := if opts.quick then CAbiExports.OptPreset.quick.pass.run ir0
            else if opts.full then fullPass.run ir0 else corePass.run ir0
          if opts.full then
            let st := collectPackedIrStats optIr
            let line := s!"{e.fileName}: {fullPass.name} stats: {st.formatCompact}"
            progress s!"[bench-mainnet] {line}"
            execLines := execLines.push line
          let plan0 := buildMachPlan ir0 (buildCfgSummary ir0)
          let planOpt := buildMachPlan optIr (buildCfgSummary optIr)
          let native? := (hostCompiler arch).map fun (n, c) =>
            let opt := if opts.quick then
                CAbiExports.compilePackedForArchWithPreset .quick (if arch == .arm64 then 1 else 2) optIr planOpt
              else c optIr planOpt
            (n, c ir0 plan0, opt)
          let (handled, unhandled) := syscallCoverage prog
          let covLine := s!"{e.fileName}: syscalls referenced {handled.length + unhandled.length}, " ++
            s!"handled by reference model {handled.length}; unhandled: " ++
            (if unhandled.isEmpty then "none" else ", ".intercalate (unhandled.map syscallName))
          progress s!"[bench-mainnet] {covLine}"
          execLines := execLines.push covLine
          let scenarios :=
            if e.fileName == "spl_token.so" then splTokenScenarios
            else genericScenarios (keyOf 0x44)
          for sc in scenarios do
            try
              let line ← execScenario e.fileName loaded prog optIr native? sc
              progress s!"[bench-mainnet] exec {line}"
              execLines := execLines.push line
            catch err =>
              let line := s!"FAIL {err}"
              progress s!"[bench-mainnet] exec {line}"
              execLines := execLines.push line
  let archStr := match arch with | .arm64 => "arm64" | .x86_64 => "x86_64" | .unknown => "unknown"
  let mut md := s!"## trjitt bench-mainnet ({rows.size} programs, host {archStr})\n\n"
  md := md ++ totalsLine rows ++ "\n\n### Loader + verifier\n\n" ++ loaderTable rows
  md := md ++ "\n### Verified `PackedIr` optimizer pipelines + pass firing\n\n" ++ passTable rows
  md := md ++ "\n### Native code generation (`MachPlan` + `Arm64Emit` / `X64Emit`)\n\n" ++ codegenTable rows
  if !execLines.isEmpty then
    md := md ++ "\n### Live differential execution\n\n"
    for l in execLines do
      md := md ++ s!"- {l}\n"
  IO.println md
  match opts.mdPath? with
  | some p => IO.FS.writeFile p md
  | none => pure ()
  let failed := rows.filter (!·.errors.isEmpty)
  let execFailed := execLines.filter (·.startsWith "FAIL")
  return if failed.isEmpty && execFailed.isEmpty then 0 else 1

end Trjitt.MainnetBench
