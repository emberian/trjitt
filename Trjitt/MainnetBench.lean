import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.ElfReloc
import Trjitt.SvmSyscalls
import Trjitt.Pass.Pipeline
import Trjitt.Pass.SuperInsn
import Trjitt.Emit.Arm64
import Trjitt.Emit.X64
import Trjitt.NativeExec
import Trjitt.FastPath

/-!
# Trjitt.MainnetBench

Whole-corpus compilation benchmark for real deployed Solana sBPF `.so` monoliths.

Given a directory (passed at runtime, so no paths are baked into the repository), every `*.so`
file is pushed through the complete trjitt pipeline and each stage is timed independently:

1. `Sbpf.parseElf` (`ElfReloc.loadRelocatedElf`): ELF64 parse + `.rel.dyn` relocation,
2. `Sbpf.verifyProgram`: static verifier + basic-block partitioner,
3. `optimizeSbpf` / `optimizeSbpfSuper`: the universally verified IR pipelines + pass telemetry,
4. `Emit.Arm64.compileIrArm64` and `Emit.X64.compileIrX64`: native ARMv8-A / x86-64 codegen.

Each stage also reports throughput in millions of sBPF instructions per second, and the ARMv8-A
backend additionally reports its far-branch layout statistics (`compileIrArm64Result`).

Optionally (`--exec`), a live differential smoke test serializes a Solana `AccountInfo` input
buffer, runs the reference interpreter `Sbpf.runFuel`, the optimized-IR interpreter, and the host
native JIT (both the direct and the optimized-IR backends) and compares exit code, remaining CU,
`r0`, and all writable guest memory bit-for-bit.
-/

namespace Trjitt.MainnetBench

open Trjitt.Sbpf
open Trjitt.SvmSyscalls
open Trjitt.Pass.Ir
open Trjitt.Pass.Pipeline
open Trjitt.Pass.SuperInsn
open Trjitt.NativeExec

/-! ## 1. Timing \& Formatting Helpers -/

/-- Evaluate `f ()` between two monotonic clock reads. `force` observes the result before the
second clock read so the measured interval covers the full (strict) computation. -/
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

/-- Count real instruction starts (LDDW counts once). -/
def countInsns (prog : VerifiedProgram) : Nat :=
  prog.insns.foldl (fun n o => if o.isSome then n + 1 else n) 0

/-- Right-pad `s` to width `w`. -/
def padR (s : String) (w : Nat) : String :=
  if s.length ≥ w then s else s ++ String.ofList (List.replicate (w - s.length) ' ')

/-! ## 2. Per-Program Benchmark Row -/

/-- Complete per-program measurement row. -/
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
  optNs         : Nat := 0
  superNs       : Nat := 0
  stats?        : Option PipelineStats := none
  superStats?   : Option SuperInsnStats := none
  armNs         : Nat := 0
  armBytes      : Nat := 0
  armChunks     : Nat := 0
  armVeneers    : Nat := 0
  armMaxSpan    : Nat := 0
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

/-- Run the complete parse → verify → optimize → native codegen pipeline on one ELF image. -/
def benchOne (name : String) (elf : ByteArray) : IO Row := do
  let mut row : Row := { name, fileBytes := elf.size, trailingZeros := trailingZeroBytes elf }
  -- 1. ELF parse + relocation
  progress s!"[bench-mainnet] {name}: parseElf ({elf.size} bytes)"
  let (parsed, parseNs) ← timed (fun _ => parseElf elf) fun r =>
    match r with | .ok l => l.text.size + l.rodata.size | .error _ => 0
  row := { row with parseNs }
  let loaded ← match parsed with
    | .ok l => pure l
    | .error e =>
      progress s!"[bench-mainnet] {name}: parseElf FAILED: {repr e}"
      return { row with errors := row.errors.push s!"parseElf: {repr e}" }
  let relocs := match Trjitt.ElfReloc.loadRelocatedElf elf with
    | .ok r => r.relocCount
    | .error _ => 0
  row := { row with version := versionName loaded.version, textBytes := loaded.text.size,
                    rodataBytes := loaded.rodata.size, relocs }
  -- 2. Static verification + basic-block partitioning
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
  row := { row with insns, slots := prog.numSlots, blocks := prog.blocks.size }
  -- 3. Verified optimization pipelines
  progress s!"[bench-mainnet] {name}: optimizeSbpf ({insns} insns, {prog.blocks.size} blocks)"
  let (optIr, optNs) ← timed (fun _ => optimizeSbpf prog) fun p => p.ops.size + 1
  row := { row with optNs, stats? := some (collectPipelineStats optIr) }
  progress s!"[bench-mainnet] {name}: optimizeSbpfSuper"
  let (superProg, superNs) ← timed (fun _ => optimizeSbpfSuper prog) fun p => p.ops.size + 1
  row := { row with superNs, superStats? := some (collectSuperInsnStats superProg) }
  -- 4. Native ARMv8-A codegen
  progress s!"[bench-mainnet] {name}: compileIrArm64"
  let (armRes, armNs) ← timed (fun _ => Trjitt.Emit.Arm64.compileIrArm64SplitResult optIr)
    fun r => r.bytes.size + 1
  row := { row with armNs, armBytes := armRes.bytes.size, armHash := fnv64 armRes.bytes, armChunks := armRes.numChunks,
                    armVeneers := armRes.numVeneers, armMaxSpan := armRes.maxCondSpan }
  if armRes.bytes.size == 0 then
    row := { row with errors := row.errors.push "compileIrArm64: empty code" }
  if armRes.maxCondSpan ≥ Trjitt.Emit.Arm64.imm19ReachWords then
    let msg := s!"compileIrArm64: imm19 span {armRes.maxCondSpan} words out of range"
    row := { row with errors := row.errors.push msg }
  if !armRes.layoutConsistent then
    row := { row with errors := row.errors.push "compileIrArm64: emitted lengths diverged from measured layout" }
  -- 5. Native x86-64 codegen
  progress s!"[bench-mainnet] {name}: compileIrX64"
  let (x64Res, x64Ns) ← timed (fun _ => Trjitt.Emit.X64.compileIrX64 optIr)
    fun r => match r with | .ok b => b.size + 1 | .error _ => 0
  row := { row with x64Ns }
  match x64Res with
  | .ok b =>
    row := { row with x64Bytes := b.size, x64Hash := fnv64 b }
    if b.size == 0 then row := { row with errors := row.errors.push "compileIrX64: empty code" }
  | .error e =>
    row := { row with errors := row.errors.push s!"compileIrX64: {e}" }
  progress s!"[bench-mainnet] {name}: done (errors={row.errors.size})"
  return row

/-! ## 3. Markdown Report Tables -/

def tableHeader (cols : List String) : String :=
  "| " ++ " | ".intercalate cols ++ " |\n|" ++ String.join (cols.map fun _ => "---|") ++ "\n"

def tableRow (cells : List String) : String :=
  "| " ++ " | ".intercalate cells ++ " |\n"

def statusOf (r : Row) : String :=
  if r.errors.isEmpty then "OK" else "FAIL: " ++ "; ".intercalate r.errors.toList

/-- Loader + verifier table. -/
def loaderTable (rows : Array Row) : String := Id.run do
  let mut s := tableHeader ["program", "sBPF", "file KiB", "trailing 0x00 KiB", ".text KiB",
    "ro image KiB", "relocs", "parse ms", "verify ms", "insns", "slots", "blocks", "verify Minsn/s", "status"]
  for r in rows do
    s := s ++ tableRow [r.name, r.version, kbOf r.fileBytes, kbOf r.trailingZeros, kbOf r.textBytes,
      kbOf r.rodataBytes, toString r.relocs, msOf r.parseNs, msOf r.verifyNs, toString r.insns,
      toString r.slots, toString r.blocks, minsnsPerSec r.insns r.verifyNs, statusOf r]
  return s

/-- Optimizer timing + pass-firing table. -/
def passTable (rows : Array Row) : String := Id.run do
  let mut s := tableHeader ["program", "optimizeSbpf ms", "Minsn/s", "optimizeSbpfSuper ms", "Minsn/s",
    "nopElim", "fusedCmpBr", "checkedWin", "fastMem", "frameBump", "fastStack",
    "rot64", "rot32", "csel64", "ubfx64", "shiftAdd64", "loadPair", "storePair", "slotsFused"]
  for r in rows do
    match r.stats?, r.superStats? with
    | some p, some q =>
      s := s ++ tableRow [r.name, msOf r.optNs, minsnsPerSec r.insns r.optNs, msOf r.superNs,
        minsnsPerSec r.insns r.superNs, toString p.nopEliminations, toString p.fusedCmpBranches,
        toString p.checkedWindows, toString p.fastMemOps, toString p.frameBumps, toString p.fastStackOps,
        toString q.rot64Count, toString q.rot32Count, toString q.csel64Count, toString q.ubfx64Count,
        toString q.shiftAdd64Count, toString q.loadPair64Count, toString q.storePair64Count,
        toString q.fusedSlotsSaved]
    | _, _ =>
      s := s ++ tableRow ([r.name] ++ List.replicate 18 "-")
  return s

/-- Native codegen table. -/
def codegenTable (rows : Array Row) : String := Id.run do
  let mut s := tableHeader ["program", "insns", "ARM64 ms", "ARM64 Minsn/s", "ARM64 KiB", "B/insn",
    "chunks", "veneers", "max imm19 span (words)", "x86-64 ms", "x86-64 Minsn/s", "x86-64 KiB", "B/insn", "ARM64 fnv64", "x86-64 fnv64"]
  for r in rows do
    s := s ++ tableRow [r.name, toString r.insns, msOf r.armNs, minsnsPerSec r.insns r.armNs,
      kbOf r.armBytes, fixed1 r.armBytes r.insns, toString r.armChunks, toString r.armVeneers,
      toString r.armMaxSpan, msOf r.x64Ns, minsnsPerSec r.insns r.x64Ns, kbOf r.x64Bytes,
      fixed1 r.x64Bytes r.insns, hex64 r.armHash, hex64 r.x64Hash]
  return s

/-- Corpus-wide totals line. -/
def totalsLine (rows : Array Row) : String :=
  let ok := rows.filter (·.errors.isEmpty)
  let sum (f : Row → Nat) := rows.foldl (fun a r => a + f r) 0
  let insns := sum (·.insns)
  let tParse := sum (·.parseNs)
  let tVer := sum (·.verifyNs)
  let tOpt := sum (·.optNs)
  let tSup := sum (·.superNs)
  let tArm := sum (·.armNs)
  let tX64 := sum (·.x64Ns)
  s!"**{ok.size}/{rows.size} programs OK** — {insns} sBPF instructions total; " ++
  s!"parse {msOf tParse} ms, verify {msOf tVer} ms, optimizeSbpf {msOf tOpt} ms " ++
  s!"({minsnsPerSec insns tOpt} Minsn/s), optimizeSbpfSuper {msOf tSup} ms, " ++
  s!"ARM64 codegen {msOf tArm} ms ({minsnsPerSec insns tArm} Minsn/s, {kbOf (sum (·.armBytes))} KiB), " ++
  s!"x86-64 codegen {msOf tX64} ms ({minsnsPerSec insns tX64} Minsn/s, {kbOf (sum (·.x64Bytes))} KiB)."

/-! ## 4. Live Differential Execution Smoke Test -/

/-- Raw 32-byte public key filled with a single byte. -/
def keyOf (b : UInt8) : ByteArray :=
  Id.run do
    let mut out := ByteArray.emptyWithCapacity 32
    for _ in [0:32] do
      out := out.push b
    return out

/-- Base58-decoded `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` (SPL Token program id). -/
def splTokenProgramId : ByteArray := ByteArray.mk #[
  0x06, 0xdd, 0xf6, 0xe1, 0xd7, 0x65, 0xa1, 0x93, 0xd9, 0xcb, 0xe1, 0x46, 0xce, 0xeb, 0x79, 0xac,
  0x1c, 0xb4, 0x85, 0xed, 0x5f, 0x5b, 0x37, 0x91, 0x3a, 0x8c, 0xf5, 0x85, 0x7e, 0xff, 0x00, 0xa9]

/-- A serialized Solana input scenario. -/
structure ExecScenario where
  label  : String
  input  : ByteArray
  /-- Optional semantic check on the final input region (e.g. decoded account state). -/
  check? : Option (ByteArray → Except String String) := none

/-- SPL Token `InitializeMint2` (tag 20) on a fresh rent-exempt 82-byte mint account, plus an
empty-instruction-data call (`InvalidInstruction` path). -/
def splTokenScenarios : Array ExecScenario :=
  let mint : SolanaAccountInput := {
    key := keyOf 0x11, owner := splTokenProgramId, lamports := 1000000000,
    data := Trjitt.Sbpf.zeroByteArray 82, isSigner := false, isWritable := true }
  let ixInit : ByteArray :=
    (ByteArray.mk #[20, 6]) ++ keyOf 0x22 ++ ByteArray.mk #[0]
  let (inInit, _) := serializeSolanaInput splTokenProgramId #[mint] ixInit
  let (inEmpty, _) := serializeSolanaInput splTokenProgramId #[mint] ByteArray.empty
  -- Serialized account data starts after: count(8) + flags(4) + pad(4) + key(32) + owner(32)
  -- + lamports(8) + data_len(8) = 96. SPL `Mint` = COption<Pubkey>(36) | supply u64 | decimals u8
  -- | is_initialized bool | COption<Pubkey> freeze_authority(36).
  let checkMint (buf : ByteArray) : Except String String := do
    let d := buf.extract 96 (96 + 82)
    if d.size != 82 then throw "mint data truncated"
    let tag := d.get! 0
    let authOk := (List.range 32).all fun i => d.get! (4 + i) == 0x22
    let supply := readU64LE d 36
    let decimals := d.get! 44
    let init := d.get! 45
    let freezeTag := d.get! 46
    if tag == 1 && authOk && supply == 0 && decimals == 6 && init == 1 && freezeTag == 0 then
      pure "mint state decoded: authority=Some(0x22..22), supply=0, decimals=6, is_initialized=1, freeze=None"
    else
      throw s!"unexpected mint state tag={tag} authOk={authOk} supply={supply} decimals={decimals} init={init} freeze={freezeTag}"
  -- Full-path Transfer (tag 3) and MintTo (tag 7) over initialized 165-byte token accounts.
  -- `Account` = mint(32) | owner(32) | amount u64 @64 | delegate COption(36) | state u8 @108
  -- | is_native COption<u64>(12) | delegated_amount u64 | close_authority COption(36).
  let u64le (v : UInt64) : ByteArray := ByteArray.mk ((List.range 8).toArray.map fun i => (v >>> (8 * i).toUInt64).toUInt8)
  let tokenAcct (mint owner : ByteArray) (amount : UInt64) : ByteArray :=
    mint ++ owner ++ u64le amount ++ Trjitt.Sbpf.zeroByteArray 36 ++ ByteArray.mk #[1] ++
      Trjitt.Sbpf.zeroByteArray (12 + 8 + 36)
  let mintData (auth : ByteArray) (supply : UInt64) : ByteArray :=
    ByteArray.mk #[1, 0, 0, 0] ++ auth ++ u64le supply ++ ByteArray.mk #[6, 1] ++ Trjitt.Sbpf.zeroByteArray 36
  let mintKey := keyOf 0x11
  let authKey := keyOf 0x22
  let systemId := Trjitt.Sbpf.zeroByteArray 32
  let mintAcct : SolanaAccountInput := {
    key := mintKey, owner := splTokenProgramId, lamports := 1461600, data := mintData authKey 1000000 }
  let src : SolanaAccountInput := {
    key := keyOf 0x55, owner := splTokenProgramId, lamports := 2039280, data := tokenAcct mintKey authKey 1000000 }
  let dst : SolanaAccountInput := {
    key := keyOf 0x66, owner := splTokenProgramId, lamports := 2039280, data := tokenAcct mintKey (keyOf 0x77) 5 }
  let auth : SolanaAccountInput := {
    key := authKey, owner := systemId, lamports := 1000000000, data := ByteArray.empty,
    isSigner := true, isWritable := false }
  let (inXfer, _) := serializeSolanaInput splTokenProgramId #[src, dst, auth]
    (ByteArray.mk #[3] ++ u64le 250000)
  let (inMintTo, _) := serializeSolanaInput splTokenProgramId #[mintAcct, dst, auth]
    (ByteArray.mk #[7] ++ u64le 4242)
  #[{ label := "InitializeMint2", input := inInit, check? := some checkMint },
    { label := "empty-ix", input := inEmpty },
    { label := "Transfer", input := inXfer },
    { label := "MintTo", input := inMintTo }]

/-- Generic scenarios for programs without a known instruction encoding. -/
def genericScenarios (programId : ByteArray) : Array ExecScenario :=
  let acc : SolanaAccountInput := {
    key := keyOf 0x33, owner := programId, lamports := 5000000,
    data := Trjitt.Sbpf.zeroByteArray 64, isSigner := true, isWritable := true }
  let (in0, _) := serializeSolanaInput programId #[] ByteArray.empty
  let (in1, _) := serializeSolanaInput programId #[acc] (ByteArray.mk #[0, 1, 2, 3, 4, 5, 6, 7])
  #[{ label := "no-accounts", input := in0 },
    { label := "1-account+8B-ix", input := in1 }]

/-- Agave runtime syscall names (resolved to their Murmur3-32 hashes at runtime), used to name
the syscall sites referenced by a program and the syscall at which a run halted. -/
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

/-- Name of a syscall hash (`0x…` if it is not a known Agave syscall). -/
def syscallName (hash : UInt32) : String :=
  match agaveSyscallNames.find? (fun n => Trjitt.ElfReloc.murmur3_32_str n == hash) with
  | some n => n
  | none => s!"0x{String.ofList (Nat.toDigits 16 hash.toNat)}"

/-- Syscall hashes the trjitt reference handler implements (`solanaBuiltinSyscallHandler`). -/
def handledSyscalls : List UInt32 :=
  [SYS_ABORT, SYS_SOL_PANIC, SYS_SOL_LOG, SYS_SOL_LOG_64, SYS_SOL_LOG_COMPUTE_UNITS, SYS_SOL_MEMCPY,
   SYS_SOL_MEMMOVE, SYS_SOL_MEMSET, SYS_SOL_MEMCMP, SYS_SOL_GET_CLOCK_SYSVAR, SYS_SOL_GET_RENT_SYSVAR,
   SYS_SOL_GET_SYSVAR]

/-- Distinct syscall hashes referenced by `callSyscall` sites, partitioned into
`(handled, unhandled)` by the reference syscall handler. -/
def syscallCoverage (prog : VerifiedProgram) : List UInt32 × List UInt32 := Id.run do
  let mut seen : Array UInt32 := #[]
  for o in prog.insns do
    if let some (.callSyscall h) := o then
      if !seen.contains h then seen := seen.push h
  return seen.toList.partition (handledSyscalls.contains ·)

/-- Localize a non-`ok` halt: the faulting instruction (for syscall halts the reference
interpreter has already advanced `pc` past the `call`, so step back one instruction). -/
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

/-- Execute one scenario on the reference interpreter, the optimized-IR interpreter, and (if
available) the host native JIT for both the direct and optimized-IR backends; returns a report
line, throwing on any divergence. -/
def execScenario (name : String) (loaded : LoadedElf) (prog : VerifiedProgram) (optIr : IrProg)
    (nativeCode? : Option (String × ByteArray × ByteArray)) (sc : ExecScenario)
    (cuLimit : Int64 := 200000) : IO String := do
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
  let roVaddr := if loaded.version.lowerRodataVaddr then 0 else loaded.rodataVaddr
  let heapSize := 32768
  let initVm : VmState := {
    regs   := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, initR10]
    pc     := prog.entryPc
    cu     := cuLimit
    frames := #[]
    mem    := {
      rodata := { vaddr := roVaddr, data := loaded.rodata, writable := false }
      stack  := { vaddr := 0x200000000, data := Trjitt.Sbpf.zeroByteArray stackSize, writable := true }
      heap   := { vaddr := 0x300000000, data := Trjitt.Sbpf.zeroByteArray heapSize, writable := true }
      input  := { vaddr := 0x400000000, data := sc.input, writable := true }
    }
  }
  let fuel : Nat := cuLimit.toInt.toNat + 16
  let (refRes, refNs) ← timed (fun _ => Trjitt.Sbpf.runFuel prog solanaBuiltinSyscallHandler fuel initVm)
    fun r => match r with | .halt _ s => s.pc + 1 | .cont s => s.pc + 1
  let (refCode, refVm) ← match refRes with
    | .halt c s => pure (c, s)
    | .cont _ => throw <| IO.userError s!"{name}/{sc.label}: reference interpreter did not halt"
  let (optCode, optVm) ← match runIrFuel optIr solanaBuiltinSyscallHandler fuel initVm with
    | .halt c s => pure (c, s)
    | .cont _ => throw <| IO.userError s!"{name}/{sc.label}: optimized IR interpreter did not halt"
  if optCode != refCode || optVm.cu != refVm.cu || (refCode == .ok && optVm.getReg 0 != refVm.getReg 0) ||
     optVm.mem.input.data != refVm.mem.input.data || optVm.mem.stack.data != refVm.mem.stack.data ||
     optVm.mem.heap.data != refVm.mem.heap.data then
    throw <| IO.userError s!"{name}/{sc.label}: optimizeSbpf IR diverged from Sbpf.runFuel"
  let cuUsed := (cuLimit - refVm.cu).toInt.toNat
  let semNote ← match sc.check? with
    | none => pure ""
    | some chk =>
      match chk refVm.mem.input.data with
      | .ok note => pure s!"; {note}"
      | .error e => throw <| IO.userError s!"{name}/{sc.label}: semantic check failed: {e}"
  let site := if refCode == .ok then "" else haltSite prog refCode refVm
  let refLine := s!"exit={repr refCode}{site}, r0=0x{String.ofList (Nat.toDigits 16 (refVm.getReg 0).toNat)}, CU used={cuUsed}, ref-interp {fixed3 refNs 1000} us{semNote}"
  match nativeCode? with
  | none => return s!"{name}/{sc.label}: {refLine}; IR interp bit-exact (no native backend on this host)"
  | some (bName, codeSbpf, codeIr) =>
    let mut nativeNotes : Array String := #[]
    for (kind, code) in [("sbpf-jit", codeSbpf), ("opt-ir-jit", codeIr)] do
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
    return s!"{name}/{sc.label}: {refLine}; IR interp + native {bName} [{", ".intercalate nativeNotes.toList}] bit-exact PASS"

/-! ## 5. Driver -/

/-- Options for `bench-mainnet`. -/
structure Opts where
  dir      : String
  exec     : Bool := false
  only     : Array String := #[]
  mdPath?  : Option String := none
  /-- Execute the `optimizeSbpfFull` IR (all verified passes) instead of `optimizeSbpf`. -/
  full     : Bool := false

def parseOpts (args : List String) : Except String Opts := do
  let rec go (rest : List String) (dir? : Option String) (o : Opts) : Except String Opts := do
    match rest with
    | [] =>
      match dir? with
      | some d => pure { o with dir := d }
      | none => throw "bench-mainnet: missing <dir> argument"
    | "--exec" :: tl => go tl dir? { o with exec := true }
    | "--full" :: tl => go tl dir? { o with full := true }
    | "--only" :: n :: tl => go tl dir? { o with only := o.only.push n }
    | "--md" :: p :: tl => go tl dir? { o with mdPath? := some p }
    | a :: tl =>
      if a.startsWith "--" then throw s!"bench-mainnet: unknown option {a}"
      else match dir? with
        | none => go tl (some a) o
        | some _ => throw s!"bench-mainnet: unexpected extra argument {a}"
  go args none { dir := "" }

/-- Native backend compile functions for the host, if any. -/
def hostCompilers (arch : HostArch) :
    Option (String × (VerifiedProgram → ByteArray) × (IrProg → ByteArray)) :=
  match arch with
  | .arm64 => some ("arm64-lnsym", Trjitt.Emit.Arm64.compileSbpfArm64, Trjitt.Emit.Arm64.compileIrArm64)
  | .x86_64 => some ("x86_64-zellic", Trjitt.Emit.X64.compileSbpfX64Bytes, Trjitt.Emit.X64.compileIrX64Bytes)
  | .unknown => none

/-- `trjitt bench-mainnet <dir> [--exec] [--only <file.so>] [--md <out.md>]`. -/
def runBenchMainnet (args : List String) : IO UInt32 := do
  let opts ← match parseOpts args with
    | .ok o => pure o
    | .error e => throw <| IO.userError e
  let entries ← System.FilePath.readDir opts.dir
  let files := (entries.filter fun e => e.fileName.endsWith ".so" &&
      (opts.only.isEmpty || opts.only.contains e.fileName)).qsort
    (fun a b => a.fileName < b.fileName)
  if files.isEmpty then
    throw <| IO.userError s!"bench-mainnet: no .so files in {opts.dir}"
  let arch ← hostArch
  let mut rows : Array Row := #[]
  let mut execLines : Array String := #[]
  for e in files do
    let elf ← IO.FS.readBinFile e.path
    let row ← benchOne e.fileName elf
    rows := rows.push row
    if opts.exec && row.errors.isEmpty then
      match parseElf elf with
      | .error _ => pure ()
      | .ok loaded =>
        match verifyProgram loaded.version loaded.text loaded.entryPc with
        | .error _ => pure ()
        | .ok prog =>
          let optIr := if opts.full then Trjitt.Pass.FullPipeline.optimizeSbpfFull prog else optimizeSbpf prog
          if opts.full then
            let base := optimizeSbpf prog
            let diff := (List.range optIr.ops.size).foldl
              (fun n i => if optIr.ops[i]! != base.ops[i]! then n + 1 else n) 0
            let st := Trjitt.Pass.FullPipeline.collectFullPipelineStats (liftSbpf prog)
            let line := s!"{e.fileName}: optimizeSbpfFull differs from optimizeSbpf in {diff} slots; " ++
              s!"affine={st.affineRewrites} corpusShift={st.corpusShiftCollapses} spill={repr st.spillStats}"
            progress s!"[bench-mainnet] {line}"
            execLines := execLines.push line
          let native? := (hostCompilers arch).map fun (n, cS, cI) => (n, cS prog, cI optIr)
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
  md := md ++ "\n### Verified optimizer pipelines + pass firing\n\n" ++ passTable rows
  md := md ++ "\n### Native code generation\n\n" ++ codegenTable rows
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

#trjitt_assert_fast_path benchOne [Trjitt.Pass.Pipeline.optimizeSbpf, Trjitt.Pass.SuperInsn.optimizeSbpfSuper]
#trjitt_assert_fast_path runBenchMainnet [Trjitt.Pass.Pipeline.optimizeSbpf, Trjitt.Pass.FullPipeline.optimizeSbpfFull]

end Trjitt.MainnetBench
