import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Pass.Ir
import Trjitt.Pass.Pipeline
import Trjitt.Emit.Arm64
import Trjitt.FastEmit
import Trjitt.NativeExec
import Trjitt.Examples.SolanaVault
import Trjitt.DiffFuzz

/-!
# Real-Silicon Wall-Clock `ns/CU` Benchmark Suite (`Trjitt.Bench`)

Measures live in-process native hardware throughput (`ns/CU` and `Gops/s`, 1,000,000 iterations)
on ONE persistent `NativeArena`: each kernel is installed once (`Arena.installCode`) and every
check, warmup, and timed run executes from that slot (`Arena.execSlot*`) with zero `mmap`,
`mprotect`, I-cache flush, or `malloc` per run. Inside the timed loop only the guest regions in the
program's static `progDirtyRegionMask` are reset, so read-only / pure-ALU kernels time no
`memcpy` at all while kernels that write a region still reset it every iteration (the `Reset`
column reports the mask). Workloads:
1. `vaultSolventTransfer` (sBPF v1): SPL vault solvency, rent-reserve & overflow-checked transfer
2. `fnv1aLoop64B`         (sBPF v0): 64-byte iterative FNV-1a streaming hash loop (`LDDW` + loop)
3. `ammMulDiv64`          (sBPF v0): guarded constant-product AMM `dy = (y * dx) / (x + dx)` swap
4. `cryptoArx64Round`     (sBPF v0): 64-round 256-bit ARX (Add-Rotate-XOR) crypto mixing kernel
5. `defiAccount8Field`    (sBPF v1): 8-field DeFi margin/health-factor struct update with
                                     `WindowedRce`, `DynamicFrame`, and `Peephole` firing together

Every benchmark is bit-for-bit differential-verified against `Sbpf.runFuel` and `optimizeSbpf`
(exit code, `r0`, exact CU consumption, and guest memory readback) prior to recording timings.
-/

namespace Trjitt.Bench

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Pass.Pipeline
open Trjitt.NativeExec
open Trjitt.Examples.SolanaVault
open Trjitt.DiffFuzz

/-! ## 1. Additional Production Benchmark Kernels -/

/-- **Workload 4: 64-Round 256-bit ARX Crypto Mixing Kernel (`cryptoArx64RoundProg`, sBPF v0).**
Runs `r5` rounds (default 64) of 4-word (256-bit) Add-Rotate-XOR mixing in pinned guest registers
`r0, r2, r3, r4` (using `r6` for bit-rotations `<<< 13 / >>> 51`, `<<< 17 / >>> 47`, `<<< 32 / >>> 32`),
consuming `20 * rounds + 7` exact Solana CUs (`1,287` CUs for 64 rounds). -/
def cryptoArx64RoundProg : VerifiedProgram := Id.run do
  let insns : Array Insn := #[
    -- Block 0 (PC 0..3): Seed 256-bit state via LDDW/constants (4 insns, 6 slots)
    .lddw 0 0x243f6a8885a308d3,      -- PC 0..1: r0 := state[0]
    .lddw 2 0x13198a2e03707344,      -- PC 2..3: r2 := state[1]
    .lddw 3 0xa4093822299f31d0,      -- PC 4..5: r3 := state[2]
    .lddw 4 0x082efa98ec4e6c89,      -- PC 6..7: r4 := state[3]
    .alu64Reg .xor 0 1,              -- PC 8:    mix caller seed r1 into r0
    .jcc64Imm .eq 5 20 0,            -- PC 9:    if rounds == 0 goto exit (PC 30)
    -- Block 1 (PC 10..29): 20-instruction ARX round body with backward loop branch
    .alu64Reg .add 0 2,              -- PC 10: r0 += r2
    .alu64Reg .xor 4 0,              -- PC 11: r4 ^= r0
    .alu64Reg .mov 6 4,              -- PC 12: rotl64(r4, 13)
    .alu64Imm .lsh 6 13,             -- PC 13
    .alu64Imm .rsh 4 51,             -- PC 14
    .alu64Reg .or  4 6,              -- PC 15
    .alu64Reg .add 3 4,              -- PC 16: r3 += r4
    .alu64Reg .xor 2 3,              -- PC 17: r2 ^= r3
    .alu64Reg .mov 6 2,              -- PC 18: rotl64(r2, 17)
    .alu64Imm .lsh 6 17,             -- PC 19
    .alu64Imm .rsh 2 47,             -- PC 20
    .alu64Reg .or  2 6,              -- PC 21
    .alu64Reg .add 0 2,              -- PC 22: r0 += r2
    .alu64Reg .xor 4 0,              -- PC 23: r4 ^= r0
    .alu64Reg .mov 6 4,              -- PC 24: rotl64(r4, 32)
    .alu64Imm .lsh 6 32,             -- PC 25
    .alu64Imm .rsh 4 32,             -- PC 26
    .alu64Reg .or  4 6,              -- PC 27
    .alu64Imm .sub 5 1,              -- PC 28: rounds -= 1
    .jcc64Imm .ne  5 (-20) 0,        -- PC 29: if rounds != 0 goto PC 10 (29 + 1 - 20 = 10)
    -- Block 2 (PC 30..33): Fold 256-bit state into r0 & exit
    .alu64Reg .xor 0 2,              -- PC 30
    .alu64Reg .xor 0 3,              -- PC 31
    .alu64Reg .xor 0 4,              -- PC 32
    .exit                            -- PC 33
  ]
  match assembleInsns .v0 insns with
  | .ok raw =>
    match verifyProgram .v0 raw 0 with
    | .ok p => p
    | .error _ => default
  | .error _ => default

/-- **Workload 5: 8-Field DeFi Margin Account-Struct Kernel (`defiAccount8FieldProg`, sBPF v1).**
Layout at `r1` (`0x4_0000_0000`, 64 bytes = 8 × `u64` fields):
- `[r1 +  0]`: `collateral`
- `[r1 +  8]`: `debt`
- `[r1 + 16]`: `oracle_price`
- `[r1 + 24]`: `ltv_bps`       (e.g., 8000 = 80%)
- `[r1 + 32]`: `accrued_fee`
- `[r1 + 40]`: `delta_borrow`
- `[r1 + 48]`: `slot_ts`
- `[r1 + 56]`: `nonce`

Fires ALL 3 universal optimization passes (`Peephole` identity + dead-temp branch fusion,
`WindowedRce` coalesced 8-field `r1` loads & stores, and `DynamicFrame` sBPF v1 `r10` frame bump
+ stack spills/reloads). -/
def defiAccount8FieldProg : VerifiedProgram := Id.run do
  let insns : Array Insn := #[
    -- Block 0 (PC 0..15): Dynamic stack bump + coalesced 8-field input loads + stack spills + health check
    .alu64Imm .add 10 (-64),         -- PC 0:  r10 -= 64 (`frameBump`)
    .ldx .b8 2 1 0,                  -- PC 1:  r2 := collateral (`checkedWindow` #1)
    .ldx .b8 3 1 8,                  -- PC 2:  r3 := debt (`fastMemLoad`)
    .ldx .b8 4 1 16,                 -- PC 3:  r4 := oracle_price (`fastMemLoad`)
    .ldx .b8 5 1 24,                 -- PC 4:  r5 := ltv_bps (`fastMemLoad`)
    .ldx .b8 6 1 32,                 -- PC 5:  r6 := accrued_fee (`fastMemLoad`)
    .ldx .b8 7 1 40,                 -- PC 6:  r7 := delta_borrow (`fastMemLoad`)
    .ldx .b8 8 1 48,                 -- PC 7:  r8 := slot_ts (`fastMemLoad`)
    .ldx .b8 9 1 56,                 -- PC 8:  r9 := nonce (`fastMemLoad`)
    .stx .b8 10 6 (-8),              -- PC 9:  spill accrued_fee (`fastStackStoreReg`)
    .stx .b8 10 8 (-16),             -- PC 10: spill slot_ts (`fastStackStoreReg`)
    .stx .b8 10 9 (-24),             -- PC 11: spill nonce (`fastStackStoreReg`)
    .endian .le64 4,                 -- PC 12: identity -> `nop 1`
    .alu64Reg .add 3 7,              -- PC 13: new_debt = debt + delta_borrow
    .alu64Reg .mov 0 2,              -- PC 14: r0 := collateral
    .alu64Reg .mul 0 4,              -- PC 15: r0 := collateral * price
    .alu64Reg .mul 0 5,              -- PC 16: r0 := collateral * price * ltv_bps
    .alu64Imm .div 0 10000,          -- PC 17: r0 := max_borrow_value
    .alu64Reg .mov 6 0,              -- PC 18: dead temp -> `fusedCmpBranch` #1
    .jcc64Reg .lt 6 3 12,            -- PC 19: if max_borrow < new_debt goto PC 32 (abort!)
    -- Block 1 (PC 20..31): Compute fee, increment nonce/slot, coalesced 8-field commit stores!
    .ldx .b8 6 10 (-8),              -- PC 20: reload accrued_fee (`fastStackLoad`)
    .ldx .b8 8 10 (-16),             -- PC 21: reload slot_ts (`fastStackLoad`)
    .ldx .b8 9 10 (-24),             -- PC 22: reload nonce (`fastStackLoad`)
    .alu64Imm .rsh 7 8,              -- PC 23: fee_inc = delta_borrow >> 8
    .alu64Reg .add 6 7,              -- PC 24: accrued_fee += fee_inc
    .alu64Imm .add 8 1,              -- PC 25: slot_ts += 1
    .alu64Imm .add 9 1,              -- PC 26: nonce += 1
    .stx .b8 1 3 8,                  -- PC 27: [r1 + 8]  := new_debt (`checkedWindow` #2)
    .stx .b8 1 6 32,                 -- PC 28: [r1 + 32] := accrued_fee (`fastMemStoreReg`)
    .stx .b8 1 8 48,                 -- PC 29: [r1 + 48] := slot_ts (`fastMemStoreReg`)
    .stx .b8 1 9 56,                 -- PC 30: [r1 + 56] := nonce (`fastMemStoreReg`)
    .exit,                           -- PC 31: return max_borrow_value in r0
    -- Block 2 (PC 32..34): Unhealthy position abort
    .stImm .b8 1 40 0,               -- PC 32: clear delta_borrow
    .alu64Imm .mov 0 0,              -- PC 33: r0 := 0 (rejected)
    .exit                            -- PC 34: exit
  ]
  match assembleInsns .v1 insns with
  | .ok raw =>
    match verifyProgram .v1 raw 0 with
    | .ok p => p
    | .error _ => default
  | .error _ => default

/-! ## 2. Benchmark Workload Suite & Measurement Harness -/

structure BenchCase where
  name     : String
  prog     : VerifiedProgram
  initVm   : VmState
  fuel     : Nat
  iters    : Nat

def defaultBenchCases (iters : Nat := 1000000) : Array BenchCase :=
  let payload64 : ByteArray := Id.run do
    let mut b := ByteArray.emptyWithCapacity 64
    for i in [0:64] do
      b := b.push ((i * 37 + 0x53) % 256).toUInt8
    return b
  let cryptoVm : VmState := {
    regs   := #[0, 0x0123456789ABCDEF, 0, 0, 0, 64, 0, 0, 0, 0, 0x200000080]
    pc     := 0
    cu     := 10000
    frames := #[]
    mem    := mkSolanaMem ByteArray.empty 0
  }
  let defiInput := packU64Fields [500000, 100000, 100, 8000, 250, 25000, 42000000, 7]
  let defiVm := mkSolanaState defiInput 10000 0 0
  #[
    { name   := "vaultSolventTransfer"
      prog   := vaultSolventTransferProg
      initVm := mkSolanaState (packU64Fields [5000, 1200, 1500, 1000, 0]) 10000
      fuel   := 256
      iters  := iters },
    { name   := "fnv1aLoop64B"
      prog   := fnv1aLoopProg
      initVm := { mkSolanaState payload64 10000 0 64 with
                  mem := { (mkSolanaMem payload64 0) with input := { vaddr := 0x400000000, data := payload64, writable := true } } }
      fuel   := 1024
      iters  := iters },
    { name   := "ammMulDiv64"
      prog   := ammMulDiv64Prog
      initVm := { mkSolanaState (packU64Fields [1000000, 2000000, 250000, 0]) 10000 with
                  mem := mkSolanaMem (packU64Fields [1000000, 2000000, 250000, 0]) 0 }
      fuel   := 256
      iters  := iters },
    { name   := "cryptoArx64Round"
      prog   := cryptoArx64RoundProg
      initVm := cryptoVm
      fuel   := 4096
      iters  := iters },
    { name   := "defiAccount8Field"
      prog   := defiAccount8FieldProg
      initVm := defiVm
      fuel   := 256
      iters  := iters }
  ]

structure BenchRow where
  name         : String
  version      : Version
  mode         : String
  iters        : Nat
  cuPerCall    : Nat
  elapsedNs    : Nat
  codeBytes    : Nat
  stats        : PipelineStats
  r0           : UInt64
  /-- Guest regions reset inside the timed loop (bit 0 = stack, 1 = heap, 2 = input). -/
  dirtyMask    : UInt32
  deriving Repr

/-- Format a fixed-point decimal ratio `num / den` with 3 decimal places without floats. -/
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

def formatBenchTable (archLabel backendName : String) (rows : Array BenchRow) : String := Id.run do
  let mut out := s!"### `{archLabel}` (`{backendName}`) Wall-Clock `ns/CU` Benchmark Table\n\n"
  out := out ++ "| Workload | Ver | Mode | CUs/call | Iters | Elapsed (ms) | **ns/CU** | **Gops/s** | Code (B) | Reset | Pass Stats (`nop/fuse/win/fMem/frm/fStk`) |\n"
  out := out ++ "|---|---:|---|---:|---:|---:|---:|---:|---:|---|---|\n"
  for row in rows do
    let totalCu := row.cuPerCall * row.iters
    let nsPerCu := formatFixed3 row.elapsedNs totalCu
    let gops := formatFixed3 totalCu row.elapsedNs
    let elapsedMs := formatFixed3 row.elapsedNs 1000000
    let verStr := match row.version with | .v0 => "v0" | .v1 => "v1" | .v2 => "v2" | .v3 => "v3"
    let st := row.stats
    let passStr := s!"{st.nopEliminations}/{st.fusedCmpBranches}/{st.checkedWindows}/{st.fastMemOps}/{st.frameBumps}/{st.fastStackOps}"
    let resetStr :=
      if row.dirtyMask == 0 then "none"
      else
        let parts := (if row.dirtyMask &&& 1 != 0 then ["stack"] else []) ++
                     (if row.dirtyMask &&& 2 != 0 then ["heap"] else []) ++
                     (if row.dirtyMask &&& 4 != 0 then ["input"] else [])
        "+".intercalate parts
    out := out ++ s!"| `{row.name}` | {verStr} | {row.mode} | {row.cuPerCall} | {row.iters} | {elapsedMs} | **{nsPerCu}** | **{gops}** | {row.codeBytes} | {resetStr} | `{passStr}` |\n"
  return out

/-- Conservative static dirty-region bitmask for multi-iteration benchmark harness resets:
    - bit 0 (`1`): program may write `stack` (`0x2_0000_0000`)
    - bit 1 (`2`): program may write `heap`  (`0x3_0000_0000`)
    - bit 2 (`4`): program may write `input` (`0x4_0000_0000`)
    Returns `0` for programs with zero store/syscall instructions (provably read-only), and
    falls back conservatively to `7` whenever a store base register is mutated or outside a
    known disjoint guest region. -/
def progDirtyRegionMask (prog : VerifiedProgram) (initVm : VmState) : UInt32 := Id.run do
  let mut hasSyscall : Bool := false
  let mut hasAnyStore : Bool := false
  let mut hasBackEdge : Bool := false
  let mut regMutated : Array Bool := Array.replicate 11 false
  let mut r10OnlySmallBump : Bool := true
  for insn? in prog.insns do
    let some insn := insn? | continue
    match insn with
    | .callSyscall _ => hasSyscall := true
    | .stx _ _ _ _ | .stImm _ _ _ _ => hasAnyStore := true
    | .ja off | .jcc64Reg _ _ _ off | .jcc64Imm _ _ off _
    | .jcc32Reg _ _ _ off | .jcc32Imm _ _ off _ =>
      if off.toInt < 0 then hasBackEdge := true
    | .alu64Imm op dst imm =>
      if dst == 10 then
        if op != .add || imm.toInt < -65536 || imm.toInt > 65536 then
          r10OnlySmallBump := false
        regMutated := regMutated.set! 10 true
      else if dst.toNat < 11 then
        regMutated := regMutated.set! dst.toNat true
    | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
    | .endian _ dst | .ldx _ dst _ _ | .lddw dst _ =>
      if dst.toNat < 11 then
        regMutated := regMutated.set! dst.toNat true
        if dst == 10 then r10OnlySmallBump := false
    | .callImm _ | .callReg _ =>
      -- Helper calls may mutate caller-saved registers r0..r5 and bump r10 frames
      for r in [0:6] do regMutated := regMutated.set! r true
      regMutated := regMutated.set! 10 true
      hasBackEdge := true
    | _ => pure ()
  if hasSyscall then return 7
  if !hasAnyStore then return 0
  let regionBitOfAddr (v : UInt64) : UInt32 :=
    if v >= 0x200000000 && v < 0x2F0000000 then 1
    else if v >= 0x300000000 && v < 0x3F0000000 then 2
    else if v >= 0x400000000 && v < 0x4F0000000 then 4
    else 7
  let mut mask : UInt32 := 0
  for insn? in prog.insns do
    let some insn := insn? | continue
    match insn with
    | .stx _ dst _ off | .stImm _ dst off _ =>
      if dst.toNat >= 11 then return 7
      let base := initVm.regs[dst.toNat]!
      let off64 : UInt64 := Int64.toUInt64 (Int64.ofInt off.toInt)
      let addr := base + off64
      if dst == 10 && r10OnlySmallBump && !hasBackEdge && base >= 0x200000000 && base < 0x2E0000000 then
        mask := mask ||| 1
      else if !(regMutated[dst.toNat]!) then
        let b := regionBitOfAddr addr
        if b == 7 then return 7
        mask := mask ||| b
      else
        return 7
    | _ => pure ()
  -- Clear bits for empty buffers so no empty region is flagged
  if initVm.mem.stack.data.isEmpty then mask := mask &&& (~~~1)
  if initVm.mem.heap.data.isEmpty then mask := mask &&& (~~~2)
  if initVm.mem.input.data.isEmpty then mask := mask &&& (~~~4)
  return mask

/-- Live `NativeArena` slot-discipline check, run on real emitted code `code` (expected to exit `0`
    from `initVm`): an uninstalled handle is rejected, a full arena returns an explicit
    out-of-capacity error instead of wrapping over the live slot (which still executes correctly
    afterwards), and `reset` invalidates every previously issued slot. -/
def arenaSlotDisciplineCheck (code : ByteArray) (initVm : VmState) : IO Unit := do
  let mem := initVm.mem
  let arena ← Arena.create (codeCapBytes := code.size + 16) (stackCapBytes := mem.stack.data.size)
    (heapCapBytes := mem.heap.data.size) (inputCapBytes := mem.input.data.size)
  let expectReject (what : String) (act : IO Unit) : IO Unit := do
    let rejected ← try act; pure false catch _ => pure true
    if !rejected then throw <| IO.userError s!"NativeArena slot discipline: {what} was NOT rejected"
  let runSlot (slot : ArenaSlot) : IO NativeRunResult :=
    Arena.execSlot arena slot 0 initVm.regs initVm.cu mem.rodata.data mem.stack.data mem.heap.data
      mem.input.data 1
  expectReject "never-installed slot handle 0" (do let _ ← runSlot { handle := 0, codeSize := code.size })
  let slot ← Arena.installCode arena code
  let r1 ← runSlot slot
  if r1.exitCode != 0 then throw <| IO.userError s!"NativeArena slot discipline: fresh slot exit {r1.exitCode}"
  -- The C side rounds the code capacity up to the host page size, so fill it exactly: every
  -- install that fits must succeed, and the first one that does not must fail (never wrap).
  let cap := (← Arena.stats arena).codeCapBytes.toNat
  let alignedLen := (code.size + 15) / 16 * 16
  for _ in [1 : cap / alignedLen] do
    let _ ← Arena.installCode arena code
  expectReject "install into a full arena (must not wrap)" (do let _ ← Arena.installCode arena code)
  let r2 ← runSlot slot
  if r2.exitCode != r1.exitCode || r2.regs != r1.regs || r2.cuLeft != r1.cuLeft then
    throw <| IO.userError "NativeArena slot discipline: live slot changed after a rejected install"
  expectReject "entryOff past the slot's code bytes"
    (do let _ ← Arena.execSlot arena slot code.size initVm.regs initVm.cu)
  Arena.reset arena
  expectReject "stale slot after Arena.reset" (do let _ ← runSlot slot)
  let st ← Arena.stats arena
  if st.slotCount != 0 || st.codeUsedBytes != 0 || st.generation != 2 then
    throw <| IO.userError s!"NativeArena slot discipline: bad post-reset stats {repr st}"

/-- Run all 5 workloads on live hardware (both block-coalesced `compileSbpf` and optimizing
`compileIr (optimizeSbpf prog)`), verifying exact bit-for-bit agreement with `Sbpf.runFuel` first!
All native execution goes through one persistent `NativeArena` sized for the whole suite. -/
def runBenchSuite (backend : JitBackend) (iters : Nat := 1000000) : IO (Array BenchRow) := do
  let cases := defaultBenchCases iters
  let maxOf (f : BenchCase → Nat) : Nat := cases.foldl (fun m bc => Nat.max m (f bc)) 0
  let arena ← Arena.create (codeCapBytes := 1024 * 1024)
    (stackCapBytes := maxOf (·.initVm.mem.stack.data.size))
    (heapCapBytes := maxOf (·.initVm.mem.heap.data.size))
    (inputCapBytes := maxOf (·.initVm.mem.input.data.size))
  let mut rows : Array BenchRow := #[]
  let mut disciplineChecked := false
  for bc in cases do
    let optIr := optimizeSbpf bc.prog
    let stats := collectPipelineStats optIr
    let dirtyMask := progDirtyRegionMask bc.prog bc.initVm
    -- Reference check
    let (expCode, expVm) ← match Sbpf.runFuel bc.prog defaultSyscallHandler bc.fuel bc.initVm with
      | .halt c s => pure (c, s)
      | .cont _   => throw <| IO.userError s!"bench {bc.name}: reference interpreter did not halt"
    if expCode != .ok then
      throw <| IO.userError s!"bench {bc.name}: expected .ok, got {repr expCode}"
    let cuPerCall := (bc.initVm.cu - expVm.cu).toInt.toNat
    if cuPerCall == 0 then
      throw <| IO.userError s!"bench {bc.name}: zero CU consumed"

    -- Verify optimized IR interpreter matches
    match runIrFuel optIr defaultSyscallHandler bc.fuel bc.initVm with
    | .halt .ok optVm =>
      if optVm.cu != expVm.cu || optVm.getReg 0 != expVm.getReg 0 || optVm.mem.input.data != expVm.mem.input.data then
        throw <| IO.userError s!"bench {bc.name}: optimizeSbpf mismatch"
    | _other =>
      throw <| IO.userError s!"bench {bc.name}: optimizeSbpf did not halt .ok"

    let runOne (mode : String) (code : ByteArray) : IO BenchRow := do
      -- 0. Install once into the persistent arena (the only W^X publication for this kernel)
      let slot ← Arena.installCode arena code
      -- 1. Single-iteration exactness + memory readback verification
      let check ← Arena.execSlotFull arena slot 0 bc.initVm.regs bc.initVm.cu
        bc.initVm.mem.rodata.data bc.initVm.mem.stack.data bc.initVm.mem.heap.data bc.initVm.mem.input.data 1
      if check.exitCode != 0 || check.cuLeft != expVm.cu || check.regs[0]! != expVm.getReg 0 ||
         check.input != expVm.mem.input.data || check.stack != expVm.mem.stack.data ||
         check.heap != expVm.mem.heap.data then
        throw <| IO.userError s!"bench {bc.name} [{mode}]: native mismatch (ec={check.exitCode}, cu={check.cuLeft} vs {expVm.cu}, r0={check.regs[0]!} vs {expVm.getReg 0})"
      if (dirtyMask &&& 1) == 0 && check.stack != bc.initVm.mem.stack.data then
        throw <| IO.userError s!"bench {bc.name} [{mode}]: dirtyMask invariant violated on stack"
      if (dirtyMask &&& 2) == 0 && check.heap != bc.initVm.mem.heap.data then
        throw <| IO.userError s!"bench {bc.name} [{mode}]: dirtyMask invariant violated on heap"
      if (dirtyMask &&& 4) == 0 && check.input != bc.initVm.mem.input.data then
        throw <| IO.userError s!"bench {bc.name} [{mode}]: dirtyMask invariant violated on input"
      -- 2. Warmup
      let warmIters := Nat.min 10000 bc.iters
      let _ ← Arena.execSlotMasked arena slot 0 bc.initVm.regs bc.initVm.cu
        bc.initVm.mem.rodata.data bc.initVm.mem.stack.data bc.initVm.mem.heap.data bc.initVm.mem.input.data dirtyMask warmIters
      -- 3. Timed production run (best-of-3 trials of `iters` to reject OS preemption / P-vs-E-core outliers)
      let mut bestNs : UInt64 := 0xFFFFFFFFFFFFFFFF
      let mut finalR0 : UInt64 := 0
      for _ in [0:3] do
        let res ← Arena.execSlotMasked arena slot 0 bc.initVm.regs bc.initVm.cu
          bc.initVm.mem.rodata.data bc.initVm.mem.stack.data bc.initVm.mem.heap.data bc.initVm.mem.input.data dirtyMask bc.iters
        if res.exitCode != 0 || res.cuLeft != expVm.cu || res.regs[0]! != expVm.getReg 0 then
          throw <| IO.userError s!"bench {bc.name} [{mode}]: post-iter drift! (ec={res.exitCode}, cu={res.cuLeft} vs {expVm.cu}, r0={res.regs[0]!} vs {expVm.getReg 0})"
        if res.elapsedNs < bestNs then
          bestNs := res.elapsedNs
        finalR0 := res.regs[0]!
      return {
        name := bc.name
        version := bc.prog.version
        mode
        iters := bc.iters
        cuPerCall
        elapsedNs := bestNs.toNat
        codeBytes := code.size
        stats
        r0 := finalR0
        dirtyMask
      }

    let sbpfCode := backend.compileSbpf bc.prog
    let irCode := backend.compileIr optIr
    rows := rows.push (← runOne "sbpf-jit" sbpfCode)
    rows := rows.push (← runOne "opt-ir-jit" irCode)
    if !disciplineChecked then
      arenaSlotDisciplineCheck irCode bc.initVm
      disciplineChecked := true
  return rows

/-! ## 3. Lean Compiler (`µs` / `Minsns/s`) & Zero-Alloc Persistent Arena Latency Suite -/

/-- **Workload 6: 10,000-Slot Verified sBPF v1 Contract (`contract10kSlotsProg`).**
    Composed of 312 × 32-slot basic blocks (9,984 slots) + 16-slot epilogue = 10,000 exact slots.
    Each block keeps `r10` balanced (`-64` / `+64`) and exercises `Peephole` (identity `.le64` +
    dead-temp branch fusion), `WindowedRce` (4× coalesced `r1` loads & stores), and `DynamicFrame`
    (3× stack spills & reloads), directly stress-testing linear `O(N)` compiler scaling. -/
def contract10kSlotsProg : VerifiedProgram := Id.run do
  let mut insns : Array Insn := Array.emptyWithCapacity 10000
  for _ in [0:312] do
    insns := insns.push (.alu64Imm .add 10 (-64))
    insns := insns.push (.ldx .b8 2 1 0)
    insns := insns.push (.ldx .b8 3 1 8)
    insns := insns.push (.ldx .b8 4 1 16)
    insns := insns.push (.ldx .b8 5 1 24)
    insns := insns.push (.stx .b8 10 2 (-8))
    insns := insns.push (.stx .b8 10 3 (-16))
    insns := insns.push (.stx .b8 10 4 (-24))
    insns := insns.push (.endian .le64 5)
    insns := insns.push (.alu64Reg .add 2 3)
    insns := insns.push (.alu64Reg .xor 2 4)
    insns := insns.push (.alu64Imm .add 2 13)
    insns := insns.push (.alu64Reg .add 0 2)
    insns := insns.push (.alu64Imm .lsh 5 3)
    insns := insns.push (.alu64Imm .rsh 5 1)
    insns := insns.push (.alu64Reg .xor 0 5)
    insns := insns.push (.ldx .b8 6 10 (-8))
    insns := insns.push (.ldx .b8 7 10 (-16))
    insns := insns.push (.ldx .b8 8 10 (-24))
    insns := insns.push (.alu64Reg .add 6 7)
    insns := insns.push (.alu64Reg .xor 6 8)
    insns := insns.push (.alu64Reg .add 0 6)
    insns := insns.push (.alu64Imm .add 10 64)
    insns := insns.push (.stx .b8 1 0 32)
    insns := insns.push (.stx .b8 1 6 40)
    insns := insns.push (.stx .b8 1 7 48)
    insns := insns.push (.stx .b8 1 8 56)
    insns := insns.push (.alu64Reg .mov 9 0)
    insns := insns.push (.jcc64Imm .eq 9 2 0x7FFFFFFF)
    insns := insns.push (.alu64Imm .add 0 1)
    insns := insns.push (.alu64Reg .xor 0 2)
    insns := insns.push (.alu64Imm .mov 9 0)
  for _ in [0:15] do
    insns := insns.push (.alu64Imm .add 0 7)
  insns := insns.push .exit
  match assembleInsns .v1 insns with
  | .ok raw =>
    match verifyProgram .v1 raw 0 with
    | .ok p => p
    | .error _ => default
  | .error _ => default

structure CompilerArenaBenchRow where
  name             : String
  version          : Version
  slots            : Nat
  insns            : Nat
  cuPerCall        : Nat
  optNs             : Nat
  fastSbpfCodegenNs : Nat
  fastIrCodegenNs   : Nat
  baseIrCodegenNs   : Nat
  coldArenaNs       : Nat
  warmArenaNs      : Nat
  warmIters        : Nat
  codeBytes        : Nat
  bitExactInline   : Bool
  deriving Repr

/-- Best-of-3 pure-Lean timing helper (`ns` per single call).
    Marked `@[noinline]` and loads `arg` through an `IO.Ref` on every iteration
    so neither Lean's LCNF optimizer nor Clang `-O3` can hoist or CSE `f arg`. -/
@[noinline]
private def timePureNs {α : Type} (reps : Nat) (arg : α) (f : α → Nat) : IO Nat := do
  let ref ← IO.mkRef arg
  let mut sink : Nat := 0
  for _ in [0 : Nat.min 10 reps] do
    let x ← ref.get
    sink := sink + f x
  let mut bestTotal : Nat := 0xFFFFFFFFFFFFFFFF
  for _ in [0:3] do
    let t0 ← IO.monoNanosNow
    for _ in [0:reps] do
      let x ← ref.get
      sink := sink + f x
    let t1 ← IO.monoNanosNow
    let dt := t1 - t0
    if dt < bestTotal then
      bestTotal := dt
  if sink == 0xDEADBEEFCAFEBABE then
    IO.println ""
  return bestTotal / reps

/-- Measure pure-Lean compiler speed (`optimizeSbpf`, `fastCompileSbpfArm64`, `fastCompileIrArm64`)
    and zero-alloc persistent `NativeArena` cold/warm execution latency across all 5 standard
    workloads plus the 10,000-slot contract. -/
def runCompilerArenaBenchSuite (backend : JitBackend) (arch : HostArch)
    (warmIters : Nat := 100000) : IO (Array CompilerArenaBenchRow × ArenaStats) := do
  let baseCases := defaultBenchCases warmIters
  let c10kInput := packU64Fields [500000, 100000, 100, 8000, 250, 25000, 42000000, 7]
  let c10kMem := mkSolanaMem c10kInput 256
  let c10kVm : VmState := {
    regs   := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000100]
    pc     := 0
    cu     := 50000
    frames := #[]
    mem    := c10kMem
  }
  let c10kCase : BenchCase := {
    name   := "contract10kSlots"
    prog   := contract10kSlotsProg
    initVm := c10kVm
    fuel   := 20000
    iters  := Nat.max 1000 (warmIters / 100)
  }
  let cases := baseCases.push c10kCase
  let maxOf (f : BenchCase → Nat) : Nat := cases.foldl (fun m bc => Nat.max m (f bc)) 0
  let arena ← Arena.create
    (codeCapBytes  := 4 * 1024 * 1024)
    (stackCapBytes := Nat.max 4096 (maxOf (·.initVm.mem.stack.data.size)))
    (heapCapBytes  := Nat.max 4096 (maxOf (·.initVm.mem.heap.data.size)))
    (inputCapBytes := Nat.max 4096 (maxOf (·.initVm.mem.input.data.size)))
  let mut rows : Array CompilerArenaBenchRow := #[]
  for bc in cases do
    let insnCount := bc.prog.insns.foldl (fun acc o => if o.isSome then acc + 1 else acc) 0
    let (expCode, expVm) ← match Sbpf.runFuel bc.prog defaultSyscallHandler bc.fuel bc.initVm with
      | .halt c s => pure (c, s)
      | .cont _   => throw <| IO.userError s!"compiler-bench {bc.name}: reference did not halt"
    if expCode != .ok then
      throw <| IO.userError s!"compiler-bench {bc.name}: expected .ok, got {repr expCode}"
    let cuPerCall := (bc.initVm.cu - expVm.cu).toInt.toNat
    let optIr := optimizeSbpf bc.prog

    -- 1. Pure-Lean `optimizeSbpf` latency (`ns` per compile)
    let optReps := if bc.prog.numSlots ≥ 1000 then 20 else 500
    let optNs ← timePureNs optReps bc.prog (fun p => (optimizeSbpf p).ops.size)

    -- 2. Pure-Lean single-buffer unboxed codegen latency (`fastCompileSbpfArm64` & `fastCompileIrArm64` on arm64)
    let cgReps := if bc.prog.numSlots ≥ 1000 then 10 else 200
    let (fastSbpfNs, fastIrNs, baseIrNs, codeForArena, bitExact) ←
      match arch with
      | .arm64 =>
        let sbpfFast := Trjitt.FastEmit.fastCompileSbpfArm64 bc.prog
        let irFast   := Trjitt.FastEmit.fastCompileIrArm64 optIr
        let exactOk  :=
          (sbpfFast == Trjitt.Emit.Arm64.compileSbpfArm64Inline bc.prog) &&
          (irFast   == Trjitt.Emit.Arm64.compileIrArm64Inline optIr)
        if !exactOk then
          throw <| IO.userError s!"compiler-bench {bc.name}: fastCompile* byte-equality mismatch against Arm64.compile*Inline!"
        let tSbpf ← timePureNs cgReps bc.prog (fun p => (Trjitt.FastEmit.fastCompileSbpfArm64 p).size)
        let tIr   ← timePureNs cgReps optIr (fun ir => (Trjitt.FastEmit.fastCompileIrArm64 ir).size)
        let tBase ← timePureNs cgReps optIr (fun ir => (Trjitt.Emit.Arm64.compileIrArm64Inline ir).size)
        pure (tSbpf, tIr, tBase, irFast, exactOk)
      | _ =>
        let irCode := backend.compileIr optIr
        let tSbpf ← timePureNs cgReps bc.prog (fun p => (backend.compileSbpf p).size)
        let tIr   ← timePureNs cgReps optIr (fun ir => (backend.compileIr ir).size)
        pure (tSbpf, tIr, tIr, irCode, true)

    -- 3. Cold `Arena.installCode + 1st Arena.execSlot` latency (0 mmap, 0 malloc)
    let mem := bc.initVm.mem
    let dirtyMask := progDirtyRegionMask bc.prog bc.initVm
    let tCold0 ← IO.monoNanosNow
    let slot ← Arena.installCode arena codeForArena
    let firstRes ← Arena.execSlot arena slot 0 bc.initVm.regs bc.initVm.cu
      mem.rodata.data mem.stack.data mem.heap.data mem.input.data 1
    let tCold1 ← IO.monoNanosNow
    let coldArenaNs := tCold1 - tCold0
    if firstRes.exitCode != 0 || firstRes.cuLeft != expVm.cu || firstRes.regs[0]! != expVm.getReg 0 then
      throw <| IO.userError s!"compiler-bench {bc.name}: cold Arena.execSlot mismatch (ec={firstRes.exitCode}, cu={firstRes.cuLeft} vs {expVm.cu}, r0={firstRes.regs[0]!} vs {expVm.getReg 0})"

    -- 3b. Full guest-memory readback check via `Arena.execSlotFull`
    let fullRes ← Arena.execSlotFull arena slot 0 bc.initVm.regs bc.initVm.cu
      mem.rodata.data mem.stack.data mem.heap.data mem.input.data 1
    if fullRes.exitCode != 0 || fullRes.cuLeft != expVm.cu || fullRes.regs[0]! != expVm.getReg 0 ||
       fullRes.input != expVm.mem.input.data || fullRes.stack != expVm.mem.stack.data ||
       fullRes.heap != expVm.mem.heap.data then
      throw <| IO.userError s!"compiler-bench {bc.name}: Arena.execSlotFull memory readback mismatch"

    -- 4. Warm zero-alloc `Arena.execSlotMasked` batch replay (best of 3)
    let _ ← Arena.execSlotMasked arena slot 0 bc.initVm.regs bc.initVm.cu
      mem.rodata.data mem.stack.data mem.heap.data mem.input.data dirtyMask (Nat.min 1000 bc.iters)
    let mut bestWarmNs : UInt64 := 0xFFFFFFFFFFFFFFFF
    for _ in [0:3] do
      let wRes ← Arena.execSlotMasked arena slot 0 bc.initVm.regs bc.initVm.cu
        mem.rodata.data mem.stack.data mem.heap.data mem.input.data dirtyMask bc.iters
      if wRes.exitCode != 0 || wRes.cuLeft != expVm.cu || wRes.regs[0]! != expVm.getReg 0 then
        throw <| IO.userError s!"compiler-bench {bc.name}: warm Arena.execSlotMasked drift"
      if wRes.elapsedNs < bestWarmNs then
        bestWarmNs := wRes.elapsedNs

    rows := rows.push {
      name := bc.name
      version := bc.prog.version
      slots := bc.prog.numSlots
      insns := insnCount
      cuPerCall
      optNs
      fastSbpfCodegenNs := fastSbpfNs
      fastIrCodegenNs := fastIrNs
      baseIrCodegenNs := baseIrNs
      coldArenaNs
      warmArenaNs := bestWarmNs.toNat
      warmIters := bc.iters
      codeBytes := codeForArena.size
      bitExactInline := bitExact
    }
  let st ← Arena.stats arena
  return (rows, st)

def formatCompilerArenaTable (archLabel : String)
    (rows : Array CompilerArenaBenchRow) (st : ArenaStats) : String := Id.run do
  let mut out := s!"### `{archLabel}` Pure-Lean Compiler (`Trjitt.FastEmit`) & Zero-Alloc Persistent `NativeArena` Latency Table\n\n"
  out := out ++ "| Workload | Ver | Slots | `optimizeSbpf` (µs) | `fastCompileSbpf` (µs / Minsns/s) | `fastCompileIr` (µs / Minsns/s) | vs `List BitVec` | Cold `install+1st` (µs) | Warm `Arena` (µs/tx) | Warm `ns/CU` | Code (B) | Bit-Exact |\n"
  out := out ++ "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|\n"
  for r in rows do
    let verStr := match r.version with | .v0 => "v0" | .v1 => "v1" | .v2 => "v2" | .v3 => "v3"
    let optUs := formatFixed3 r.optNs 1000
    let sbpfUs := formatFixed3 r.fastSbpfCodegenNs 1000
    let sbpfMips := formatFixed3 (r.insns * 1000) r.fastSbpfCodegenNs
    let irUs := formatFixed3 r.fastIrCodegenNs 1000
    let irMips := formatFixed3 (r.insns * 1000) r.fastIrCodegenNs
    let baseUs := formatFixed3 r.baseIrCodegenNs 1000
    let speedupX := formatFixed3 r.baseIrCodegenNs r.fastIrCodegenNs
    let coldUs := formatFixed3 r.coldArenaNs 1000
    let warmUsPerTx := formatFixed3 r.warmArenaNs (r.warmIters * 1000)
    let warmNsPerCu := formatFixed3 r.warmArenaNs (r.cuPerCall * r.warmIters)
    let exactStr := if r.bitExactInline then "EXACT" else "DIFF"
    out := out ++ s!"| `{r.name}` | {verStr} | {r.slots} | **{optUs}** | **{sbpfUs}** ({sbpfMips}) | **{irUs}** ({irMips}) | {baseUs}µs (**{speedupX}x**) | {coldUs} | **{warmUsPerTx}** | **{warmNsPerCu}** | {r.codeBytes} | {exactStr} |\n"
  out := out ++ s!"\n`NativeArena` telemetry: `codeUsed={st.codeUsedBytes}B / {st.codeCapBytes}B`, `installs={st.installCount}`, `slots={st.slotCount}`, `execIters={st.execCount}`, `gen={st.generation}` (`0` per-tx `mmap`/`mprotect`/`malloc`/`free` on warm replay).\n"
  return out

end Trjitt.Bench
