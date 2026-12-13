import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedSem
import Trjitt.Ir.PackedStats
import Trjitt.Ir.CfgSummary
import Trjitt.Backend.MachPlan
import Trjitt.Backend.Arm64Emit
import Trjitt.Backend.X64Emit
import Trjitt.NativeExec
import Trjitt.Examples.SolanaVault
import Trjitt.DiffFuzz

/-!
# Real-Silicon Wall-Clock `ns/CU` & Single-Source Compiler Benchmark Suite (`Trjitt.Bench`)

Measures live in-process native hardware throughput (`ns/CU` and `Gops/s`, 1,000,000 iterations)
on ONE persistent `NativeArena`: each kernel is installed once (`Arena.installCode`) and every
check, warmup, and timed run executes from that slot (`Arena.execSlot*`) with zero `mmap`,
`mprotect`, I-cache flush, or `malloc` per run. Inside the timed loop only the guest regions in the
program's static `progDirtyRegionMask` are reset, so read-only / pure-ALU kernels time no
`memcpy` at all while kernels that write a region still reset it every iteration.

Workloads:
1. `vaultSolventTransfer` (sBPF v1): SPL vault solvency, rent-reserve & overflow-checked transfer
2. `fnv1aLoop64B`         (sBPF v0): 64-byte iterative FNV-1a streaming hash loop (`LDDW` + loop)
3. `ammMulDiv64`          (sBPF v0): guarded constant-product AMM `dy = (y * dx) / (x + dx)` swap
4. `cryptoArx64Round`     (sBPF v0): 64-round 256-bit ARX (Add-Rotate-XOR) crypto mixing kernel
5. `defiAccount8Field`    (sBPF v1): 8-field DeFi margin/health-factor struct update
6. `dualWindowMacro`      (sBPF v0): dual-window (`win0` & `win1`) settlement + `constUdiv64`/`satSub64`
7. `contract10kSlots`     (sBPF v1): 10,000-slot verified contract for `O(N)` compiler scaling

Every benchmark is bit-for-bit differential-verified against `Sbpf.runFuel` and `packedSemantics.runFuel`
(exit code, `r0`, exact CU consumption, and guest memory readback) prior to recording timings.
-/

namespace Trjitt.Bench

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Backend
open Trjitt.NativeExec
open Trjitt.Examples.SolanaVault
open Trjitt.DiffFuzz

/-! ## 1. Additional Production Benchmark Kernels -/

/-- **Workload 4: 64-Round 256-bit ARX Crypto Mixing Kernel (`cryptoArx64RoundProg`, sBPF v0).**
    Runs `r5` rounds (default 64) of 4-word (256-bit) Add-Rotate-XOR mixing in pinned guest registers
    `r0, r2, r3, r4` (exercising `rot64Imm` `<<< 13`, `<<< 17`, `<<< 32`), consuming `20 * rounds + 7`
    exact Solana CUs (`1,287` CUs for 64 rounds). -/
def cryptoArx64RoundProg : VerifiedProgram := Id.run do
  let insns : Array Insn := #[
    .lddw 0 0x243f6a8885a308d3,
    .lddw 2 0x13198a2e03707344,
    .lddw 3 0xa4093822299f31d0,
    .lddw 4 0x082efa98ec4e6c89,
    .alu64Reg .xor 0 1,
    .jcc64Imm .eq 5 20 0,
    .alu64Reg .add 0 2,
    .alu64Reg .xor 4 0,
    .alu64Reg .mov 6 4,
    .alu64Imm .lsh 6 13,
    .alu64Imm .rsh 4 51,
    .alu64Reg .or  4 6,
    .alu64Reg .add 3 4,
    .alu64Reg .xor 2 3,
    .alu64Reg .mov 6 2,
    .alu64Imm .lsh 6 17,
    .alu64Imm .rsh 2 47,
    .alu64Reg .or  2 6,
    .alu64Reg .add 0 2,
    .alu64Reg .xor 4 0,
    .alu64Reg .mov 6 4,
    .alu64Imm .lsh 6 32,
    .alu64Imm .rsh 4 32,
    .alu64Reg .or  4 6,
    .alu64Imm .sub 5 1,
    .jcc64Imm .ne  5 (-20) 0,
    .alu64Reg .xor 0 2,
    .alu64Reg .xor 0 3,
    .alu64Reg .xor 0 4,
    .exit
  ]
  match assembleInsns .v0 insns with
  | .ok raw =>
    match verifyProgram .v0 raw 0 with
    | .ok p => p
    | .error _ => default
  | .error _ => default

/-- **Workload 5: 8-Field DeFi Margin Account-Struct Kernel (`defiAccount8FieldProg`, sBPF v1).**
    Fires identity elimination, dead-temp branch fusion, coalesced 8-field `r1` loads/stores,
    `constUdiv64` (`/ 10000`), and `v1` dynamic `r10` frame hoisting + stack spills/reloads. -/
def defiAccount8FieldProg : VerifiedProgram := Id.run do
  let insns : Array Insn := #[
    .alu64Imm .add 10 (-64),
    .ldx .b8 2 1 0,
    .ldx .b8 3 1 8,
    .ldx .b8 4 1 16,
    .ldx .b8 5 1 24,
    .ldx .b8 6 1 32,
    .ldx .b8 7 1 40,
    .ldx .b8 8 1 48,
    .ldx .b8 9 1 56,
    .stx .b8 10 6 (-8),
    .stx .b8 10 8 (-16),
    .stx .b8 10 9 (-24),
    .endian .le64 4,
    .alu64Reg .add 3 7,
    .alu64Reg .mov 0 2,
    .alu64Reg .mul 0 4,
    .alu64Reg .mul 0 5,
    .alu64Imm .div 0 10000,
    .alu64Reg .mov 6 0,
    .jcc64Reg .lt 6 3 12,
    .ldx .b8 6 10 (-8),
    .ldx .b8 8 10 (-16),
    .ldx .b8 9 10 (-24),
    .alu64Imm .rsh 7 8,
    .alu64Reg .add 6 7,
    .alu64Imm .add 8 1,
    .alu64Imm .add 9 1,
    .stx .b8 1 3 8,
    .stx .b8 1 6 32,
    .stx .b8 1 8 48,
    .stx .b8 1 9 56,
    .exit,
    .stImm .b8 1 40 0,
    .alu64Imm .mov 0 0,
    .exit
  ]
  match assembleInsns .v1 insns with
  | .ok raw =>
    match verifyProgram .v1 raw 0 with
    | .ok p => p
    | .error _ => default
  | .error _ => default

/-- **Workload 7: 10,000-Slot Verified sBPF v1 Contract (`contract10kSlotsProg`).**
    Composed of 312 × 32-slot basic blocks (9,984 slots) + 16-slot epilogue = 10,000 exact slots.
    Stress-tests linear `O(N)` `PackedIr` optimizer + `MachPlan` + native backend scaling. -/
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
  let dualWinInput := packU64Fields [50000, 20000, 0, 0, 1000, 500]
  let dualWinVm := { mkSolanaState dualWinInput 10000 with
                     mem := mkSolanaMem dualWinInput 0 }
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
      iters  := iters },
    { name   := "dualWindowMacro"
      prog   := dualWindowMacroProg
      initVm := dualWinVm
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
  arm64Bytes   : Nat
  x64Bytes     : Nat
  stats        : PackedIrStats
  r0           : UInt64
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
  out := out ++ "| Workload | Ver | Mode | CUs/call | Iters | Elapsed (ms) | **ns/CU** | **Gops/s** | ARM64 (B) | x86-64 (B) | Reset | Live `PackedIrStats` (`nop/fuse/frm/fFrm/w0/w1/mac`) |\n"
  out := out ++ "|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---|---|\n"
  for row in rows do
    let totalCu := row.cuPerCall * row.iters
    let nsPerCu := formatFixed3 row.elapsedNs totalCu
    let gops := formatFixed3 totalCu row.elapsedNs
    let elapsedMs := formatFixed3 row.elapsedNs 1000000
    let verStr := match row.version with | .v0 => "v0" | .v1 => "v1" | .v2 => "v2" | .v3 => "v3"
    let st := row.stats
    let passStr := s!"{st.nopEliminations}/{st.fusedCmpBranches}/{st.frameBumps}/{st.fastFrameOps}/{st.checkedWin0}:{st.fastWin0Ops}/{st.checkedWin1}:{st.fastWin1Ops}/{st.macroTotal}"
    let resetStr :=
      if row.dirtyMask == 0 then "none"
      else
        let parts := (if row.dirtyMask &&& 1 != 0 then ["stack"] else []) ++
                     (if row.dirtyMask &&& 2 != 0 then ["heap"] else []) ++
                     (if row.dirtyMask &&& 4 != 0 then ["input"] else [])
        "+".intercalate parts
    out := out ++ s!"| `{row.name}` | {verStr} | {row.mode} | {row.cuPerCall} | {row.iters} | {elapsedMs} | **{nsPerCu}** | **{gops}** | {row.arm64Bytes} | {row.x64Bytes} | {resetStr} | `{passStr}` |\n"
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
  if initVm.mem.stack.data.isEmpty then mask := mask &&& (~~~1)
  if initVm.mem.heap.data.isEmpty then mask := mask &&& (~~~2)
  if initVm.mem.input.data.isEmpty then mask := mask &&& (~~~4)
  return mask

/-- Live `NativeArena` slot-discipline check on real emitted code `code`. -/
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

/-- Run all 6 wall-clock workloads on live hardware (both unoptimized `PackedIr` and `optPass`-optimized
    `PackedIr`), verifying exact bit-for-bit agreement with `Sbpf.runFuel` and `packedSemantics.runFuel`
    on ONE persistent `NativeArena`. -/
def runBenchSuiteWith (optPass : VerifiedPackedPass packedSemantics.runFuel)
    (backend : JitBackend) (iters : Nat := 1000000) : IO (Array BenchRow) := do
  let cases := defaultBenchCases iters
  let maxOf (f : BenchCase → Nat) : Nat := cases.foldl (fun m bc => Nat.max m (f bc)) 0
  let arena ← Arena.create (codeCapBytes := 1024 * 1024)
    (stackCapBytes := maxOf (·.initVm.mem.stack.data.size))
    (heapCapBytes := maxOf (·.initVm.mem.heap.data.size))
    (inputCapBytes := maxOf (·.initVm.mem.input.data.size))
  let mut rows : Array BenchRow := #[]
  let mut disciplineChecked := false
  for bc in cases do
    let ir0 := liftVerifiedProgram bc.prog
    let irOpt := optPass.run ir0
    let plan0 := buildMachPlan ir0 (buildCfgSummary ir0)
    let planOpt := buildMachPlan irOpt (buildCfgSummary irOpt)
    let stats0 := collectPackedIrStats ir0
    let statsOpt := collectPackedIrStats irOpt
    let dirtyMask := progDirtyRegionMask bc.prog bc.initVm

    let (expCode, expVm) ← match Sbpf.runFuel bc.prog defaultSyscallHandler bc.fuel bc.initVm with
      | .halt c s => pure (c, s)
      | .cont _   => throw <| IO.userError s!"bench {bc.name}: reference interpreter did not halt"
    if expCode != .ok then
      throw <| IO.userError s!"bench {bc.name}: expected .ok, got {repr expCode}"
    let cuPerCall := (bc.initVm.cu - expVm.cu).toInt.toNat
    if cuPerCall == 0 then
      throw <| IO.userError s!"bench {bc.name}: zero CU consumed"

    match packedSemantics.runFuel irOpt defaultSyscallHandler bc.fuel bc.initVm with
    | .halt .ok optVm =>
      if optVm.cu != expVm.cu || optVm.getReg 0 != expVm.getReg 0 || optVm.mem.input.data != expVm.mem.input.data then
        throw <| IO.userError s!"bench {bc.name}: {optPass.name} mismatch"
    | _ =>
      throw <| IO.userError s!"bench {bc.name}: {optPass.name} did not halt .ok"

    let runOne (mode : String) (ir : PackedIrProg) (plan : MachPlan)
        (code : ByteArray) (st : PackedIrStats) : IO BenchRow := do
      let armBytes := (Arm64Emit.compileArm64 ir plan).code.size
      let x64Bytes := (X64Emit.compileX64 ir plan).code.size
      let slot ← Arena.installCode arena code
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
      let warmIters := Nat.min 10000 bc.iters
      let _ ← Arena.execSlotMasked arena slot 0 bc.initVm.regs bc.initVm.cu
        bc.initVm.mem.rodata.data bc.initVm.mem.stack.data bc.initVm.mem.heap.data bc.initVm.mem.input.data dirtyMask warmIters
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
        arm64Bytes := armBytes
        x64Bytes := x64Bytes
        stats := st
        r0 := finalR0
        dirtyMask
      }

    let rawCode := backend.compileRaw ir0 plan0
    let optCode := backend.compileOpt irOpt planOpt
    rows := rows.push (← runOne "raw-jit" ir0 plan0 rawCode stats0)
    rows := rows.push (← runOne "opt-jit" irOpt planOpt optCode statsOpt)
    if !disciplineChecked then
      arenaSlotDisciplineCheck optCode bc.initVm
      disciplineChecked := true
  return rows

/-! ## 3. Single-Source `PackedIr` + `MachPlan` Compiler & Persistent Arena Latency Suite -/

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

structure CompilerArenaBenchRow where
  name           : String
  version        : Version
  slots          : Nat
  insns          : Nat
  cuPerCall      : Nat
  optNs          : Nat
  planNs         : Nat
  arm64CodegenNs : Nat
  x64CodegenNs   : Nat
  coldArenaNs    : Nat
  warmArenaNs    : Nat
  warmIters      : Nat
  arm64Bytes     : Nat
  x64Bytes       : Nat
  stats          : PackedIrStats
  deriving Repr

/-- Measure pure-Lean single-source `PackedIr` compiler speed (`optPass`, `buildMachPlan`,
    `Arm64Emit.compileArm64`, `X64Emit.compileX64`) and zero-alloc persistent `NativeArena`
    cold/warm execution latency across all 6 workloads plus `contract10kSlots`. -/
def runCompilerArenaBenchSuiteWith (optPass : VerifiedPackedPass packedSemantics.runFuel)
    (backend : JitBackend) (_arch : HostArch)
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
    let ir0 := liftVerifiedProgram bc.prog
    let irOpt := optPass.run ir0
    let planOpt := buildMachPlan irOpt (buildCfgSummary irOpt)
    let stats := collectPackedIrStats irOpt

    let optReps := if bc.prog.numSlots ≥ 1000 then 20 else 500
    let optNs ← timePureNs optReps ir0 (fun p => (optPass.run p).slots.size)
    let planNs ← timePureNs optReps irOpt (fun p => (buildMachPlan p (buildCfgSummary p)).blocks.size)

    let cgReps := if bc.prog.numSlots ≥ 1000 then 10 else 200
    let armCode := (Arm64Emit.compileArm64 irOpt planOpt).code
    let x64Code := (X64Emit.compileX64 irOpt planOpt).code
    let arm64CodegenNs ← timePureNs cgReps (irOpt, planOpt) (fun (p, pl) => (Arm64Emit.compileArm64 p pl).code.size)
    let x64CodegenNs ← timePureNs cgReps (irOpt, planOpt) (fun (p, pl) => (X64Emit.compileX64 p pl).code.size)
    let codeForArena := backend.compileOpt irOpt planOpt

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

    let fullRes ← Arena.execSlotFull arena slot 0 bc.initVm.regs bc.initVm.cu
      mem.rodata.data mem.stack.data mem.heap.data mem.input.data 1
    if fullRes.exitCode != 0 || fullRes.cuLeft != expVm.cu || fullRes.regs[0]! != expVm.getReg 0 ||
       fullRes.input != expVm.mem.input.data || fullRes.stack != expVm.mem.stack.data ||
       fullRes.heap != expVm.mem.heap.data then
      throw <| IO.userError s!"compiler-bench {bc.name}: Arena.execSlotFull memory readback mismatch"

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
      planNs
      arm64CodegenNs
      x64CodegenNs
      coldArenaNs
      warmArenaNs := bestWarmNs.toNat
      warmIters := bc.iters
      arm64Bytes := armCode.size
      x64Bytes := x64Code.size
      stats
    }
  let st ← Arena.stats arena
  return (rows, st)

def formatCompilerArenaTable (archLabel : String)
    (rows : Array CompilerArenaBenchRow) (st : ArenaStats) : String := Id.run do
  let mut out := s!"### `{archLabel}` Single-Source `PackedIr` + `MachPlan` Compiler & `NativeArena` Latency Table\n\n"
  out := out ++ "| Workload | Ver | Slots | `optimizePackedFull` (µs) | `MachPlan` (µs) | `Arm64Emit` (µs / Minsn/s) | `X64Emit` (µs / Minsn/s) | Cold `install+1st` (µs) | Warm `Arena` (µs/tx) | Warm `ns/CU` | ARM64 / x64 (B) | Macros |\n"
  out := out ++ "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|\n"
  for r in rows do
    let verStr := match r.version with | .v0 => "v0" | .v1 => "v1" | .v2 => "v2" | .v3 => "v3"
    let optUs := formatFixed3 r.optNs 1000
    let planUs := formatFixed3 r.planNs 1000
    let armUs := formatFixed3 r.arm64CodegenNs 1000
    let armMips := formatFixed3 (r.insns * 1000) r.arm64CodegenNs
    let x64Us := formatFixed3 r.x64CodegenNs 1000
    let x64Mips := formatFixed3 (r.insns * 1000) r.x64CodegenNs
    let coldUs := formatFixed3 r.coldArenaNs 1000
    let warmUsPerTx := formatFixed3 r.warmArenaNs (r.warmIters * 1000)
    let warmNsPerCu := formatFixed3 r.warmArenaNs (r.cuPerCall * r.warmIters)
    out := out ++ s!"| `{r.name}` | {verStr} | {r.slots} | **{optUs}** | {planUs} | **{armUs}** ({armMips}) | **{x64Us}** ({x64Mips}) | {coldUs} | **{warmUsPerTx}** | **{warmNsPerCu}** | {r.arm64Bytes} / {r.x64Bytes} | {r.stats.formatMacroBreakdown} |\n"
  out := out ++ s!"\n`NativeArena` telemetry: `codeUsed={st.codeUsedBytes}B / {st.codeCapBytes}B`, `installs={st.installCount}`, `slots={st.slotCount}`, `execIters={st.execCount}`, `gen={st.generation}` (`0` per-tx `mmap`/`mprotect`/`malloc`/`free` on warm replay).\n"
  return out

end Trjitt.Bench
