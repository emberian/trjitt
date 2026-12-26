import Lean.Data.Json
import Trjitt.Gpu.Rdna2Emit

/-!
# Direct `sBPF → gfx1031` RDNA 2 Machine-Code & 512-Case `Sbpf.runFuel` Oracle Generator

Compiles verified sBPF contracts directly to raw little-endian `UInt32` `gfx1031` machine-code
dwords via `Trjitt.Gpu.Rdna2.compileSbpfToRdna2` (zero `glslc`, zero SPIR-V, zero Mesa ACO) and
generates 512-case `Sbpf.runFuel` ground-truth binary fixtures + `manifest.json` consumed by
`gpu/run_direct_rdna2.py`.
-/

namespace Trjitt.Gpu.EmitDirectRdna2

open Lean
open Trjitt.Sbpf
open Trjitt.ElfReloc
open Trjitt.Gpu.Rdna2

/-- Pack one 8-byte little-endian sBPF slot `(opc, dst, src, off, imm)`. -/
def packSlot (opc dst src : UInt8) (off : Int16) (imm : UInt32) : ByteArray :=
  let b := pushZeroBytes 8 ByteArray.empty
  let b := b.set! 0 opc
  let b := b.set! 1 ((dst &&& (0x0F : UInt8)) ||| ((src &&& (0x0F : UInt8)) <<< 4))
  let u16 := off.toUInt16
  let b := b.set! 2 (u16 &&& (0xFF : UInt16)).toUInt8
  let b := b.set! 3 ((u16 >>> 8) &&& (0xFF : UInt16)).toUInt8
  writeU32LE b 4 imm

def packProgram (slots : List (UInt8 × UInt8 × UInt8 × Int16 × UInt32)) : ByteArray :=
  slots.foldl (fun acc (o, d, s, off, imm) => acc ++ packSlot o d s off imm) ByteArray.empty

def packLddwSlots (dst : UInt8) (imm64 : UInt64) : List (UInt8 × UInt8 × UInt8 × Int16 × UInt32) :=
  [ (0x18, dst, 0, 0, lo imm64),
    (0x00, 0,   0, 0, hi imm64) ]

/-- Contract 1 (`guard_branch`, 11 slots, sBPF v3):
    Threshold debit + nested 2-way divergent branch diamond (`r1` = balance, `r2` = threshold). -/
def guardBranchBytes : ByteArray :=
  packProgram [
    (0xbf, 0, 1, 0, 0), -- 0: mov64 r0, r1
    (0x3d, 1, 2, 1, 0), -- 1: jge r1, r2, +1 (to 3)
    (0x95, 0, 0, 0, 0), -- 2: exit
    (0x1f, 0, 2, 0, 0), -- 3: sub64 r0, r2
    (0xad, 0, 2, 2, 0), -- 4: jlt r0, r2, +2 (to 7)
    (0xaf, 0, 2, 0, 0), -- 5: xor64 r0, r2
    (0x95, 0, 0, 0, 0), -- 6: exit
    (0xaf, 0, 1, 0, 0), -- 7: xor64 r0, r1
    (0x0f, 0, 2, 0, 0), -- 8: add64 r0, r2
    (0xaf, 0, 1, 0, 0), -- 9: xor64 r0, r1
    (0x95, 0, 0, 0, 0)  -- 10: exit
  ]

/-- Contract 2 (`escrow_settlement`, 22 slots, sBPF v3):
    - Loads `inputBase = 0x400000000` into `r3`
    - Masks `r2` (`dynamic_offset &= 0x1FC`) and loads `[r3 + r2]` (`AccessViolation = 3` when `r2 & 0x1FC > 56`!)
    - Loads `src_bal` (`[r3+0]`), `dst_bal` (`[r3+8]`), `amount` (`[r3+16]`), `vault` (`[r3+24]`)
    - Computes protocol fee `fee = (amount >> 5) + 1`, spills `fee` to stack `[r10 - 8]`, reloads `fee`
    - Branches on `src_bal < amount + fee`:
      * Insufficient funds: writes `status = 1` to `[r3+32]`, returns `r0 = 1`
      * Sufficient funds: debits `[r3+0]`, credits `[r3+8]`, credits `[r3+24]`, writes `status = 0` to `[r3+32]`, returns `r0 = 0`. -/
def escrowSettlementBytes : ByteArray :=
  packProgram (
    packLddwSlots 3 0x400000000 ++ [
      (0xbf, 4, 3, 0, 0),     -- 2: mov64 r4, r3 (inputBase)
      (0x57, 2, 0, 0, 0x1FC), -- 3: and64 r2, 0x1FC (lowAligned16)
      (0x0f, 4, 2, 0, 0),     -- 4: add64 r4, r2 (inputAligned)
      (0x79, 5, 4, 0, 0),     -- 5: ldx64 r5, [r4 + 0] (dynamic checked load -> AV=3 if OOB!)
      (0x79, 6, 3, 0, 0),     -- 6: ldx64 r6, [r3 + 0] (src_bal)
      (0x79, 7, 3, 8, 0),     -- 7: ldx64 r7, [r3 + 8] (dst_bal)
      (0x79, 8, 3, 16, 0),    -- 8: ldx64 r8, [r3 + 16] (amount)
      (0xbf, 9, 8, 0, 0),     -- 9: mov64 r9, r8
      (0x77, 9, 0, 0, 5),     -- 10: rsh64 r9, 5
      (0x07, 9, 0, 0, 1),     -- 11: add64 r9, 1 (fee)
      (0x7b, 10, 9, -8, 0),   -- 12: stx64 [r10 - 8], r9 (stack spill!)
      (0x79, 9, 10, -8, 0),   -- 13: ldx64 r9, [r10 - 8] (stack reload!)
      (0x0f, 9, 8, 0, 0),     -- 14: add64 r9, r8 (total = fee + amount)
      (0x3d, 6, 9, 3, 0),     -- 15: jge r6, r9, +3 (to 19: sufficient funds!)
      (0xb7, 0, 0, 0, 1),     -- 16: mov64 r0, 1
      (0x7b, 3, 0, 32, 0),    -- 17: stx64 [r3 + 32], r0
      (0x95, 0, 0, 0, 0),     -- 18: exit (insufficient funds)
      (0x1f, 6, 9, 0, 0),     -- 19: sub64 r6, r9 (src_bal - total)
      (0x7b, 3, 6, 0, 0),     -- 20: stx64 [r3 + 0], r6
      (0x0f, 7, 8, 0, 0),     -- 21: add64 r7, r8 (dst_bal + amount)
      (0x7b, 3, 7, 8, 0),     -- 22: stx64 [r3 + 8], r7
      (0x79, 9, 10, -8, 0),   -- 23: ldx64 r9, [r10 - 8] (reload fee)
      (0x79, 5, 3, 24, 0),    -- 24: ldx64 r5, [r3 + 24] (vault)
      (0x0f, 5, 9, 0, 0),     -- 25: add64 r5, r9
      (0x7b, 3, 5, 24, 0),    -- 26: stx64 [r3 + 24], r5
      (0xb7, 0, 0, 0, 0),     -- 27: mov64 r0, 0
      (0x7b, 3, 0, 32, 0),    -- 28: stx64 [r3 + 32], r0
      (0x95, 0, 0, 0, 0)      -- 29: exit
    ]
  )

/-- Contract 3 (`amm_quote_diamond`, 23 slots, sBPF v3):
    Signed delta clamping (`slt` / `sge` + `arsh64`), shift-add constant-product approximation,
    128-byte stack spill/reload, and in-place quote writeback into `input[40..56]`. -/
def ammQuoteDiamondBytes : ByteArray :=
  packProgram (
    packLddwSlots 3 0x400000000 ++ [
      (0x79, 4, 3, 0, 0),     -- 2: ldx64 r4, [r3 + 0] (reserve_x)
      (0x79, 5, 3, 8, 0),     -- 3: ldx64 r5, [r3 + 8] (reserve_y)
      (0x79, 6, 3, 16, 0),    -- 4: ldx64 r6, [r3 + 16] (signed price_delta)
      (0x75, 6, 0, 2, 0),     -- 5: jsge r6, 0, +2 (to 8: non-negative delta)
      (0xc7, 6, 0, 0, 2),     -- 6: arsh64 r6, 2 (dampen negative delta)
      (0x05, 0, 0, 1, 0),     -- 7: ja +1 (to 9)
      (0x77, 6, 0, 0, 1),     -- 8: rsh64 r6, 1 (positive delta scale)
      (0x0f, 4, 6, 0, 0),     -- 9: add64 r4, r6 (adjusted_x)
      (0x7b, 10, 4, -16, 0),  -- 10: stx64 [r10 - 16], r4
      (0xbf, 7, 5, 0, 0),     -- 11: mov64 r7, r5
      (0x77, 7, 0, 0, 3),     -- 12: rsh64 r7, 3
      (0xc5, 4, 0, 3, 1000),  -- 13: jslt r4, 1000, +3 (to 17: floor clamp)
      (0xbf, 0, 7, 0, 0),     -- 14: mov64 r0, r7
      (0x67, 7, 0, 0, 1),     -- 15: lsh64 r7, 1
      (0x05, 0, 0, 1, 0),     -- 16: ja +1 (to 18)
      (0xbf, 0, 5, 0, 0),     -- 17: mov64 r0, r5
      (0x0f, 0, 7, 0, 0),     -- 18: add64 r0, r7
      (0x79, 8, 10, -16, 0),  -- 19: ldx64 r8, [r10 - 16]
      (0x7b, 3, 8, 40, 0),    -- 20: stx64 [r3 + 40], r8
      (0x7b, 3, 0, 48, 0),    -- 21: stx64 [r3 + 48], r0
      (0x95, 0, 0, 0, 0)      -- 22: exit
    ]
  )

/-- Contract 4 (`syscall_gate`, 17 slots, sBPF v3):
    Exercises ALL FOUR `ExitCode`s (`0` `ok`, `1` `outOfCompute`, `3` `accessViolation`,
    `7` `syscallAbort`) simultaneously inside the same 64-lane Wave64 wavefront:
    - Dynamic offset check `[0x400000000 + (r2 & 0x1FC)]` (`AV = 3` when OOB!)
    - Bitwise flag test `jset r1, 1` (`syscallAbort = 7` via `callSyscall` on fallback lanes!)
    - Fast-path settlement mutating `[r3 + 0]` & `[r3 + 8]` (`ok = 0`!). -/
def syscallGateBytes : ByteArray :=
  packProgram (
    packLddwSlots 3 0x400000000 ++ [
      (0xbf, 4, 3, 0, 0),      -- 2: mov64 r4, r3
      (0x57, 2, 0, 0, 0x1FC),  -- 3: and64 r2, 0x1FC
      (0x0f, 4, 2, 0, 0),      -- 4: add64 r4, r2
      (0x61, 5, 4, 0, 0),      -- 5: ldx32 r5, [r4 + 0] (AV = 3 if > 60!)
      (0x45, 1, 0, 8, 1),      -- 6: jset r1, 1, +8 (lands at 6 + 1 + 8 = 15!)
      (0x79, 6, 3, 0, 0),      -- 7: ldx64 r6, [r3 + 0]
      (0x79, 7, 3, 8, 0),      -- 8: ldx64 r7, [r3 + 8]
      (0x0f, 6, 5, 0, 0),      -- 9: add64 r6, r5
      (0xaf, 7, 6, 0, 0),      -- 10: xor64 r7, r6
      (0x7b, 3, 6, 0, 0),      -- 11: stx64 [r3 + 0], r6
      (0x7b, 3, 7, 8, 0),      -- 12: stx64 [r3 + 8], r7
      (0xbf, 0, 7, 0, 0),      -- 13: mov64 r0, r7
      (0x95, 0, 0, 0, 0),      -- 14: exit (ok = 0)
      (0x85, 0, 0, 0, 0x1234), -- 15: callSyscall 0x1234 (syscallAbort = 7)
      (0x95, 0, 0, 0, 0)       -- 16: exit
    ]
  )

/-- Deterministic SplitMix64 PRNG for diverse 512-pattern oracle generation. -/
def splitMix64 (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def serializeWordsLE (words : Array UInt32) : ByteArray :=
  let buf := pushZeroBytes (words.size * 4) ByteArray.empty
  (List.range words.size).foldl (fun b idx => writeU32LE b (4 * idx) words[idx]!) buf

/-- Emit one contract's `.rdna2.bin` + 512-case `.cases` (`88,064` bytes) and return manifest entry JSON. -/
def emitOneContract (workDir : System.FilePath) (name : String) (seedBase : UInt64)
    (sbpfBytes : ByteArray) : IO Json := do
  let .ok prog := verifyProgram .v3 sbpfBytes 0
    | throw <| IO.userError s!"{name}: verifyProgram failed"

  -- Benchmark Lean's `compileSbpfToRdna2` across 64 iterations for accurate microsecond timing
  let iters := 64
  let t0 ← IO.monoNanosNow
  let mut words : Array UInt32 := #[]
  for _ in [:iters] do
    match compileSbpfToRdna2 prog {} with
    | .error msg => throw <| IO.userError s!"{name}: compileSbpfToRdna2 failed: {msg}"
    | .ok ws => words := ws
  let t1 ← IO.monoNanosNow
  let compileUs : Float := (Float.ofNat (t1 - t0)) / (1000.0 * Float.ofNat iters)

  -- Check each concrete output outside the timed compilation loop.
  let some code := decode words.toList
    | throw <| IO.userError s!"{name}: gfx1031 decode failed"
  unless checkWaitcnt code do
    throw <| IO.userError s!"{name}: pending memory hazard"
  unless encodeCode code == some words.toList do
    throw <| IO.userError s!"{name}: gfx1031 re-encoding mismatch"

  let binPath := workDir / s!"{name}.rdna2.bin"
  let casesPath := workDir / s!"{name}.cases"
  IO.FS.writeBinFile binPath (serializeWordsLE words)

  let mut casesBuf := ByteArray.emptyWithCapacity (512 * 172)
  let mut periodCuTotal : Nat := 0
  let mut okCnt := 0
  let mut oocCnt := 0
  let mut stops : Array Nat := #[]
  let mut avCnt := 0
  let mut abortCnt := 0
  let stackZero := pushZeroBytes 128 ByteArray.empty

  -- Keep the one-in-six mix for short programs. Use a denser stride when
  -- necessary to fit a complete budget sweep and at least one full run.
  unless prog.numSlots + 1 < 512 do
    throw <| IO.userError s!"{name}: too many budgets for the 512-case fixture"
  let stride := min 6 (511 / (prog.numSlots + 1))
  for idx in [:512] do
    let s0 := splitMix64 (seedBase + idx.toUInt64 * 17)
    -- Build 64-byte initial guest input slice (8 x UInt64 words)
    let mut inInit := pushZeroBytes 64 ByteArray.empty
    for w in [:8] do
      let v := splitMix64 (s0 + (w * 31).toUInt64)
      let val :=
        if w == 0 then (v % 50000) + 500
        else if w == 1 then (v % 50000)
        else if w == 2 then
          -- Mix positive/negative signed deltas & amounts
          if idx % 3 == 0 then 0 - ((v % 4000) + 1) else (v % 40000)
        else v % 100000
      inInit := writeU64LE inInit (8 * w) val

    let r1Init : UInt64 :=
      if name == "guard_branch" then (splitMix64 (s0 + 901)) % 20000
      else if idx % 5 == 0 then 1 -- triggers `jset r1, 1` in `syscall_gate`
      else 0

    let r2Init : UInt64 :=
      if name == "guard_branch" then ((splitMix64 (s0 + 902)) % 15000) + 1
      else if idx % 7 == 0 then 64 + ((idx % 8).toUInt64 * 8) -- OOB (> 56) -> AccessViolation = 3!
      else ((idx % 7).toUInt64 * 8) -- in-bounds 8-byte aligned [0..48]

    -- Count sampled lanes, so strides sharing a factor with the period work too.
    let cuInit : UInt64 :=
      if idx < 511 && idx % stride == 0 then (idx / stride % (prog.numSlots + 1)).toUInt64
      else (prog.numSlots + 4).toUInt64

    let vm0 : VmState := {
      regs := #[0, r1Init, r2Init, 0, 0, 0, 0, 0, 0, 0, 0x200001000]
      pc := prog.entryPc
      cu := Int64.ofUInt64 cuInit
      frames := #[]
      mem := {
        rodata := ⟨0, .empty, false⟩
        stack  := ⟨0x200000f80, stackZero, true⟩
        heap   := ⟨0x300000000, .empty, true⟩
        input  := ⟨0x400000000, inInit, true⟩
        extRegions := #[]
      }
    }
    let .halt exitCode vmFinal := runFuel prog defaultSyscallHandler prog.numSlots vm0
      | throw <| IO.userError s!"{name}: case {idx} did not halt within {prog.numSlots} steps"

    let cuSpent : Nat := (Int64.ofUInt64 cuInit - vmFinal.cu).toInt.toNat
    periodCuTotal := periodCuTotal + cuSpent
    match exitCode with
    | .ok => okCnt := okCnt + 1
    | .outOfCompute =>
      oocCnt := oocCnt + 1
      unless stops.contains vmFinal.pc do stops := stops.push vmFinal.pc
    | .accessViolation => avCnt := avCnt + 1
    | .syscallAbort => abortCnt := abortCnt + 1
    | _ => pure ()

    -- Append 172-byte record matching `gpu/run_direct_rdna2.py` `ORACLE_REC_BYTES = 172`
    let mut rowRec := pushZeroBytes 172 ByteArray.empty
    for b in [:64] do
      rowRec := rowRec.set! b (inInit.get! b)
    rowRec := writeU64LE rowRec 64 r1Init
    rowRec := writeU64LE rowRec 72 r2Init
    rowRec := writeU64LE rowRec 80 cuInit
    for b in [:64] do
      rowRec := rowRec.set! (88 + b) (vmFinal.mem.input.data.get! b)
    rowRec := writeU64LE rowRec 152 (vmFinal.getReg 0)
    rowRec := writeU64LE rowRec 160 vmFinal.cu.toUInt64
    rowRec := writeU32LE rowRec 168 exitCode.toUInt32
    casesBuf := casesBuf ++ rowRec

  unless stops.size > 3 do
    throw <| IO.userError s!"{name}: the lanes run out of units at {stops} only"
  IO.FS.writeBinFile casesPath casesBuf
  let usHundredths : Nat := (Float.toUInt64 (compileUs * 100.0)).toNat
  let usJsonNum : JsonNumber := { mantissa := Int.ofNat usHundredths, exponent := 2 }
  IO.println s!"[Lean compileSbpfToRdna2] {name}: {prog.numSlots} sBPF slots -> {words.size} gfx1031 dwords in {usJsonNum} us | decode/encode + waitcnt OK | 512 cases (ok={okCnt}, ooc={oocCnt} at {stops.size} places, av={avCnt}, abort={abortCnt}, cu_sum={periodCuTotal})"

  return Json.mkObj [
    ("name", Json.str name),
    ("sbpf_slots", Json.num prog.numSlots),
    ("rdna2_dwords", Json.num words.size),
    ("compile_us", Json.num usJsonNum),
    ("period_cu_total", Json.num periodCuTotal),
    ("rdna2_bin", Json.str binPath.toString),
    ("oracle_cases", Json.str casesPath.toString)
  ]

def run (args : List String) : IO UInt32 := do
  let workDir := System.FilePath.mk (args.headD ".lake/gpu-direct")
  IO.FS.createDirAll workDir
  let contracts : List (String × UInt64 × ByteArray) := [
    ("guard_branch",      0x1111222233334444, guardBranchBytes),
    ("escrow_settlement", 0x5555666677778888, escrowSettlementBytes),
    ("amm_quote_diamond", 0x9999aaaabbbbcccc, ammQuoteDiamondBytes),
    ("syscall_gate",      0xddddeeeeffff0001, syscallGateBytes)
  ]
  let mut entries : Array Json := #[]
  for (name, seed, bytes) in contracts do
    entries := entries.push (← emitOneContract workDir name seed bytes)
  let manifest := Json.mkObj [("contracts", Json.arr entries)]
  let manifestPath := workDir / "manifest.json"
  IO.FS.writeFile manifestPath (manifest.pretty ++ "\n")
  IO.println s!"Wrote direct RDNA 2 manifest to {manifestPath}"
  return 0

end Trjitt.Gpu.EmitDirectRdna2

def main (args : List String) : IO UInt32 :=
  Trjitt.Gpu.EmitDirectRdna2.run args
