import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Pass.Ir
import Trjitt.Pass.Pipeline
import Trjitt.NativeExec
import Trjitt.Examples.SolanaVault

/-!
# 2,000+ Program Differential Fuzzer & sBPF Assembler / ELF64 Builder (`Trjitt.DiffFuzz`)

Deterministic SplitMix64 / xorshift64* sBPF `v0..v3` program generator and 3-way differential
conformance harness verifying 100% bit-for-bit agreement across:
1. Reference operational semantics (`Trjitt.Sbpf.runFuel`)
2. Universally verified optimizing IR pipeline (`Trjitt.Pass.Pipeline.optimizeSbpf` via `runIrFuel`)
3. Live in-process native hardware execution (`Trjitt.NativeExec.execNativeFull`), verifying
   `exitCode`, exact Solana consensus `cuLeft`, registers (`r0..r10` for unoptimized JIT, `r0` on
   `.ok` for dead-temp-eliminating optimized IR), and all writable guest memory buffers
   (`stack`, `heap`, `input`).

Program families generated across sBPF `v0`, `v1`, `v2`, and `v3`:
- Family 0: Random 64-bit & 32-bit ALU chains (`add`, `sub`, `mul`, `and`, `or`, `xor`, `lsh`,
            `rsh`, `arsh`, `neg`, `mov`, `lddw`, `hor64`, `uhmul`, `shmul`, `endian`, identities)
- Family 1: Division & signed-division edge cases (`div`/`mod`/`sdiv`/`smod` by `0`, `1`, `-1`,
            `INT32_MIN / -1`, `INT64_MIN / -1`, high-bits-set 32-bit zero divisors)
- Family 2: Multi-block forward diamonds covering all 11 `JmpCond` predicates (64-bit & v3 32-bit)
            plus dead-temp `mov`/`alu` + branch fusion patterns
- Family 3: Backward counted loops with `LDDW`/`hor64`, byte/word loads, and exact loop CU metering
- Family 4: Multi-field `r1`/`r10`/`heap`/`rodata` memory loads & stores (`b1`/`b2`/`b4`/`b8`,
            `stx`/`stImm`), `WindowedRce`, sBPF `v1`/`v2` dynamic `r10` frames, and OOB/RO traps
- Family 5: Exact CU exhaustion boundaries (including mid-block slow-path fallback), internal calls
            (`callImm` + callee-saved restoration + depth-64 overflow), and execution overrun
-/

namespace Trjitt.DiffFuzz

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Pass.Pipeline
open Trjitt.NativeExec
open Trjitt.Examples.SolanaVault

/-! ## 1. Native JIT Backend Abstraction -/

/-- Pluggable native JIT compiler pair (unoptimized sBPF backend + optimized IR backend). -/
structure JitBackend where
  name        : String
  compileSbpf : VerifiedProgram → ByteArray
  compileIr   : IrProg → ByteArray

/-! ## 2. Deterministic SplitMix64 + xorshift64* PRNG -/

structure Rng where
  state : UInt64
  deriving Repr, Inhabited

def Rng.ofSeed (seed : UInt64) : Rng :=
  let z := seed + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  let s := z ^^^ (z >>> 31)
  { state := if s == 0 then 0xdeadbeefcafebabe else s }

def Rng.nextU64 (r : Rng) : UInt64 × Rng :=
  let x := r.state
  let x := x ^^^ (x >>> 12)
  let x := x ^^^ (x <<< 25)
  let x := x ^^^ (x >>> 27)
  (x * 0x2545f4914f6cdd1d, { state := x })

def Rng.nextNat (r : Rng) (bound : Nat) : Nat × Rng :=
  if bound == 0 then (0, r)
  else
    let (v, r') := r.nextU64
    (v.toNat % bound, r')

def Rng.nextBool (r : Rng) : Bool × Rng :=
  let (v, r') := r.nextU64
  ((v &&& 1) == 1, r')

def Rng.pick {α : Type} [Inhabited α] (r : Rng) (xs : Array α) : α × Rng :=
  let (i, r') := r.nextNat xs.size
  (xs[i]!, r')

/-! ## 3. Raw sBPF `v0..v3` Bytecode Assembler & Minimal Strict ELF64 `.so` Builder -/

private def pushU16LE (b : ByteArray) (v : UInt16) : ByteArray :=
  b |>.push (v &&& 0xFF).toUInt8
    |>.push ((v >>> 8) &&& 0xFF).toUInt8

private def pushU32LE (b : ByteArray) (v : UInt32) : ByteArray :=
  b |>.push (v &&& 0xFF).toUInt8
    |>.push ((v >>> 8) &&& 0xFF).toUInt8
    |>.push ((v >>> 16) &&& 0xFF).toUInt8
    |>.push ((v >>> 24) &&& 0xFF).toUInt8

private def pushRawWord (b : ByteArray) (opc dst src : UInt8) (off : Int16) (imm : UInt32) : ByteArray :=
  let regs : UInt8 := (dst &&& (0x0F : UInt8)) ||| ((src &&& (0x0F : UInt8)) <<< (4 : UInt8))
  b |>.push opc
    |>.push regs
    |> (fun x => pushU16LE x off.toUInt16)
    |> (fun x => pushU32LE x imm)

private def jcc64ImmOpc : JmpCond → UInt8
  | .eq => 0x15 | .gt => 0x25 | .ge => 0x35 | .set => 0x45 | .ne => 0x55
  | .sgt => 0x65 | .sge => 0x75 | .lt => 0xa5 | .le => 0xb5 | .slt => 0xc5 | .sle => 0xd5

private def jcc64RegOpc : JmpCond → UInt8
  | .eq => 0x1d | .gt => 0x2d | .ge => 0x3d | .set => 0x4d | .ne => 0x5d
  | .sgt => 0x6d | .sge => 0x7d | .lt => 0xad | .le => 0xbd | .slt => 0xcd | .sle => 0xdd

private def jcc32ImmOpc : JmpCond → UInt8
  | .eq => 0x16 | .gt => 0x26 | .ge => 0x36 | .set => 0x46 | .ne => 0x56
  | .sgt => 0x66 | .sge => 0x76 | .lt => 0xa6 | .le => 0xb6 | .slt => 0xc6 | .sle => 0xd6

private def jcc32RegOpc : JmpCond → UInt8
  | .eq => 0x1e | .gt => 0x2e | .ge => 0x3e | .set => 0x4e | .ne => 0x5e
  | .sgt => 0x6e | .sge => 0x7e | .lt => 0xae | .le => 0xbe | .slt => 0xce | .sle => 0xde

/-- Encode a single decoded sBPF `Insn` at slot `pc` into 8 (or 16 for `LDDW`) raw bytes
matching `Trjitt.Sbpf.decodeAt` across `v0..v3`. -/
def encodeInsn (ver : Version) (pc : Nat) (b : ByteArray) (insn : Insn) : Except String ByteArray := do
  match insn with
  | .lddw dst imm =>
    if ver.disableLddw then throw "lddw disabled in sBPF v2"
    let lo : UInt32 := (imm &&& 0xFFFFFFFF).toUInt32
    let hi : UInt32 := ((imm >>> 32) &&& 0xFFFFFFFF).toUInt32
    let b1 := pushRawWord b 0x18 dst 0 0 lo
    return pushRawWord b1 0x00 0 0 0 hi
  | .ldx w dst src off =>
    let opc : UInt8 :=
      if ver.moveMemClasses then
        match w with | .b1 => 0x2c | .b2 => 0x3c | .b4 => 0x8c | .b8 => 0x9c
      else
        match w with | .b1 => 0x71 | .b2 => 0x69 | .b4 => 0x61 | .b8 => 0x79
    return pushRawWord b opc dst src off 0
  | .stx w dst src off =>
    let opc : UInt8 :=
      if ver.moveMemClasses then
        match w with | .b1 => 0x2f | .b2 => 0x3f | .b4 => 0x8f | .b8 => 0x9f
      else
        match w with | .b1 => 0x73 | .b2 => 0x6b | .b4 => 0x63 | .b8 => 0x7b
    return pushRawWord b opc dst src off 0
  | .stImm w dst off imm =>
    let opc : UInt8 :=
      if ver.moveMemClasses then
        match w with | .b1 => 0x27 | .b2 => 0x37 | .b4 => 0x87 | .b8 => 0x97
      else
        match w with | .b1 => 0x72 | .b2 => 0x6a | .b4 => 0x62 | .b8 => 0x7a
    return pushRawWord b opc dst 0 off imm.toUInt32
  | .alu32Imm op dst imm =>
    let opc ← match op with
      | .add  => pure 0x04
      | .sub  => pure 0x14
      | .mul  => pure (if ver.enablePqr then 0x86 else 0x24)
      | .div  => pure (if ver.enablePqr then 0x46 else 0x34)
      | .or   => pure 0x44
      | .and  => pure 0x54
      | .lsh  => pure 0x64
      | .rsh  => pure 0x74
      | .neg  => if ver.disableNeg then throw "neg32 disabled in v2" else pure 0x84
      | .mod  => pure (if ver.enablePqr then 0x66 else 0x94)
      | .xor  => pure 0xa4
      | .mov  => pure 0xb4
      | .arsh => pure 0xc4
      | .sdiv => if ver.enablePqr then pure 0xc6 else throw "sdiv32 requires v2"
      | .smod => if ver.enablePqr then pure 0xe6 else throw "smod32 requires v2"
      | _     => throw s!"unsupported alu32Imm op {repr op}"
    return pushRawWord b opc dst 0 0 (if op == .neg then 0 else imm.toUInt32)
  | .alu32Reg op dst src =>
    let opc ← match op with
      | .add  => pure 0x0c
      | .sub  => pure 0x1c
      | .mul  => pure (if ver.enablePqr then 0x8e else 0x2c)
      | .div  => pure (if ver.enablePqr then 0x4e else 0x3c)
      | .or   => pure 0x4c
      | .and  => pure 0x5c
      | .lsh  => pure 0x6c
      | .rsh  => pure 0x7c
      | .mod  => pure (if ver.enablePqr then 0x6e else 0x9c)
      | .xor  => pure 0xac
      | .mov  => pure 0xbc
      | .arsh => pure 0xcc
      | .sdiv => if ver.enablePqr then pure 0xce else throw "sdiv32 requires v2"
      | .smod => if ver.enablePqr then pure 0xee else throw "smod32 requires v2"
      | _     => throw s!"unsupported alu32Reg op {repr op}"
    return pushRawWord b opc dst src 0 0
  | .alu64Imm op dst imm =>
    let opc ← match op with
      | .add   => pure 0x07
      | .sub   => pure 0x17
      | .mul   => pure (if ver.enablePqr then 0x96 else 0x27)
      | .div   => pure (if ver.enablePqr then 0x56 else 0x37)
      | .or    => pure 0x47
      | .and   => pure 0x57
      | .lsh   => pure 0x67
      | .rsh   => pure 0x77
      | .neg   => if ver.disableNeg then throw "neg64 disabled in v2" else pure 0x87
      | .mod   => pure (if ver.enablePqr then 0x76 else 0x97)
      | .xor   => pure 0xa7
      | .mov   => pure 0xb7
      | .arsh  => pure 0xc7
      | .hor64 => if ver.disableLddw then pure 0xf7 else throw "hor64 requires v2"
      | .uhmul => if ver.enablePqr then pure 0x36 else throw "uhmul requires v2"
      | .shmul => if ver.enablePqr then pure 0xb6 else throw "shmul requires v2"
      | .sdiv  => if ver.enablePqr then pure 0xd6 else throw "sdiv64 requires v2"
      | .smod  => if ver.enablePqr then pure 0xf6 else throw "smod64 requires v2"
    return pushRawWord b opc dst 0 0 (if op == .neg then 0 else imm.toUInt32)
  | .alu64Reg op dst src =>
    let opc ← match op with
      | .add   => pure 0x0f
      | .sub   => pure 0x1f
      | .mul   => pure (if ver.enablePqr then 0x9e else 0x2f)
      | .div   => pure (if ver.enablePqr then 0x5e else 0x3f)
      | .or    => pure 0x4f
      | .and   => pure 0x5f
      | .lsh   => pure 0x6f
      | .rsh   => pure 0x7f
      | .mod   => pure (if ver.enablePqr then 0x7e else 0x9f)
      | .xor   => pure 0xaf
      | .mov   => pure 0xbf
      | .arsh  => pure 0xcf
      | .uhmul => if ver.enablePqr then pure 0x3e else throw "uhmul requires v2"
      | .shmul => if ver.enablePqr then pure 0xbe else throw "shmul requires v2"
      | .sdiv  => if ver.enablePqr then pure 0xde else throw "sdiv64 requires v2"
      | .smod  => if ver.enablePqr then pure 0xfe else throw "smod64 requires v2"
      | _      => throw s!"unsupported alu64Reg op {repr op}"
    return pushRawWord b opc dst src 0 0
  | .endian k dst =>
    match k with
    | .le16 => if ver.disableLe then throw "le16 disabled in v2" else return pushRawWord b 0xd4 dst 0 0 16
    | .le32 => if ver.disableLe then throw "le32 disabled in v2" else return pushRawWord b 0xd4 dst 0 0 32
    | .le64 => if ver.disableLe then throw "le64 disabled in v2" else return pushRawWord b 0xd4 dst 0 0 64
    | .be16 => return pushRawWord b 0xdc dst 0 0 16
    | .be32 => return pushRawWord b 0xdc dst 0 0 32
    | .be64 => return pushRawWord b 0xdc dst 0 0 64
  | .ja off =>
    return pushRawWord b 0x05 0 0 off 0
  | .jcc64Imm cond dst off imm =>
    return pushRawWord b (jcc64ImmOpc cond) dst 0 off imm.toUInt32
  | .jcc64Reg cond dst src off =>
    return pushRawWord b (jcc64RegOpc cond) dst src off 0
  | .jcc32Imm cond dst off imm =>
    if !ver.enableJmp32 then throw "jcc32Imm requires v3"
    return pushRawWord b (jcc32ImmOpc cond) dst 0 off imm.toUInt32
  | .jcc32Reg cond dst src off =>
    if !ver.enableJmp32 then throw "jcc32Reg requires v3"
    return pushRawWord b (jcc32RegOpc cond) dst src off 0
  | .callImm tgtPc =>
    let rel : Int32 := Int32.ofInt ((tgtPc : Int) - ((pc : Int) + 1))
    return pushRawWord b 0x85 0 1 0 rel.toUInt32
  | .callSyscall hash =>
    return pushRawWord b 0x85 0 0 0 hash
  | .callReg r =>
    if ver.callxUsesDst then return pushRawWord b 0x8d r 0 0 0
    else if ver.callxUsesSrc then return pushRawWord b 0x8d 0 r 0 0
    else return pushRawWord b 0x8d 0 0 0 r.toUInt32
  | .exit =>
    return pushRawWord b 0x95 0 0 0 0

/-- Assemble a sequence of decoded `Insn`s into raw `.text` bytes. -/
def assembleInsns (ver : Version) (insns : Array Insn) : Except String ByteArray := do
  let mut out := ByteArray.emptyWithCapacity (insns.size * 8)
  let mut pc : Nat := 0
  for insn in insns do
    out ← encodeInsn ver pc out insn
    pc := pc + insn.slots
  return out

/-- Assemble a `VerifiedProgram` back into raw `.text` bytes. -/
def assembleVerified (prog : VerifiedProgram) : Except String ByteArray := do
  let mut out := ByteArray.emptyWithCapacity (prog.numSlots * 8)
  let mut pc : Nat := 0
  while pc < prog.numSlots do
    match prog.insns[pc]! with
    | none => pc := pc + 1
    | some insn =>
      out ← encodeInsn prog.version pc out insn
      pc := pc + insn.slots
  return out

def versionToFlags : Version → UInt32
  | .v0 => 0
  | .v1 => 1
  | .v2 => 2
  | .v3 => 3

/-- Build a minimal spec-compliant sBPF `v0..v3` ELF64 little-endian `.so` binary accepted by
`Trjitt.Sbpf.parseElf` and `Trjitt.Sbpf.verifyProgram`. -/
def buildElf64 (ver : Version) (text : ByteArray) (rodata : ByteArray := ByteArray.empty)
    (entryPc : Nat := 0) : ByteArray := Id.run do
  let hasRodata := !rodata.isEmpty
  let phnum : UInt16 := if hasRodata then 2 else 1
  let textFileOff : UInt64 := 64 + phnum.toUInt64 * 56
  let textVaddr : UInt64 := 0x100000000
  let eEntry : UInt64 := textVaddr + (entryPc * 8).toUInt64
  let eMachine : UInt16 := match ver with | .v0 => 247 | _ => 263
  let mut out := ByteArray.emptyWithCapacity (textFileOff.toNat + text.size + rodata.size)
  -- ELF64 e_ident (16 bytes)
  out := out.push 0x7f |>.push 0x45 |>.push 0x4c |>.push 0x46 -- \x7fELF
  out := out.push 2 |>.push 1 |>.push 1                       -- ELFCLASS64, LSB, EV_CURRENT
  for _ in [0:9] do out := out.push 0
  out := pushU16LE out 3                                      -- e_type = ET_DYN
  out := pushU16LE out eMachine                               -- e_machine = EM_BPF / EM_SBPF
  out := pushU32LE out 1                                      -- e_version = 1
  out := pushU64LE out eEntry                                 -- e_entry
  out := pushU64LE out 64                                     -- e_phoff
  out := pushU64LE out 0                                      -- e_shoff
  out := pushU32LE out (versionToFlags ver)                   -- e_flags
  out := pushU16LE out 64                                     -- e_ehsize
  out := pushU16LE out 56                                     -- e_phentsize
  out := pushU16LE out phnum                                  -- e_phnum
  out := pushU16LE out 0                                      -- e_shentsize
  out := pushU16LE out 0                                      -- e_shnum
  out := pushU16LE out 0                                      -- e_shstrndx
  -- PHDR 0: PT_LOAD executable .text (PF_R | PF_X = 5)
  out := pushU32LE out 1                                      -- p_type = PT_LOAD
  out := pushU32LE out 5                                      -- p_flags = PF_R | PF_X
  out := pushU64LE out textFileOff                            -- p_offset
  out := pushU64LE out textVaddr                              -- p_vaddr
  out := pushU64LE out textVaddr                              -- p_paddr
  out := pushU64LE out text.size.toUInt64                     -- p_filesz
  out := pushU64LE out text.size.toUInt64                     -- p_memsz
  out := pushU64LE out 8                                      -- p_align
  -- PHDR 1: PT_LOAD read-only .rodata (PF_R = 4)
  if hasRodata then
    let roFileOff : UInt64 := textFileOff + text.size.toUInt64
    let roVaddr : UInt64 := if ver.lowerRodataVaddr then 0 else 0x100000000
    out := pushU32LE out 1                                    -- p_type = PT_LOAD
    out := pushU32LE out 4                                    -- p_flags = PF_R
    out := pushU64LE out roFileOff                            -- p_offset
    out := pushU64LE out roVaddr                              -- p_vaddr
    out := pushU64LE out roVaddr                              -- p_paddr
    out := pushU64LE out rodata.size.toUInt64                 -- p_filesz
    out := pushU64LE out rodata.size.toUInt64                 -- p_memsz
    out := pushU64LE out 8                                    -- p_align
  out := out ++ text
  if hasRodata then out := out ++ rodata
  return out

/-! ## 4. Structured Program Builder (Slot-Accurate Labels & Branches) -/

/-- Helper to load an arbitrary 64-bit constant into `dst` cleanly across sBPF `v0..v3`
(uses `LDDW` on v0/v1/v3 and `mov32` + `hor64` on v2 where `LDDW` is disabled!). -/
private def emitLoadU64 (ver : Version) (dst : Reg) (val : UInt64) : Array Insn :=
  if !ver.disableLddw then
    #[.lddw dst val]
  else
    let lo : Int32 := Int32.ofUInt32 (val &&& 0xFFFFFFFF).toUInt32
    let hi : Int32 := Int32.ofUInt32 ((val >>> 32) &&& 0xFFFFFFFF).toUInt32
    if hi == 0 then
      #[.alu32Imm .mov dst lo]
    else
      #[.alu32Imm .mov dst lo, .alu64Imm .hor64 dst hi]

private def countSlots (insns : Array Insn) : Nat :=
  insns.foldl (fun acc insn => acc + insn.slots) 0

private def relOff (fromPc targetPc : Nat) : Int16 :=
  Int16.ofInt ((targetPc : Int) - ((fromPc : Int) + 1))

/-! ## 5. Test Case Representation & Edge-Value Pools -/

structure FuzzCase where
  seed       : Nat
  family     : Nat
  familyName : String
  version    : Version
  insns      : Array Insn
  initRegs   : Array UInt64
  initCu     : Int64
  rodata     : ByteArray
  stack      : ByteArray
  heap       : ByteArray
  input      : ByteArray
  fuel       : Nat

private def edgeU64s : Array UInt64 := #[
  0, 1, 2, 3, 7, 15, 31, 32, 63, 64, 255, 256, 4095, 4096,
  0x000000007FFFFFFF, 0x0000000080000000, 0x00000000FFFFFFFF,
  0x0000000100000000, 0xFFFFFFFF00000000, 0xFFFFFFFF80000000,
  0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF,
  0x0123456789ABCDEF, 0xDEADBEEFCAFEBABE
]

private def edgeI32s : Array Int32 := #[
  0, 1, -1, 2, -2, 7, -7, 31, 32, 63, 64, 127, -128, 255, -256,
  4095, 4096, -4096, 32767, -32768, 0x7FFFFFFF, Int32.ofUInt32 0x80000000
]

private def allConds : Array JmpCond := #[
  .eq, .gt, .ge, .set, .ne, .sgt, .sge, .lt, .le, .slt, .sle
]

private def allWidths : Array MemWidth := #[.b1, .b2, .b4, .b8]

private def randVal64 (r : Rng) : UInt64 × Rng :=
  let (tag, r) := r.nextNat 3
  if tag == 0 then r.pick edgeU64s else r.nextU64

private def randImm32 (r : Rng) : Int32 × Rng :=
  let (tag, r) := r.nextNat 3
  if tag == 0 then r.pick edgeI32s
  else
    let (v, r) := r.nextU64
    (Int32.ofUInt32 v.toUInt32, r)

private def randBytes (r : Rng) (len : Nat) : ByteArray × Rng := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  let mut cur := r
  for _ in [0:len] do
    let (v, r') := cur.nextU64
    cur := r'
    out := out.push (v &&& 0xFF).toUInt8
  return (out, cur)

private def mkVmState (ver : Version) (regs : Array UInt64) (cu : Int64)
    (rodata stack heap input : ByteArray) (entryPc : Nat := 0) : VmState where
  regs   := regs
  pc     := entryPc
  cu     := cu
  frames := #[]
  mem    := {
    rodata := { vaddr := if ver.lowerRodataVaddr then 0x0 else 0x100000000, data := rodata, writable := false }
    stack  := { vaddr := 0x200000000, data := stack, writable := true }
    heap   := { vaddr := 0x300000000, data := heap, writable := true }
    input  := { vaddr := 0x400000000, data := input, writable := true }
  }

/-! ## 6. Six Diverse sBPF `v0..v3` Fuzz Generators -/

/-- Family 0: Random 64-bit & 32-bit ALU chains, `LDDW`/`hor64`, `uhmul`/`shmul`, `endian`,
and deliberate peephole identity ops (`add r, 0`, `or r, 0`, `mov r, r`, `le64 r`). -/
private def genAluChain (seed : Nat) (ver : Version) (r0 : Rng) : FuzzCase := Id.run do
  let mut r := r0
  let mut insns : Array Insn := #[]
  let mut initRegs : Array UInt64 := Array.replicate 11 0
  for i in [0:10] do
    let (v, r') := randVal64 r
    r := r'
    initRegs := initRegs.set! i v
  initRegs := initRegs.set! 10 0x200000100

  let (nSteps, r') := r.nextNat 20
  r := r'
  let len := 8 + nSteps
  let nonDivOps : Array AluOp := #[.add, .sub, .mul, .or, .and, .lsh, .rsh, .xor, .mov, .arsh]
  let endians : Array EndianKind :=
    if ver.disableLe then #[.be16, .be32, .be64]
    else #[.le16, .le32, .le64, .be16, .be32, .be64]

  for _ in [0:len] do
    let (kind, r1) := r.nextNat 10
    r := r1
    let (dstN, r2) := r.nextNat 10
    let (srcN, r3) := r.nextNat 10
    r := r3
    let dst := dstN.toUInt8
    let src := srcN.toUInt8
    match kind with
    | 0 | 1 =>
      -- ALU64 reg
      let (op, r4) := r.pick nonDivOps
      r := r4
      insns := insns.push (.alu64Reg op dst src)
    | 2 | 3 =>
      -- ALU64 imm (respect shift bounds 0..63)
      let (op, r4) := r.pick nonDivOps
      r := r4
      let (imm, r5) :=
        if op == .lsh || op == .rsh || op == .arsh then
          let (sh, rx) := r.nextNat 64
          (Int32.ofInt sh, rx)
        else
          randImm32 r
      r := r5
      insns := insns.push (.alu64Imm op dst imm)
    | 4 =>
      -- ALU32 reg
      let (op, r4) := r.pick nonDivOps
      r := r4
      insns := insns.push (.alu32Reg op dst src)
    | 5 =>
      -- ALU32 imm (respect shift bounds 0..31)
      let (op, r4) := r.pick nonDivOps
      r := r4
      let (imm, r5) :=
        if op == .lsh || op == .rsh || op == .arsh then
          let (sh, rx) := r.nextNat 32
          (Int32.ofInt sh, rx)
        else
          randImm32 r
      r := r5
      insns := insns.push (.alu32Imm op dst imm)
    | 6 =>
      -- Endian
      let (ek, r4) := r.pick endians
      r := r4
      insns := insns.push (.endian ek dst)
    | 7 =>
      -- Version-specific extended ops: LDDW / hor64 / uhmul / shmul / neg
      if ver.enablePqr then
        let (sub, r4) := r.nextNat 5
        r := r4
        let (imm, r5) := randImm32 r
        r := r5
        match sub with
        | 0 => insns := insns.push (.alu64Imm .hor64 dst imm)
        | 1 => insns := insns.push (.alu64Reg .uhmul dst src)
        | 2 => insns := insns.push (.alu64Imm .uhmul dst imm)
        | 3 => insns := insns.push (.alu64Reg .shmul dst src)
        | _ => insns := insns.push (.alu64Imm .shmul dst imm)
      else
        let (sub, r4) := r.nextNat 3
        r := r4
        match sub with
        | 0 =>
          let (v64, r5) := randVal64 r
          r := r5
          insns := insns.push (.lddw dst v64)
        | 1 => insns := insns.push (.alu64Imm .neg dst 0)
        | _ => insns := insns.push (.alu32Imm .neg dst 0)
    | 8 =>
      -- Deliberate peephole identities
      let (sub, r4) := r.nextNat 4
      r := r4
      match sub with
      | 0 => insns := insns.push (.alu64Imm .add dst 0)
      | 1 => insns := insns.push (.alu64Imm .or dst 0)
      | 2 => insns := insns.push (.alu64Reg .mov dst dst)
      | _ =>
        if ver.disableLe then insns := insns.push (.alu64Imm .xor dst 0)
        else insns := insns.push (.endian .le64 dst)
    | _ =>
      -- Fold registers into r0 so final return reflects all computations
      insns := insns.push (.alu64Reg .xor 0 dst)

  -- Mix all r1..r9 into r0 before exit
  for reg in [1:10] do
    insns := insns.push (.alu64Reg .add 0 reg.toUInt8)
    insns := insns.push (.alu64Reg .xor 0 reg.toUInt8)
  insns := insns.push .exit
  return {
    seed, family := 0, familyName := "alu_chain", version := ver, insns,
    initRegs, initCu := 500,
    rodata := ByteArray.empty, stack := ByteArray.empty,
    heap := ByteArray.empty, input := ByteArray.empty, fuel := 600
  }

/-- Family 1: Division & signed-division edge cases (`div`/`mod`/`sdiv`/`smod` 64 & 32, reg & imm),
explicitly hitting `0`, `1`, `-1`, `INT32_MIN / -1`, `INT64_MIN / -1`, and high-32-nonzero/low-32-zero! -/
private def genDivEdge (seed : Nat) (ver : Version) (r0 : Rng) : FuzzCase := Id.run do
  let mut r := r0
  let mut insns : Array Insn := #[]
  let divEdgeNums : Array UInt64 := #[
    0, 1, 2, 3, 7, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFE,
    0x8000000000000000, 0x7FFFFFFFFFFFFFFF,
    0x0000000080000000, 0x000000007FFFFFFF,
    0xFFFFFFFF80000000, 0xFFFFFFFF00000000, 0x0000000100000000,
    0x00000000FFFFFFFF, 0x123456789ABCDEF0
  ]
  let mut initRegs : Array UInt64 := Array.replicate 11 0
  for i in [0:10] do
    let (useEdge, r1) := r.nextNat 4
    let (v, r2) := if useEdge != 0 then r1.pick divEdgeNums else r1.nextU64
    r := r2
    initRegs := initRegs.set! i v
  initRegs := initRegs.set! 10 0x200000100

  -- Force classic nasty pairs deterministically on low seeds
  let special := seed % 12
  if special == 0 then
    initRegs := initRegs.set! 2 0x8000000000000000 |>.set! 3 0xFFFFFFFFFFFFFFFF
  else if special == 1 then
    initRegs := initRegs.set! 2 0x0000000080000000 |>.set! 3 0x00000000FFFFFFFF
  else if special == 2 then
    initRegs := initRegs.set! 2 0x123456789ABCDEF0 |>.set! 3 0
  else if special == 3 then
    initRegs := initRegs.set! 2 0x123456789ABCDEF0 |>.set! 3 0xFFFFFFFF00000000
  else if special == 4 then
    initRegs := initRegs.set! 2 0x8000000000000000 |>.set! 3 0xFFFFFFFFFFFFFFFE
  else if special == 5 then
    initRegs := initRegs.set! 2 0xFFFFFFFFFFFFFFFF |>.set! 3 1

  let divOps : Array AluOp :=
    if ver.enablePqr then #[.div, .mod, .sdiv, .smod] else #[.div, .mod]

  -- Preamble ALU before division (tests mid-block trap CU restoration!)
  insns := insns.push (.alu64Imm .add 5 17)
  insns := insns.push (.alu64Reg .xor 6 2)

  let (nOps, r1) := r.nextNat 5
  r := r1
  for step in [0:1 + nOps] do
    let (op, r2) := r.pick divOps
    let (is32, r3) := r2.nextBool
    let (isImm, r4) := r3.nextBool
    r := r4
    let dst : Reg := if step == 0 then 2 else ((step % 4) + 1).toUInt8
    let src : Reg := if step == 0 then 3 else (((step + 2) % 4) + 1).toUInt8
    if isImm then
      let nzImms : Array Int32 := #[1, -1, 2, -2, 3, 7, 16, 0x7FFFFFFF, Int32.ofUInt32 0x80000000]
      let (imm, r5) := r.pick nzImms
      r := r5
      if is32 then insns := insns.push (.alu32Imm op dst imm)
      else insns := insns.push (.alu64Imm op dst imm)
    else
      if is32 then insns := insns.push (.alu32Reg op dst src)
      else insns := insns.push (.alu64Reg op dst src)
    insns := insns.push (.alu64Reg .xor 0 dst)

  -- Trailing ALU after division (tests mid-block trap CU restoration when earlier div traps!)
  insns := insns.push (.alu64Imm .add 0 123)
  insns := insns.push (.alu64Reg .add 0 5)
  insns := insns.push .exit
  return {
    seed, family := 1, familyName := "div_edge", version := ver, insns,
    initRegs, initCu := 200,
    rodata := ByteArray.empty, stack := ByteArray.empty,
    heap := ByteArray.empty, input := ByteArray.empty, fuel := 250
  }

/-- Family 2: Multi-block forward diamonds covering all 11 `JmpCond` predicates (64-bit & v3 32-bit)
plus dead-temp `mov`/`alu` + branch fusion patterns for `Peephole`. -/
private def genDiamonds (seed : Nat) (ver : Version) (r0 : Rng) : FuzzCase := Id.run do
  let mut r := r0
  let mut initRegs : Array UInt64 := Array.replicate 11 0
  for i in [0:10] do
    let (v, r') := randVal64 r
    r := r'
    initRegs := initRegs.set! i v
  initRegs := initRegs.set! 10 0x200000100

  let mut insns : Array Insn := #[]
  let (stages, r1) := r.nextNat 3
  r := r1
  let numDiamonds := 2 + stages

  for stg in [0:numDiamonds] do
    let (cond, r2) := r.pick allConds
    let (use32, r3) := if ver.enableJmp32 then r2.nextBool else (false, r2)
    let (useImm, r4) := r3.nextBool
    let (useFused, r5) := r4.nextNat 3
    let (imm, r6) := randImm32 r5
    let (lhsN, r7) := r6.nextNat 5
    let (rhsN, r8) := r7.nextNat 5
    r := r8
    let lhs := lhsN.toUInt8
    let rhs := rhsN.toUInt8
    let tmp : Reg := 8 -- dead temp overwritten on both branches so Peephole fuses!

    -- Optional dead-temp mov / alu preceding branch (fires `Peephole.fusedCmpBranch`!)
    let mut cmpReg : Reg := lhs
    if useFused == 0 then
      insns := insns.push (.alu64Reg .mov tmp lhs)
      cmpReg := tmp
    else if useFused == 1 && !use32 then
      insns := insns.push (.alu64Reg .mov tmp lhs)
      insns := insns.push (.alu64Imm .add tmp 7)
      cmpReg := tmp

    -- Branch over false-arm (3 insns: overwrite tmp, update r0, ja over true-arm) to true-arm!
    let brOff : Int16 := 3
    let brInsn : Insn :=
      match use32, useImm with
      | false, true  => .jcc64Imm cond cmpReg brOff imm
      | false, false => .jcc64Reg cond cmpReg rhs brOff
      | true,  true  => .jcc32Imm cond cmpReg brOff imm
      | true,  false => .jcc32Reg cond cmpReg rhs brOff
    insns := insns.push brInsn
    -- False arm (3 slots)
    insns := insns.push (.alu64Imm .mov tmp 0) -- kills tmp!
    insns := insns.push (.alu64Imm .add 0 (Int32.ofInt (11 + stg * 7)))
    insns := insns.push (.ja 2)               -- skip true arm (2 slots)
    -- True arm (2 slots)
    insns := insns.push (.alu64Imm .mov tmp 1) -- kills tmp!
    insns := insns.push (.alu64Imm .xor 0 (Int32.ofInt (37 + stg * 13)))
    -- Join: fold tmp & rotate r0
    insns := insns.push (.alu64Reg .add 0 tmp)
    insns := insns.push (.alu64Imm .add 1 3)

  insns := insns.push .exit
  return {
    seed, family := 2, familyName := "diamonds_jcc", version := ver, insns,
    initRegs, initCu := 500,
    rodata := ByteArray.empty, stack := ByteArray.empty,
    heap := ByteArray.empty, input := ByteArray.empty, fuel := 600
  }

/-- Family 3: Backward counted loops with `LDDW`/`hor64`, streaming `input`/`rodata` loads,
conditional inner branches, and exact loop CU metering. -/
private def genLoops (seed : Nat) (ver : Version) (r0 : Rng) : FuzzCase := Id.run do
  let mut r := r0
  let (nIters0, r1) := r.nextNat 20
  let nIters := 1 + nIters0 -- 1..20 iterations
  let (inputBytes, r2) := randBytes r1 64
  let (roBytes, r3) := randBytes r2 64
  let (useRodata, r4) := r3.nextBool
  let (wIdx, r5) := r4.nextNat 3
  r := r5
  let w : MemWidth := match wIdx with | 0 => .b1 | 1 => .b2 | _ => .b4
  let stride : Int32 := Int32.ofInt w.bytes.toNat
  let maxIters := Nat.min nIters (64 / w.bytes.toNat)

  let basePtr : UInt64 :=
    if useRodata then (if ver.lowerRodataVaddr then 0x0 else 0x100000000)
    else 0x400000000
  let initRegs : Array UInt64 := #[0, basePtr, maxIters.toUInt64, 0, 0, 0, 0, 0, 0, 0, 0x200000100]

  let mut insns : Array Insn := #[]
  insns := insns ++ emitLoadU64 ver 0 0xcbf29ce484222325
  insns := insns ++ emitLoadU64 ver 3 0x00000100000001b3
  -- Guard r2 == 0 -> jump to exit (computed below)
  let guardIdx := insns.size
  insns := insns.push (.jcc64Imm .eq 2 0 0) -- placeholder
  let loopStartPc := countSlots insns

  -- Loop body
  insns := insns.push (.ldx w 4 1 0)
  insns := insns.push (.alu64Reg .xor 0 4)
  insns := insns.push (.alu64Reg .mul 0 3)
  -- Inner conditional branch inside loop (tests multi-block loops!)
  insns := insns.push (.jcc64Imm .set 4 1 1)
  insns := insns.push (.alu64Imm .add 0 19)
  insns := insns.push (.alu64Imm .add 1 stride)
  insns := insns.push (.alu64Imm .sub 2 1)
  let backBrPc := countSlots insns
  let backOff := relOff backBrPc loopStartPc
  insns := insns.push (.jcc64Imm .ne 2 backOff 0)
  let exitPc := countSlots insns
  insns := insns.push .exit

  -- Patch guard branch offset
  let guardPc := countSlots (insns.extract 0 guardIdx)
  insns := insns.set! guardIdx (.jcc64Imm .eq 2 (relOff guardPc exitPc) 0)

  return {
    seed, family := 3, familyName := "counted_loop", version := ver, insns,
    initRegs, initCu := 500,
    rodata := roBytes, stack := ByteArray.empty,
    heap := ByteArray.empty, input := inputBytes, fuel := 600
  }

/-- Family 4: Multi-field `WindowedRce` (`r1`/`r3`/`r4`/`r10`) memory loads & stores (`b1`/`b2`/`b4`/`b8`),
sBPF `v1`/`v2` dynamic `r10` stack adjustments (`DynamicFrame`), and deliberate OOB / RO-write traps. -/
private def genMemAndFrame (seed : Nat) (ver : Version) (r0 : Rng) : FuzzCase := Id.run do
  let mut r := r0
  let (inputBytes, r1) := randBytes r 128
  let (heapBytes, r2) := randBytes r1 128
  let (roBytes, r3) := randBytes r2 64
  let (stackBytes, r4) := randBytes r3 256
  r := r4

  let roVaddr : UInt64 := if ver.lowerRodataVaddr then 0x0 else 0x100000000
  let initRegs : Array UInt64 := #[
    0, 0x400000000, 0x1122334455667788, 0x300000000, roVaddr,
    0xA5A5A5A55A5A5A5A, 42, 0xFFFFFFFFFFFFFFF0, 99, 0x0102030405060708, 0x200000100
  ]
  let mut insns : Array Insn := #[]

  -- On v1/v2, fire `DynamicFrame` with manual stack bump + coalesced stack spills & reloads!
  if ver.manualStackFrameBump then
    let (bumpIdx, r') := r.nextNat 2
    r := r'
    let bump : Int32 := if bumpIdx == 0 then -64 else -128
    insns := insns.push (.alu64Imm .add 10 bump)
    insns := insns.push (.stx .b8 10 2 (-8))
    insns := insns.push (.stx .b4 10 5 (-16))
    insns := insns.push (.stImm .b2 10 (-20) 0x1234)
    insns := insns.push (.stImm .b1 10 (-24) (-5))
    insns := insns.push (.ldx .b8 6 10 (-8))
    insns := insns.push (.ldx .b4 7 10 (-16))
    insns := insns.push (.ldx .b2 8 10 (-20))
    insns := insns.push (.ldx .b1 9 10 (-24))
    insns := insns.push (.alu64Reg .xor 0 6)
    insns := insns.push (.alu64Reg .add 0 7)
    insns := insns.push (.alu64Reg .xor 0 8)
    insns := insns.push (.alu64Reg .add 0 9)
  else
    -- Classic stack accesses below r10
    insns := insns.push (.stx .b8 10 2 (-8))
    insns := insns.push (.stx .b4 10 5 (-16))
    insns := insns.push (.stImm .b8 10 (-24) (-42))
    insns := insns.push (.ldx .b8 6 10 (-8))
    insns := insns.push (.ldx .b4 7 10 (-16))
    insns := insns.push (.ldx .b8 8 10 (-24))
    insns := insns.push (.alu64Reg .xor 0 6)
    insns := insns.push (.alu64Reg .add 0 7)
    insns := insns.push (.alu64Reg .xor 0 8)

  -- Coalesced multi-field `r1` (input) window reads & writes (fires `WindowedRce`!)
  let (nFields, r') := r.nextNat 5
  r := r'
  for i in [0:4 + nFields] do
    let (w, r5) := r.pick allWidths
    let (offN, r6) := r5.nextNat 104
    let (isStore, r7) := r6.nextNat 3
    let (imm, r8) := randImm32 r7
    r := r8
    let off : Int16 := Int16.ofInt offN
    let reg : Reg := ((i % 4) + 5).toUInt8
    if isStore == 0 then
      insns := insns.push (.ldx w reg 1 off)
      insns := insns.push (.alu64Reg .xor 0 reg)
    else if isStore == 1 then
      insns := insns.push (.stx w 1 reg off)
    else
      insns := insns.push (.stImm w 1 off imm)

  -- Heap & rodata accesses (all 4 regions exercised!)
  insns := insns.push (.ldx .b8 6 4 0)
  insns := insns.push (.ldx .b4 7 4 16)
  insns := insns.push (.stx .b8 3 6 8)
  insns := insns.push (.stImm .b4 3 24 (-777))
  insns := insns.push (.ldx .b8 8 3 8)
  insns := insns.push (.ldx .b4 9 3 24)
  insns := insns.push (.alu64Reg .add 0 6)
  insns := insns.push (.alu64Reg .xor 0 7)
  insns := insns.push (.alu64Reg .add 0 8)
  insns := insns.push (.alu64Reg .xor 0 9)

  -- Deliberate accessViolation fault tests on ~20% of cases (OOB load, OOB store, or RO write!)
  let (faultMode, r9) := r.nextNat 15
  r := r9
  if faultMode == 0 then
    insns := insns.push (.stx .b8 4 0 0)        -- write to rodata -> accessViolation!
  else if faultMode == 1 then
    insns := insns.push (.ldx .b8 2 1 124)      -- 124 + 8 = 132 > 128 -> boundary OOB!
  else if faultMode == 2 then
    insns := insns.push (.stImm .b4 3 126 1)    -- 126 + 4 = 130 > 128 -> boundary OOB!

  -- Trailing insns after potential fault (verifies exact mid-block trap CU restoration!)
  insns := insns.push (.alu64Imm .add 0 1)
  insns := insns.push .exit
  return {
    seed, family := 4, familyName := "mem_rce_frame", version := ver, insns,
    initRegs, initCu := 500,
    rodata := roBytes, stack := stackBytes,
    heap := heapBytes, input := inputBytes, fuel := 600
  }

/-- Family 5: CU exhaustion boundaries (0, 1, mid-block, exact-fit, +1), internal `callImm`
& indirect `callReg` (`CALLX 0x8d`) callee-saved restoration, interior-PC & invalid-target traps,
depth-64 overflow, and execution overrun. -/
private def genCuCallsOverrun (seed : Nat) (ver : Version) (r0 : Rng) : FuzzCase := Id.run do
  let mut r := r0
  let (mode, r1) := r.nextNat 8
  r := r1
  let (inputBytes, r2) := randBytes r 64
  let stackBytes := ByteArray.mk (Array.replicate 256 0)
  r := r2

  match mode with
  | 0 | 1 =>
    -- Exact CU boundary sweep (including mid-block exhaustion!) on a multi-block loop
    let (v1, r3) := randVal64 r
    let (v2, r4) := randVal64 r3
    let (cuChoice, r5) := r4.nextNat 18
    r := r5
    let initRegs : Array UInt64 := #[v1, 0x400000000, 6, v2, 0, 0, 0, 0, 0, 0, 0x200000100]
    let insns : Array Insn := #[
      .alu64Imm .add 0 1,
      .alu64Reg .xor 0 3,
      .alu64Imm .add 0 2,
      .alu64Imm .add 0 3,
      .alu64Imm .add 0 4,
      .jcc64Imm .eq 2 6 0,      -- PC 5: if r2 == 0 goto exit (PC 12)
      -- Loop block (PC 6..11, 6 insns)
      .ldx .b8 4 1 0,
      .alu64Reg .xor 0 4,
      .alu64Imm .add 0 7,
      .alu64Imm .add 1 8,
      .alu64Imm .sub 2 1,
      .jcc64Imm .ne 2 (-6) 0,
      .exit
    ]
    -- Budgets spanning 0, 1, 2, 3, 5, 6, 8, 10, 11, 12, 15, 25, 41, 42, 43, 44, 100
    let budgets : Array Int64 := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 25, 41, 42, 43, 100]
    let budget := budgets[cuChoice % budgets.size]!
    return {
      seed, family := 5, familyName := "cu_calls_overrun", version := ver, insns,
      initRegs, initCu := budget,
      rodata := ByteArray.empty, stack := stackBytes,
      heap := ByteArray.empty, input := inputBytes, fuel := 200
    }
  | 2 =>
    -- Nested depth-2 internal helper calls (`callImm`) verifying callee-saved `r6..r9` + `r10` + nested LR restoration!
    let (k1, r3) := randVal64 r
    let (k2, r4) := randVal64 r3
    r := r4
    let initRegs : Array UInt64 := #[0, 0x400000000, k1, k2, 0, 0, 0x6666, 0x7777, 0x8888, 0x9999, 0x200000100]
    let insns : Array Insn := #[
      -- Caller (PC 0..6): call mid-helper twice, verify r6..r9 + r10 untouched!
      .alu64Imm .mov 2 10,
      .callImm 7,               -- PC 1 -> calls mid-helper (PC 7)
      .alu64Reg .add 2 0,       -- PC 2: r2 += mid(10)
      .callImm 7,               -- PC 3 -> calls mid-helper again
      .alu64Reg .add 0 6,       -- PC 4: add preserved r6
      .alu64Reg .xor 0 7,       -- PC 5: xor preserved r7
      .exit,                    -- PC 6: top-level exit
      -- Mid-helper (PC 7..14): clobber r6..r9, call leaf-helper (PC 15), fold preserved r6, return
      .alu64Imm .mov 6 0x1111,
      .alu64Imm .mov 7 0x2222,
      .alu64Imm .mov 8 0x3333,
      .alu64Imm .mov 9 0x4444,
      .callImm 15,              -- PC 11 -> nested depth-2 call to leaf!
      .alu64Reg .add 0 6,       -- PC 12: verifies mid's r6 (0x1111) survived leaf clobber!
      .alu64Reg .add 0 2,       -- PC 13
      .exit,                    -- PC 14: returns to caller!
      -- Leaf-helper (PC 15..19): clobber r6..r9 again, read input, return r0
      .alu64Imm .mov 6 0xAAAA,
      .alu64Imm .mov 7 0xBBBB,
      .ldx .b8 0 1 0,
      .alu64Imm .add 0 77,
      .exit                     -- PC 19: returns to mid-helper!
    ]
    return {
      seed, family := 5, familyName := "cu_calls_overrun", version := ver, insns,
      initRegs, initCu := 200,
      rodata := ByteArray.empty, stack := stackBytes,
      heap := ByteArray.empty, input := inputBytes, fuel := 250
    }
  | 3 =>
    -- Recursive depth-64 overflow (`callImm`) -> `.callDepthExceeded`
    let initRegs : Array UInt64 := #[0, 0x400000000, 0, 0, 0, 0, 1, 2, 3, 4, 0x200000100]
    let insns : Array Insn := #[
      .alu64Imm .add 0 1,
      .callImm 0,
      .exit
    ]
    return {
      seed, family := 5, familyName := "cu_calls_overrun", version := ver, insns,
      initRegs, initCu := 500,
      rodata := ByteArray.empty, stack := stackBytes,
      heap := ByteArray.empty, input := ByteArray.empty, fuel := 600
    }
  | 4 =>
    -- Fall-off-end execution overrun -> `.executionOverrun`
    let (v, r3) := randVal64 r
    r := r3
    let initRegs : Array UInt64 := #[v, 0x400000000, 3, 0, 0, 0, 0, 0, 0, 0, 0x200000100]
    let insns : Array Insn := #[
      .alu64Imm .add 0 11,
      .alu64Imm .xor 0 29,
      .alu64Reg .add 0 2
    ]
    return {
      seed, family := 5, familyName := "cu_calls_overrun", version := ver, insns,
      initRegs, initCu := 100,
      rodata := ByteArray.empty, stack := ByteArray.empty,
      heap := ByteArray.empty, input := ByteArray.empty, fuel := 150
    }
  | 5 =>
    -- Valid randomized `callReg` (`CALLX 0x8d`) indirect dispatch across v0..v3:
    -- exercises caller-saved & callee-saved target regs, block-leader & interior-PC targets,
    -- WindowedRce interaction (`xWin` clearing), nested `callReg` -> `callReg`, and exact CU!
    let (tRegChoice, r3) := r.nextNat 7
    let (subMode, r4) := r3.nextNat 3
    let (cuChoice, r5) := r4.nextNat 5
    r := r5
    let targetRegs : Array Reg := #[2, 3, 4, 5, 6, 7, 8]
    let tReg := targetRegs[tRegChoice % targetRegs.size]!
    let initRegs : Array UInt64 := #[0, 0x400000000, 17, 29, 31, 37, 0x6006, 0x7007, 0x8008, 0x9009, 0x200000100]
    let budgets : Array Int64 := #[200, 200, 200, 12, 4]
    let initCu := budgets[cuChoice % budgets.size]!
    if subMode == 0 then
      -- Indirect call to block-leader helper (verifies r6..r9 + r10 preservation)
      -- Caller prefix has 2 (load target) + 6 = 8 slots -> helper starts at PC 8!
      let helperPc : Nat := 8
      let helperAddr : UInt64 := 0x100000000 + (helperPc * 8).toUInt64
      let insns : Array Insn :=
        emitLoadU64 ver tReg helperAddr ++ #[
          .callReg tReg,              -- PC 2 -> calls helper at PC 8
          .alu64Reg .add 0 6,         -- PC 3: fold preserved r6
          .alu64Reg .xor 0 7,         -- PC 4: fold preserved r7
          .alu64Reg .add 0 8,         -- PC 5: fold preserved r8
          .alu64Reg .xor 0 9,         -- PC 6: fold preserved r9
          .exit,                      -- PC 7: top-level exit
          -- Helper (PC 8..14): clobber r6..r9, read input, return
          .alu64Imm .mov 6 0x1234,
          .alu64Imm .mov 7 0x2345,
          .alu64Imm .mov 8 0x3456,
          .alu64Imm .mov 9 0x4567,
          .ldx .b8 0 1 0,
          .alu64Imm .add 0 55,
          .exit
        ]
      return {
        seed, family := 5, familyName := "cu_calls_overrun", version := ver, insns,
        initRegs, initCu,
        rodata := ByteArray.empty, stack := stackBytes,
        heap := ByteArray.empty, input := inputBytes, fuel := 250
      }
    else if subMode == 1 then
      -- Indirect call to an INTERIOR PC inside a multi-instruction block with active `r1` window!
      -- Caller slots: ldx(1) + ldx(1) + loadU64(2) + callReg(1) + add(1) + xor(1) + exit(1) = 8 slots.
      -- Helper starts at PC 8; interior target is PC 10 (mid-block after two helper insns!).
      let interiorPc : Nat := 10
      let interiorAddr : UInt64 := 0x100000000 + (interiorPc * 8).toUInt64
      let insns : Array Insn :=
        #[.ldx .b8 5 1 0, .ldx .b8 9 1 8] ++
        emitLoadU64 ver tReg interiorAddr ++ #[
          .callReg tReg,              -- PC 4 -> calls interior PC 10!
          .alu64Reg .add 0 5,         -- PC 5
          .alu64Reg .xor 0 9,         -- PC 6: preserved r9!
          .exit,                      -- PC 7
          -- Helper block (PC 8..13): PC 8..9 skipped by interior call!
          .alu64Imm .mov 0 0x7FFF,    -- PC 8 (skipped!)
          .alu64Imm .mov 6 0x1111,    -- PC 9 (skipped!)
          .ldx .b8 0 1 16,            -- PC 10 (interior callReg target!)
          .ldx .b8 6 1 24,            -- PC 11 (clobbers r6!)
          .alu64Reg .add 0 6,         -- PC 12
          .exit                       -- PC 13
        ]
      return {
        seed, family := 5, familyName := "cu_calls_overrun", version := ver, insns,
        initRegs, initCu,
        rodata := ByteArray.empty, stack := stackBytes,
        heap := ByteArray.empty, input := inputBytes, fuel := 250
      }
    else
      -- Nested depth-2 `callReg` -> `callReg` indirect dispatch chain!
      -- Caller: loadU64(2) + callReg(1) + add(1) + xor(1) + exit(1) = 6 slots -> mid at PC 6.
      -- Mid: mov6(1) + mov7(1) + loadU64(2) + callReg(1) + add(1) + exit(1) = 7 slots -> leaf at PC 13.
      let midAddr : UInt64 := 0x100000000 + (6 * 8).toUInt64
      let leafAddr : UInt64 := 0x100000000 + (13 * 8).toUInt64
      let insns : Array Insn :=
        emitLoadU64 ver tReg midAddr ++ #[
          .callReg tReg,              -- PC 2 -> mid (PC 6)
          .alu64Reg .add 0 6,         -- PC 3: caller's r6 (0x6006)
          .alu64Reg .xor 0 7,         -- PC 4: caller's r7 (0x7007)
          .exit,                      -- PC 5
          -- Mid-helper (PC 6..12)
          .alu64Imm .mov 6 0x1111,    -- PC 6
          .alu64Imm .mov 7 0x2222     -- PC 7
        ] ++ emitLoadU64 ver 4 leafAddr ++ #[
          .callReg 4,                 -- PC 10 -> leaf (PC 13)
          .alu64Reg .add 0 6,         -- PC 11: mid's r6 (0x1111)
          .exit,                      -- PC 12
          -- Leaf-helper (PC 13..17)
          .alu64Imm .mov 6 0xAAAA,    -- PC 13
          .ldx .b8 0 1 8,             -- PC 14
          .alu64Imm .add 0 99,        -- PC 15
          .exit                       -- PC 16
        ]
      return {
        seed, family := 5, familyName := "cu_calls_overrun", version := ver, insns,
        initRegs, initCu,
        rodata := ByteArray.empty, stack := stackBytes,
        heap := ByteArray.empty, input := inputBytes, fuel := 250
      }
  | 6 =>
    -- Invalid `callReg` targets -> `.invalidCallTarget` (below base, unaligned, OOB, overflow, LDDW-mid!)
    let (tRegChoice, r3) := r.nextNat 7
    let (badKind, r4) := r3.nextNat 5
    r := r4
    let targetRegs : Array Reg := #[2, 3, 4, 5, 6, 7, 8]
    let tReg := targetRegs[tRegChoice % targetRegs.size]!
    let initRegs : Array UInt64 := #[7, 0x400000000, 0, 0, 0, 0, 1, 2, 3, 4, 0x200000100]
    -- Program layout: emitLoadU64 (2 slots at PC 0..1; LDDW on v0/v1/v3!), callReg (PC 2), add (PC 3), exit (PC 4) -> 5 slots
    let badAddr : UInt64 :=
      match badKind with
      | 0 => 0x00000000FFFFFFFF          -- < 0x100000000
      | 1 => 0x100000000 + 4             -- unaligned (+4)
      | 2 => 0x100000000 + 5 * 8         -- OOB (== numSlots)
      | 3 => 0xFFFFFFFFFFFFFFF8          -- huge 64-bit OOB (tests 64-bit unsigned cmp!)
      | _ => if !ver.disableLddw then 0x100000000 + 1 * 8 -- PC 1 = LDDW slot 2!
             else 0x100000000 + 3        -- unaligned (+3) on v2
    let insns : Array Insn :=
      emitLoadU64 ver tReg badAddr ++ #[
        .callReg tReg,
        .alu64Imm .add 0 1,
        .exit
      ]
    return {
      seed, family := 5, familyName := "cu_calls_overrun", version := ver, insns,
      initRegs, initCu := 100,
      rodata := ByteArray.empty, stack := stackBytes,
      heap := ByteArray.empty, input := ByteArray.empty, fuel := 150
    }
  | _ =>
    -- Recursive `callReg` depth-64 overflow -> `.callDepthExceeded`
    let (tRegChoice, r3) := r.nextNat 4
    r := r3
    let tReg : Reg := (tRegChoice + 2).toUInt8
    let initRegs : Array UInt64 := #[0, 0x400000000, 0, 0, 0, 0, 1, 2, 3, 4, 0x200000100]
    let insns : Array Insn :=
      emitLoadU64 ver tReg 0x100000000 ++ #[
        .alu64Imm .add 0 1,
        .callReg tReg,
        .exit
      ]
    return {
      seed, family := 5, familyName := "cu_calls_overrun", version := ver, insns,
      initRegs, initCu := 500,
      rodata := ByteArray.empty, stack := stackBytes,
      heap := ByteArray.empty, input := ByteArray.empty, fuel := 600
    }

/-- Generate deterministic sBPF `v0..v3` test case `seed`. -/
def generateCase (seed : Nat) : FuzzCase :=
  let r := Rng.ofSeed (0x54524A4954540000 + seed.toUInt64)
  let ver : Version :=
    match seed % 4 with
    | 0 => .v0
    | 1 => .v1
    | 2 => .v2
    | _ => .v3
  let family := (seed / 4) % 6
  match family with
  | 0 => genAluChain seed ver r
  | 1 => genDivEdge seed ver r
  | 2 => genDiamonds seed ver r
  | 3 => genLoops seed ver r
  | 4 => genMemAndFrame seed ver r
  | _ => genCuCallsOverrun seed ver r

/-! ## 7. 3-Way Differential Runner (`Sbpf.runFuel` vs `optimizeSbpf` vs Live Native Silicon) -/

structure FuzzSummary where
  totalPrograms     : Nat
  passedPrograms    : Nat
  elfRoundTrips     : Nat
  nativeSbpfChecks  : Nat
  nativeIrChecks    : Nat
  familyCounts      : Array Nat     -- 6 families
  versionCounts     : Array Nat     -- v0..v3
  exitCodeCounts    : Array Nat     -- ExitCode 0..7
  totalNops         : Nat
  totalFused        : Nat
  totalWindows      : Nat
  totalFastMem      : Nat
  totalFrameBumps   : Nat
  totalFastStack    : Nat
  elapsedMs         : Nat
  deriving Repr

private def checkOutcomeEq (label : String) (codeOrig codeOpt : ExitCode)
    (sOrig sOpt : VmState) : Except String Unit := do
  if codeOrig != codeOpt then
    throw s!"{label}: exitCode mismatch (orig={repr codeOrig}, opt={repr codeOpt})"
  if sOrig.pc != sOpt.pc then
    throw s!"{label}: pc mismatch (orig={sOrig.pc}, opt={sOpt.pc})"
  if sOrig.cu != sOpt.cu then
    throw s!"{label}: cu mismatch (orig={sOrig.cu}, opt={sOpt.cu})"
  if sOrig.frames != sOpt.frames then
    throw s!"{label}: frames mismatch"
  if codeOrig == .ok && sOrig.getReg 0 != sOpt.getReg 0 then
    throw s!"{label}: r0 mismatch (orig={sOrig.getReg 0}, opt={sOpt.getReg 0})"
  if sOrig.mem.stack.data != sOpt.mem.stack.data then
    throw s!"{label}: stack memory mismatch"
  if sOrig.mem.heap.data != sOpt.mem.heap.data then
    throw s!"{label}: heap memory mismatch"
  if sOrig.mem.input.data != sOpt.mem.input.data then
    throw s!"{label}: input memory mismatch"

private def checkNativeEq (label : String) (checkAllRegs : Bool)
    (expectedCode : ExitCode) (expectedVm : VmState) (nat : NativeFullRunResult) :
    Except String Unit := do
  if nat.exitCode != expectedCode.toUInt32 then
    throw s!"{label}: exitCode mismatch (expected={expectedCode.toUInt32} [{repr expectedCode}], native={nat.exitCode})"
  if nat.cuLeft != expectedVm.cu then
    throw s!"{label}: cu mismatch (expected={expectedVm.cu}, native={nat.cuLeft})"
  if nat.haltPc != expectedVm.pc.toUInt64 then
    throw s!"{label}: halt pc mismatch (expected={expectedVm.pc}, native={nat.haltPc})"
  if checkAllRegs then
    for i in [0:11] do
      let exp := expectedVm.getReg i.toUInt8
      let got := nat.regs[i]!
      if exp != got then
        throw s!"{label}: r{i} mismatch (expected=0x{String.ofList (Nat.toDigits 16 exp.toNat)}, native=0x{String.ofList (Nat.toDigits 16 got.toNat)})"
  else
    if expectedCode == .ok then
      let exp := expectedVm.getReg 0
      let got := nat.regs[0]!
      if exp != got then
        throw s!"{label}: r0 mismatch (expected=0x{String.ofList (Nat.toDigits 16 exp.toNat)}, native=0x{String.ofList (Nat.toDigits 16 got.toNat)})"
  if nat.stack != expectedVm.mem.stack.data then
    throw s!"{label}: stack bytes mismatch"
  if nat.heap != expectedVm.mem.heap.data then
    throw s!"{label}: heap bytes mismatch"
  if nat.input != expectedVm.mem.input.data then
    throw s!"{label}: input bytes mismatch"

/-- Verify a single `VerifiedProgram` + initial `VmState` 3-ways:
1. `Sbpf.runFuel` vs `runIrFuel (optimizeSbpf prog)`
2. `Sbpf.runFuel` vs live native `backend.compileSbpf prog` (all 11 regs + CU + exitCode + halt pc + memory)
3. `runIrFuel (optimizeSbpf prog)` vs live native `backend.compileIr (optimizeSbpf prog)` (`r0` + CU + exitCode + halt pc + memory) -/
def verifySingleProgram (label : String) (prog : VerifiedProgram) (initVm : VmState)
    (fuel : Nat) (backend? : Option JitBackend) :
    IO (ExitCode × PipelineStats × Nat × Nat) := do
  let optIr := optimizeSbpf prog
  let stats := collectPipelineStats optIr
  let origOut := Sbpf.runFuel prog defaultSyscallHandler fuel initVm
  let optOut := runIrFuel optIr defaultSyscallHandler fuel initVm
  let (codeOrig, sOrig) ← match origOut with
    | .halt c s => pure (c, s)
    | .cont _   => throw <| IO.userError s!"{label}: reference runFuel did not halt within fuel={fuel}"
  let (codeOpt, sOpt) ← match optOut with
    | .halt c s => pure (c, s)
    | .cont _   => throw <| IO.userError s!"{label}: optimized runIrFuel did not halt within fuel={fuel}"
  match checkOutcomeEq s!"{label} [IR vs Ref]" codeOrig codeOpt sOrig sOpt with
  | .error e => throw <| IO.userError e
  | .ok () => pure ()

  let mut nSbpf := 0
  let mut nIr := 0
  if let some backend := backend? then
    let codeSbpf := backend.compileSbpf prog
    let resSbpf ← execNativeFull codeSbpf 0 initVm.regs initVm.cu
      initVm.mem.rodata.data initVm.mem.stack.data initVm.mem.heap.data initVm.mem.input.data 1
    match checkNativeEq s!"{label} [Native-{backend.name} Sbpf vs Ref]" true codeOrig sOrig resSbpf with
    | .error e => throw <| IO.userError e
    | .ok () => nSbpf := 1

    let codeIr := backend.compileIr optIr
    let resIr ← execNativeFull codeIr 0 initVm.regs initVm.cu
      initVm.mem.rodata.data initVm.mem.stack.data initVm.mem.heap.data initVm.mem.input.data 1
    match checkNativeEq s!"{label} [Native-{backend.name} OptIr vs Ir]" false codeOpt sOpt resIr with
    | .error e => throw <| IO.userError e
    | .ok () => nIr := 1

  return (codeOrig, stats, nSbpf, nIr)

/-- Run the curated Solana real-world workloads (`vaultSolventTransferProg`, `fnv1aLoopProg`,
`ammMulDiv64Prog`) plus `count` (default `2000`) deterministic fuzzer programs across `v0..v3`. -/
def runDiffFuzz (count : Nat := 2000) (backend? : Option JitBackend := none) : IO FuzzSummary := do
  let t0 ← IO.monoMsNow
  let mut passed := 0
  let mut elfRoundTrips := 0
  let mut nativeSbpfChecks := 0
  let mut nativeIrChecks := 0
  let mut familyCounts := Array.replicate 6 0
  let mut versionCounts := Array.replicate 4 0
  let mut exitCodeCounts := Array.replicate 8 0
  let mut totalNops := 0
  let mut totalFused := 0
  let mut totalWindows := 0
  let mut totalFastMem := 0
  let mut totalFrameBumps := 0
  let mut totalFastStack := 0

  -- 1. Curated Solana real-world workload differential checks (happy + abort/overflow paths)
  let curated : List (String × VerifiedProgram × VmState × Nat) := [
    ("vaultSolventTransfer[commit]", vaultSolventTransferProg,
      mkSolanaState (packU64Fields [5000, 1200, 1500, 1000, 0]) 100, 128),
    ("vaultSolventTransfer[overflow_abort]", vaultSolventTransferProg,
      mkSolanaState (packU64Fields [5000, 0xFFFFFFFFFFFFF000, 5000, 0, 99]) 100, 128),
    ("vaultSolventTransfer[insolvent_abort]", vaultSolventTransferProg,
      mkSolanaState (packU64Fields [500, 1200, 1500, 100, 99]) 100, 128),
    ("vaultSolventTransfer[rent_floor_abort]", vaultSolventTransferProg,
      mkSolanaState (packU64Fields [2000, 1200, 1500, 1000, 99]) 100, 128),
    ("fnv1aLoop[SOL!]", fnv1aLoopProg,
      mkSolanaState (ByteArray.mk #[0x53, 0x4F, 0x4C, 0x21]) 100 0 4, 128),
    ("fnv1aLoop[empty]", fnv1aLoopProg,
      mkSolanaState ByteArray.empty 100 0 0, 128),
    ("ammMulDiv64[swap]", ammMulDiv64Prog,
      mkSolanaState (packU64Fields [1000000, 2000000, 250000, 0]) 100, 128),
    ("ammMulDiv64[overflow]", ammMulDiv64Prog,
      mkSolanaState (packU64Fields [0xFFFFFFFFFFFFFFF6, 1000, 20, 0]) 100, 128),
    ("ammMulDiv64[zero_dx]", ammMulDiv64Prog,
      mkSolanaState (packU64Fields [1000000, 2000000, 0, 0]) 100, 128)
  ]
  for (name, prog, initVm, fuel) in curated do
    -- Also test ELF64 round-trip on curated workloads
    let raw ← match assembleVerified prog with
      | .ok b => pure b
      | .error e => throw <| IO.userError s!"{name}: assembleVerified failed: {e}"
    let elfBytes := buildElf64 prog.version raw initVm.mem.rodata.data prog.entryPc
    let loaded ← match parseElf elfBytes with
      | .ok l => pure l
      | .error e => throw <| IO.userError s!"{name}: parseElf round-trip failed: {repr e}"
    let progRt ← match verifyProgram loaded.version loaded.text loaded.entryPc with
      | .ok p => pure p
      | .error e => throw <| IO.userError s!"{name}: verifyProgram round-trip failed: {repr e}"
    elfRoundTrips := elfRoundTrips + 1
    let (ec, stats, ns, ni) ← verifySingleProgram name progRt initVm fuel backend?
    passed := passed + 1
    nativeSbpfChecks := nativeSbpfChecks + ns
    nativeIrChecks := nativeIrChecks + ni
    let ecIdx := ec.toUInt32.toNat
    if ecIdx < 8 then exitCodeCounts := exitCodeCounts.set! ecIdx (exitCodeCounts[ecIdx]! + 1)
    totalNops := totalNops + stats.nopEliminations
    totalFused := totalFused + stats.fusedCmpBranches
    totalWindows := totalWindows + stats.checkedWindows
    totalFastMem := totalFastMem + stats.fastMemOps
    totalFrameBumps := totalFrameBumps + stats.frameBumps
    totalFastStack := totalFastStack + stats.fastStackOps

  -- 2. Randomized deterministic sBPF v0..v3 differential fuzz suite
  for seed in [0:count] do
    let tc := generateCase seed
    let raw ← match assembleInsns tc.version tc.insns with
      | .ok b => pure b
      | .error e => throw <| IO.userError s!"seed={seed} ({tc.familyName}/{repr tc.version}): assemble failed: {e}"
    let prog ←
      if seed % 10 == 0 then
        let elfBytes := buildElf64 tc.version raw tc.rodata 0
        let loaded ← match parseElf elfBytes with
          | .ok l => pure l
          | .error e => throw <| IO.userError s!"seed={seed}: parseElf failed: {repr e}"
        elfRoundTrips := elfRoundTrips + 1
        match verifyProgram loaded.version loaded.text loaded.entryPc with
        | .ok p => pure p
        | .error e => throw <| IO.userError s!"seed={seed}: verifyProgram (ELF) failed: {repr e}"
      else
        match verifyProgram tc.version raw 0 with
        | .ok p => pure p
        | .error e => throw <| IO.userError s!"seed={seed} ({tc.familyName}/{repr tc.version}): verifyProgram failed: {repr e}"
    let initVm := mkVmState tc.version tc.initRegs tc.initCu tc.rodata tc.stack tc.heap tc.input 0
    let label := s!"seed={seed} ({tc.familyName}/{repr tc.version})"
    let (ec, stats, ns, ni) ← verifySingleProgram label prog initVm tc.fuel backend?
    passed := passed + 1
    nativeSbpfChecks := nativeSbpfChecks + ns
    nativeIrChecks := nativeIrChecks + ni
    familyCounts := familyCounts.set! tc.family (familyCounts[tc.family]! + 1)
    let vIdx := (versionToFlags tc.version).toNat
    versionCounts := versionCounts.set! vIdx (versionCounts[vIdx]! + 1)
    let ecIdx := ec.toUInt32.toNat
    if ecIdx < 8 then exitCodeCounts := exitCodeCounts.set! ecIdx (exitCodeCounts[ecIdx]! + 1)
    totalNops := totalNops + stats.nopEliminations
    totalFused := totalFused + stats.fusedCmpBranches
    totalWindows := totalWindows + stats.checkedWindows
    totalFastMem := totalFastMem + stats.fastMemOps
    totalFrameBumps := totalFrameBumps + stats.frameBumps
    totalFastStack := totalFastStack + stats.fastStackOps

  let t1 ← IO.monoMsNow
  return {
    totalPrograms := count + curated.length
    passedPrograms := passed
    elfRoundTrips
    nativeSbpfChecks
    nativeIrChecks
    familyCounts
    versionCounts
    exitCodeCounts
    totalNops
    totalFused
    totalWindows
    totalFastMem
    totalFrameBumps
    totalFastStack
    elapsedMs := t1 - t0
  }

def formatSummary (s : FuzzSummary) (backendName : String) : String :=
  let famNames := #["alu_chain", "div_edge", "diamonds_jcc", "counted_loop", "mem_rce_frame", "cu_calls_overrun"]
  let ecNames := #["ok", "outOfCompute", "divByZeroOrOverflow", "accessViolation",
                   "callDepthExceeded", "invalidCallTarget", "executionOverrun", "syscallAbort"]
  let famLine := String.intercalate ", " <| (List.range 6).map fun i =>
    s!"{famNames[i]!}:{s.familyCounts[i]!}"
  let verLine := s!"v0:{s.versionCounts[0]!}, v1:{s.versionCounts[1]!}, v2:{s.versionCounts[2]!}, v3:{s.versionCounts[3]!}"
  let ecLine := String.intercalate ", " <| ((List.range 8).filter fun i => s.exitCodeCounts[i]! > 0).map fun i =>
    s!"{ecNames[i]!}:{s.exitCodeCounts[i]!}"
  s!"[DiffFuzz PASS] {s.passedPrograms}/{s.totalPrograms} programs 100% bit-exact ({s.elapsedMs} ms)\n" ++
  s!"  Backend          : {backendName} (native Sbpf checks={s.nativeSbpfChecks}, native OptIr checks={s.nativeIrChecks}, ELF64 round-trips={s.elfRoundTrips})\n" ++
  s!"  sBPF versions    : {verLine}\n" ++
  s!"  Fuzz families    : {famLine}\n" ++
  s!"  ExitCodes hit    : {ecLine}\n" ++
  s!"  Optimizer firing : nops={s.totalNops}, fusedBranches={s.totalFused}, checkedWindows={s.totalWindows}, fastMemOps={s.totalFastMem}, frameBumps={s.totalFrameBumps}, fastStackOps={s.totalFastStack}"

end Trjitt.DiffFuzz
