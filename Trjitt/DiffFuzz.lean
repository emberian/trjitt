import Trjitt.ElfReloc
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.SvmSyscalls
import Trjitt.DiscreteExtRegions
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedSem
import Trjitt.Ir.PackedStats
import Trjitt.Ir.CfgSummary
import Trjitt.Backend.MachPlan
import Trjitt.NativeExec
import Trjitt.Examples.SolanaVault

/-!
# Differential Fuzzer, `.rel.dyn` Relocation Suite & sBPF Assembler (`Trjitt.DiffFuzz`)

Deterministic SplitMix64 / xorshift64* sBPF `v0..v3` program generator and 3-way differential
conformance harness verifying 100% bit-for-bit agreement across:
1. Reference operational semantics (`Trjitt.Sbpf.runFuel`)
2. Universally verified `PackedIr` optimizing pipeline (`packedSemantics.runFuel`)
3. Live in-process native hardware execution (`Trjitt.NativeExec.execNativeSvmFull`), verifying
   `exitCode`, exact Solana consensus `cuLeft`, `haltPc`, registers (`r0..r10` for unoptimized JIT,
   `r0` on `.ok` for dead-temp-eliminating optimized IR), and all writable guest memory buffers
   (`stack`, `heap`, `input`).

Program families generated across sBPF `v0`, `v1`, `v2`, and `v3`:
- Family 0 (`alu_chain`): 64/32 ALU chains, `LDDW`/`hor64`, `uhmul`/`shmul`, `endian`, identities
- Family 1 (`div_edge`): `div`/`mod`/`sdiv`/`smod` edge cases (`0`, `1`, `-1`, `INT_MIN / -1`,
  high-bits-set 32-bit zero divisors) & mid-block trap CU restoration
- Family 2 (`diamonds_jcc`): all 11 `JmpCond` predicates (64-bit & v3 32-bit) + dead-temp fusion
- Family 3 (`counted_loop`): backward counted loops, `LDDW`/`hor64`, streaming `input`/`rodata`
- Family 4 (`mem_rce_frame`): multi-field `r1`/`r3`/`r4`/`r10` memory, `v1`/`v2` dynamic frames,
  windowed RCE, and deliberate OOB / RO-write traps
- Family 5 (`cu_calls_overrun`): CU exhaustion boundaries, nested `callImm`, depth-64 overflow,
  execution overrun, valid & invalid `callReg` (`callx` leader, mid-block interior, nested)
- Family 6 (`macro_19_idioms`): all 19 `MacroKind` hardware idioms across `v0..v3` (both normal
  execution AND mid-macro CU exhaustion)
- Family 7 (`syscalls_builtin`): live Solana builtin syscalls (`sol_log_64_`, `sol_memcpy_`,
  `sol_memmove_`, `sol_memset_`, `sol_memcmp_`, clock/rent sysvars, overlapping/RO aborts)
- Family 8 (`textvaddr_gaps_faults`): non-default `textVaddr` `callReg` (leader & mid-block),
  `v0` 4 KiB stack guard gaps (`FAULT_STACK_GAP_AV`), `DivideByZero` vs `DivideOverflow`, RO fault
- Family 9 (`ext_regions_direct_mapping`): non-contiguous multi-region `GuestMem.extRegions`
  (`direct_mapping` writable & RO account subregions, gap faults, dual-window RCE, cross-region syscalls)
- Plus `.rel.dyn` 5-path relocation fixtures (`R_BPF_64_64`, `R_BPF_64_RELATIVE` in `.text` and
  `.data.rel.ro`, `R_BPF_64_32` internal call & external syscall) with `shAddr != shOffset`.
-/

namespace Trjitt.DiffFuzz

open Trjitt.Sbpf
open Trjitt.SvmSyscalls
open Trjitt.Ir
open Trjitt.Backend
open Trjitt.NativeExec
open Trjitt.Examples.SolanaVault

/-! ## 1. Native JIT Backend Abstraction (`PackedIrProg` + `MachPlan` → `ByteArray`) -/

/-- Pluggable native JIT compiler pair operating on `PackedIrProg` + `MachPlan`. -/
structure JitBackend where
  name       : String
  compileRaw : PackedIrProg → MachPlan → ByteArray
  compileOpt : PackedIrProg → MachPlan → ByteArray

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

/-! ## 3. Raw sBPF `v0..v3` Bytecode Assembler & ELF64 / `.rel.dyn` Builders -/

private def pushU16LE (b : ByteArray) (v : UInt16) : ByteArray :=
  b |>.push (v &&& 0xFF).toUInt8
    |>.push ((v >>> 8) &&& 0xFF).toUInt8

private def pushU32LE (b : ByteArray) (v : UInt32) : ByteArray :=
  b |>.push (v &&& 0xFF).toUInt8
    |>.push ((v >>> 8) &&& 0xFF).toUInt8
    |>.push ((v >>> 16) &&& 0xFF).toUInt8
    |>.push ((v >>> 24) &&& 0xFF).toUInt8

private def pushU64LE (b : ByteArray) (v : UInt64) : ByteArray :=
  pushU32LE (pushU32LE b v.toUInt32) (v >>> 32).toUInt32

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
  | .ja off => return pushRawWord b 0x05 0 0 off 0
  | .jcc64Imm cond dst off imm => return pushRawWord b (jcc64ImmOpc cond) dst 0 off imm.toUInt32
  | .jcc64Reg cond dst src off => return pushRawWord b (jcc64RegOpc cond) dst src off 0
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
    return pushRawWord b (if ver.staticSyscalls then 0x9d else 0x95) 0 0 0 0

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
  out := out.push 0x7f |>.push 0x45 |>.push 0x4c |>.push 0x46
  out := out.push 2 |>.push 1 |>.push 1
  for _ in [0:9] do out := out.push 0
  out := pushU16LE out 3
  out := pushU16LE out eMachine
  out := pushU32LE out 1
  out := pushU64LE out eEntry
  out := pushU64LE out 64
  out := pushU64LE out 0
  out := pushU32LE out (versionToFlags ver)
  out := pushU16LE out 64
  out := pushU16LE out 56
  out := pushU16LE out phnum
  out := pushU16LE out 0
  out := pushU16LE out 0
  out := pushU16LE out 0
  -- PHDR 0: PT_LOAD executable .text (PF_R | PF_X = 5)
  out := pushU32LE out 1
  out := pushU32LE out 5
  out := pushU64LE out textFileOff
  out := pushU64LE out textVaddr
  out := pushU64LE out textVaddr
  out := pushU64LE out text.size.toUInt64
  out := pushU64LE out text.size.toUInt64
  out := pushU64LE out 8
  -- PHDR 1: PT_LOAD read-only .rodata (PF_R = 4)
  if hasRodata then
    let roFileOff : UInt64 := textFileOff + text.size.toUInt64
    let roVaddr : UInt64 := if ver.lowerRodataVaddr then 0 else 0x100000000
    out := pushU32LE out 1
    out := pushU32LE out 4
    out := pushU64LE out roFileOff
    out := pushU64LE out roVaddr
    out := pushU64LE out roVaddr
    out := pushU64LE out rodata.size.toUInt64
    out := pushU64LE out rodata.size.toUInt64
    out := pushU64LE out 8
  out := out ++ text
  if hasRodata then out := out ++ rodata
  return out

/-- Build a section-based sBPF `v0`/`v1` ELF64 `.so` with `shAddr != shOffset` exercising ALL 5
    `.rel.dyn` relocation paths: `R_BPF_64_64`, `R_BPF_64_RELATIVE` (`.text`), `R_BPF_64_RELATIVE`
    (`.data.rel.ro` 64-bit data pointer), `R_BPF_64_32` (internal call), and `R_BPF_64_32`
    (external syscall `sol_log_64_`). Returns `roWord0 ^^^ roWord1` in `r0`. -/
def buildRelocFixtureElf (ver : Version := .v0)
    (roWord0 roWord1 : UInt64 := 0x1122334455667788) : ByteArray := Id.run do
  let textShAddr : UInt64 := 0x1000
  let textFileOff : Nat := 0x100
  let textSize : Nat := 14 * 8
  let roShAddr : UInt64 := textShAddr + textSize.toUInt64 + 16
  let dataRelRoAddr : UInt64 := roShAddr + 16

  let mut text := ByteArray.emptyWithCapacity textSize
  text := pushRawWord text 0x18 2 0 0 0                    -- PC 0..1: lddw r2, 0 (R_BPF_64_64 -> ro_const)
  text := pushRawWord text 0x00 0 0 0 0
  text := pushRawWord text 0x18 3 0 0 dataRelRoAddr.toUInt32 -- PC 2..3: lddw r3, dataRelRoAddr (R_BPF_64_RELATIVE .text)
  text := pushRawWord text 0x00 0 0 0 0
  text := pushRawWord text 0x79 4 2 0 0                    -- PC 4: ldx .b8 r4, [r2+0] (roWord0)
  text := pushRawWord text 0x79 5 3 0 0                    -- PC 5: ldx .b8 r5, [r3+0] (relocated ptr in .data.rel.ro)
  text := pushRawWord text 0x79 6 5 8 0                    -- PC 6: ldx .b8 r6, [r5+8] (roWord1)
  text := pushRawWord text 0x85 0 0 0 0xFFFFFFFF           -- PC 7: call sol_log_64_ (R_BPF_64_32 syscall)
  text := pushRawWord text 0xbf 1 4 0 0                    -- PC 8: mov64 r1, r4
  text := pushRawWord text 0x85 0 0 0 0xFFFFFFFF           -- PC 9: call helper_fn (R_BPF_64_32 internal -> PC 12)
  text := pushRawWord text 0xaf 0 6 0 0                    -- PC 10: xor64 r0, r6
  text := pushRawWord text 0x95 0 0 0 0                    -- PC 11: exit
  text := pushRawWord text 0x0f 0 1 0 0                    -- PC 12: add64 r0, r1
  text := pushRawWord text 0x95 0 0 0 0                    -- PC 13: exit

  let rodata := pushU64LE (pushU64LE ByteArray.empty roWord0) roWord1
  let dataRelRo := pushU64LE ByteArray.empty roShAddr
  let dynstr : ByteArray :=
    ByteArray.mk #[0] ++ "ro_const".toUTF8 ++ ByteArray.mk #[0] ++
    "helper_fn".toUTF8 ++ ByteArray.mk #[0] ++ "sol_log_64_".toUTF8 ++ ByteArray.mk #[0]
  let pushSym (b : ByteArray) (stName : UInt32) (stInfo stOther : UInt8) (stShndx : UInt16)
      (stValue stSize : UInt64) : ByteArray :=
    pushU64LE (pushU64LE (pushU16LE ((pushU32LE b stName).push stInfo |>.push stOther) stShndx) stValue) stSize
  let mut dynsym := ByteArray.empty
  dynsym := pushSym dynsym 0  0    0 0 0                        0
  dynsym := pushSym dynsym 1  0x11 0 2 roShAddr                 16
  dynsym := pushSym dynsym 10 0x12 0 1 (textShAddr + 12 * 8)    16
  dynsym := pushSym dynsym 20 0x10 0 0 0                        0

  let shstrtab : ByteArray :=
    ByteArray.mk #[0] ++
    ".text".toUTF8 ++ ByteArray.mk #[0] ++
    ".rodata".toUTF8 ++ ByteArray.mk #[0] ++
    ".data.rel.ro".toUTF8 ++ ByteArray.mk #[0] ++
    ".dynsym".toUTF8 ++ ByteArray.mk #[0] ++
    ".dynstr".toUTF8 ++ ByteArray.mk #[0] ++
    ".rel.dyn".toUTF8 ++ ByteArray.mk #[0] ++
    ".shstrtab".toUTF8 ++ ByteArray.mk #[0]

  let roFileOff := textFileOff + text.size
  let dataRelRoFileOff := roFileOff + rodata.size
  let dynsymFileOff := ((dataRelRoFileOff + dataRelRo.size + 7) / 8) * 8
  let dynstrFileOff := dynsymFileOff + dynsym.size
  let reldynFileOff := ((dynstrFileOff + dynstr.size + 7) / 8) * 8

  let pushRel (b : ByteArray) (rOff rInfo : UInt64) : ByteArray :=
    pushU64LE (pushU64LE b rOff) rInfo
  let mut reldyn := ByteArray.empty
  reldyn := pushRel reldyn (textShAddr + 0 * 8) (((1 : UInt64) <<< 32) ||| 1)
  reldyn := pushRel reldyn (textShAddr + 2 * 8) 8
  reldyn := pushRel reldyn dataRelRoAddr        8
  reldyn := pushRel reldyn (textShAddr + 7 * 8) (((3 : UInt64) <<< 32) ||| 10)
  reldyn := pushRel reldyn (textShAddr + 9 * 8) (((2 : UInt64) <<< 32) ||| 10)

  let shstrFileOff := reldynFileOff + reldyn.size
  let shoff := ((shstrFileOff + shstrtab.size + 7) / 8) * 8
  let eMachine : UInt16 := match ver with | .v0 => 247 | _ => 263

  let mut out := ByteArray.empty
  out := out.push 0x7f |>.push 0x45 |>.push 0x4c |>.push 0x46 |>.push 2 |>.push 1 |>.push 1
  out := out ++ Trjitt.Sbpf.zeroByteArray 9
  out := pushU16LE out 3
  out := pushU16LE out eMachine
  out := pushU32LE out 1
  out := pushU64LE out (0x100000000 + textShAddr)
  out := pushU64LE out 0
  out := pushU64LE out shoff.toUInt64
  out := pushU32LE out (versionToFlags ver)
  out := pushU16LE out 64
  out := pushU16LE out 56
  out := pushU16LE out 0
  out := pushU16LE out 64
  out := pushU16LE out 8
  out := pushU16LE out 7

  out := out ++ Trjitt.Sbpf.zeroByteArray (textFileOff - out.size)
  out := out ++ text
  out := out ++ rodata
  out := out ++ dataRelRo
  out := out ++ Trjitt.Sbpf.zeroByteArray (dynsymFileOff - out.size)
  out := out ++ dynsym
  out := out ++ dynstr
  out := out ++ Trjitt.Sbpf.zeroByteArray (reldynFileOff - out.size)
  out := out ++ reldyn
  out := out ++ shstrtab
  out := out ++ Trjitt.Sbpf.zeroByteArray (shoff - out.size)

  let pushShdr (b : ByteArray) (name type : UInt32) (flags addr : UInt64) (off size : Nat)
      (link info : UInt32) (align entsize : UInt64) : ByteArray :=
    b |> (fun x => pushU32LE x name)
      |> (fun x => pushU32LE x type)
      |> (fun x => pushU64LE x flags)
      |> (fun x => pushU64LE x addr)
      |> (fun x => pushU64LE x off.toUInt64)
      |> (fun x => pushU64LE x size.toUInt64)
      |> (fun x => pushU32LE x link)
      |> (fun x => pushU32LE x info)
      |> (fun x => pushU64LE x align)
      |> (fun x => pushU64LE x entsize)

  out := pushShdr out 0  0  0 0             0                0              0 0 0 0
  out := pushShdr out 1  1  6 textShAddr    textFileOff      text.size      0 0 8 0
  out := pushShdr out 7  1  2 roShAddr      roFileOff        rodata.size    0 0 8 0
  out := pushShdr out 15 1  2 dataRelRoAddr dataRelRoFileOff dataRelRo.size 0 0 8 0
  out := pushShdr out 28 11 2 0             dynsymFileOff    dynsym.size    5 1 8 24
  out := pushShdr out 36 3  2 0             dynstrFileOff    dynstr.size    0 0 1 0
  out := pushShdr out 44 9  2 0             reldynFileOff    reldyn.size    4 0 8 16
  out := pushShdr out 53 3  0 0             shstrFileOff     shstrtab.size  0 0 1 0
  return out

/-! ## 4. Structured Program Builder & Edge-Value Pools -/

private def emitLoadU64 (ver : Version) (dst : Reg) (val : UInt64) : Array Insn :=
  if !ver.disableLddw then
    #[.lddw dst val]
  else
    let lo : Int32 := Int32.ofUInt32 (val &&& 0xFFFFFFFF).toUInt32
    let hi : Int32 := Int32.ofUInt32 ((val >>> 32) &&& 0xFFFFFFFF).toUInt32
    if hi == 0 then #[.alu32Imm .mov dst lo]
    else #[.alu32Imm .mov dst lo, .alu64Imm .hor64 dst hi]

private def countSlots (insns : Array Insn) : Nat :=
  insns.foldl (fun acc insn => acc + insn.slots) 0

private def relOff (fromPc targetPc : Nat) : Int16 :=
  Int16.ofInt ((targetPc : Int) - ((fromPc : Int) + 1))

structure FuzzCase where
  seed           : Nat
  family         : Nat
  familyName     : String
  version        : Version
  cfg            : AgaveConfig
  insns          : Array Insn
  initRegs       : Array UInt64
  initCu         : Int64
  rodata         : ByteArray
  stack          : ByteArray
  heap           : ByteArray
  input          : ByteArray
  extRegions     : Array MemRegion := #[]
  fuel           : Nat
  enableSyscalls : Bool := false
  skipNative     : Bool := false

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
    (rodata stack heap input : ByteArray) (extRegions : Array MemRegion := #[])
    (entryPc : Nat := 0) : VmState where
  regs   := regs
  pc     := entryPc
  cu     := cu
  frames := #[]
  mem    := {
    rodata     := { vaddr := if ver.lowerRodataVaddr then 0x0 else 0x100000000, data := rodata, writable := false }
    stack      := { vaddr := 0x200000000, data := stack, writable := true }
    heap       := { vaddr := 0x300000000, data := heap, writable := true }
    input      := { vaddr := 0x400000000, data := input, writable := true }
    extRegions := extRegions
  }

/-! ## 5. Ten Diverse sBPF `v0..v3` Fuzz Generators -/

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
    let (srcN, r3) := r2.nextNat 10
    r := r3
    let dst := dstN.toUInt8
    let src := srcN.toUInt8
    match kind with
    | 0 | 1 =>
      let (op, r4) := r.pick nonDivOps
      r := r4
      insns := insns.push (.alu64Reg op dst src)
    | 2 | 3 =>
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
      let (op, r4) := r.pick nonDivOps
      r := r4
      insns := insns.push (.alu32Reg op dst src)
    | 5 =>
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
      let (ek, r4) := r.pick endians
      r := r4
      insns := insns.push (.endian ek dst)
    | 7 =>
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
      insns := insns.push (.alu64Reg .xor 0 dst)

  for reg in [1:10] do
    insns := insns.push (.alu64Reg .add 0 reg.toUInt8)
    insns := insns.push (.alu64Reg .xor 0 reg.toUInt8)
  insns := insns.push .exit
  return {
    seed, family := 0, familyName := "alu_chain", version := ver,
    cfg := AgaveConfig.forVersion ver, insns,
    initRegs, initCu := 500,
    rodata := ByteArray.empty, stack := ByteArray.empty,
    heap := ByteArray.empty, input := ByteArray.empty, fuel := 600
  }

/-- Family 1: Division & signed-division edge cases (`div`/`mod`/`sdiv`/`smod` 64 & 32, reg & imm). -/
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

  insns := insns.push (.alu64Imm .add 0 123)
  insns := insns.push (.alu64Reg .add 0 5)
  insns := insns.push .exit
  return {
    seed, family := 1, familyName := "div_edge", version := ver,
    cfg := AgaveConfig.forVersion ver, insns,
    initRegs, initCu := 200,
    rodata := ByteArray.empty, stack := ByteArray.empty,
    heap := ByteArray.empty, input := ByteArray.empty, fuel := 250
  }

/-- Family 2: Multi-block forward diamonds covering all 11 `JmpCond` predicates (64-bit & v3 32-bit)
    plus dead-temp `mov`/`alu` + branch fusion patterns. -/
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
    let tmp : Reg := 8

    let mut cmpReg : Reg := lhs
    if useFused == 0 then
      insns := insns.push (.alu64Reg .mov tmp lhs)
      cmpReg := tmp
    else if useFused == 1 && !use32 then
      insns := insns.push (.alu64Reg .mov tmp lhs)
      insns := insns.push (.alu64Imm .add tmp 7)
      cmpReg := tmp

    let brOff : Int16 := 3
    let brInsn : Insn :=
      match use32, useImm with
      | false, true  => .jcc64Imm cond cmpReg brOff imm
      | false, false => .jcc64Reg cond cmpReg rhs brOff
      | true,  true  => .jcc32Imm cond cmpReg brOff imm
      | true,  false => .jcc32Reg cond cmpReg rhs brOff
    insns := insns.push brInsn
    insns := insns.push (.alu64Imm .mov tmp 0)
    insns := insns.push (.alu64Imm .add 0 (Int32.ofInt (11 + stg * 7)))
    insns := insns.push (.ja 2)
    insns := insns.push (.alu64Imm .mov tmp 1)
    insns := insns.push (.alu64Imm .xor 0 (Int32.ofInt (37 + stg * 13)))
    insns := insns.push (.alu64Reg .add 0 tmp)
    insns := insns.push (.alu64Imm .add 1 3)

  insns := insns.push .exit
  return {
    seed, family := 2, familyName := "diamonds_jcc", version := ver,
    cfg := AgaveConfig.forVersion ver, insns,
    initRegs, initCu := 500,
    rodata := ByteArray.empty, stack := ByteArray.empty,
    heap := ByteArray.empty, input := ByteArray.empty, fuel := 600
  }

/-- Family 3: Backward counted loops with `LDDW`/`hor64`, streaming `input`/`rodata` loads,
    conditional inner branches, and exact loop CU metering. -/
private def genLoops (seed : Nat) (ver : Version) (r0 : Rng) : FuzzCase := Id.run do
  let mut r := r0
  let (nIters0, r1) := r.nextNat 20
  let nIters := 1 + nIters0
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
  let guardIdx := insns.size
  insns := insns.push (.jcc64Imm .eq 2 0 0)
  let loopStartPc := countSlots insns

  insns := insns.push (.ldx w 4 1 0)
  insns := insns.push (.alu64Reg .xor 0 4)
  insns := insns.push (.alu64Reg .mul 0 3)
  insns := insns.push (.jcc64Imm .set 4 1 1)
  insns := insns.push (.alu64Imm .add 0 19)
  insns := insns.push (.alu64Imm .add 1 stride)
  insns := insns.push (.alu64Imm .add 2 (-1))
  let backBrPc := countSlots insns
  let backOff := relOff backBrPc loopStartPc
  insns := insns.push (.jcc64Imm .ne 2 backOff 0)
  let exitPc := countSlots insns
  insns := insns.push .exit

  let guardPc := countSlots (insns.extract 0 guardIdx)
  insns := insns.set! guardIdx (.jcc64Imm .eq 2 (relOff guardPc exitPc) 0)

  return {
    seed, family := 3, familyName := "counted_loop", version := ver,
    cfg := AgaveConfig.forVersion ver, insns,
    initRegs, initCu := 500,
    rodata := roBytes, stack := ByteArray.empty,
    heap := ByteArray.empty, input := inputBytes, fuel := 600
  }

/-- Family 4: Multi-field windowed memory loads & stores (`b1`/`b2`/`b4`/`b8`),
    sBPF `v1`/`v2` dynamic `r10` stack adjustments, and deliberate OOB / RO-write traps. -/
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
    insns := insns.push (.stx .b8 10 2 (-8))
    insns := insns.push (.stx .b4 10 5 (-16))
    insns := insns.push (.stImm .b8 10 (-24) (-42))
    insns := insns.push (.ldx .b8 6 10 (-8))
    insns := insns.push (.ldx .b4 7 10 (-16))
    insns := insns.push (.ldx .b8 8 10 (-24))
    insns := insns.push (.alu64Reg .xor 0 6)
    insns := insns.push (.alu64Reg .add 0 7)
    insns := insns.push (.alu64Reg .xor 0 8)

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

  let (faultMode, r9) := r.nextNat 15
  r := r9
  if faultMode == 0 then
    insns := insns.push (.stx .b8 4 0 0)
  else if faultMode == 1 then
    insns := insns.push (.ldx .b8 2 1 124)
  else if faultMode == 2 then
    insns := insns.push (.stImm .b4 3 126 1)

  insns := insns.push (.alu64Imm .add 0 1)
  insns := insns.push .exit
  return {
    seed, family := 4, familyName := "mem_rce_frame", version := ver,
    cfg := AgaveConfig.forVersion ver, insns,
    initRegs, initCu := 500,
    rodata := roBytes, stack := stackBytes,
    heap := heapBytes, input := inputBytes, fuel := 600
  }

/-- Family 5: CU exhaustion boundaries, nested `callImm`, depth-64 overflow, execution overrun,
    and valid/invalid `callReg` (`callx` leader, mid-block interior, nested, and bad targets). -/
private def genCuCallsOverrun (seed : Nat) (ver : Version) (r0 : Rng) : FuzzCase := Id.run do
  let mut r := r0
  let (mode, r1) := r.nextNat 8
  r := r1
  let (inputBytes, r2) := randBytes r 64
  let stackBytes := Trjitt.Sbpf.zeroByteArray 256
  r := r2
  let baseCfg := AgaveConfig.forVersion ver
  let textBase := baseCfg.textVaddr

  match mode with
  | 0 | 1 =>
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
      .jcc64Imm .eq 2 6 0,
      .ldx .b8 4 1 0,
      .alu64Reg .xor 0 4,
      .alu64Imm .add 0 7,
      .alu64Imm .add 1 8,
      .alu64Imm .add 2 (-1),
      .jcc64Imm .ne 2 (-6) 0,
      .exit
    ]
    let budgets : Array Int64 := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 25, 41, 42, 43, 100]
    let budget := budgets[cuChoice % budgets.size]!
    return {
      seed, family := 5, familyName := "cu_calls_overrun", version := ver, cfg := baseCfg, insns,
      initRegs, initCu := budget,
      rodata := ByteArray.empty, stack := stackBytes,
      heap := ByteArray.empty, input := inputBytes, fuel := 200
    }
  | 2 =>
    let (k1, r3) := randVal64 r
    let (k2, r4) := randVal64 r3
    r := r4
    let initRegs : Array UInt64 := #[0, 0x400000000, k1, k2, 0, 0, 0x6666, 0x7777, 0x8888, 0x9999, 0x200000100]
    let insns : Array Insn := #[
      .alu64Imm .mov 2 10,
      .callImm 7,
      .alu64Reg .add 2 0,
      .callImm 7,
      .alu64Reg .add 0 6,
      .alu64Reg .xor 0 7,
      .exit,
      .alu64Imm .mov 6 0x1111,
      .alu64Imm .mov 7 0x2222,
      .alu64Imm .mov 8 0x3333,
      .alu64Imm .mov 9 0x4444,
      .callImm 15,
      .alu64Reg .add 0 6,
      .alu64Reg .add 0 2,
      .exit,
      .alu64Imm .mov 6 0xAAAA,
      .alu64Imm .mov 7 0xBBBB,
      .ldx .b8 0 1 0,
      .alu64Imm .add 0 77,
      .exit
    ]
    return {
      seed, family := 5, familyName := "cu_calls_overrun", version := ver, cfg := baseCfg, insns,
      initRegs, initCu := 200,
      rodata := ByteArray.empty, stack := stackBytes,
      heap := ByteArray.empty, input := inputBytes, fuel := 250
    }
  | 3 =>
    let initRegs : Array UInt64 := #[0, 0x400000000, 0, 0, 0, 0, 1, 2, 3, 4, 0x200000100]
    let insns : Array Insn := #[.alu64Imm .add 0 1, .callImm 0, .exit]
    return {
      seed, family := 5, familyName := "cu_calls_overrun", version := ver, cfg := baseCfg, insns,
      initRegs, initCu := 500,
      rodata := ByteArray.empty, stack := stackBytes,
      heap := ByteArray.empty, input := ByteArray.empty, fuel := 600
    }
  | 4 =>
    let (v, r3) := randVal64 r
    r := r3
    let initRegs : Array UInt64 := #[v, 0x400000000, 3, 0, 0, 0, 0, 0, 0, 0, 0x200000100]
    let insns : Array Insn := #[.alu64Imm .add 0 11, .alu64Imm .xor 0 29, .alu64Reg .add 0 2]
    return {
      seed, family := 5, familyName := "cu_calls_overrun", version := ver, cfg := baseCfg, insns,
      initRegs, initCu := 100,
      rodata := ByteArray.empty, stack := ByteArray.empty,
      heap := ByteArray.empty, input := ByteArray.empty, fuel := 150
    }
  | 5 =>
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
      let ldr := emitLoadU64 ver tReg (textBase + 8)
      let helperPc : Nat := countSlots ldr + 6
      let helperAddr : UInt64 := textBase + (helperPc * 8).toUInt64
      let insns : Array Insn :=
        emitLoadU64 ver tReg helperAddr ++ #[
          .callReg tReg,
          .alu64Reg .add 0 6,
          .alu64Reg .xor 0 7,
          .alu64Reg .add 0 8,
          .alu64Reg .xor 0 9,
          .exit,
          .alu64Imm .mov 6 0x1234,
          .alu64Imm .mov 7 0x2345,
          .alu64Imm .mov 8 0x3456,
          .alu64Imm .mov 9 0x4567,
          .ldx .b8 0 1 0,
          .alu64Imm .add 0 55,
          .exit
        ]
      return {
        seed, family := 5, familyName := "cu_calls_overrun", version := ver, cfg := baseCfg, insns,
        initRegs, initCu,
        rodata := ByteArray.empty, stack := stackBytes,
        heap := ByteArray.empty, input := inputBytes, fuel := 250
      }
    else if subMode == 1 then
      let ldr := emitLoadU64 ver tReg (textBase + 8)
      let interiorPc : Nat := 2 + countSlots ldr + 4 + 2
      let interiorAddr : UInt64 := textBase + (interiorPc * 8).toUInt64
      let insns : Array Insn :=
        #[.ldx .b8 5 1 0, .ldx .b8 9 1 8] ++
        emitLoadU64 ver tReg interiorAddr ++ #[
          .callReg tReg,
          .alu64Reg .add 0 5,
          .alu64Reg .xor 0 9,
          .exit,
          .alu64Imm .mov 0 0x7FFF,
          .alu64Imm .mov 6 0x1111,
          .ldx .b8 0 1 16,
          .ldx .b8 6 1 24,
          .alu64Reg .add 0 6,
          .exit
        ]
      return {
        seed, family := 5, familyName := "cu_calls_overrun", version := ver, cfg := baseCfg, insns,
        initRegs, initCu,
        rodata := ByteArray.empty, stack := stackBytes,
        heap := ByteArray.empty, input := inputBytes, fuel := 250
      }
    else
      let ldr1 := emitLoadU64 ver tReg (textBase + 8)
      let midPc : Nat := countSlots ldr1 + 4
      let ldr2 := emitLoadU64 ver 4 (textBase + 8)
      let leafPc : Nat := midPc + 2 + countSlots ldr2 + 3
      let midAddr : UInt64 := textBase + (midPc * 8).toUInt64
      let leafAddr : UInt64 := textBase + (leafPc * 8).toUInt64
      let insns : Array Insn :=
        emitLoadU64 ver tReg midAddr ++ #[
          .callReg tReg,
          .alu64Reg .add 0 6,
          .alu64Reg .xor 0 7,
          .exit,
          .alu64Imm .mov 6 0x1111,
          .alu64Imm .mov 7 0x2222
        ] ++ emitLoadU64 ver 4 leafAddr ++ #[
          .callReg 4,
          .alu64Reg .add 0 6,
          .exit,
          .alu64Imm .mov 6 0xAAAA,
          .ldx .b8 0 1 8,
          .alu64Imm .add 0 99,
          .exit
        ]
      return {
        seed, family := 5, familyName := "cu_calls_overrun", version := ver, cfg := baseCfg, insns,
        initRegs, initCu,
        rodata := ByteArray.empty, stack := stackBytes,
        heap := ByteArray.empty, input := inputBytes, fuel := 250
      }
  | 6 =>
    let (tRegChoice, r3) := r.nextNat 7
    let (badKind, r4) := r3.nextNat 5
    r := r4
    let targetRegs : Array Reg := #[2, 3, 4, 5, 6, 7, 8]
    let tReg := targetRegs[tRegChoice % targetRegs.size]!
    let initRegs : Array UInt64 := #[7, 0x400000000, 0, 0, 0, 0, 1, 2, 3, 4, 0x200000100]
    let badAddr : UInt64 :=
      match badKind with
      | 0 => if textBase > 0 then textBase - 1 else 0xFFFFFFFFFFFFFFF8
      | 1 => textBase + 4
      | 2 => textBase + 10 * 8
      | 3 => 0xFFFFFFFFFFFFFFF8
      | _ => if !ver.disableLddw then textBase + 1 * 8
             else textBase + 3
    let insns : Array Insn :=
      emitLoadU64 ver tReg badAddr ++ #[
        .callReg tReg,
        .alu64Imm .add 0 1,
        .exit
      ]
    return {
      seed, family := 5, familyName := "cu_calls_overrun", version := ver, cfg := baseCfg, insns,
      initRegs, initCu := 100,
      rodata := ByteArray.empty, stack := stackBytes,
      heap := ByteArray.empty, input := ByteArray.empty, fuel := 150
    }
  | _ =>
    let (tRegChoice, r3) := r.nextNat 4
    r := r3
    let tReg : Reg := (tRegChoice + 2).toUInt8
    let initRegs : Array UInt64 := #[0, 0x400000000, 0, 0, 0, 0, 1, 2, 3, 4, 0x200000100]
    let insns : Array Insn :=
      emitLoadU64 ver tReg textBase ++ #[
        .alu64Imm .add 0 1,
        .callReg tReg,
        .exit
      ]
    return {
      seed, family := 5, familyName := "cu_calls_overrun", version := ver, cfg := baseCfg, insns,
      initRegs, initCu := 500,
      rodata := ByteArray.empty, stack := stackBytes,
      heap := ByteArray.empty, input := ByteArray.empty, fuel := 600
    }

/-- Family 6: All 19 `MacroKind` hardware idioms across `v0..v3` (both normal execution AND
    mid-macro CU exhaustion boundaries). -/
def genMacro19Idiom (seed : Nat) (ver : Version) (r0 : Rng) : FuzzCase := Id.run do
  let macroIdx := (seed / 4) % 19
  let (a, r1) := r0.nextU64
  let (b, r2) := r1.nextU64
  let (c, r3) := r2.nextU64
  let (d, r4) := r3.nextU64
  let (cuMode, r5) := r4.nextNat 5
  let (inpBytes0, _) := randBytes r5 128
  let inpBytes :=
    if macroIdx == 16 && (seed % 2 == 0) then
      let pk := inpBytes0.extract 0 32
      pk ++ pk ++ inpBytes0.extract 64 128
    else inpBytes0
  let condVal : UInt64 := if seed % 2 == 0 then 0x1234 else 0x5678
  let initRegs : Array UInt64 := #[a, 0x400000000, b, c, d, 0x400000020, condVal, 0x5678, 0, 0, 0x200000100]
  let initCu : Int64 :=
    match cuMode with
    | 0 => 2
    | 1 => 4
    | 2 => 7
    | _ => 200
  let insns : Array Insn :=
    match macroIdx with
    | 0 => -- rot64Imm
      #[.alu64Reg .mov 8 2, .alu64Imm .lsh 8 13, .alu64Imm .rsh 2 51, .alu64Reg .or 2 8,
        .alu64Reg .mov 0 2, .exit]
    | 1 => -- rot32Imm
      #[.alu32Reg .mov 8 2, .alu32Imm .lsh 8 7, .alu32Imm .rsh 2 25, .alu32Reg .or 2 8,
        .alu64Reg .mov 0 2, .exit]
    | 2 => -- csel64 (distinct condition regs r6 == r7)
      #[.alu64Reg .mov 0 2, .jcc64Reg .eq 6 7 1, .alu64Reg .mov 0 3, .exit]
    | 3 => -- boolCset64
      #[.alu64Imm .mov 0 1, .jcc64Reg .ge 2 3 1, .alu64Imm .mov 0 0, .exit]
    | 4 => -- satSub64
      #[.alu64Reg .mov 0 2, .alu64Reg .sub 0 3, .jcc64Reg .ge 2 3 1, .alu64Imm .mov 0 0, .exit]
    | 5 => -- uMin64
      #[.alu64Reg .mov 0 2, .jcc64Reg .lt 2 3 1, .alu64Reg .mov 0 3, .exit]
    | 6 => -- uMax64
      #[.alu64Reg .mov 0 2, .jcc64Reg .gt 2 3 1, .alu64Reg .mov 0 3, .exit]
    | 7 => -- zextShift64
      #[.alu64Imm .lsh 2 32, .alu64Imm .rsh 2 32,
        .alu64Imm .lsh 3 48, .alu64Imm .rsh 3 48,
        .alu64Imm .lsh 4 56, .alu64Imm .rsh 4 56,
        .alu64Reg .mov 0 2, .alu64Reg .xor 0 3, .alu64Reg .add 0 4, .exit]
    | 8 => -- sextShift64
      #[.alu64Imm .lsh 2 32, .alu64Imm .arsh 2 32,
        .alu64Imm .lsh 3 48, .alu64Imm .arsh 3 48,
        .alu64Imm .lsh 4 56, .alu64Imm .arsh 4 56,
        .alu64Reg .mov 0 2, .alu64Reg .xor 0 3, .alu64Reg .add 0 4, .exit]
    | 9 => -- ubfx64
      #[.alu64Imm .rsh 2 8, .alu64Imm .and 2 0xFFFF, .alu64Reg .mov 0 2, .exit]
    | 10 => -- shiftAdd64
      #[.alu64Reg .mov 8 3, .alu64Imm .lsh 8 3, .alu64Reg .add 2 8, .alu64Reg .mov 0 2, .exit]
    | 11 => -- leaImm64
      #[.alu64Reg .mov 0 2, .alu64Imm .add 0 4096, .exit]
    | 12 => -- u128Add
      #[.alu64Reg .add 2 4, .jcc64Reg .ge 2 4 1, .alu64Imm .add 3 1,
        .alu64Reg .add 3 6, .alu64Reg .mov 0 2, .alu64Reg .xor 0 3, .exit]
    | 13 => -- u128Sub (v2-safe `add64 -1`)
      #[.jcc64Reg .ge 2 4 1, .alu64Imm .add 3 (-1),
        .alu64Reg .sub 2 4, .alu64Reg .sub 3 6,
        .alu64Reg .mov 0 2, .alu64Reg .xor 0 3, .exit]
    | 14 => -- constUdiv64
      #[.alu64Imm .div 2 1000, .alu64Imm .mod 3 7, .alu64Imm .div 4 16,
        .alu64Reg .mov 0 2, .alu64Reg .xor 0 3, .alu64Reg .add 0 4, .exit]
    | 15 => -- constUdiv32
      #[.alu32Imm .div 2 10, .alu32Imm .mod 3 3, .alu32Imm .div 4 64,
        .alu64Reg .mov 0 2, .alu64Reg .xor 0 3, .alu64Reg .add 0 4, .exit]
    | 16 => -- pubkeyEqBranch (4 x 8B ldx + xor + or + jcc64Imm)
      #[.ldx .b8 2 1 0,  .ldx .b8 3 5 0,  .alu64Reg .xor 2 3,
        .ldx .b8 4 1 8,  .ldx .b8 6 5 8,  .alu64Reg .xor 4 6,  .alu64Reg .or 2 4,
        .ldx .b8 4 1 16, .ldx .b8 6 5 16, .alu64Reg .xor 4 6,  .alu64Reg .or 2 4,
        .ldx .b8 4 1 24, .ldx .b8 6 5 24, .alu64Reg .xor 4 6,  .alu64Reg .or 2 4,
        .jcc64Imm .ne 2 2 0,
        .alu64Imm .mov 0 1, .exit,
        .alu64Imm .mov 0 0, .exit]
    | 17 => -- winLoadPair64 (adjacent 8B loads on win0 & win1)
      #[.ldx .b8 2 1 0, .ldx .b8 3 1 8, .ldx .b8 4 1 16, .ldx .b8 6 1 24,
        .ldx .b8 7 5 0, .ldx .b8 8 5 8,
        .alu64Reg .mov 0 2, .alu64Reg .xor 0 3, .alu64Reg .add 0 4,
        .alu64Reg .xor 0 6, .alu64Reg .add 0 7, .alu64Reg .xor 0 8, .exit]
    | _ => -- winStorePair64 (adjacent 8B stores + reload verification)
      #[.stx .b8 1 2 0, .stx .b8 1 3 8, .stx .b8 1 4 16, .stx .b8 1 6 24,
        .ldx .b8 7 1 0, .ldx .b8 8 1 8, .alu64Reg .mov 0 7, .alu64Reg .xor 0 8, .exit]
  return {
    seed, family := 6, familyName := "macro_19_idioms", version := ver,
    cfg := AgaveConfig.forVersion ver, insns, initRegs, initCu,
    rodata := ByteArray.empty, stack := Trjitt.Sbpf.zeroByteArray 256,
    heap := Trjitt.Sbpf.zeroByteArray 128, input := inpBytes, fuel := 250
  }

/-- Family 7: Live Solana builtin syscalls (`solanaBuiltinSyscallHandler` + `enableSyscalls := true`). -/
def genSyscallCase (seed : Nat) (ver : Version) (r0 : Rng) : FuzzCase := Id.run do
  let (inpBytes, r1) := randBytes r0 128
  let (mode, _) := r1.nextNat 7
  let initRegs : Array UInt64 := #[0, 0x400000000, 0x300000000, 32, 0x300000040, 5, 0, 0, 0, 0, 0x200000100]
  let insns : Array Insn :=
    match mode with
    | 0 =>
      #[.alu64Imm .mov 1 11, .alu64Imm .mov 2 22, .alu64Imm .mov 3 33,
        .alu64Imm .mov 4 44, .alu64Imm .mov 5 55,
        .callSyscall SYS_SOL_LOG_64, .alu64Imm .add 0 7, .exit]
    | 1 =>
      #[.alu64Reg .mov 6 1, .alu64Reg .mov 7 2,
        .alu64Reg .mov 1 7, .alu64Reg .mov 2 6, .alu64Imm .mov 3 32,
        .callSyscall SYS_SOL_MEMCPY,
        .alu64Reg .mov 1 7, .alu64Reg .mov 2 6, .alu64Imm .mov 3 32, .alu64Reg .mov 4 4,
        .callSyscall SYS_SOL_MEMCMP,
        .ldx .b4 0 4 0, .ldx .b8 8 7 0, .alu64Reg .xor 0 8, .exit]
    | 2 =>
      #[.alu64Reg .mov 6 2,
        .alu64Reg .mov 1 6, .alu64Imm .mov 2 0x5A, .alu64Imm .mov 3 32,
        .callSyscall SYS_SOL_MEMSET,
        .alu64Reg .mov 1 6, .alu64Imm .add 1 8, .alu64Reg .mov 2 6, .alu64Imm .mov 3 24,
        .callSyscall SYS_SOL_MEMMOVE,
        .ldx .b8 0 6 16, .exit]
    | 3 =>
      #[.alu64Reg .mov 1 2, .alu64Imm .add 1 4, .alu64Imm .mov 3 16,
        .callSyscall SYS_SOL_MEMCPY, .exit]
    | 4 =>
      #[.alu64Reg .mov 6 2, .alu64Reg .mov 7 1,
        .alu64Reg .mov 1 6, .callSyscall SYS_SOL_GET_CLOCK_SYSVAR,
        .alu64Reg .mov 1 7, .callSyscall SYS_SOL_GET_RENT_SYSVAR,
        .ldx .b8 0 6 0, .ldx .b8 8 7 0, .alu64Reg .xor 0 8, .exit]
    | 5 =>
      emitLoadU64 ver 1 (if ver.lowerRodataVaddr then 0 else 0x100000000) ++ #[
        .alu64Imm .mov 2 0xAA, .alu64Imm .mov 3 8,
        .callSyscall SYS_SOL_MEMSET, .exit]
    | _ =>
      #[.alu64Imm .add 0 1, .callSyscall SYS_SOL_LOG_COMPUTE_UNITS, .alu64Imm .add 0 9, .exit]
  return {
    seed, family := 7, familyName := "syscalls_builtin", version := ver,
    cfg := AgaveConfig.forVersion ver, insns, initRegs, initCu := 5000,
    rodata := Trjitt.Sbpf.zeroByteArray 32, stack := Trjitt.Sbpf.zeroByteArray 256,
    heap := Trjitt.Sbpf.zeroByteArray 256, input := inpBytes, fuel := 500,
    enableSyscalls := true
  }

/-- Family 8: Non-default `textVaddr != 0x100000000` `callReg` (leader & mid-block non-leader),
    `v0` 4 KiB stack guard gaps (`enableStackFrameGaps := true`), `DivideByZero` vs `DivideOverflow`,
    and read-only region write faults (`FAULT_STORE_AV` vs `FAULT_LOAD_AV`). -/
def genTextVaddrGapsFaults (seed : Nat) (ver : Version) (r0 : Rng) : FuzzCase := Id.run do
  let (inpBytes, r1) := randBytes r0 64
  let (mode, _) := r1.nextNat 7
  let baseCfg := AgaveConfig.forVersion ver
  match mode with
  | 0 =>
    let customVaddr : UInt64 := 0x100004000
    let cfg := { baseCfg with textVaddr := customVaddr }
    let ldr := emitLoadU64 ver 4 (customVaddr + (6 * 8).toUInt64)
    let helperPc := countSlots ldr + 4
    let ldrExact := emitLoadU64 ver 4 (customVaddr + (helperPc * 8).toUInt64)
    let insns := ldrExact ++ #[
      .callReg 4,
      .alu64Reg .add 0 6,
      .alu64Imm .add 0 3,
      .exit,
      .alu64Imm .mov 6 0x2222,
      .ldx .b8 0 1 0,
      .alu64Imm .add 0 99,
      .exit
    ]
    return {
      seed, family := 8, familyName := "textvaddr_gaps_faults", version := ver, cfg, insns,
      initRegs := #[0, 0x400000000, 0, 0, 0, 0, 0x6006, 0, 0, 0, 0x200000100],
      initCu := 300, rodata := ByteArray.empty, stack := Trjitt.Sbpf.zeroByteArray 256,
      heap := ByteArray.empty, input := inpBytes, fuel := 300
    }
  | 1 =>
    let customVaddr : UInt64 := 0
    let cfg := { baseCfg with textVaddr := customVaddr }
    let ldrSlots := countSlots (emitLoadU64 ver 4 0x100)
    let interiorPc := 2 + ldrSlots + 4 + 2
    let insns := #[.ldx .b8 5 1 0, .ldx .b8 9 1 8] ++
      emitLoadU64 ver 4 (customVaddr + (interiorPc * 8).toUInt64) ++ #[
        .callReg 4,
        .alu64Reg .add 0 5,
        .alu64Reg .xor 0 9,
        .exit,
        .alu64Imm .mov 0 0x7FFF,
        .alu64Imm .mov 6 0x1111,
        .ldx .b8 0 1 16,
        .ldx .b8 6 1 24,
        .alu64Reg .add 0 6,
        .exit
      ]
    return {
      seed, family := 8, familyName := "textvaddr_gaps_faults", version := ver, cfg, insns,
      initRegs := #[0, 0x400000000, 0, 0, 0, 0, 0x6006, 0, 0, 0, 0x200000100],
      initCu := 300, rodata := ByteArray.empty, stack := Trjitt.Sbpf.zeroByteArray 256,
      heap := ByteArray.empty, input := inpBytes, fuel := 300
    }
  | 2 =>
    let cfg : AgaveConfig := { (AgaveConfig.forVersion .v0) with enableStackFrameGaps := true }
    let insns : Array Insn := #[
      .stx .b8 10 1 (-8),
      .ldx .b8 2 10 (-8),
      .ldx .b8 3 10 0,
      .exit
    ]
    return {
      seed, family := 8, familyName := "textvaddr_gaps_faults", version := .v0, cfg, insns,
      initRegs := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000],
      initCu := 200, rodata := ByteArray.empty, stack := Trjitt.Sbpf.zeroByteArray 8192,
      heap := ByteArray.empty, input := inpBytes, fuel := 200
    }
  | 3 =>
    let cfg : AgaveConfig := { (AgaveConfig.forVersion .v0) with enableStackFrameGaps := true }
    let insns : Array Insn := #[
      .stx .b8 10 1 (-8),
      .callImm 4,
      .ldx .b8 2 10 (-8),
      .exit,
      .stx .b8 10 1 (-8),
      .ldx .b8 0 10 (-8),
      .exit
    ]
    return {
      seed, family := 8, familyName := "textvaddr_gaps_faults", version := .v0, cfg, insns,
      initRegs := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000],
      initCu := 200, rodata := ByteArray.empty, stack := Trjitt.Sbpf.zeroByteArray 16384,
      heap := ByteArray.empty, input := inpBytes, fuel := 200,
      skipNative := true
    }
  | 4 =>
    let insns : Array Insn := #[.alu64Imm .add 5 1, .alu64Reg .div 2 3, .exit]
    return {
      seed, family := 8, familyName := "textvaddr_gaps_faults", version := ver, cfg := baseCfg, insns,
      initRegs := #[0, 0x400000000, 42, 0, 0, 0, 0, 0, 0, 0, 0x200000100],
      initCu := 100, rodata := ByteArray.empty, stack := ByteArray.empty,
      heap := ByteArray.empty, input := ByteArray.empty, fuel := 100
    }
  | 5 =>
    let insns : Array Insn :=
      if ver.enablePqr then #[.alu64Imm .add 5 1, .alu64Reg .sdiv 2 3, .exit]
      else #[.alu64Imm .add 5 1, .alu32Reg .div 2 3, .exit]
    let r2 : UInt64 := if ver.enablePqr then 0x8000000000000000 else 123
    let r3 : UInt64 := if ver.enablePqr then 0xFFFFFFFFFFFFFFFF else 0xFFFFFFFF00000000
    return {
      seed, family := 8, familyName := "textvaddr_gaps_faults", version := ver, cfg := baseCfg, insns,
      initRegs := #[0, 0x400000000, r2, r3, 0, 0, 0, 0, 0, 0, 0x200000100],
      initCu := 100, rodata := ByteArray.empty, stack := ByteArray.empty,
      heap := ByteArray.empty, input := ByteArray.empty, fuel := 100
    }
  | _ =>
    let roBase : UInt64 := if ver.lowerRodataVaddr then 0 else 0x100000000
    let insns : Array Insn := emitLoadU64 ver 4 roBase ++ #[
      .ldx .b8 2 4 0,
      .stx .b8 4 2 0,
      .exit
    ]
    return {
      seed, family := 8, familyName := "textvaddr_gaps_faults", version := ver, cfg := baseCfg, insns,
      initRegs := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000100],
      initCu := 100, rodata := Trjitt.Sbpf.zeroByteArray 64, stack := ByteArray.empty,
      heap := ByteArray.empty, input := ByteArray.empty, fuel := 100
    }

/-- Family 9: Multi-region `direct_mapping` `GuestMem.extRegions` differential tests:
    non-contiguous writable & read-only subregions (`0x4_0000_0000` RW, `0x4_0000_0100` RO,
    `0x4_0000_0200` RW with unmapped inter-region gaps), exercising dual-window `win0`/`win1`
    RCE on `extRegions`, read-only `extRegion` store fault, inter-region gap load/store fault,
    and `sol_memcpy_`/`sol_memcmp_` across discrete account subregions. -/
def genExtRegionsCase (seed : Nat) (ver : Version) (r0 : Rng) : FuzzCase := Id.run do
  let (acct0, r1) := randBytes r0 64
  let (acct1Ro, r2) := randBytes r1 64
  let (acct2, r3) := randBytes r2 64
  let (mode, _) := r3.nextNat 5
  let exts : Array MemRegion := #[
    { vaddr := 0x400000000, data := acct0,   writable := true },
    { vaddr := 0x400000100, data := acct1Ro, writable := false },
    { vaddr := 0x400000200, data := acct2,   writable := true }
  ]
  -- r1 = acct0 (RW), r2 = acct1 (RO), r5 = acct2 (RW)
  let initRegs : Array UInt64 := #[
    0, 0x400000000, 0x400000100, 0x300000000, 0, 0x400000200, 0, 0, 0, 0, 0x200000100
  ]
  let (insns, enableSys) : Array Insn × Bool :=
    match mode with
    | 0 =>
      -- Dual-window coalesced loads & stores across acct0 (win0) and acct2 (win1), plus RO read from acct1
      (#[.ldx .b8 6 1 0, .ldx .b8 7 1 8, .ldx .b8 8 5 0, .ldx .b8 9 5 8,
         .ldx .b8 4 2 0, .alu64Reg .add 6 4, .alu64Reg .xor 7 8,
         .stx .b8 1 6 0, .stx .b8 1 7 8, .stx .b8 5 6 0, .stx .b8 5 9 8,
         .ldx .b8 0 1 0, .ldx .b8 4 5 0, .alu64Reg .xor 0 4, .exit], false)
    | 1 =>
      -- Illegal write to read-only `extRegion` (`acct1Ro` @ 0x400000100) -> FAULT_STORE_AV
      (#[.ldx .b8 6 2 0, .stx .b8 2 6 0, .exit], false)
    | 2 =>
      -- Inter-region gap access `[acct0 + 64]` (unmapped hole `[0x400000040..0x400000100)`) -> FAULT_LOAD_AV
      (#[.ldx .b8 6 1 0, .ldx .b8 7 1 64, .exit], false)
    | 3 =>
      -- Boundary straddling store at `[acct2 + 60]` (4 bytes inside, 4 bytes in unmapped tail) -> FAULT_STORE_AV
      (#[.ldx .b8 6 1 0, .stx .b8 5 6 60, .exit], false)
    | _ =>
      -- Syscall `sol_memcpy_` from RO acct1 -> RW acct2, then `sol_memcmp_` acct1 vs acct2 (result == 0!)
      (#[.alu64Reg .mov 6 5, .alu64Reg .mov 7 2, .alu64Reg .mov 8 3,
         .alu64Reg .mov 1 6, .alu64Reg .mov 2 7, .alu64Imm .mov 3 32,
         .callSyscall SYS_SOL_MEMCPY,
         .alu64Reg .mov 1 6, .alu64Reg .mov 2 7, .alu64Imm .mov 3 32, .alu64Reg .mov 4 8,
         .callSyscall SYS_SOL_MEMCMP,
         .ldx .b4 0 8 0, .ldx .b8 9 6 0, .alu64Reg .xor 0 9, .exit], true)
  return {
    seed, family := 9, familyName := "ext_regions_direct_mapping", version := ver,
    cfg := AgaveConfig.forVersion ver, insns, initRegs, initCu := 5000,
    rodata := ByteArray.empty, stack := Trjitt.Sbpf.zeroByteArray 256,
    heap := Trjitt.Sbpf.zeroByteArray 128, input := ByteArray.empty,
    extRegions := exts, fuel := 500, enableSyscalls := enableSys,
    skipNative := true -- `NativeExec` passes flat 4-region Ctx; `extRegions` native path verified via `trjitt_host_exec`
  }

/-- Generate deterministic sBPF `v0..v3` test case `seed` across all 10 families. -/
def generateCase (seed : Nat) : FuzzCase :=
  let r := Rng.ofSeed (0x54524A4954540000 + seed.toUInt64)
  let ver : Version :=
    match seed % 4 with
    | 0 => .v0
    | 1 => .v1
    | 2 => .v2
    | _ => .v3
  let family := (seed / 4) % 10
  match family with
  | 0 => genAluChain seed ver r
  | 1 => genDivEdge seed ver r
  | 2 => genDiamonds seed ver r
  | 3 => genLoops seed ver r
  | 4 => genMemAndFrame seed ver r
  | 5 => genCuCallsOverrun seed ver r
  | 6 => genMacro19Idiom seed ver r
  | 7 => genSyscallCase seed ver r
  | 8 => genTextVaddrGapsFaults seed ver r
  | _ => genExtRegionsCase seed ver r

/-! ## 6. 3-Way Differential Runner (`Sbpf.runFuel` vs `PackedIr` vs Live Native Silicon) -/

structure FuzzSummary where
  totalPrograms     : Nat
  passedPrograms    : Nat
  elfRoundTrips     : Nat
  relocFixtures     : Nat
  nativeRawChecks   : Nat
  nativeOptChecks   : Nat
  familyCounts      : Array Nat     -- 10 families
  versionCounts     : Array Nat     -- v0..v3
  exitCodeCounts    : Array Nat     -- ExitCode 0..7
  stats             : PackedIrStats
  elapsedMs         : Nat
  deriving Repr

/-- Check observable + fault-kind + `extRegions` equality between `Sbpf.runFuel` and `packedSemantics.runFuel`. -/
def checkOutcomeEq (label : String) (codeOrig codeOpt : ExitCode)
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
  if codeOrig != .ok && sOrig.faultKind != sOpt.faultKind then
    throw s!"{label}: faultKind mismatch (orig={sOrig.faultKind}, opt={sOpt.faultKind})"
  if sOrig.mem.stack.data != sOpt.mem.stack.data then
    throw s!"{label}: stack memory mismatch"
  if sOrig.mem.heap.data != sOpt.mem.heap.data then
    throw s!"{label}: heap memory mismatch"
  if sOrig.mem.input.data != sOpt.mem.input.data then
    throw s!"{label}: input memory mismatch"
  if sOrig.mem.extRegions.size != sOpt.mem.extRegions.size then
    throw s!"{label}: extRegions count mismatch"
  for i in [0:sOrig.mem.extRegions.size] do
    if sOrig.mem.extRegions[i]!.data != sOpt.mem.extRegions[i]!.data then
      throw s!"{label}: extRegion[{i}] bytes mismatch"

private def checkNativeEq (label : String) (checkAllRegs : Bool)
    (expectedCode : ExitCode) (expectedVm : VmState) (nat : NativeFullRunResult) :
    Except String Unit := do
  if nat.exitCode != expectedCode.toUInt32 then
    throw s!"{label}: exitCode mismatch (expected={expectedCode.toUInt32} [{repr expectedCode}], native={nat.exitCode})"
  if nat.cuLeft != expectedVm.cu then
    throw s!"{label}: cu mismatch (expected={expectedVm.cu}, native={nat.cuLeft})"
  if nat.haltPc != expectedVm.pc.toUInt64 then
    throw s!"{label}: halt pc mismatch (expected={expectedVm.pc}, native={nat.haltPc})"
  if checkAllRegs && expectedCode != .outOfCompute then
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

/-- Verify a single `VerifiedProgram` + raw text + initial `VmState` 3-ways:
    1. `Sbpf.runFuel` vs `packedSemantics.runFuel (optPass.run ir0)`
    2. `Sbpf.runFuel` vs live native `backend.compileRaw ir0 plan0`
    3. `packedSemantics.runFuel (optPass.run ir0)` vs live native `backend.compileOpt irOpt planOpt` -/
def verifySingleProgram (optPass : VerifiedPackedPass packedSemantics.runFuel)
    (label : String) (prog : VerifiedProgram) (rawText : ByteArray) (initVm : VmState)
    (fuel : Nat) (backend? : Option JitBackend)
    (enableSyscalls : Bool := false) (skipNative : Bool := false) :
    IO (ExitCode × PackedIrStats × Nat × Nat) := do
  let sysHandler : SyscallHandler :=
    if enableSyscalls then solanaBuiltinSyscallHandler else defaultSyscallHandler
  let ir0 := liftVerifiedProgramWithRaw prog rawText
  let irOpt := optPass.run ir0
  let stats := collectPackedIrStats irOpt
  let origOut := Sbpf.runFuel prog sysHandler fuel initVm
  let optOut := packedSemantics.runFuel irOpt sysHandler fuel initVm
  let (codeOrig, sOrig) ← match origOut with
    | .halt c s => pure (c, s)
    | .cont _   => throw <| IO.userError s!"{label}: reference runFuel did not halt within fuel={fuel}"
  let (codeOpt, sOpt) ← match optOut with
    | .halt c s => pure (c, s)
    | .cont _   => throw <| IO.userError s!"{label}: optimized packedSemantics.runFuel did not halt within fuel={fuel}"
  match checkOutcomeEq s!"{label} [PackedOpt vs Ref]" codeOrig codeOpt sOrig sOpt with
  | .error e => throw <| IO.userError e
  | .ok () => pure ()

  let mut nRaw := 0
  let mut nOpt := 0
  if !skipNative then
    if let some backend := backend? then
      let roVaddr := initVm.mem.rodata.vaddr
      let plan0 := buildMachPlan ir0 (buildCfgSummary ir0)
      let bytesRaw := backend.compileRaw ir0 plan0
      let resRaw ← execNativeSvmFull bytesRaw 0 initVm.regs initVm.cu
        initVm.mem.rodata.data roVaddr initVm.mem.stack.data initVm.mem.heap.data initVm.mem.input.data
        enableSyscalls 1
      match checkNativeEq s!"{label} [Native-{backend.name} Raw vs Ref]" true codeOrig sOrig resRaw with
      | .error e => throw <| IO.userError e
      | .ok () => nRaw := 1

      let planOpt := buildMachPlan irOpt (buildCfgSummary irOpt)
      let bytesOpt := backend.compileOpt irOpt planOpt
      let resOpt ← execNativeSvmFull bytesOpt 0 initVm.regs initVm.cu
        initVm.mem.rodata.data roVaddr initVm.mem.stack.data initVm.mem.heap.data initVm.mem.input.data
        enableSyscalls 1
      match checkNativeEq s!"{label} [Native-{backend.name} Opt vs PackedOpt]" false codeOpt sOpt resOpt with
      | .error e => throw <| IO.userError e
      | .ok () => nOpt := 1

  return (codeOrig, stats, nRaw, nOpt)

/-- Verify a relocated `.rel.dyn` ELF64 fixture end-to-end across `loadRelocatedElf` →
    `verifyProgram` → `optPass` → `buildMachPlan` → live native `execNativeSvmFull`. -/
def verifyRelocFixture (optPass : VerifiedPackedPass packedSemantics.runFuel)
    (ver : Version) (roWord0 roWord1 : UInt64) (backend? : Option JitBackend) :
    IO (PackedIrStats × Nat × Nat) := do
  let elf := buildRelocFixtureElf ver roWord0 roWord1
  let rel ← match parseElf elf with
    | .ok r => pure r
    | .error e => throw <| IO.userError s!"relocFixture/{repr ver}: parseElf failed: {repr e}"
  if rel.relocCount != 5 then
    throw <| IO.userError s!"relocFixture/{repr ver}: expected relocCount=5, got {rel.relocCount}"
  let prog ← match verifyProgram rel.version rel.text rel.entryPc with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"relocFixture/{repr ver}: verifyProgram failed: {repr e}"
  let ir0 := liftVerifiedProgramWithRaw prog rel.text
  let irOpt := optPass.run ir0
  let stats := collectPackedIrStats irOpt
  let initVm : VmState := {
    regs := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000]
    pc := prog.entryPc
    cu := 5000
    frames := #[]
    mem := {
      rodata := { vaddr := rel.rodataVaddr, data := rel.rodata, writable := false }
      stack  := { vaddr := 0x200000000, data := Trjitt.Sbpf.zeroByteArray 4096, writable := true }
      heap   := { vaddr := 0x300000000, data := Trjitt.Sbpf.zeroByteArray 64, writable := true }
      input  := { vaddr := 0x400000000, data := Trjitt.Sbpf.zeroByteArray 64, writable := true }
    }
  }
  let (cOrig, sOrig) ← match Sbpf.runFuel prog solanaBuiltinSyscallHandler 500 initVm with
    | .halt c s => pure (c, s)
    | .cont _ => throw <| IO.userError s!"relocFixture/{repr ver}: ref did not halt"
  let (cOpt, sOpt) ← match packedSemantics.runFuel irOpt solanaBuiltinSyscallHandler 500 initVm with
    | .halt c s => pure (c, s)
    | .cont _ => throw <| IO.userError s!"relocFixture/{repr ver}: opt did not halt"
  if cOrig != .ok || sOrig.getReg 0 != (roWord0 ^^^ roWord1) then
    throw <| IO.userError s!"relocFixture/{repr ver}: unexpected ref result (exit={repr cOrig}, r0={sOrig.getReg 0} vs {roWord0 ^^^ roWord1})"
  match checkOutcomeEq s!"relocFixture/{repr ver} [Opt vs Ref]" cOrig cOpt sOrig sOpt with
  | .error e => throw <| IO.userError e
  | .ok () => pure ()
  let mut nRaw := 0
  let mut nOpt := 0
  if let some backend := backend? then
    let plan0 := buildMachPlan ir0 (buildCfgSummary ir0)
    let codeRaw := backend.compileRaw ir0 plan0
    let resRaw ← execNativeSvmFull codeRaw 0 initVm.regs initVm.cu
      rel.rodata rel.rodataVaddr initVm.mem.stack.data initVm.mem.heap.data initVm.mem.input.data true 1
    if resRaw.exitCode != 0 || resRaw.cuLeft != sOrig.cu || resRaw.regs[0]! != sOrig.getReg 0 then
      throw <| IO.userError s!"relocFixture/{repr ver}: native raw mismatch"
    nRaw := 1
    let planOpt := buildMachPlan irOpt (buildCfgSummary irOpt)
    let codeOpt := backend.compileOpt irOpt planOpt
    let resOpt ← execNativeSvmFull codeOpt 0 initVm.regs initVm.cu
      rel.rodata rel.rodataVaddr initVm.mem.stack.data initVm.mem.heap.data initVm.mem.input.data true 1
    if resOpt.exitCode != 0 || resOpt.cuLeft != sOpt.cu || resOpt.regs[0]! != sOpt.getReg 0 then
      throw <| IO.userError s!"relocFixture/{repr ver}: native opt mismatch"
    nOpt := 1
  return (stats, nRaw, nOpt)

/-- Run curated Solana workloads, `.rel.dyn` 5-path relocation fixtures (`v0` & `v1`), plus
    `count` (default `2000`) deterministic fuzzer programs across `v0..v3` and all 10 families. -/
def runDiffFuzzWith (optPass : VerifiedPackedPass packedSemantics.runFuel)
    (count : Nat := 2000) (backend? : Option JitBackend := none) : IO FuzzSummary := do
  let t0 ← IO.monoMsNow
  let mut passed := 0
  let mut elfRoundTrips := 0
  let mut relocFixtures := 0
  let mut nativeRawChecks := 0
  let mut nativeOptChecks := 0
  let mut familyCounts := Array.replicate 10 0
  let mut versionCounts := Array.replicate 4 0
  let mut exitCodeCounts := Array.replicate 8 0
  let mut aggStats : PackedIrStats := {}

  -- 1. Curated Solana real-world workload differential checks (happy + abort/overflow + dual-window)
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
      mkSolanaState (packU64Fields [1000000, 2000000, 0, 0]) 100, 128),
    ("dualWindowMacro[settle]", dualWindowMacroProg,
      mkSolanaState (packU64Fields [50000, 20000, 0, 0, 1000, 500]) 100, 128)
  ]
  for (name, prog, initVm, fuel) in curated do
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
    let (ec, stats, nr, no) ← verifySingleProgram optPass name progRt loaded.text initVm fuel backend?
    passed := passed + 1
    nativeRawChecks := nativeRawChecks + nr
    nativeOptChecks := nativeOptChecks + no
    let ecIdx := ec.toUInt32.toNat
    if ecIdx < 8 then exitCodeCounts := exitCodeCounts.set! ecIdx (exitCodeCounts[ecIdx]! + 1)
    aggStats := PackedIrStats.add aggStats stats

  -- 2. `.rel.dyn` 5-path relocation fixtures (`v0` & `v1`, `shAddr != shOffset`)
  for (ver, w0, w1) in [(.v0, 0x1122334455667788, 0xAABBCCDDEEFF0011),
                         (.v1, 0xCAFEBABE1337C0DE, 0x0123456789ABCDEF)] do
    let (rStats, nr, no) ← verifyRelocFixture optPass ver w0 w1 backend?
    relocFixtures := relocFixtures + 1
    elfRoundTrips := elfRoundTrips + 1
    passed := passed + 1
    nativeRawChecks := nativeRawChecks + nr
    nativeOptChecks := nativeOptChecks + no
    exitCodeCounts := exitCodeCounts.set! 0 (exitCodeCounts[0]! + 1)
    aggStats := PackedIrStats.add aggStats rStats

  -- 3. Randomized deterministic sBPF v0..v3 differential fuzz suite (all 10 families)
  for seed in [0:count] do
    let tc := generateCase seed
    let raw ← match assembleInsns tc.version tc.insns with
      | .ok b => pure b
      | .error e => throw <| IO.userError s!"seed={seed} ({tc.familyName}/{repr tc.version}): assemble failed: {e}"
    let isDefaultCfg := tc.cfg == AgaveConfig.forVersion tc.version
    let (prog, textUsed) ←
      if isDefaultCfg && seed % 10 == 0 then
        let elfBytes := buildElf64 tc.version raw tc.rodata 0
        let loaded ← match parseElf elfBytes with
          | .ok l => pure l
          | .error e => throw <| IO.userError s!"seed={seed}: parseElf failed: {repr e}"
        elfRoundTrips := elfRoundTrips + 1
        match verifyProgram loaded.version loaded.text loaded.entryPc with
        | .ok p => pure (p, loaded.text)
        | .error e => throw <| IO.userError s!"seed={seed}: verifyProgram (ELF) failed: {repr e}"
      else if isDefaultCfg then
        match verifyProgram tc.version raw 0 with
        | .ok p => pure (p, raw)
        | .error e => throw <| IO.userError s!"seed={seed} ({tc.familyName}/{repr tc.version}): verifyProgram failed: {repr e}"
      else
        match verifyProgramWithConfig tc.version raw 0 tc.cfg with
        | .ok p => pure (p, raw)
        | .error e => throw <| IO.userError s!"seed={seed} ({tc.familyName}/{repr tc.version}): verifyProgramWithConfig failed: {repr e}"
    let initVm := mkVmState tc.version tc.initRegs tc.initCu tc.rodata tc.stack tc.heap tc.input tc.extRegions 0
    let label := s!"seed={seed} ({tc.familyName}/{repr tc.version})"
    let (ec, stats, nr, no) ← verifySingleProgram optPass label prog textUsed initVm tc.fuel backend?
      tc.enableSyscalls tc.skipNative
    passed := passed + 1
    nativeRawChecks := nativeRawChecks + nr
    nativeOptChecks := nativeOptChecks + no
    if tc.family < 10 then
      familyCounts := familyCounts.set! tc.family (familyCounts[tc.family]! + 1)
    let vIdx := (versionToFlags tc.version).toNat
    if vIdx < 4 then
      versionCounts := versionCounts.set! vIdx (versionCounts[vIdx]! + 1)
    let ecIdx := ec.toUInt32.toNat
    if ecIdx < 8 then exitCodeCounts := exitCodeCounts.set! ecIdx (exitCodeCounts[ecIdx]! + 1)
    aggStats := PackedIrStats.add aggStats stats

  let t1 ← IO.monoMsNow
  return {
    totalPrograms := count + curated.length + relocFixtures
    passedPrograms := passed
    elfRoundTrips
    relocFixtures
    nativeRawChecks
    nativeOptChecks
    familyCounts
    versionCounts
    exitCodeCounts
    stats := aggStats
    elapsedMs := t1 - t0
  }

def formatSummary (s : FuzzSummary) (backendName : String) : String :=
  let famNames := #[
    "alu_chain", "div_edge", "diamonds_jcc", "counted_loop", "mem_rce_frame",
    "cu_calls_overrun", "macro_19_idioms", "syscalls_builtin", "textvaddr_gaps_faults",
    "ext_regions_direct_mapping"
  ]
  let ecNames := #["ok", "outOfCompute", "divByZeroOrOverflow", "accessViolation",
                   "callDepthExceeded", "invalidCallTarget", "executionOverrun", "syscallAbort"]
  let famLine := String.intercalate ", " <| (List.range 10).map fun i =>
    s!"{famNames[i]!}:{s.familyCounts.getD i 0}"
  let verLine := s!"v0:{s.versionCounts.getD 0 0}, v1:{s.versionCounts.getD 1 0}, v2:{s.versionCounts.getD 2 0}, v3:{s.versionCounts.getD 3 0}"
  let ecLine := String.intercalate ", " <| ((List.range 8).filter fun i => s.exitCodeCounts.getD i 0 > 0).map fun i =>
    s!"{ecNames[i]!}:{s.exitCodeCounts.getD i 0}"
  s!"[DiffFuzz PASS] {s.passedPrograms}/{s.totalPrograms} programs 100% bit-exact ({s.elapsedMs} ms)\n" ++
  s!"  Backend          : {backendName} (native raw checks={s.nativeRawChecks}, native opt checks={s.nativeOptChecks}, ELF64 round-trips={s.elfRoundTrips}, .rel.dyn fixtures={s.relocFixtures})\n" ++
  s!"  sBPF versions    : {verLine}\n" ++
  s!"  Fuzz families    : {famLine}\n" ++
  s!"  ExitCodes hit    : {ecLine}\n" ++
  s!"  PackedIr stats   : {s.stats.formatCompact}"

end Trjitt.DiffFuzz
