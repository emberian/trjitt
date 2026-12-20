import Trjitt.SvmSyscalls

/-!
# W^X + I-Cache Coherent Native JIT Execution Bridge (`Trjitt.NativeExec`)

Thin Lean 4 FFI bindings to `ffi/trjitt_ffi.c`, allowing `ByteArray` machine code emitted by
kernel-verified Lean JIT functions to execute natively in-process under strict W^X permissions:
- Canonical `< 2^47` (`LA48` / `Sv48` / ARMv8 48-bit) user-VA range guards on every mapped code,
  context, and guest memory buffer.
- Apple Silicon: `MAP_JIT` + `pthread_jit_write_protect_np` + `sys_icache_invalidate`.
- Linux ARM64: `mmap(RW)` → `mprotect(RX)` + explicit `CTR_EL0` `dc cvau` / `dsb ish` / `ic ivau` /
  `dsb ish` / `isb` synchronization.
- Linux x86-64: `mmap(RW)` → `mprotect(RX)` + `__builtin___clear_cache`.
- Deterministic per-iteration reset of mutable guest buffers (`stack`/`heap`/`input`) across
  multi-iteration benchmarks (only the regions selected by a `dirtyMask`), plus full writable
  guest-memory readback (`execNativeFull`).
- Persistent `NativeArena`: install once, execute many times; slots are generation-checked handles
  and a full arena is an explicit error, never a silent wrap.
- Every `Nat` entry offset / iteration count is range-checked in Lean before `UInt64` narrowing.
-/

namespace Trjitt.NativeExec

open Trjitt.Sbpf Trjitt.SvmSyscalls in
/-- Reference handler for the fixed clock and rent provided by the native FFI.
    The rent account stores 17 bytes. The typed getter adds seven bytes of padding. -/
def nativeBuiltinHandler (prog : VerifiedProgram) : SyscallHandler :=
  let rent := ByteArray.mk #[0x98, 0x0d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40, 0x32]
  let clock := ByteArray.mk #[1] ++ Sbpf.zeroByteArray 39
  solanaBuiltinSyscallHandler { SyscallCfg.ofProgram prog with
    sysvars := [(SYSVAR_RENT_ID, rent), (SYSVAR_CLOCK_ID, clock)] }

inductive HostArch where
  | arm64
  | x86_64
  | unknown
  deriving Repr, DecidableEq, Inhabited

@[extern "trjitt_host_arch"]
private opaque rawHostArch : BaseIO UInt32

@[extern "trjitt_lean_svm_ctx_size"]
private opaque rawLeanSvmCtxSize : BaseIO UInt64

def hostArch : IO HostArch := do
  match (← rawHostArch) with
  | 1 => pure .arm64
  | 2 => pure .x86_64
  | _ => pure .unknown

/-- Compile-time C `sizeof(LeanSvmJitContext)` (`0xCC0` = 3264 bytes). -/
def leanSvmCtxSize : IO UInt64 := rawLeanSvmCtxSize

/-- Shared constant zeroed 11-register array (avoids per-call `Array.replicate 11 0` heap churn). -/
def zeroRegs : Array UInt64 := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- In-place 12-element → 11-element register trim when `halt_pc` is carried at index 11
    (`RC = 1` array pop: O(1), 0 allocations vs `Array.extract 0 11`). -/
@[inline] private def trimRegs11 (rs : Array UInt64) : Array UInt64 :=
  if rs.size > 11 then rs.pop else rs

/-- Pure fallback for flat unboxed zero-initialized byte slab (matches `trjitt_zero_byte_array`). -/
private def pushZeroSlabBytes : Nat → ByteArray → ByteArray
  | 0, buf => buf
  | k + 1, buf => pushZeroSlabBytes k (buf.push 0)

@[extern "trjitt_zero_byte_array"]
private def allocZeroSlab (n : @& Nat) : ByteArray :=
  pushZeroSlabBytes n (ByteArray.emptyWithCapacity n)

/-! ## Flat Unboxed 112-Byte Execution Slab (`RawExecBuf`)
    Layout (`14 × UInt64` LE = 112 bytes):
    - `0x00..0x57` (bytes   0.. 87): `regs[0..10]` (IN: initial regs; OUT: final regs)
    - `0x58..0x5F` (bytes  88.. 95): `cu_rem`      (OUT: signed `Int64` remaining CU bits)
    - `0x60..0x67` (bytes  96..103): `exit_code`   (OUT: `UInt32` exit code zero-extended to u64)
    - `0x68..0x6F` (bytes 104..111): `halt_pc`     (OUT: halting sBPF PC) -/
namespace RawExecBuf

abbrev byteSize : Nat := 112

/-- Allocate a fresh zeroed 112-byte unboxed execution slab (`RC = 1`). -/
@[inline] def create : ByteArray := allocZeroSlab byteSize

@[inline] private def readU64LE (b : @& ByteArray) (off : Nat) : UInt64 :=
  (b.get! off).toUInt64 |||
  ((b.get! (off + 1)).toUInt64 <<< 8) |||
  ((b.get! (off + 2)).toUInt64 <<< 16) |||
  ((b.get! (off + 3)).toUInt64 <<< 24) |||
  ((b.get! (off + 4)).toUInt64 <<< 32) |||
  ((b.get! (off + 5)).toUInt64 <<< 40) |||
  ((b.get! (off + 6)).toUInt64 <<< 48) |||
  ((b.get! (off + 7)).toUInt64 <<< 56)

@[inline] private def writeU64LE (b : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  let b := b.set! off (v &&& 0xFF).toUInt8
  let b := b.set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8
  let b := b.set! (off + 2) ((v >>> 16) &&& 0xFF).toUInt8
  let b := b.set! (off + 3) ((v >>> 24) &&& 0xFF).toUInt8
  let b := b.set! (off + 4) ((v >>> 32) &&& 0xFF).toUInt8
  let b := b.set! (off + 5) ((v >>> 40) &&& 0xFF).toUInt8
  let b := b.set! (off + 6) ((v >>> 48) &&& 0xFF).toUInt8
  b.set! (off + 7) ((v >>> 56) &&& 0xFF).toUInt8

@[inline] def getReg (buf : @& ByteArray) (r : Nat) : UInt64 :=
  if r < 11 then readU64LE buf (r * 8) else 0

@[inline] def setReg (buf : ByteArray) (r : Nat) (v : UInt64) : ByteArray :=
  if r < 11 then writeU64LE buf (r * 8) v else buf

@[inline] def cuLeft (buf : @& ByteArray) : Int64 :=
  Int64.ofUInt64 (readU64LE buf 88)

@[inline] def exitCode (buf : @& ByteArray) : UInt32 :=
  (readU64LE buf 96).toUInt32

@[inline] def haltPc (buf : @& ByteArray) : UInt64 :=
  readU64LE buf 104

end RawExecBuf

/-- Checked `Nat → UInt64` entry-offset conversion: rejects `entryOff ≥ codeSize` in Lean BEFORE
narrowing, so an out-of-range offset (e.g. `2^64`) can never truncate to a valid in-bounds offset. -/
private def checkedEntryOff (fn : String) (entryOff codeSize : Nat) : IO UInt64 := do
  if entryOff ≥ codeSize then
    throw <| IO.userError s!"{fn}: entryOff {entryOff} out of bounds for {codeSize}-byte code buffer"
  pure entryOff.toUInt64

/-- Checked `Nat → UInt64` iteration-count conversion (no silent `mod 2^64` truncation). -/
private def checkedIters (fn : String) (iters : Nat) : IO UInt64 := do
  if iters ≥ UInt64.size then
    throw <| IO.userError s!"{fn}: iters {iters} exceeds UInt64 range"
  pure iters.toUInt64

@[extern "trjitt_exec_native"]
private opaque rawExecNative
    (code : @& ByteArray)
    (entryOff : UInt64)
    (initRegs : @& Array UInt64)
    (initCuBits : UInt64)
    (rodata : @& ByteArray)
    (stack : @& ByteArray)
    (heap : @& ByteArray)
    (input : @& ByteArray)
    (iters : UInt64) :
    IO (UInt32 × (Array UInt64 × (UInt64 × UInt64)))

@[extern "trjitt_exec_native_masked"]
private opaque rawExecNativeMasked
    (code : @& ByteArray)
    (entryOff : UInt64)
    (initRegs : @& Array UInt64)
    (initCuBits : UInt64)
    (rodata : @& ByteArray)
    (stack : @& ByteArray)
    (heap : @& ByteArray)
    (input : @& ByteArray)
    (dirtyMask : UInt32)
    (iters : UInt64) :
    IO (UInt32 × (Array UInt64 × (UInt64 × UInt64)))

@[extern "trjitt_exec_native_full"]
private opaque rawExecNativeFull
    (code : @& ByteArray)
    (entryOff : UInt64)
    (initRegs : @& Array UInt64)
    (initCuBits : UInt64)
    (rodata : @& ByteArray)
    (stack : @& ByteArray)
    (heap : @& ByteArray)
    (input : @& ByteArray)
    (iters : UInt64) :
    IO (UInt32 × (Array UInt64 × (UInt64 × (UInt64 × (ByteArray × (ByteArray × ByteArray))))))

@[extern "trjitt_exec_native_svm"]
private opaque rawExecNativeSvm
    (code : @& ByteArray)
    (entryOff : UInt64)
    (initRegs : @& Array UInt64)
    (initCuBits : UInt64)
    (rodata : @& ByteArray)
    (rodataVaddr : UInt64)
    (stack : @& ByteArray)
    (heap : @& ByteArray)
    (input : @& ByteArray)
    (enableSyscalls : UInt8)
    (dirtyMask : UInt32)
    (iters : UInt64) :
    IO (UInt32 × (Array UInt64 × (UInt64 × UInt64)))

@[extern "trjitt_exec_native_svm_full"]
private opaque rawExecNativeSvmFull
    (code : @& ByteArray)
    (entryOff : UInt64)
    (initRegs : @& Array UInt64)
    (initCuBits : UInt64)
    (rodata : @& ByteArray)
    (rodataVaddr : UInt64)
    (stack : @& ByteArray)
    (heap : @& ByteArray)
    (input : @& ByteArray)
    (enableSyscalls : UInt8)
    (iters : UInt64) :
    IO (UInt32 × (Array UInt64 × (UInt64 × (UInt64 × (ByteArray × (ByteArray × ByteArray))))))

structure NativeRunResult where
  exitCode  : UInt32
  regs      : Array UInt64
  cuLeft    : Int64
  elapsedNs : UInt64
  deriving Repr

structure NativeFullRunResult where
  exitCode  : UInt32
  regs      : Array UInt64
  /-- `TrjittNativeCtx.halt_pc`: the sBPF pc of the halting instruction (`UInt64` all-ones when
      the native code did not write it). -/
  haltPc    : UInt64
  cuLeft    : Int64
  elapsedNs : UInt64
  stack     : ByteArray
  heap      : ByteArray
  input     : ByteArray

def execNative
    (code : ByteArray)
    (entryOff : Nat := 0)
    (initRegs : Array UInt64 := zeroRegs)
    (initCu : Int64 := 10000)
    (rodata : ByteArray := ByteArray.empty)
    (stack : ByteArray := ByteArray.empty)
    (heap : ByteArray := ByteArray.empty)
    (input : ByteArray := ByteArray.empty)
    (iters : Nat := 1) : IO NativeRunResult := do
  let (ec, (rs, (cuBits, ns))) ←
    rawExecNative code (← checkedEntryOff "execNative" entryOff code.size) initRegs initCu.toUInt64
      rodata stack heap input (← checkedIters "execNative" iters)
  pure {
    exitCode := ec
    regs := rs
    cuLeft := Int64.ofUInt64 cuBits
    elapsedNs := ns
  }

/-- Execute native code for `iters` iterations, resetting only guest regions indicated by
    `dirtyMask` (bit 0 = stack, bit 1 = heap, bit 2 = input; default `7` resets all). -/
def execNativeMasked
    (code : ByteArray)
    (entryOff : Nat := 0)
    (initRegs : Array UInt64 := zeroRegs)
    (initCu : Int64 := 10000)
    (rodata : ByteArray := ByteArray.empty)
    (stack : ByteArray := ByteArray.empty)
    (heap : ByteArray := ByteArray.empty)
    (input : ByteArray := ByteArray.empty)
    (dirtyMask : UInt32 := 7)
    (iters : Nat := 1) : IO NativeRunResult := do
  let (ec, (rs, (cuBits, ns))) ←
    rawExecNativeMasked code (← checkedEntryOff "execNativeMasked" entryOff code.size) initRegs initCu.toUInt64
      rodata stack heap input dirtyMask (← checkedIters "execNativeMasked" iters)
  pure {
    exitCode := ec
    regs := rs
    cuLeft := Int64.ofUInt64 cuBits
    elapsedNs := ns
  }

def execNativeFull
    (code : ByteArray)
    (entryOff : Nat := 0)
    (initRegs : Array UInt64 := zeroRegs)
    (initCu : Int64 := 10000)
    (rodata : ByteArray := ByteArray.empty)
    (stack : ByteArray := ByteArray.empty)
    (heap : ByteArray := ByteArray.empty)
    (input : ByteArray := ByteArray.empty)
    (iters : Nat := 1) : IO NativeFullRunResult := do
  let (ec, (rs, (cuBits, (ns, (stOut, (hpOut, inOut)))))) ←
    rawExecNativeFull code (← checkedEntryOff "execNativeFull" entryOff code.size) initRegs initCu.toUInt64
      rodata stack heap input (← checkedIters "execNativeFull" iters)
  let haltPc := rs.getD 11 0xFFFFFFFFFFFFFFFF
  pure {
    exitCode := ec
    regs := trimRegs11 rs
    haltPc := haltPc
    cuLeft := Int64.ofUInt64 cuBits
    elapsedNs := ns
    stack := stOut
    heap := hpOut
    input := inOut
  }

/-- Execute native code with exact `.rodata` virtual base and optional Solana built-in syscall trampoline.
    `dirtyMask` selects the guest regions reset between iterations (bit 0 = stack, bit 1 = heap,
    bit 2 = input; default `7` resets all — pass a smaller mask only for provably read-only regions). -/
def execNativeSvm
    (code : ByteArray)
    (entryOff : Nat := 0)
    (initRegs : Array UInt64 := zeroRegs)
    (initCu : Int64 := 10000)
    (rodata : ByteArray := ByteArray.empty)
    (rodataVaddr : UInt64 := 0x100000000)
    (stack : ByteArray := ByteArray.empty)
    (heap : ByteArray := ByteArray.empty)
    (input : ByteArray := ByteArray.empty)
    (enableSyscalls : Bool := true)
    (iters : Nat := 1)
    (dirtyMask : UInt32 := 7) : IO NativeRunResult := do
  let (ec, (rs, (cuBits, ns))) ←
    rawExecNativeSvm code (← checkedEntryOff "execNativeSvm" entryOff code.size) initRegs initCu.toUInt64
      rodata rodataVaddr stack heap input (if enableSyscalls then 1 else 0) dirtyMask
      (← checkedIters "execNativeSvm" iters)
  pure {
    exitCode := ec
    regs := rs
    cuLeft := Int64.ofUInt64 cuBits
    elapsedNs := ns
  }

/-- Execute native code with exact `.rodata` virtual base, optional Solana built-in syscall trampoline,
    and full writable guest-memory readback (`stack`, `heap`, `input`). -/
def execNativeSvmFull
    (code : ByteArray)
    (entryOff : Nat := 0)
    (initRegs : Array UInt64 := zeroRegs)
    (initCu : Int64 := 10000)
    (rodata : ByteArray := ByteArray.empty)
    (rodataVaddr : UInt64 := 0x100000000)
    (stack : ByteArray := ByteArray.empty)
    (heap : ByteArray := ByteArray.empty)
    (input : ByteArray := ByteArray.empty)
    (enableSyscalls : Bool := true)
    (iters : Nat := 1) : IO NativeFullRunResult := do
  let (ec, (rs, (cuBits, (ns, (stOut, (hpOut, inOut)))))) ←
    rawExecNativeSvmFull code (← checkedEntryOff "execNativeSvmFull" entryOff code.size) initRegs initCu.toUInt64
      rodata rodataVaddr stack heap input (if enableSyscalls then 1 else 0)
      (← checkedIters "execNativeSvmFull" iters)
  let haltPc := rs.getD 11 0xFFFFFFFFFFFFFFFF
  pure {
    exitCode := ec
    regs := trimRegs11 rs
    haltPc := haltPc
    cuLeft := Int64.ofUInt64 cuBits
    elapsedNs := ns
    stack := stOut
    heap := hpOut
    input := inOut
  }

/-! ## Persistent W^X Native Arena (`NativeArena`) -/

private opaque NativeArenaPointed : NonemptyType

/-- Persistent W^X code arena + contiguous LA48-verified guest memory slab backed by a C finalizer.
    Allows compiling once via `Arena.installCode` and executing arbitrarily many transactions with
    `0` `mmap`s, `0` `mprotect`s, `0` I-cache flushes, and `0` C `malloc`/`free`s.
    For hot benchmark/fuzz loops with ZERO Lean `UInt64` boxing and ZERO `Prod` heap allocations,
    use `Arena.execSlotRawBuf` with an exclusively-owned 112-byte `RawExecBuf`.
    The C side serializes all operations on one arena with a mutex. -/
def NativeArena : Type := NativeArenaPointed.type

instance : Nonempty NativeArena := NativeArenaPointed.property

/-- An installed code slot: the opaque C slot-table handle (`generation << 32 | index`) plus the
    exact installed code length. The C side rejects handles never issued or invalidated by
    `Arena.reset`; `codeSize` lets Lean reject out-of-range `entryOff`s before `UInt64` narrowing. -/
structure ArenaSlot where
  handle   : UInt64
  codeSize : Nat
  deriving Repr, BEq

structure ArenaStats where
  codeUsedBytes : UInt64
  codeCapBytes  : UInt64
  installCount  : UInt64
  execCount     : UInt64
  /-- Live slots installed in the current generation. -/
  slotCount     : UInt64
  /-- Current slot generation (bumped by every `Arena.reset`). -/
  generation    : UInt64
  deriving Repr

@[extern "trjitt_arena_create"]
private opaque rawArenaCreate
    (codeCapBytes : UInt64)
    (stackCapBytes : UInt64)
    (heapCapBytes : UInt64)
    (inputCapBytes : UInt64) : IO NativeArena

@[extern "trjitt_arena_install_code"]
private opaque rawArenaInstallCode
    (arena : @& NativeArena)
    (code : @& ByteArray) : IO UInt64

@[extern "trjitt_arena_reset"]
private opaque rawArenaReset
    (arena : @& NativeArena) : IO Unit

@[extern "trjitt_arena_stats"]
private opaque rawArenaStats
    (arena : @& NativeArena) : IO (UInt64 × (UInt64 × (UInt64 × (UInt64 × (UInt64 × UInt64)))))

@[extern "trjitt_arena_exec_slot"]
private opaque rawArenaExecSlot
    (arena : @& NativeArena)
    (slotHandle : UInt64)
    (entryOff : UInt64)
    (initRegs : @& Array UInt64)
    (initCuBits : UInt64)
    (rodata : @& ByteArray)
    (stack : @& ByteArray)
    (heap : @& ByteArray)
    (input : @& ByteArray)
    (iters : UInt64) :
    IO (UInt32 × (Array UInt64 × (UInt64 × UInt64)))

@[extern "trjitt_arena_exec_slot_masked"]
private opaque rawArenaExecSlotMasked
    (arena : @& NativeArena)
    (slotHandle : UInt64)
    (entryOff : UInt64)
    (initRegs : @& Array UInt64)
    (initCuBits : UInt64)
    (rodata : @& ByteArray)
    (stack : @& ByteArray)
    (heap : @& ByteArray)
    (input : @& ByteArray)
    (dirtyMask : UInt32)
    (iters : UInt64) :
    IO (UInt32 × (Array UInt64 × (UInt64 × UInt64)))

@[extern "trjitt_arena_exec_slot_full"]
private opaque rawArenaExecSlotFull
    (arena : @& NativeArena)
    (slotHandle : UInt64)
    (entryOff : UInt64)
    (initRegs : @& Array UInt64)
    (initCuBits : UInt64)
    (rodata : @& ByteArray)
    (stack : @& ByteArray)
    (heap : @& ByteArray)
    (input : @& ByteArray)
    (iters : UInt64) :
    IO (UInt32 × (Array UInt64 × (UInt64 × (UInt64 × (ByteArray × (ByteArray × ByteArray))))))

@[extern "trjitt_arena_exec_slot_svm"]
private opaque rawArenaExecSlotSvm
    (arena : @& NativeArena)
    (slotHandle : UInt64)
    (entryOff : UInt64)
    (initRegs : @& Array UInt64)
    (initCuBits : UInt64)
    (rodata : @& ByteArray)
    (rodataVaddr : UInt64)
    (stack : @& ByteArray)
    (heap : @& ByteArray)
    (input : @& ByteArray)
    (enableSyscalls : UInt8)
    (dirtyMask : UInt32)
    (iters : UInt64) :
    IO (UInt32 × (Array UInt64 × (UInt64 × UInt64)))

@[extern "trjitt_arena_exec_slot_svm_full"]
private opaque rawArenaExecSlotSvmFull
    (arena : @& NativeArena)
    (slotHandle : UInt64)
    (entryOff : UInt64)
    (initRegs : @& Array UInt64)
    (initCuBits : UInt64)
    (rodata : @& ByteArray)
    (rodataVaddr : UInt64)
    (stack : @& ByteArray)
    (heap : @& ByteArray)
    (input : @& ByteArray)
    (enableSyscalls : UInt8)
    (iters : UInt64) :
    IO (UInt32 × (Array UInt64 × (UInt64 × (UInt64 × (ByteArray × (ByteArray × ByteArray))))))

@[extern "trjitt_arena_exec_slot_raw_buf"]
private opaque rawArenaExecSlotRawBuf
    (arena : @& NativeArena)
    (slotHandle : UInt64)
    (entryOff : UInt64)
    (ioBuf : ByteArray)
    (initCuBits : UInt64)
    (rodata : @& ByteArray)
    (rodataVaddr : UInt64)
    (stack : @& ByteArray)
    (heap : @& ByteArray)
    (input : @& ByteArray)
    (enableSyscalls : UInt8)
    (dirtyMask : UInt32)
    (iters : UInt64) :
    IO ByteArray

namespace Arena

/-- Allocate one persistent W^X code region (`MAP_JIT` on Apple Silicon; RX arena on Linux)
    and one contiguous LA48-verified (`< 2^47`) guest memory slab. -/
def create
    (codeCapBytes  : Nat := 1024 * 1024)
    (stackCapBytes : Nat := 65536)
    (heapCapBytes  : Nat := 65536)
    (inputCapBytes : Nat := 65536) : IO NativeArena := do
  for (label, n) in [("codeCapBytes", codeCapBytes), ("stackCapBytes", stackCapBytes),
                     ("heapCapBytes", heapCapBytes), ("inputCapBytes", inputCapBytes)] do
    if n ≥ UInt64.size then
      throw <| IO.userError s!"Arena.create: {label} {n} exceeds UInt64 range"
  rawArenaCreate codeCapBytes.toUInt64 stackCapBytes.toUInt64 heapCapBytes.toUInt64 inputCapBytes.toUInt64

/-- Bump-allocate a 16-byte-aligned code slot, publish `code` under strict W^X + I-cache
    synchronization, and return its slot. Fails with an explicit out-of-capacity error when the
    arena is full (it never wraps over live slots); `reset` reclaims the arena. -/
def installCode (arena : NativeArena) (code : @& ByteArray) : IO ArenaSlot := do
  let handle ← rawArenaInstallCode arena code
  pure { handle, codeSize := code.size }

/-- Reclaim the whole code arena: rewinds the bump cursor and bumps the slot generation, so every
    previously returned `ArenaSlot` is rejected by `execSlot*` from now on. -/
def reset (arena : NativeArena) : IO Unit :=
  rawArenaReset arena

/-- Read current arena telemetry. -/
def stats (arena : NativeArena) : IO ArenaStats := do
  let (used, (cap, (insts, (execs, (slots, gen))))) ← rawArenaStats arena
  pure { codeUsedBytes := used, codeCapBytes := cap, installCount := insts, execCount := execs,
         slotCount := slots, generation := gen }

/-- Execute pre-installed native code at `slot + entryOff` with ZERO C `mmap`/`mprotect`/`malloc`
    or I-cache flushes (note: returns boxed Lean `NativeRunResult`; for zero-Lean-alloc loops, use
    `Arena.execSlotRawBuf`). -/
def execSlot
    (arena : NativeArena)
    (slot : ArenaSlot)
    (entryOff : Nat := 0)
    (initRegs : Array UInt64 := zeroRegs)
    (initCu : Int64 := 10000)
    (rodata : ByteArray := ByteArray.empty)
    (stack : ByteArray := ByteArray.empty)
    (heap : ByteArray := ByteArray.empty)
    (input : ByteArray := ByteArray.empty)
    (iters : Nat := 1) : IO NativeRunResult := do
  let (ec, (rs, (cuBits, ns))) ←
    rawArenaExecSlot arena slot.handle (← checkedEntryOff "Arena.execSlot" entryOff slot.codeSize)
      initRegs initCu.toUInt64 rodata stack heap input (← checkedIters "Arena.execSlot" iters)
  pure {
    exitCode := ec
    regs := rs
    cuLeft := Int64.ofUInt64 cuBits
    elapsedNs := ns
  }

/-- Execute pre-installed native code at `slot + entryOff`, resetting only guest regions
    selected by `dirtyMask` (bit 0 = stack, bit 1 = heap, bit 2 = input; default `7`). -/
def execSlotMasked
    (arena : NativeArena)
    (slot : ArenaSlot)
    (entryOff : Nat := 0)
    (initRegs : Array UInt64 := zeroRegs)
    (initCu : Int64 := 10000)
    (rodata : ByteArray := ByteArray.empty)
    (stack : ByteArray := ByteArray.empty)
    (heap : ByteArray := ByteArray.empty)
    (input : ByteArray := ByteArray.empty)
    (dirtyMask : UInt32 := 7)
    (iters : Nat := 1) : IO NativeRunResult := do
  let (ec, (rs, (cuBits, ns))) ←
    rawArenaExecSlotMasked arena slot.handle (← checkedEntryOff "Arena.execSlotMasked" entryOff slot.codeSize)
      initRegs initCu.toUInt64 rodata stack heap input dirtyMask (← checkedIters "Arena.execSlotMasked" iters)
  pure {
    exitCode := ec
    regs := rs
    cuLeft := Int64.ofUInt64 cuBits
    elapsedNs := ns
  }

/-- Execute pre-installed native code at `slot + entryOff` with full writable guest-memory
    readback (`stack`, `heap`, `input`) and ZERO C `mmap`/`malloc` overhead. -/
def execSlotFull
    (arena : NativeArena)
    (slot : ArenaSlot)
    (entryOff : Nat := 0)
    (initRegs : Array UInt64 := zeroRegs)
    (initCu : Int64 := 10000)
    (rodata : ByteArray := ByteArray.empty)
    (stack : ByteArray := ByteArray.empty)
    (heap : ByteArray := ByteArray.empty)
    (input : ByteArray := ByteArray.empty)
    (iters : Nat := 1) : IO NativeFullRunResult := do
  let (ec, (rs, (cuBits, (ns, (stOut, (hpOut, inOut)))))) ←
    rawArenaExecSlotFull arena slot.handle (← checkedEntryOff "Arena.execSlotFull" entryOff slot.codeSize)
      initRegs initCu.toUInt64 rodata stack heap input (← checkedIters "Arena.execSlotFull" iters)
  let haltPc := rs.getD 11 0xFFFFFFFFFFFFFFFF
  pure {
    exitCode := ec
    regs := trimRegs11 rs
    haltPc := haltPc
    cuLeft := Int64.ofUInt64 cuBits
    elapsedNs := ns
    stack := stOut
    heap := hpOut
    input := inOut
  }

/-- Execute pre-installed native code in the persistent arena with exact `.rodata` virtual base,
    optional built-in Solana syscall trampoline, and per-iteration resets selected by `dirtyMask`. -/
def execSlotSvm
    (arena : NativeArena)
    (slot : ArenaSlot)
    (entryOff : Nat := 0)
    (initRegs : Array UInt64 := zeroRegs)
    (initCu : Int64 := 10000)
    (rodata : ByteArray := ByteArray.empty)
    (rodataVaddr : UInt64 := 0x100000000)
    (stack : ByteArray := ByteArray.empty)
    (heap : ByteArray := ByteArray.empty)
    (input : ByteArray := ByteArray.empty)
    (enableSyscalls : Bool := true)
    (iters : Nat := 1)
    (dirtyMask : UInt32 := 7) : IO NativeRunResult := do
  let (ec, (rs, (cuBits, ns))) ←
    rawArenaExecSlotSvm arena slot.handle (← checkedEntryOff "Arena.execSlotSvm" entryOff slot.codeSize)
      initRegs initCu.toUInt64 rodata rodataVaddr stack heap input (if enableSyscalls then 1 else 0)
      dirtyMask (← checkedIters "Arena.execSlotSvm" iters)
  pure {
    exitCode := ec
    regs := rs
    cuLeft := Int64.ofUInt64 cuBits
    elapsedNs := ns
  }

/-- Execute pre-installed native code in the persistent arena with exact `.rodata` virtual base,
    optional built-in Solana syscall trampoline, and full writable guest-memory readback. -/
def execSlotSvmFull
    (arena : NativeArena)
    (slot : ArenaSlot)
    (entryOff : Nat := 0)
    (initRegs : Array UInt64 := zeroRegs)
    (initCu : Int64 := 10000)
    (rodata : ByteArray := ByteArray.empty)
    (rodataVaddr : UInt64 := 0x100000000)
    (stack : ByteArray := ByteArray.empty)
    (heap : ByteArray := ByteArray.empty)
    (input : ByteArray := ByteArray.empty)
    (enableSyscalls : Bool := true)
    (iters : Nat := 1) : IO NativeFullRunResult := do
  let (ec, (rs, (cuBits, (ns, (stOut, (hpOut, inOut)))))) ←
    rawArenaExecSlotSvmFull arena slot.handle (← checkedEntryOff "Arena.execSlotSvmFull" entryOff slot.codeSize)
      initRegs initCu.toUInt64 rodata rodataVaddr stack heap input (if enableSyscalls then 1 else 0)
      (← checkedIters "Arena.execSlotSvmFull" iters)
  let haltPc := rs.getD 11 0xFFFFFFFFFFFFFFFF
  pure {
    exitCode := ec
    regs := trimRegs11 rs
    haltPc := haltPc
    cuLeft := Int64.ofUInt64 cuBits
    elapsedNs := ns
    stack := stOut
    heap := hpOut
    input := inOut
  }

/-- True zero-allocation persistent arena execution using a caller-owned flat 112-byte unboxed
    `RawExecBuf` (`ByteArray`). When `ioBuf` is exclusively owned (`RC = 1`), C reads initial
    `r0..r10` and writes final `r0..r10`, `cu_rem`, `exit_code`, and `halt_pc` directly in-place
    via `lean_sarray_cptr` with ZERO `lean_box_uint64`s and ZERO nested `Prod` heap constructors. -/
def execSlotRawBuf
    (arena : NativeArena)
    (slot : ArenaSlot)
    (ioBuf : ByteArray)
    (entryOff : Nat := 0)
    (initCu : Int64 := 10000)
    (rodata : ByteArray := ByteArray.empty)
    (rodataVaddr : UInt64 := 0x100000000)
    (stack : ByteArray := ByteArray.empty)
    (heap : ByteArray := ByteArray.empty)
    (input : ByteArray := ByteArray.empty)
    (enableSyscalls : Bool := true)
    (dirtyMask : UInt32 := 7)
    (iters : Nat := 1) : IO ByteArray := do
  rawArenaExecSlotRawBuf arena slot.handle
    (← checkedEntryOff "Arena.execSlotRawBuf" entryOff slot.codeSize)
    ioBuf initCu.toUInt64 rodata rodataVaddr stack heap input
    (if enableSyscalls then 1 else 0) dirtyMask
    (← checkedIters "Arena.execSlotRawBuf" iters)

end Arena

end Trjitt.NativeExec
