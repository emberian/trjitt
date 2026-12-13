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
    (initRegs : Array UInt64 := Array.replicate 11 0)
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
    (initRegs : Array UInt64 := Array.replicate 11 0)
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
    (initRegs : Array UInt64 := Array.replicate 11 0)
    (initCu : Int64 := 10000)
    (rodata : ByteArray := ByteArray.empty)
    (stack : ByteArray := ByteArray.empty)
    (heap : ByteArray := ByteArray.empty)
    (input : ByteArray := ByteArray.empty)
    (iters : Nat := 1) : IO NativeFullRunResult := do
  let (ec, (rs, (cuBits, (ns, (stOut, (hpOut, inOut)))))) ←
    rawExecNativeFull code (← checkedEntryOff "execNativeFull" entryOff code.size) initRegs initCu.toUInt64
      rodata stack heap input (← checkedIters "execNativeFull" iters)
  pure {
    exitCode := ec
    regs := rs.extract 0 11
    haltPc := rs.getD 11 0xFFFFFFFFFFFFFFFF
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
    (initRegs : Array UInt64 := Array.replicate 11 0)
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
    (initRegs : Array UInt64 := Array.replicate 11 0)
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
  pure {
    exitCode := ec
    regs := rs.extract 0 11
    haltPc := rs.getD 11 0xFFFFFFFFFFFFFFFF
    cuLeft := Int64.ofUInt64 cuBits
    elapsedNs := ns
    stack := stOut
    heap := hpOut
    input := inOut
  }

/-! ## Zero-Alloc Persistent W^X Native Arena (`NativeArena`) -/

private opaque NativeArenaPointed : NonemptyType

/-- Persistent W^X code arena + contiguous LA48-verified guest memory slab backed by a C finalizer.
    Allows compiling once via `Arena.installCode` and executing arbitrarily many transactions via
    `Arena.execSlot` with `0` `mmap`s, `0` `mprotect`s, `0` I-cache flushes, and `0` `malloc`/`free`s.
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

/-- Execute pre-installed native code at `slot + entryOff` with ZERO `mmap`s, ZERO `mprotect`s,
    ZERO I-cache flushes, and ZERO `malloc`/`free` calls (all guest regions reset per iteration). -/
def execSlot
    (arena : NativeArena)
    (slot : ArenaSlot)
    (entryOff : Nat := 0)
    (initRegs : Array UInt64 := Array.replicate 11 0)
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
    (initRegs : Array UInt64 := Array.replicate 11 0)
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
    readback (`stack`, `heap`, `input`) and ZERO per-transaction `mmap`/`malloc` overhead. -/
def execSlotFull
    (arena : NativeArena)
    (slot : ArenaSlot)
    (entryOff : Nat := 0)
    (initRegs : Array UInt64 := Array.replicate 11 0)
    (initCu : Int64 := 10000)
    (rodata : ByteArray := ByteArray.empty)
    (stack : ByteArray := ByteArray.empty)
    (heap : ByteArray := ByteArray.empty)
    (input : ByteArray := ByteArray.empty)
    (iters : Nat := 1) : IO NativeFullRunResult := do
  let (ec, (rs, (cuBits, (ns, (stOut, (hpOut, inOut)))))) ←
    rawArenaExecSlotFull arena slot.handle (← checkedEntryOff "Arena.execSlotFull" entryOff slot.codeSize)
      initRegs initCu.toUInt64 rodata stack heap input (← checkedIters "Arena.execSlotFull" iters)
  pure {
    exitCode := ec
    regs := rs.extract 0 11
    haltPc := rs.getD 11 0xFFFFFFFFFFFFFFFF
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
    (initRegs : Array UInt64 := Array.replicate 11 0)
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
    (initRegs : Array UInt64 := Array.replicate 11 0)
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
  pure {
    exitCode := ec
    regs := rs.extract 0 11
    haltPc := rs.getD 11 0xFFFFFFFFFFFFFFFF
    cuLeft := Int64.ofUInt64 cuBits
    elapsedNs := ns
    stack := stOut
    heap := hpOut
    input := inOut
  }

end Arena

end Trjitt.NativeExec
