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
  multi-iteration benchmarks, plus full writable guest-memory readback (`execNativeFull`).
-/

namespace Trjitt.NativeExec

inductive HostArch where
  | arm64
  | x86_64
  | unknown
  deriving Repr, DecidableEq, Inhabited

@[extern "trjitt_host_arch"]
private opaque rawHostArch : BaseIO UInt32

def hostArch : IO HostArch := do
  match (← rawHostArch) with
  | 1 => pure .arm64
  | 2 => pure .x86_64
  | _ => pure .unknown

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

structure NativeRunResult where
  exitCode  : UInt32
  regs      : Array UInt64
  cuLeft    : Int64
  elapsedNs : UInt64
  deriving Repr

structure NativeFullRunResult where
  exitCode  : UInt32
  regs      : Array UInt64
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
    rawExecNative code entryOff.toUInt64 initRegs initCu.toUInt64 rodata stack heap input iters.toUInt64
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
    rawExecNativeFull code entryOff.toUInt64 initRegs initCu.toUInt64 rodata stack heap input iters.toUInt64
  pure {
    exitCode := ec
    regs := rs
    cuLeft := Int64.ofUInt64 cuBits
    elapsedNs := ns
    stack := stOut
    heap := hpOut
    input := inOut
  }

end Trjitt.NativeExec
