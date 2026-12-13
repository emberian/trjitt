/-!
# W^X + I-Cache Coherent Native JIT Execution Bridge (`Trjitt.NativeExec`)

Thin Lean 4 FFI bindings to `ffi/trjitt_ffi.c`, allowing `ByteArray` machine code emitted by
kernel-verified Lean JIT functions to execute natively in-process under strict W^X permissions
(`MAP_JIT` + `pthread_jit_write_protect_np` + `sys_icache_invalidate` on Apple Silicon;
`mmap(RW)` → `mprotect(RX)` + `__builtin___clear_cache` on Linux).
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

structure NativeRunResult where
  exitCode  : UInt32
  regs      : Array UInt64
  cuLeft    : Int64
  elapsedNs : UInt64
  deriving Repr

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

end Trjitt.NativeExec
