-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindCheck
import Trjitt.SvmSyscalls

/-!
# What the runtime's system calls read and write

`builtinSpec` is about `solanaBuiltinSyscallHandler`; `KindObeys.lean` proves that the handler keeps to it. A log reads what it prints, though
the handler's answer does not depend on it: the host prints the bytes that are there.
-/

namespace Trjitt.Decompile.Kind
open Sbpf SvmSyscalls

def builtinReads (h : UInt32) : Option (List Part) :=
  if h == SYS_ABORT || h == SYS_SOL_LOG_64 || h == SYS_SOL_LOG_COMPUTE_UNITS || h == SYS_SOL_MEMSET || h == SYS_SOL_GET_STACK_HEIGHT || h == SYS_SOL_GET_RETURN_DATA ||
    h == SYS_SOL_GET_RENT_SYSVAR || h == SYS_SOL_GET_CLOCK_SYSVAR then some []
  else if h == SYS_SOL_PANIC || h == SYS_SOL_LOG || h == SYS_SOL_SET_RETURN_DATA then some [.upTo 1 2]
  else if h == SYS_SOL_MEMCPY || h == SYS_SOL_MEMMOVE then some [.upTo 2 3]
  else if h == SYS_SOL_MEMCMP then some [.upTo 1 3, .upTo 2 3]
  else if h == SYS_SOL_LOG_PUBKEY || h == SYS_SOL_GET_SYSVAR then some [.fixed 1 32]
  else if h == SYS_SOL_LOG_DATA || h == SYS_SOL_SHA256 then some [.table 1 2, .slices 1 2]
  else if h == SYS_SOL_CREATE_PROGRAM_ADDRESS || h == SYS_SOL_TRY_FIND_PROGRAM_ADDRESS then some [.table 1 2, .slices 1 2, .fixed 3 32]
  else none

/-- The two derivations write a digest at `r4`: it must not be longer than 32 bytes (`SyscallCfg.crypto` may be any function). -/
def builtinWrites (h : UInt32) : Option (List Part) :=
  if h == SYS_ABORT || h == SYS_SOL_PANIC || h == SYS_SOL_LOG || h == SYS_SOL_LOG_64 || h == SYS_SOL_LOG_COMPUTE_UNITS || h == SYS_SOL_LOG_PUBKEY || h == SYS_SOL_LOG_DATA ||
    h == SYS_SOL_GET_STACK_HEIGHT || h == SYS_SOL_SET_RETURN_DATA then some []
  else if h == SYS_SOL_MEMCPY || h == SYS_SOL_MEMMOVE || h == SYS_SOL_MEMSET then some [.upTo 1 3]
  else if h == SYS_SOL_MEMCMP then some [.fixed 4 4]
  else if h == SYS_SOL_GET_RETURN_DATA then some [.upTo 1 2, .fixed 3 32]
  else if h == SYS_SOL_SHA256 then some [.fixed 3 32]
  else if h == SYS_SOL_GET_RENT_SYSVAR then some [.fixed 1 24]
  else if h == SYS_SOL_GET_CLOCK_SYSVAR then some [.fixed 1 40]
  else if h == SYS_SOL_GET_SYSVAR then some [.upTo 2 4]
  else if h == SYS_SOL_CREATE_PROGRAM_ADDRESS then some [.fixed 4 32]
  else if h == SYS_SOL_TRY_FIND_PROGRAM_ADDRESS then some [.fixed 4 32, .fixed 5 1]
  else none

/-- A call that prints its arguments looks at them. -/
def builtinArgs (h : UInt32) : Nat :=
  if h == SYS_ABORT || h == SYS_SOL_LOG_COMPUTE_UNITS || h == SYS_SOL_GET_STACK_HEIGHT then 0
  else if h == SYS_SOL_LOG_PUBKEY || h == SYS_SOL_GET_RENT_SYSVAR || h == SYS_SOL_GET_CLOCK_SYSVAR then 1
  else if h == SYS_SOL_LOG || h == SYS_SOL_LOG_DATA || h == SYS_SOL_SET_RETURN_DATA then 2
  else if h == SYS_SOL_MEMCPY || h == SYS_SOL_MEMMOVE || h == SYS_SOL_MEMSET || h == SYS_SOL_SHA256 || h == SYS_SOL_GET_RETURN_DATA then 3
  else if h == SYS_SOL_MEMCMP || h == SYS_SOL_GET_SYSVAR || h == SYS_SOL_CREATE_PROGRAM_ADDRESS then 4
  else 5

/-- What the runtime's built-in system calls read and write at most. -/
def builtinSpec : CallSpec := ⟨builtinReads, builtinWrites, builtinArgs⟩

end Trjitt.Decompile.Kind
