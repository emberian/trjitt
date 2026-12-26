import Trjitt.AxiomGate
import Trjitt.FastByteSlab
import Trjitt.LegacyRegistry
import Trjitt.Sbpf
import Trjitt.SbpfSem

/-!
# Executable Formal sBPF Semantics Host Backend (`Trjitt.ExecSemHost`)

Exposes the authoritative Lean operational semantics (`Trjitt.Sbpf.runFuel`) directly behind
the `include/trjitt_host.h` C ABI (`TRJITT_HOST_FLAG_EXEC_SEMANTICS` / `SBPF_JIT_BACKEND=trjitt-sem`),
so real-world host test suites (including all 439 `solana-sbpf` conformance tests) execute directly
against the unmodified formal sBPF specification rather than native machine code:

1. **Verified Program Preparation (`trjitt_cabi_sem_prepare`):**
   - Resolves sBPF `v0..v2` `CALL_IMM` dual-registry entries via kernel-verified
     `Trjitt.LegacyRegistry.resolveLegacyCalls` (O(1) identity on `v3`).
   - Verifies `.text` with `Trjitt.Sbpf.verifyProgramWithConfig`, returning exact negative
     verifier rejection codes (`-1..-6`) matching native compilation 1:1.
2. **Authoritative Formal Execution (`trjitt_cabi_sem_exec`):**
   - Snapshots `TrjittNativeCtx` (`regs[0..10]`, `cu`, `rodata`, `stack`, `heap`, `input`,
     per-region writeability `*_wlen`, `rodata_vaddr`, and `ext_regions_ptr[0..ext_regions_count)`
     into `GuestMem.extRegions`) into `Sbpf.VmState`.
   - Executes **unmodified `Trjitt.Sbpf.runFuel`** via a chunked small-`Nat` fuel loop (proved
     equivalent to unbounded `Sbpf.runFuel` by `runFuel_chunk_continue`).
   - Bridges `.callSyscall hash` through `@[extern "trjitt_sem_host_syscall"]` to the host
     `ctx->syscall_trampoline(ctx)` callback: flushes registers, `cu`, and writable guest memory
     buffers back to live host buffers, runs the host builtin, and reloads updated registers,
     `cu`, exit status, and any mutated / COW-redirected memory regions.
   - Bridges pending copy-on-write (`TRJITT_EXT_REGION_COW`) store/load traps through the host
     callback and replays the trapping instruction with exact Agave CU accounting.
   - Writes final `regs[0..10]`, `cu`, `exit_code`, `halt_pc`, `fault_vaddr`, `fault_len`,
     `fault_kind`, and mutated writable guest memory back to `TrjittNativeCtx`.

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO `bv_decide`,
ZERO `native_decide`.
-/

namespace Trjitt.ExecSemHost

open Trjitt.Sbpf

/-! ## 1. Canonical Verifier Error Mapping & Program Preparation (`trjitt_cabi_sem_prepare`) -/

/-- Map `VerifyError` to stable negative C ABI error codes (`-1..-6`), matching `CAbiExports`. -/
def semVerifyErrorToCode : VerifyError → Int64
  | .emptyProgram             => -1
  | .unalignedText            => -1
  | .invalidOpcode _ _        => -2
  | .invalidEndianImm _ _     => -2
  | .divByZeroImm _           => -2
  | .shiftOverflowImm _ _     => -2
  | .invalidRegister _ _      => -3
  | .writeToR10 _             => -4
  | .unalignedStackBump _ _   => -4
  | .truncatedLddw _          => -5
  | .invalidLddwSecondSlot _  => -5
  | .jumpOutOfBounds _ _      => -6
  | .jumpIntoLddwMiddle _ _   => -6
  | .callOutOfBounds _ _      => -6
  | .invalidElf _             => -2

/-- Every `VerifyError` maps to a strictly negative signed 64-bit C ABI status code. -/
theorem semVerifyErrorToCode_lt_zero (e : VerifyError) :
    semVerifyErrorToCode e < 0 := by
  cases e <;> simp only [semVerifyErrorToCode] <;> decide

/-- Every `VerifyError` maps to a non-zero `UInt64` C ABI status word. -/
theorem semVerifyErrorToCode_ne_zero (e : VerifyError) :
    (semVerifyErrorToCode e).toUInt64 ≠ 0 := by
  cases e <;> simp only [semVerifyErrorToCode] <;> decide

/-- Resolve legacy `v0..v2` call registries and verify raw sBPF `.text` into a `VerifiedProgram`
    for direct execution via `Sbpf.runFuel`. Text whose calls are `resolved` already is taken as it is, as the native compilers take it.
    Returns `(0, prog)` on success or `(negativeStatusBits, default)` on rejection. -/
@[export trjitt_cabi_sem_prepare]
def prepareSemProgCAbi
    (code : ByteArray)
    (startPc : UInt64)
    (sbpfVer : UInt32)
    (textVaddr : UInt64)
    (maxCallDepth : UInt32)
    (stackFrameSize : UInt32)
    (enableStackFrameGaps : UInt8)
    (syscallKeys : ByteArray)
    (funcKeysAndPcs : ByteArray)
    (resolved : UInt8) :
    UInt64 × VerifiedProgram :=
  match Version.ofFlags sbpfVer with
  | none => (Int64.toUInt64 (-1), default)
  | some ver =>
    let text := if resolved != 0 then code else Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code
    let cfg : AgaveConfig := {
      textVaddr := textVaddr
      maxCallDepth := maxCallDepth.toNat
      stackFrameSize := if stackFrameSize == 0 then 4096 else stackFrameSize.toNat
      enableStackFrameGaps := enableStackFrameGaps != 0
    }
    match verifyProgramWithConfig ver text startPc.toNat cfg with
    | .ok prog => (0, prog)
    | .error e => (Int64.toUInt64 (semVerifyErrorToCode e), default)

/-- `prepareSemProgCAbi` returns status `0` iff `sbpfVer` is valid (`0..3`) and
    `verifyProgramWithConfig` accepts the bytecode with its calls resolved. -/
theorem prepareSemProgCAbi_ok_iff
    (code : ByteArray) (startPc : UInt64) (sbpfVer : UInt32)
    (textVaddr : UInt64) (maxCallDepth stackFrameSize : UInt32)
    (enableStackFrameGaps : UInt8) (syscallKeys funcKeysAndPcs : ByteArray) (resolved : UInt8) :
    (prepareSemProgCAbi code startPc sbpfVer textVaddr maxCallDepth stackFrameSize
      enableStackFrameGaps syscallKeys funcKeysAndPcs resolved).1 = 0 ↔
      ∃ ver prog,
        Version.ofFlags sbpfVer = some ver ∧
        verifyProgramWithConfig ver
          (if resolved != 0 then code else Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code)
          startPc.toNat
          { textVaddr := textVaddr
            maxCallDepth := maxCallDepth.toNat
            stackFrameSize := if stackFrameSize == 0 then 4096 else stackFrameSize.toNat
            enableStackFrameGaps := enableStackFrameGaps != 0 } = .ok prog := by
  unfold prepareSemProgCAbi
  cases hv : Version.ofFlags sbpfVer with
  | none =>
    simp only
    constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨_, _, h, _⟩; cases h
  | some ver =>
    simp only
    cases hp : verifyProgramWithConfig ver
        (if resolved != 0 then code else Trjitt.LegacyRegistry.resolveLegacyCalls ver syscallKeys funcKeysAndPcs code)
        startPc.toNat
        { textVaddr := textVaddr
          maxCallDepth := maxCallDepth.toNat
          stackFrameSize := if stackFrameSize == 0 then 4096 else stackFrameSize.toNat
          enableStackFrameGaps := enableStackFrameGaps != 0 } with
    | error e =>
      simp only
      constructor
      · intro h; exact absurd h (semVerifyErrorToCode_ne_zero e)
      · rintro ⟨ver', prog', h1, h2⟩
        cases h1
        rw [hp] at h2
        cases h2
    | ok prog =>
      simp only
      constructor
      · intro _; exact ⟨ver, prog, rfl, hp⟩
      · intro _; trivial

/-! ## 2. Verified Chunked `Sbpf.runFuel` Semantics Equivalence -/

/-- Unboxed small-`Nat` chunk size for executing `Sbpf.runFuel` with zero bignum overhead. -/
def defaultChunkFuel : Nat := 1000000

/-- Execute one chunk of unmodified formal sBPF operational semantics (`Sbpf.runFuel`). -/
@[inline] def runSemChunk (prog : VerifiedProgram) (fuel : Nat) (st : VmState) : StepOutcome :=
  Sbpf.runFuel prog defaultSyscallHandler fuel st

/-- `stepInsn` with `defaultSyscallHandler` can only halt `.outOfCompute` when `st.cu ≤ 0`
    (leaving `st'.cu = st.cu ≤ 0`). -/
theorem stepInsn_defaultSyscall_ooc_cu_le_zero
    (prog : VerifiedProgram) (st st' : VmState)
    (h : stepInsn prog defaultSyscallHandler st = .halt .outOfCompute st') :
    st'.cu ≤ 0 := by
  unfold stepInsn at h
  by_cases hcu : st.cu ≤ 0
  · simp only [hcu, ↓reduceIte] at h
    cases h
    exact hcu
  · simp only [hcu, ↓reduceIte] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i insn _
        cases insn <;> dsimp only at h
        · split at h <;> cases h
        · split at h <;> cases h
        · split at h <;> cases h
        · split at h <;> cases h
        · cases h
        · cases h
        · split at h <;> cases h
        · split at h <;> cases h
        · split at h <;> cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · split at h
          · cases h
          · split at h <;> cases h
        · simp only [defaultSyscallHandler] at h
          cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h <;> cases h
        · split at h <;> cases h

/-- **Chunked Fuel Continuation Soundness (`runFuel_chunk_continue`):**
    If `Sbpf.runFuel prog defaultSyscallHandler fuel st` halts with `.outOfCompute` while
    `st'.cu > 0`, that halt came strictly from chunk fuel exhaustion (never from a real CU
    exhaustion in `stepInsn`), so resuming `Sbpf.runFuel` from `st'` for `fuel'` steps produces
    the EXACT same `StepOutcome` as a single unbroken `Sbpf.runFuel` call of `fuel + fuel'` steps! -/
theorem runFuel_chunk_continue
    (prog : VerifiedProgram) :
    ∀ (fuel fuel' : Nat) (st st' : VmState),
      Sbpf.runFuel prog defaultSyscallHandler fuel st = .halt .outOfCompute st' →
      ¬ (st'.cu ≤ 0) →
      Sbpf.runFuel prog defaultSyscallHandler (fuel + fuel') st =
        Sbpf.runFuel prog defaultSyscallHandler fuel' st'
  | 0, fuel', st, st', h, _ => by
    simp only [Sbpf.runFuel, Nat.zero_add] at h ⊢
    cases h
    rfl
  | n + 1, fuel', st, st', h, hpos => by
    rw [Nat.succ_add]
    unfold Sbpf.runFuel at h
    conv => lhs; unfold Sbpf.runFuel
    cases hstep : stepInsn prog defaultSyscallHandler st with
    | halt c st₁ =>
      rw [hstep] at h
      cases h
      exact absurd (stepInsn_defaultSyscall_ooc_cu_le_zero prog st st' hstep) hpos
    | cont st₁ =>
      rw [hstep] at h
      dsimp only
      exact runFuel_chunk_continue prog n fuel' st₁ st' h hpos

/-! ## 3. Host `TrjittNativeCtx` Snapshot / Flush / Syscall Trampoline FFI Bridge -/

/-- Flat unboxed tuple transferred across C FFI (`trjitt_sem_load_ctx` / `trjitt_sem_host_syscall`):
    `(metaU64, (rodata, (stack, (heap, (input, (extMeta, extData))))))`.
    `metaU64` layout (17 `UInt64`s):
    - `[0..10]` : `ctx->regs[0..10]`
    - `[11]`    : `(uint64_t)ctx->cu`
    - `[12]`    : effective `rodata_vaddr` (`0` on v3, else `ctx->rodata_vaddr`)
    - `[13]`    : flags bitmask:
                  bit 0 = `stack_wlen > 0`, bit 1 = `heap_wlen > 0`, bit 2 = `input_wlen > 0`,
                  bit 3 = `syscall_trampoline != NULL`, bit 4 = any pending `TRJITT_EXT_REGION_COW`
    - `[14]`    : `(uint64_t)ctx->exit_code`
    - `[15]`    : `ctx->fault_vaddr`
    - `[16]`    : `ctx->fault_len | (ctx->fault_kind << 32)` -/
abbrev RawCtxSnapshot :=
  Array UInt64 × (ByteArray × (ByteArray × (ByteArray × (ByteArray × (Array UInt64 × Array ByteArray)))))

@[extern "trjitt_sem_load_ctx"]
private opaque rawSemLoadCtx (ctxPtr : UInt64) (lowerRodata : UInt8) : IO RawCtxSnapshot

@[extern "trjitt_sem_store_ctx"]
private opaque rawSemStoreCtx
    (ctxPtr : UInt64)
    (regs : @& Array UInt64)
    (cuBits : UInt64)
    (exitCode : UInt32)
    (haltPc : UInt64)
    (faultVaddr : UInt64)
    (faultLen : UInt32)
    (faultKind : UInt8)
    (stack : @& ByteArray)
    (heap : @& ByteArray)
    (input : @& ByteArray)
    (extData : @& Array ByteArray) : IO Unit

@[extern "trjitt_sem_host_syscall"]
private opaque rawSemHostSyscall
    (ctxPtr : UInt64)
    (syscallId : UInt32)
    (lowerRodata : UInt8)
    (regs : @& Array UInt64)
    (cuBits : UInt64)
    (faultVaddr : UInt64)
    (faultLen : UInt32)
    (faultKind : UInt8)
    (stack : @& ByteArray)
    (heap : @& ByteArray)
    (input : @& ByteArray)
    (extData : @& Array ByteArray) : IO (UInt64 × RawCtxSnapshot)

private structure DecodedHostSnap where
  regs          : Array UInt64
  cu            : Int64
  mem           : GuestMem
  hasTrampoline : Bool
  hasCow        : Bool
  exitCode      : UInt32
  faultVaddr    : UInt64
  faultLen      : UInt32
  faultKind     : UInt8

private def decodeRawSnapshot (raw : RawCtxSnapshot) : DecodedHostSnap :=
  let (metaU64, (rodata, (stack, (heap, (input, (extMeta, extData)))))) := raw
  let regs : Array UInt64 := Id.run do
    let mut rs := Array.mkEmpty 11
    for i in [0:11] do
      rs := rs.push (metaU64.getD i 0)
    return rs
  let cu := Int64.ofUInt64 (metaU64.getD 11 0)
  let roVaddr := metaU64.getD 12 0
  let flagsMask := metaU64.getD 13 0
  let exitCode := (metaU64.getD 14 0).toUInt32
  let faultVaddr := metaU64.getD 15 0
  let faultPacked := metaU64.getD 16 0
  let faultLen := (faultPacked &&& 0xFFFFFFFF).toUInt32
  let faultKind := ((faultPacked >>> 32) &&& 0xFF).toUInt8
  let exts : Array MemRegion := Id.run do
    let mut arr := Array.mkEmpty extData.size
    for i in [0:extData.size] do
      let vaddr := extMeta.getD (2 * i) 0
      let rflags := extMeta.getD (2 * i + 1) 0
      let writable := (rflags &&& 1) != 0
      arr := arr.push { vaddr, data := extData[i]!, writable }
    return arr
  {
    regs := regs
    cu := cu
    mem := {
      rodata := { vaddr := roVaddr, data := rodata, writable := false }
      stack  := { vaddr := 0x200000000, data := stack, writable := (flagsMask &&& 1) != 0 }
      heap   := { vaddr := 0x300000000, data := heap,  writable := (flagsMask &&& 2) != 0 }
      input  := { vaddr := 0x400000000, data := input, writable := (flagsMask &&& 4) != 0 }
      extRegions := exts
    }
    hasTrampoline := (flagsMask &&& 8) != 0
    hasCow        := (flagsMask &&& 16) != 0
    exitCode      := exitCode
    faultVaddr    := faultVaddr
    faultLen      := faultLen
    faultKind     := faultKind
  }

@[inline] private def extDataOfMem (m : GuestMem) : Array ByteArray :=
  m.extRegions.map (·.data)

private def flushState (ctxPtr : UInt64) (exitCode : UInt32) (haltPc : Nat) (st : VmState) : IO UInt64 := do
  rawSemStoreCtx ctxPtr st.regs st.cu.toUInt64 exitCode haltPc.toUInt64
    st.faultVaddr st.faultLen st.faultKind
    st.mem.stack.data st.mem.heap.data st.mem.input.data (extDataOfMem st.mem)
  pure exitCode.toUInt64

private partial def execSemLoop
    (prog : VerifiedProgram)
    (ctxPtr : UInt64)
    (lowerRo : UInt8)
    (hasTrampoline : Bool)
    (hasCow : Bool)
    (lastCowRetry : Option (Nat × UInt64 × UInt8))
    (st : VmState) : IO UInt64 := do
  match runSemChunk prog defaultChunkFuel st with
  | .cont st' =>
    execSemLoop prog ctxPtr lowerRo hasTrampoline hasCow lastCowRetry st'
  | .halt .outOfCompute st' =>
    if st'.cu > 0 then
      -- Chunk fuel expired while compute budget remains positive (see `runFuel_chunk_continue`).
      execSemLoop prog ctxPtr lowerRo hasTrampoline hasCow lastCowRetry st'
    else
      flushState ctxPtr ExitCode.outOfCompute.toUInt32 st'.pc st'
  | .halt .syscallAbort st' =>
    let insn? : Option Insn :=
      if h : st'.pc < prog.insns.size then prog.insns[st'.pc] else none
    match insn? with
    | some (.callSyscall hash) =>
      if !hasTrampoline then
        flushState ctxPtr ExitCode.syscallAbort.toUInt32 st'.pc st'
      else
        let (cbRcBits, rawSnap) ← rawSemHostSyscall ctxPtr hash lowerRo
          st'.regs st'.cu.toUInt64 0 0 0
          st'.mem.stack.data st'.mem.heap.data st'.mem.input.data (extDataOfMem st'.mem)
        let snap := decodeRawSnapshot rawSnap
        let cbRc := Int64.ofUInt64 cbRcBits
        if cbRc == 0 && snap.exitCode == 0 then
          let st'' : VmState := {
            st' with
            regs := snap.regs
            cu := snap.cu
            mem := snap.mem
            pc := st'.pc + 1
            faultVaddr := 0
            faultLen := 0
            faultKind := 0
          }
          execSemLoop prog ctxPtr lowerRo snap.hasTrampoline snap.hasCow none st''
        else
          let ec : UInt32 :=
            if snap.exitCode != 0 then snap.exitCode else ExitCode.syscallAbort.toUInt32
          let stFinal : VmState := {
            st' with
            regs := snap.regs
            cu := snap.cu
            mem := snap.mem
            faultVaddr := snap.faultVaddr
            faultLen := snap.faultLen
            faultKind := snap.faultKind
          }
          flushState ctxPtr ec st'.pc stFinal
    | _ =>
      flushState ctxPtr ExitCode.syscallAbort.toUInt32 st'.pc st'
  | .halt .accessViolation st' =>
    let retryKey := (st'.pc, st'.faultVaddr, st'.faultKind)
    let canCowRetry :=
      hasTrampoline && hasCow &&
      (st'.faultKind == FAULT_STORE_AV || st'.faultKind == FAULT_LOAD_AV) &&
      st'.faultLen > 0 &&
      lastCowRetry != some retryKey
    if canCowRetry then
      let (cbRcBits, rawSnap) ← rawSemHostSyscall ctxPtr 0 lowerRo
        st'.regs st'.cu.toUInt64 st'.faultVaddr st'.faultLen st'.faultKind
        st'.mem.stack.data st'.mem.heap.data st'.mem.input.data (extDataOfMem st'.mem)
      let snap := decodeRawSnapshot rawSnap
      let cbRc := Int64.ofUInt64 cbRcBits
      if cbRc == 0 && snap.exitCode == 0 then
        -- Host COW handler succeeded and updated the mapping: refund the 1 CU charged by
        -- the aborted attempt so re-executing `st'.pc` charges exact 1 CU net.
        let st'' : VmState := {
          st' with
          regs := snap.regs
          cu := snap.cu + 1
          mem := snap.mem
          faultVaddr := 0
          faultLen := 0
          faultKind := 0
        }
        execSemLoop prog ctxPtr lowerRo snap.hasTrampoline snap.hasCow (some retryKey) st''
      else
        let ec : UInt32 :=
          if snap.exitCode != 0 then snap.exitCode else ExitCode.accessViolation.toUInt32
        let stFinal : VmState := {
          st' with
          regs := snap.regs
          cu := snap.cu
          mem := snap.mem
          faultVaddr := st'.faultVaddr
          faultLen := st'.faultLen
          faultKind := st'.faultKind
        }
        flushState ctxPtr ec st'.pc stFinal
    else
      flushState ctxPtr ExitCode.accessViolation.toUInt32 st'.pc st'
  | .halt code st' =>
    flushState ctxPtr code.toUInt32 st'.pc st'

/-- Execute a prepared `VerifiedProgram` directly through formal `Trjitt.Sbpf.runFuel` against
    a live `TrjittNativeCtx *` (`ctxPtr`), synchronizing registers, CU meter, fault descriptors,
    guest memory regions (`stack`/`heap`/`input`/`extRegions`), and host `syscall_trampoline`
    callbacks. Returns `ctx->exit_code`. -/
@[export trjitt_cabi_sem_exec]
def execSemProgCAbi (prog : VerifiedProgram) (ctxPtr : UInt64) : IO UInt64 := do
  let lowerRo : UInt8 := if prog.version.lowerRodataVaddr then 1 else 0
  let rawSnap ← rawSemLoadCtx ctxPtr lowerRo
  let snap := decodeRawSnapshot rawSnap
  let initVm : VmState := {
    regs := snap.regs
    pc := prog.entryPc
    cu := snap.cu
    frames := #[]
    mem := snap.mem
  }
  execSemLoop prog ctxPtr lowerRo snap.hasTrampoline snap.hasCow none initVm

/-- Resume a prepared `VerifiedProgram` directly through formal `Trjitt.Sbpf.runFuel` from an
    arbitrary `(resumePc, frames)` call-stack state (`framesBuf`: `depth` packed frames of
    6 little-endian `UInt64`s `[returnPc, savedR6, savedR7, savedR8, savedR9, savedR10]`,
    outermost first matching `VmState.frames`). -/
@[export trjitt_cabi_sem_resume]
def execSemResumeCAbi (prog : VerifiedProgram) (ctxPtr : UInt64) (resumePc : UInt64)
    (framesBuf : ByteArray) : IO UInt64 := do
  let lowerRo : UInt8 := if prog.version.lowerRodataVaddr then 1 else 0
  let rawSnap ← rawSemLoadCtx ctxPtr lowerRo
  let snap := decodeRawSnapshot rawSnap
  let rd64 (off : Nat) : UInt64 :=
    (List.range 8).foldl (fun acc j => acc ||| ((framesBuf.get! (off + j)).toUInt64 <<< (8 * j).toUInt64)) 0
  let nFrames := framesBuf.size / 48
  let frames : Array CallFrame := Id.run do
    let mut fs := Array.mkEmpty nFrames
    for i in [0:nFrames] do
      let base := 48 * i
      fs := fs.push {
        returnPc := (rd64 base).toNat
        savedR6  := rd64 (base + 8)
        savedR7  := rd64 (base + 16)
        savedR8  := rd64 (base + 24)
        savedR9  := rd64 (base + 32)
        savedR10 := rd64 (base + 40)
      }
    return fs
  let initVm : VmState := {
    regs := snap.regs
    pc := resumePc.toNat
    cu := snap.cu
    frames := frames
    mem := snap.mem
  }
  execSemLoop prog ctxPtr lowerRo snap.hasTrampoline snap.hasCow none initVm

#trjitt_verify_axioms semVerifyErrorToCode_lt_zero
#trjitt_verify_axioms semVerifyErrorToCode_ne_zero
#trjitt_verify_axioms prepareSemProgCAbi_ok_iff
#trjitt_verify_axioms stepInsn_defaultSyscall_ooc_cu_le_zero
#trjitt_verify_axioms runFuel_chunk_continue

end Trjitt.ExecSemHost
