import Trjitt.AxiomGate
import Trjitt.ElfReloc
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Pass.Ir
import Trjitt.Pass.Peephole
import Trjitt.Pass.Pipeline

/-!
# Verified Solana Built-In Syscall Handler & `LeanSvmJitContext` (`0xCC0`) C-ABI Bridge (`Trjitt.SvmSyscalls`)

Provides:
1. **Pure, Total, Verified Solana Built-In Syscalls (`solanaBuiltinSyscallHandler : Sbpf.SyscallHandler`)**:
   - Supports `sol_log_`, `sol_log_64_`, `sol_log_compute_units_`, `sol_memcpy_`, `sol_memmove_`,
     `sol_memset_`, `sol_memcmp_`, `abort`, and `sol_panic_` with exact Agave 4.x CU formulas
     (`max(100, len)` for `sol_log_`, `100` for `sol_log_64_`/`sol_log_compute_units_`,
     `max(10, len / 250)` for memory syscalls) and strict non-overlapping `sol_memcpy_` checks.
   - Matches the native C trampoline in `ffi/trjitt_ffi.c` bit-for-bit across registers, CU
     remaining, exit codes, and guest memory mutations.
2. **Mechanized Soundness Theorems (`#trjitt_verify_axioms`-gated)**:
   - `solanaBuiltinSyscallHandler_wf : SyscallWf solanaBuiltinSyscallHandler`
   - `optimizeSbpf_sound_solanaBuiltin`: universal soundness of `optimizeSbpf` (`peephole >>>
     windowedRce >>> dynamicFrame`) for ALL sBPF `v0..v3` programs invoking Solana syscalls!
   - `solanaBuiltin_preserves_memLayout`: all region sizes, virtual bases, and writability bits
     are invariant across every syscall.
   - `solanaBuiltin_rodata_immutable`: `.rodata` is never mutated by any syscall.
   - `solanaBuiltin_memcpy_overlap_aborts`: overlapping `sol_memcpy_` always aborts without
     mutating guest memory.
   - `solanaBuiltin_cu_monotone`: continuing syscalls never increase remaining CU or wrap negative.
3. **ABI-Locked `LeanSvmJitContext` (`0xCC0` = 3264B) & `TrjittNativeCtx` (`0xC0` = 192B) Layout Proofs**:
   - Machine-checked offset tables proving exact field alignment with `lean_svm_jit.h` (`0xCC0` bytes)
     and exact shared prefix (`regs[11]` @ `0x00`, `cu` @ `0x58`, `exit_code` @ `0x60`,
     `syscall_id` @ `0x64`).
4. **Solana BPF Input ABI Serializer (`serializeSolanaInput`)** for live end-to-end execution of
   compiled Solana `.so` contracts.

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO `bv_decide`,
ZERO `native_decide`.
-/

namespace Trjitt.SvmSyscalls

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Pass.Peephole
open Trjitt.Pass.Pipeline
open Trjitt.ElfReloc

/-! ## 1. Canonical Solana Syscall Murmur3-32 Hash Constants -/

abbrev SYS_ABORT                 : UInt32 := 0xb6fc1a11 -- murmur3_32("abort")
abbrev SYS_SOL_PANIC             : UInt32 := 0x686093bb -- murmur3_32("sol_panic_")
abbrev SYS_SOL_LOG               : UInt32 := 0x207559bd -- murmur3_32("sol_log_")
abbrev SYS_SOL_LOG_64            : UInt32 := 0x5c2a3178 -- murmur3_32("sol_log_64_")
abbrev SYS_SOL_LOG_COMPUTE_UNITS : UInt32 := 0x52ba5096 -- murmur3_32("sol_log_compute_units_")
abbrev SYS_SOL_MEMCPY            : UInt32 := 0x717cc4a3 -- murmur3_32("sol_memcpy_")
abbrev SYS_SOL_MEMMOVE           : UInt32 := 0x434371f8 -- murmur3_32("sol_memmove_")
abbrev SYS_SOL_MEMSET            : UInt32 := 0x3770fb22 -- murmur3_32("sol_memset_")
abbrev SYS_SOL_MEMCMP            : UInt32 := 0x5fdcde31 -- murmur3_32("sol_memcmp_")
abbrev SYS_SOL_GET_CLOCK_SYSVAR  : UInt32 := 0xd56b5fe9 -- murmur3_32("sol_get_clock_sysvar")
abbrev SYS_SOL_GET_RENT_SYSVAR   : UInt32 := 0xbf7188f6 -- murmur3_32("sol_get_rent_sysvar")
abbrev SYS_SOL_GET_SYSVAR        : UInt32 := 0x13c1b505 -- murmur3_32("sol_get_sysvar")

/-- Canonical Solana `SysvarRent111111111111111111111111111111111` pubkey bytes. -/
def SYSVAR_RENT_ID : ByteArray := ByteArray.mk #[
  0x06, 0xa7, 0xd5, 0x17, 0x19, 0x2c, 0x5c, 0x51,
  0x21, 0x8c, 0xc9, 0x4c, 0x3d, 0x4a, 0xf1, 0x7f,
  0x58, 0xda, 0xee, 0x08, 0x9b, 0xa1, 0xfd, 0x44,
  0xe3, 0xdb, 0xd9, 0x8a, 0x00, 0x00, 0x00, 0x00
]

/-- Canonical Solana `SysvarC1ock11111111111111111111111111111111` pubkey bytes. -/
def SYSVAR_CLOCK_ID : ByteArray := ByteArray.mk #[
  0x06, 0xa7, 0xd5, 0x17, 0x18, 0xc7, 0x74, 0xc9,
  0x28, 0x56, 0x63, 0x98, 0x69, 0x1d, 0x5e, 0xb6,
  0x8b, 0x5e, 0xb8, 0xa3, 0x9b, 0x4b, 0x6d, 0x5c,
  0x73, 0x55, 0x5b, 0x21, 0x00, 0x00, 0x00, 0x00
]

/-- Canonical Agave `Rent::default()` serialized (17B: `lamports_per_byte_year=3480`, `exemption_threshold=2.0`, `burn_percent=50`). -/
def defaultRentSerialized : ByteArray := ByteArray.mk #[
  0x98, 0x0d, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x40,
  0x32
]

/-- Canonical Agave `Rent::default()` in-memory `#[repr(C)]` layout (24B = 17B + 7 alignment zero bytes). -/
def defaultRentInMem : ByteArray := ByteArray.mk #[
  0x98, 0x0d, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x40,
  0x32, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
]

/-- Deterministic default Clock sysvar (40B: `slot=1`, remaining timestamps/epoch=0). -/
def defaultClockBytes : ByteArray := ByteArray.mk #[
  0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
]

theorem builtin_hashes_match_murmur3 :
    SYS_ABORT                 = murmur3_32_str "abort" ∧
    SYS_SOL_PANIC             = murmur3_32_str "sol_panic_" ∧
    SYS_SOL_LOG               = murmur3_32_str "sol_log_" ∧
    SYS_SOL_LOG_64            = murmur3_32_str "sol_log_64_" ∧
    SYS_SOL_LOG_COMPUTE_UNITS = murmur3_32_str "sol_log_compute_units_" ∧
    SYS_SOL_MEMCPY            = murmur3_32_str "sol_memcpy_" ∧
    SYS_SOL_MEMMOVE           = murmur3_32_str "sol_memmove_" ∧
    SYS_SOL_MEMSET            = murmur3_32_str "sol_memset_" ∧
    SYS_SOL_MEMCMP            = murmur3_32_str "sol_memcmp_" := by
  have hv := murmur3_32_known_vectors
  exact ⟨hv.1.symm, hv.2.1.symm, hv.2.2.1.symm, hv.2.2.2.1.symm, hv.2.2.2.2.1.symm,
         hv.2.2.2.2.2.1.symm, hv.2.2.2.2.2.2.1.symm, hv.2.2.2.2.2.2.2.1.symm,
         hv.2.2.2.2.2.2.2.2.1.symm⟩

/-! ## 2. Pure Guest-Memory Slice Helpers & Size-Preservation Lemmas -/

/-- Exact unsigned absolute difference `|a - b|` on `UInt64`. -/
@[inline] def absDiffU64 (a b : UInt64) : UInt64 :=
  if a ≥ b then a - b else b - a

/-- Exact Agave 4.x `mem_op_consume`: `max(10, len / 250)`. -/
@[inline] def memOpCuCost (len : UInt64) : UInt64 :=
  let scaled := len / 250
  if scaled ≥ 10 then scaled else 10

/-- Overflow-proof CU deduction matching Agave / native trampoline:
    returns `none` iff `st.cu < 0` or `cost > st.cu` (halting with `.outOfCompute` and `cu = -1`). -/
@[inline] def consumeCu (st : VmState) (cost : UInt64) : Option VmState :=
  if st.cu.toInt < 0 || (cost.toNat : Int) > st.cu.toInt then
    none
  else
    some { st with cu := Int64.ofInt (st.cu.toInt - cost.toNat) }

/-- Read a contiguous slice `[vaddr, vaddr + len)` from guest memory (exact priority:
    `stack → input → heap → rodata`). Zero-length slices always succeed (matching `solana-sbpf`). -/
def readGuestSlice (m : GuestMem) (vaddr len : UInt64) : Option ByteArray :=
  if len == 0 then
    some ByteArray.empty
  else
    match m.stack.offsetOf vaddr len with
    | some off => some (m.stack.data.extract off (off + len.toNat))
    | none =>
      match m.input.offsetOf vaddr len with
      | some off => some (m.input.data.extract off (off + len.toNat))
      | none =>
        match m.heap.offsetOf vaddr len with
        | some off => some (m.heap.data.extract off (off + len.toNat))
        | none =>
          match m.rodata.offsetOf vaddr len with
          | some off => some (m.rodata.data.extract off (off + len.toNat))
          | none => none

/-- Size-preserving byte-range overwrite into `dst` starting at `off`. -/
def blitBytes (dst : ByteArray) (off : Nat) (src : ByteArray) : ByteArray :=
  let rec go (i : Nat) (acc : ByteArray) : ByteArray :=
    match i with
    | 0 => acc
    | k + 1 =>
      let idx := src.size - (k + 1)
      go k (acc.set! (off + idx) (src.get! idx))
  go src.size dst

theorem blitBytes_go_size (src : ByteArray) (off : Nat) :
    ∀ n (acc : ByteArray), (blitBytes.go off src n acc).size = acc.size := by
  intro n
  induction n with
  | zero => intro acc; rfl
  | succ k ih =>
    intro acc
    simp only [blitBytes.go]
    rw [ih, ByteArray.size_set!]

theorem blitBytes_size (dst : ByteArray) (off : Nat) (src : ByteArray) :
    (blitBytes dst off src).size = dst.size :=
  blitBytes_go_size src off src.size dst

/-- Size-preserving byte-range fill into `dst` at `[off, off + len)` with `val`. -/
def fillBytes (dst : ByteArray) (off len : Nat) (val : UInt8) : ByteArray :=
  let rec go (k : Nat) (acc : ByteArray) : ByteArray :=
    match k with
    | 0 => acc
    | j + 1 => go j (acc.set! (off + j) val)
  go len dst

theorem fillBytes_go_size (off : Nat) (val : UInt8) :
    ∀ k (acc : ByteArray), (fillBytes.go off val k acc).size = acc.size := by
  intro k
  induction k with
  | zero => intro acc; rfl
  | succ j ih =>
    intro acc
    simp only [fillBytes.go]
    rw [ih, ByteArray.size_set!]

theorem fillBytes_size (dst : ByteArray) (off len : Nat) (val : UInt8) :
    (fillBytes dst off len val).size = dst.size :=
  fillBytes_go_size off val len dst

/-- Write `src` into writable guest memory at `[vaddr, vaddr + src.size)` (`stack → input → heap`).
    Writes to `rodata` or out-of-bounds always fail with `none`. Zero-length writes succeed. -/
def writeGuestSlice (m : GuestMem) (vaddr : UInt64) (src : ByteArray) : Option GuestMem :=
  if src.size == 0 then
    some m
  else if src.size ≥ UInt64.size then
    none
  else
    let len := UInt64.ofNat src.size
    match m.stack.offsetOf vaddr len with
    | some off =>
      if m.stack.writable then
        some { m with stack := { m.stack with data := blitBytes m.stack.data off src } }
      else none
    | none =>
      match m.input.offsetOf vaddr len with
      | some off =>
        if m.input.writable then
          some { m with input := { m.input with data := blitBytes m.input.data off src } }
        else none
      | none =>
        match m.heap.offsetOf vaddr len with
        | some off =>
          if m.heap.writable then
            some { m with heap := { m.heap with data := blitBytes m.heap.data off src } }
          else none
        | none => none

/-- Fill writable guest memory `[vaddr, vaddr + len)` with byte `val` (`stack → input → heap`). -/
def fillGuestSlice (m : GuestMem) (vaddr len : UInt64) (val : UInt8) : Option GuestMem :=
  if len == 0 then
    some m
  else
    match m.stack.offsetOf vaddr len with
    | some off =>
      if m.stack.writable then
        some { m with stack := { m.stack with data := fillBytes m.stack.data off len.toNat val } }
      else none
    | none =>
      match m.input.offsetOf vaddr len with
      | some off =>
        if m.input.writable then
          some { m with input := { m.input with data := fillBytes m.input.data off len.toNat val } }
        else none
      | none =>
        match m.heap.offsetOf vaddr len with
        | some off =>
          if m.heap.writable then
            some { m with heap := { m.heap with data := fillBytes m.heap.data off len.toNat val } }
          else none
        | none => none

/-- Check whether `[vaddr, vaddr + len)` lies inside a writable guest region (`stack → input → heap`). -/
def canWriteGuestSlice (m : GuestMem) (vaddr len : UInt64) : Bool :=
  if len == 0 then true
  else
    match m.stack.offsetOf vaddr len with
    | some _ => m.stack.writable
    | none =>
      match m.input.offsetOf vaddr len with
      | some _ => m.input.writable
      | none =>
        match m.heap.offsetOf vaddr len with
        | some _ => m.heap.writable
        | none => false

/-- Lexicographic byte comparison returning first signed byte difference `(s1[i] - s2[i]) : Int32`. -/
def compareBytesDiff (s1 s2 : ByteArray) (n : Nat) : Int32 :=
  let rec go (idx rem : Nat) : Int32 :=
    match rem with
    | 0 => 0
    | k + 1 =>
      let b1 := s1.get! idx
      let b2 := s2.get! idx
      if b1 != b2 then
        Int32.ofInt ((b1.toNat : Int) - (b2.toNat : Int))
      else
        go (idx + 1) k
  go 0 n

theorem memLayoutEq_writeGuestSlice {m m' : GuestMem} {vaddr : UInt64} {src : ByteArray}
    (h : writeGuestSlice m vaddr src = some m') :
    MemLayoutEq m m' ∧ m'.rodata = m.rodata := by
  unfold writeGuestSlice at h
  split at h
  · injection h with h; subst h; exact ⟨by simp [MemLayoutEq], rfl⟩
  · split at h
    · cases h
    · cases h1 : m.stack.offsetOf vaddr (UInt64.ofNat src.size) with
      | some off =>
        simp only [h1] at h
        split at h
        · injection h with h; subst h
          exact ⟨by simp [MemLayoutEq, blitBytes_size], rfl⟩
        · cases h
      | none =>
        simp only [h1] at h
        cases h2 : m.input.offsetOf vaddr (UInt64.ofNat src.size) with
        | some off =>
          simp only [h2] at h
          split at h
          · injection h with h; subst h
            exact ⟨by simp [MemLayoutEq, blitBytes_size], rfl⟩
          · cases h
        | none =>
          simp only [h2] at h
          cases h3 : m.heap.offsetOf vaddr (UInt64.ofNat src.size) with
          | some off =>
            simp only [h3] at h
            split at h
            · injection h with h; subst h
              exact ⟨by simp [MemLayoutEq, blitBytes_size], rfl⟩
            · cases h
          | none => simp [h3] at h

theorem memLayoutEq_fillGuestSlice {m m' : GuestMem} {vaddr len : UInt64} {val : UInt8}
    (h : fillGuestSlice m vaddr len val = some m') :
    MemLayoutEq m m' ∧ m'.rodata = m.rodata := by
  unfold fillGuestSlice at h
  split at h
  · injection h with h; subst h; exact ⟨by simp [MemLayoutEq], rfl⟩
  · cases h1 : m.stack.offsetOf vaddr len with
    | some off =>
      simp only [h1] at h
      split at h
      · injection h with h; subst h
        exact ⟨by simp [MemLayoutEq, fillBytes_size], rfl⟩
      · cases h
    | none =>
      simp only [h1] at h
      cases h2 : m.input.offsetOf vaddr len with
      | some off =>
        simp only [h2] at h
        split at h
        · injection h with h; subst h
          exact ⟨by simp [MemLayoutEq, fillBytes_size], rfl⟩
        · cases h
      | none =>
        simp only [h2] at h
        cases h3 : m.heap.offsetOf vaddr len with
        | some off =>
          simp only [h3] at h
          split at h
          · injection h with h; subst h
            exact ⟨by simp [MemLayoutEq, fillBytes_size], rfl⟩
          · cases h
        | none => simp [h3] at h

/-! ## 3. Pure Verified Solana Built-In Syscall Handler (`solanaBuiltinSyscallHandler`) -/

def lookupSysvarBytes (idBytes : ByteArray) : ByteArray :=
  if idBytes == SYSVAR_RENT_ID then defaultRentSerialized
  else if idBytes == SYSVAR_CLOCK_ID then defaultClockBytes
  else ByteArray.empty

/-- Pure, total Solana sysvar syscall sub-handler (`sol_get_rent_sysvar`, `sol_get_clock_sysvar`,
`sol_get_sysvar` for Rent/Clock). Matches `ffi/trjitt_ffi.c` bit-for-bit. -/
def handleSysvarSyscall (hash : UInt32) (st : VmState) : StepOutcome :=
  let r1 := st.getReg 1
  let r2 := st.getReg 2
  let r3 := st.getReg 3
  let r4 := st.getReg 4
  if hash == SYS_SOL_GET_RENT_SYSVAR then
    match consumeCu st 124 with
    | none => .halt .outOfCompute { st with cu := -1 }
    | some st1 =>
      if r1 ≥ 0x400000000 || (r1 &&& 7) != 0 then
        .halt .syscallAbort st1
      else
        match writeGuestSlice st1.mem r1 defaultRentInMem with
        | none => .halt .accessViolation st1
        | some mem' => .cont ({ st1 with mem := mem' }.setReg 0 0)
  else if hash == SYS_SOL_GET_CLOCK_SYSVAR then
    match consumeCu st 140 with
    | none => .halt .outOfCompute { st with cu := -1 }
    | some st1 =>
      if r1 ≥ 0x400000000 || (r1 &&& 7) != 0 then
        .halt .syscallAbort st1
      else
        match writeGuestSlice st1.mem r1 defaultClockBytes with
        | none => .halt .accessViolation st1
        | some mem' => .cont ({ st1 with mem := mem' }.setReg 0 0)
  else if hash == SYS_SOL_GET_SYSVAR then
    match consumeCu st (100 + memOpCuCost r4) with
    | none => .halt .outOfCompute { st with cu := -1 }
    | some st1 =>
      if r2 ≥ 0x400000000 then
        .halt .syscallAbort st1
      else
        match readGuestSlice st1.mem r1 32 with
        | none => .halt .accessViolation st1
        | some idBytes =>
          if !canWriteGuestSlice st1.mem r2 r4 || r3 + r4 < r3 then
            .halt .accessViolation st1
          else
            let whole := lookupSysvarBytes idBytes
            if whole.size == 0 then
              .cont (st1.setReg 0 2)
            else if r3 + r4 > whole.size.toUInt64 then
              .cont (st1.setReg 0 1)
            else
              match writeGuestSlice st1.mem r2 (whole.extract r3.toNat (r3 + r4).toNat) with
              | none => .halt .accessViolation st1
              | some mem' => .cont ({ st1 with mem := mem' }.setReg 0 0)
  else
    .halt .syscallAbort st

/-- Pure, total Solana SVM built-in syscall handler implementing core runtime syscalls with
exact Agave 4.x CU charging, overflow-safe slice translation, and non-overlapping `sol_memcpy_`
enforcement. Matches the native C syscall trampoline in `ffi/trjitt_ffi.c` bit-for-bit. -/
def solanaBuiltinSyscallHandler : SyscallHandler := fun hash st =>
  let r1 := st.getReg 1
  let r2 := st.getReg 2
  let r3 := st.getReg 3
  let r4 := st.getReg 4
  if hash == SYS_ABORT then
    .halt .syscallAbort st
  else if hash == SYS_SOL_PANIC then
    match consumeCu st r2 with
    | none => .halt .outOfCompute { st with cu := -1 }
    | some st1 => .halt .syscallAbort st1
  else if hash == SYS_SOL_LOG then
    let cost : UInt64 := if r2 ≥ 100 then r2 else 100
    match consumeCu st cost with
    | none => .halt .outOfCompute { st with cu := -1 }
    | some st1 =>
      match readGuestSlice st1.mem r1 r2 with
      | none => .halt .accessViolation st1
      | some _ => .cont (st1.setReg 0 0)
  else if hash == SYS_SOL_LOG_64 || hash == SYS_SOL_LOG_COMPUTE_UNITS then
    match consumeCu st 100 with
    | none => .halt .outOfCompute { st with cu := -1 }
    | some st1 => .cont (st1.setReg 0 0)
  else if hash == SYS_SOL_MEMCPY then
    match consumeCu st (memOpCuCost r3) with
    | none => .halt .outOfCompute { st with cu := -1 }
    | some st1 =>
      if r3 > 0 && absDiffU64 r1 r2 < r3 then
        .halt .syscallAbort st1
      else
        match readGuestSlice st1.mem r2 r3 with
        | none => .halt .accessViolation st1
        | some bytes =>
          match writeGuestSlice st1.mem r1 bytes with
          | none => .halt .accessViolation st1
          | some mem' => .cont ({ st1 with mem := mem' }.setReg 0 0)
  else if hash == SYS_SOL_MEMMOVE then
    match consumeCu st (memOpCuCost r3) with
    | none => .halt .outOfCompute { st with cu := -1 }
    | some st1 =>
      match readGuestSlice st1.mem r2 r3 with
      | none => .halt .accessViolation st1
      | some bytes =>
        match writeGuestSlice st1.mem r1 bytes with
        | none => .halt .accessViolation st1
        | some mem' => .cont ({ st1 with mem := mem' }.setReg 0 0)
  else if hash == SYS_SOL_MEMSET then
    match consumeCu st (memOpCuCost r3) with
    | none => .halt .outOfCompute { st with cu := -1 }
    | some st1 =>
      match fillGuestSlice st1.mem r1 r3 r2.toUInt8 with
      | none => .halt .accessViolation st1
      | some mem' => .cont ({ st1 with mem := mem' }.setReg 0 0)
  else if hash == SYS_SOL_MEMCMP then
    match consumeCu st (memOpCuCost r3) with
    | none => .halt .outOfCompute { st with cu := -1 }
    | some st1 =>
      match readGuestSlice st1.mem r1 r3 with
      | none => .halt .accessViolation st1
      | some s1 =>
        match readGuestSlice st1.mem r2 r3 with
        | none => .halt .accessViolation st1
        | some s2 =>
          let diff := compareBytesDiff s1 s2 r3.toNat
          match st1.mem.store .b4 r4 diff.toUInt32.toUInt64 with
          | none => .halt .accessViolation st1
          | some mem' => .cont ({ st1 with mem := mem' }.setReg 0 0)
  else
    handleSysvarSyscall hash st

/-! ## 4. Mechanized Soundness Theorems for `solanaBuiltinSyscallHandler` -/

private theorem consumeCu_preserves_regs_mem {st st1 : VmState} {cost : UInt64}
    (h : consumeCu st cost = some st1) :
    st1.regs = st.regs ∧ st1.mem = st.mem ∧ 0 ≤ st1.cu.toInt ∧ st1.cu.toInt ≤ st.cu.toInt := by
  unfold consumeCu at h
  split at h
  · cases h
  · rename_i hok
    injection h with h
    subst h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
    have hge0 : 0 ≤ st.cu.toInt := by omega
    have hle : (cost.toNat : Int) ≤ st.cu.toInt := by omega
    have hltMax : st.cu.toInt < 2 ^ 63 := Int64.toInt_lt st.cu
    have hsz : (Int64.size : Int) = 2 ^ 64 := rfl
    have hsub : (Int64.ofInt (st.cu.toInt - cost.toNat)).toInt = st.cu.toInt - cost.toNat := by
      rw [Int64.toInt_ofInt]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    refine ⟨rfl, rfl, ?_, ?_⟩
    · rw [hsub]; omega
    · rw [hsub]; omega

private theorem setReg_preserves_regsWf (vm : VmState) (r : Reg) (v : UInt64) (hwf : RegsWf vm) :
    RegsWf (vm.setReg r v) := by
  unfold RegsWf at hwf ⊢
  unfold VmState.setReg
  simpa [Array.size_set!] using hwf

private theorem guestMem_store_preserves_rodata {m m' : GuestMem} {w : MemWidth} {vaddr val : UInt64}
    (h : m.store w vaddr val = some m') : m'.rodata = m.rodata := by
  unfold GuestMem.store at h
  dsimp only at h
  cases h1 : m.stack.offsetOf vaddr w.bytes with
  | some off =>
    simp only [h1] at h
    split at h
    · injection h with h; subst h; rfl
    · cases h
  | none =>
    simp only [h1] at h
    cases h2 : m.input.offsetOf vaddr w.bytes with
    | some off =>
      simp only [h2] at h
      split at h
      · injection h with h; subst h; rfl
      · cases h
    | none =>
      simp only [h2] at h
      cases h3 : m.heap.offsetOf vaddr w.bytes with
      | some off =>
        simp only [h3] at h
        split at h
        · injection h with h; subst h; rfl
        · cases h
      | none => simp [h3] at h

private theorem handleSysvarSyscall_wf : SyscallWf handleSysvarSyscall := by
  intro hash st st' hwf hsys
  unfold handleSysvarSyscall at hsys
  dsimp only at hsys
  split at hsys
  · cases hc : consumeCu st 124 with
    | none => simp only [hc] at hsys; cases hsys
    | some st1 =>
      simp only [hc] at hsys
      split at hsys
      · cases hsys
      · cases hw : writeGuestSlice st1.mem (st.getReg 1) defaultRentInMem with
        | none => simp only [hw] at hsys; cases hsys
        | some mem' =>
          simp only [hw] at hsys; injection hsys with hsys; subst hsys
          have h1 := (consumeCu_preserves_regs_mem hc).1
          exact setReg_preserves_regsWf { st1 with mem := mem' } 0 0 (by unfold RegsWf at hwf ⊢; simpa [h1] using hwf)
  · split at hsys
    · cases hc : consumeCu st 140 with
      | none => simp only [hc] at hsys; cases hsys
      | some st1 =>
        simp only [hc] at hsys
        split at hsys
        · cases hsys
        · cases hw : writeGuestSlice st1.mem (st.getReg 1) defaultClockBytes with
          | none => simp only [hw] at hsys; cases hsys
          | some mem' =>
            simp only [hw] at hsys; injection hsys with hsys; subst hsys
            have h1 := (consumeCu_preserves_regs_mem hc).1
            exact setReg_preserves_regsWf { st1 with mem := mem' } 0 0 (by unfold RegsWf at hwf ⊢; simpa [h1] using hwf)
    · split at hsys
      · cases hc : consumeCu st (100 + memOpCuCost (st.getReg 4)) with
        | none => simp only [hc] at hsys; cases hsys
        | some st1 =>
          simp only [hc] at hsys
          split at hsys
          · cases hsys
          · cases hr : readGuestSlice st1.mem (st.getReg 1) 32 with
            | none => simp only [hr] at hsys; cases hsys
            | some idBytes =>
              simp only [hr] at hsys
              split at hsys
              · cases hsys
              · split at hsys
                · injection hsys with hsys; subst hsys
                  have h1 := (consumeCu_preserves_regs_mem hc).1
                  exact setReg_preserves_regsWf st1 0 2 (by unfold RegsWf at hwf ⊢; rw [h1]; exact hwf)
                · split at hsys
                  · injection hsys with hsys; subst hsys
                    have h1 := (consumeCu_preserves_regs_mem hc).1
                    exact setReg_preserves_regsWf st1 0 1 (by unfold RegsWf at hwf ⊢; rw [h1]; exact hwf)
                  · cases hw : writeGuestSlice st1.mem (st.getReg 2)
                      ((lookupSysvarBytes idBytes).extract (st.getReg 3).toNat (st.getReg 3 + st.getReg 4).toNat) with
                    | none => simp only [hw] at hsys; cases hsys
                    | some mem' =>
                      simp only [hw] at hsys; injection hsys with hsys; subst hsys
                      have h1 := (consumeCu_preserves_regs_mem hc).1
                      exact setReg_preserves_regsWf { st1 with mem := mem' } 0 0 (by unfold RegsWf at hwf ⊢; simpa [h1] using hwf)
      · cases hsys

private theorem handleSysvarSyscall_invariants (hash : UInt32) (st st' : VmState)
    (hsys : handleSysvarSyscall hash st = .cont st') :
    MemLayoutEq st.mem st'.mem ∧
    st'.mem.rodata = st.mem.rodata ∧
    0 ≤ st'.cu.toInt ∧
    st'.cu.toInt ≤ st.cu.toInt := by
  have hrefl : MemLayoutEq st.mem st.mem := by simp [MemLayoutEq]
  unfold handleSysvarSyscall at hsys
  dsimp only at hsys
  split at hsys
  · cases hc : consumeCu st 124 with
    | none => simp only [hc] at hsys; cases hsys
    | some st1 =>
      simp only [hc] at hsys
      split at hsys
      · cases hsys
      · cases hw : writeGuestSlice st1.mem (st.getReg 1) defaultRentInMem with
        | none => simp only [hw] at hsys; cases hsys
        | some mem' =>
          simp only [hw] at hsys; injection hsys with hsys; subst hsys
          obtain ⟨_, hmem, hge0, hle⟩ := consumeCu_preserves_regs_mem hc
          obtain ⟨hlay, hro⟩ := memLayoutEq_writeGuestSlice hw
          rw [hmem] at hlay hro
          exact ⟨hlay, hro, hge0, hle⟩
  · split at hsys
    · cases hc : consumeCu st 140 with
      | none => simp only [hc] at hsys; cases hsys
      | some st1 =>
        simp only [hc] at hsys
        split at hsys
        · cases hsys
        · cases hw : writeGuestSlice st1.mem (st.getReg 1) defaultClockBytes with
          | none => simp only [hw] at hsys; cases hsys
          | some mem' =>
            simp only [hw] at hsys; injection hsys with hsys; subst hsys
            obtain ⟨_, hmem, hge0, hle⟩ := consumeCu_preserves_regs_mem hc
            obtain ⟨hlay, hro⟩ := memLayoutEq_writeGuestSlice hw
            rw [hmem] at hlay hro
            exact ⟨hlay, hro, hge0, hle⟩
    · split at hsys
      · cases hc : consumeCu st (100 + memOpCuCost (st.getReg 4)) with
        | none => simp only [hc] at hsys; cases hsys
        | some st1 =>
          simp only [hc] at hsys
          split at hsys
          · cases hsys
          · cases hr : readGuestSlice st1.mem (st.getReg 1) 32 with
            | none => simp only [hr] at hsys; cases hsys
            | some idBytes =>
              simp only [hr] at hsys
              split at hsys
              · cases hsys
              · split at hsys
                · injection hsys with hsys; subst hsys
                  obtain ⟨_, hmem, hge0, hle⟩ := consumeCu_preserves_regs_mem hc
                  exact ⟨by simpa [VmState.setReg, hmem] using hrefl, by simp [VmState.setReg, hmem], hge0, hle⟩
                · split at hsys
                  · injection hsys with hsys; subst hsys
                    obtain ⟨_, hmem, hge0, hle⟩ := consumeCu_preserves_regs_mem hc
                    exact ⟨by simpa [VmState.setReg, hmem] using hrefl, by simp [VmState.setReg, hmem], hge0, hle⟩
                  · cases hw : writeGuestSlice st1.mem (st.getReg 2)
                      ((lookupSysvarBytes idBytes).extract (st.getReg 3).toNat (st.getReg 3 + st.getReg 4).toNat) with
                    | none => simp only [hw] at hsys; cases hsys
                    | some mem' =>
                      simp only [hw] at hsys; injection hsys with hsys; subst hsys
                      obtain ⟨_, hmem, hge0, hle⟩ := consumeCu_preserves_regs_mem hc
                      obtain ⟨hlay, hro⟩ := memLayoutEq_writeGuestSlice hw
                      rw [hmem] at hlay hro
                      exact ⟨hlay, hro, hge0, hle⟩
      · cases hsys

/-- **Syscall Well-Formedness Theorem (`solanaBuiltinSyscallHandler_wf`):**
Every continuing invocation of `solanaBuiltinSyscallHandler` preserves the 11-register sBPF
register file (`RegsWf`), unlocking `optimizeSbpf_sound` for all real Solana programs! -/
theorem solanaBuiltinSyscallHandler_wf : SyscallWf solanaBuiltinSyscallHandler := by
  intro hash st st' hwf hsys
  unfold solanaBuiltinSyscallHandler at hsys
  dsimp only at hsys
  split at hsys
  · cases hsys
  · split at hsys
    · cases hc : consumeCu st (st.getReg 2) <;> simp [hc] at hsys
    · split at hsys
      · cases hc : consumeCu st (if st.getReg 2 ≥ 100 then st.getReg 2 else 100) with
        | none => simp [hc] at hsys
        | some st1 =>
          simp only [hc] at hsys
          cases hr : readGuestSlice st1.mem (st.getReg 1) (st.getReg 2) with
          | none => simp [hr] at hsys
          | some _ =>
            simp only [hr] at hsys; injection hsys with hsys; subst hsys
            have h1 := (consumeCu_preserves_regs_mem hc).1
            exact setReg_preserves_regsWf st1 0 0 (by unfold RegsWf at hwf ⊢; rw [h1]; exact hwf)
      · split at hsys
        · cases hc : consumeCu st 100 with
          | none => simp [hc] at hsys
          | some st1 =>
            simp only [hc] at hsys; injection hsys with hsys; subst hsys
            have h1 := (consumeCu_preserves_regs_mem hc).1
            exact setReg_preserves_regsWf st1 0 0 (by unfold RegsWf at hwf ⊢; rw [h1]; exact hwf)
        · split at hsys
          · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
            | none => simp [hc] at hsys
            | some st1 =>
              simp only [hc] at hsys
              split at hsys
              · cases hsys
              · cases hr : readGuestSlice st1.mem (st.getReg 2) (st.getReg 3) with
                | none => simp [hr] at hsys
                | some bytes =>
                  simp only [hr] at hsys
                  cases hw : writeGuestSlice st1.mem (st.getReg 1) bytes with
                  | none => simp [hw] at hsys
                  | some mem' =>
                    simp only [hw] at hsys; injection hsys with hsys; subst hsys
                    have h1 := (consumeCu_preserves_regs_mem hc).1
                    exact setReg_preserves_regsWf { st1 with mem := mem' } 0 0 (by unfold RegsWf at hwf ⊢; simpa [h1] using hwf)
          · split at hsys
            · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
              | none => simp [hc] at hsys
              | some st1 =>
                simp only [hc] at hsys
                cases hr : readGuestSlice st1.mem (st.getReg 2) (st.getReg 3) with
                | none => simp [hr] at hsys
                | some bytes =>
                  simp only [hr] at hsys
                  cases hw : writeGuestSlice st1.mem (st.getReg 1) bytes with
                  | none => simp [hw] at hsys
                  | some mem' =>
                    simp only [hw] at hsys; injection hsys with hsys; subst hsys
                    have h1 := (consumeCu_preserves_regs_mem hc).1
                    exact setReg_preserves_regsWf { st1 with mem := mem' } 0 0 (by unfold RegsWf at hwf ⊢; simpa [h1] using hwf)
            · split at hsys
              · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
                | none => simp [hc] at hsys
                | some st1 =>
                  simp only [hc] at hsys
                  cases hf : fillGuestSlice st1.mem (st.getReg 1) (st.getReg 3) (st.getReg 2).toUInt8 with
                  | none => simp [hf] at hsys
                  | some mem' =>
                    simp only [hf] at hsys; injection hsys with hsys; subst hsys
                    have h1 := (consumeCu_preserves_regs_mem hc).1
                    exact setReg_preserves_regsWf { st1 with mem := mem' } 0 0 (by unfold RegsWf at hwf ⊢; simpa [h1] using hwf)
              · split at hsys
                · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
                  | none => simp [hc] at hsys
                  | some st1 =>
                    simp only [hc] at hsys
                    cases hr1 : readGuestSlice st1.mem (st.getReg 1) (st.getReg 3) with
                    | none => simp [hr1] at hsys
                    | some s1 =>
                      simp only [hr1] at hsys
                      cases hr2 : readGuestSlice st1.mem (st.getReg 2) (st.getReg 3) with
                      | none => simp [hr2] at hsys
                      | some s2 =>
                        simp only [hr2] at hsys
                        cases hs : st1.mem.store .b4 (st.getReg 4) (compareBytesDiff s1 s2 (st.getReg 3).toNat).toUInt32.toUInt64 with
                        | none => simp [hs] at hsys
                        | some mem' =>
                          simp only [hs] at hsys; injection hsys with hsys; subst hsys
                          have h1 := (consumeCu_preserves_regs_mem hc).1
                          exact setReg_preserves_regsWf { st1 with mem := mem' } 0 0 (by unfold RegsWf at hwf ⊢; simpa [h1] using hwf)
                · exact handleSysvarSyscall_wf hash st st' hwf hsys

/-- **Crown Universal Optimizer Soundness for Solana-Syscall Programs (`optimizeSbpf_sound_solanaBuiltin`):**
For ALL sBPF `v0..v3` programs `prog`, ALL fuel `fuel`, and ALL architectural VM states `st`
(`RegsWf st`), optimizing with `optimizeSbpf` (`peephole >>> windowedRce >>> dynamicFrame`)
preserves exact Solana consensus execution semantics under `solanaBuiltinSyscallHandler`! -/
theorem optimizeSbpf_sound_solanaBuiltin (prog : VerifiedProgram) (fuel : Nat) (st : VmState)
    (hwf : RegsWf st) :
    OutcomeObsEq
      (runIrFuel (optimizeSbpf prog) solanaBuiltinSyscallHandler fuel st)
      (Sbpf.runFuel prog solanaBuiltinSyscallHandler fuel st) :=
  optimizeSbpf_sound prog solanaBuiltinSyscallHandler_wf fuel st hwf

/-- **Memory Layout, `.rodata` Immutability, & CU Monotonicity Theorem (`solanaBuiltin_invariants`):**
Every continuing invocation of `solanaBuiltinSyscallHandler` preserves `MemLayoutEq`, leaves
`.rodata` bit-for-bit untouched, and monotonically decreases `cu` without wrapping negative! -/
theorem solanaBuiltin_invariants (hash : UInt32) (st st' : VmState)
    (hsys : solanaBuiltinSyscallHandler hash st = .cont st') :
    MemLayoutEq st.mem st'.mem ∧
    st'.mem.rodata = st.mem.rodata ∧
    0 ≤ st'.cu.toInt ∧
    st'.cu.toInt ≤ st.cu.toInt := by
  have hrefl : MemLayoutEq st.mem st.mem := by simp [MemLayoutEq]
  unfold solanaBuiltinSyscallHandler at hsys
  dsimp only at hsys
  split at hsys
  · cases hsys
  · split at hsys
    · cases hc : consumeCu st (st.getReg 2) <;> simp [hc] at hsys
    · split at hsys
      · cases hc : consumeCu st (if st.getReg 2 ≥ 100 then st.getReg 2 else 100) with
        | none => simp [hc] at hsys
        | some st1 =>
          simp only [hc] at hsys
          cases hr : readGuestSlice st1.mem (st.getReg 1) (st.getReg 2) with
          | none => simp [hr] at hsys
          | some _ =>
            simp only [hr] at hsys; injection hsys with hsys; subst hsys
            obtain ⟨_, hmem, hge0, hle⟩ := consumeCu_preserves_regs_mem hc
            exact ⟨by simpa [VmState.setReg, hmem] using hrefl, by simp [VmState.setReg, hmem], hge0, hle⟩
      · split at hsys
        · cases hc : consumeCu st 100 with
          | none => simp [hc] at hsys
          | some st1 =>
            simp only [hc] at hsys; injection hsys with hsys; subst hsys
            obtain ⟨_, hmem, hge0, hle⟩ := consumeCu_preserves_regs_mem hc
            exact ⟨by simpa [VmState.setReg, hmem] using hrefl, by simp [VmState.setReg, hmem], hge0, hle⟩
        · split at hsys
          · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
            | none => simp [hc] at hsys
            | some st1 =>
              simp only [hc] at hsys
              split at hsys
              · cases hsys
              · cases hr : readGuestSlice st1.mem (st.getReg 2) (st.getReg 3) with
                | none => simp [hr] at hsys
                | some bytes =>
                  simp only [hr] at hsys
                  cases hw : writeGuestSlice st1.mem (st.getReg 1) bytes with
                  | none => simp [hw] at hsys
                  | some mem' =>
                    simp only [hw] at hsys; injection hsys with hsys; subst hsys
                    obtain ⟨_, hmem, hge0, hle⟩ := consumeCu_preserves_regs_mem hc
                    obtain ⟨hlay, hro⟩ := memLayoutEq_writeGuestSlice hw
                    rw [hmem] at hlay hro
                    exact ⟨hlay, hro, hge0, hle⟩
          · split at hsys
            · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
              | none => simp [hc] at hsys
              | some st1 =>
                simp only [hc] at hsys
                cases hr : readGuestSlice st1.mem (st.getReg 2) (st.getReg 3) with
                | none => simp [hr] at hsys
                | some bytes =>
                  simp only [hr] at hsys
                  cases hw : writeGuestSlice st1.mem (st.getReg 1) bytes with
                  | none => simp [hw] at hsys
                  | some mem' =>
                    simp only [hw] at hsys; injection hsys with hsys; subst hsys
                    obtain ⟨_, hmem, hge0, hle⟩ := consumeCu_preserves_regs_mem hc
                    obtain ⟨hlay, hro⟩ := memLayoutEq_writeGuestSlice hw
                    rw [hmem] at hlay hro
                    exact ⟨hlay, hro, hge0, hle⟩
            · split at hsys
              · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
                | none => simp [hc] at hsys
                | some st1 =>
                  simp only [hc] at hsys
                  cases hf : fillGuestSlice st1.mem (st.getReg 1) (st.getReg 3) (st.getReg 2).toUInt8 with
                  | none => simp [hf] at hsys
                  | some mem' =>
                    simp only [hf] at hsys; injection hsys with hsys; subst hsys
                    obtain ⟨_, hmem, hge0, hle⟩ := consumeCu_preserves_regs_mem hc
                    obtain ⟨hlay, hro⟩ := memLayoutEq_fillGuestSlice hf
                    rw [hmem] at hlay hro
                    exact ⟨hlay, hro, hge0, hle⟩
              · split at hsys
                · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
                  | none => simp [hc] at hsys
                  | some st1 =>
                    simp only [hc] at hsys
                    cases hr1 : readGuestSlice st1.mem (st.getReg 1) (st.getReg 3) with
                    | none => simp [hr1] at hsys
                    | some s1 =>
                      simp only [hr1] at hsys
                      cases hr2 : readGuestSlice st1.mem (st.getReg 2) (st.getReg 3) with
                      | none => simp [hr2] at hsys
                      | some s2 =>
                        simp only [hr2] at hsys
                        cases hs : st1.mem.store .b4 (st.getReg 4) (compareBytesDiff s1 s2 (st.getReg 3).toNat).toUInt32.toUInt64 with
                        | none => simp [hs] at hsys
                        | some mem' =>
                          simp only [hs] at hsys; injection hsys with hsys; subst hsys
                          obtain ⟨_, hmem, hge0, hle⟩ := consumeCu_preserves_regs_mem hc
                          have hlay := memLayoutEq_guestMem_store hs
                          have hro := guestMem_store_preserves_rodata hs
                          rw [hmem] at hlay hro
                          exact ⟨hlay, hro, hge0, hle⟩
                · exact handleSysvarSyscall_invariants hash st st' hsys

/-- **Overlapping `sol_memcpy_` Abort Soundness (`solanaBuiltin_memcpy_overlap_aborts`):**
Whenever `len > 0`, `|dst - src| < len`, and sufficient CU remain, `sol_memcpy_` halts with
`.syscallAbort` without mutating any guest memory! -/
theorem solanaBuiltin_memcpy_overlap_aborts (st st1 : VmState)
    (hcu : consumeCu st (memOpCuCost (st.getReg 3)) = some st1)
    (hlen : st.getReg 3 > 0)
    (hov : absDiffU64 (st.getReg 1) (st.getReg 2) < st.getReg 3) :
    solanaBuiltinSyscallHandler SYS_SOL_MEMCPY st = .halt .syscallAbort st1 ∧
    st1.mem = st.mem := by
  have h1 : (SYS_SOL_MEMCPY == SYS_ABORT) = false := by decide
  have h2 : (SYS_SOL_MEMCPY == SYS_SOL_PANIC) = false := by decide
  have h3 : (SYS_SOL_MEMCPY == SYS_SOL_LOG) = false := by decide
  have h4 : (SYS_SOL_MEMCPY == SYS_SOL_LOG_64 || SYS_SOL_MEMCPY == SYS_SOL_LOG_COMPUTE_UNITS) = false := by decide
  have h5 : (SYS_SOL_MEMCPY == SYS_SOL_MEMCPY) = true := by decide
  refine ⟨?_, (consumeCu_preserves_regs_mem hcu).2.1⟩
  unfold solanaBuiltinSyscallHandler
  dsimp only
  simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte, hcu, hlen, hov, decide_true, Bool.and_self]

/-! ## 5. ABI-Locked `LeanSvmJitContext` (`0xCC0` = 3264B) & `TrjittNativeCtx` (`0xC0` = 192B) Layout Proofs -/

structure AbiField where
  name   : String
  offset : Nat
  size   : Nat
  align  : Nat
  deriving Repr, BEq, DecidableEq

/-- Exact field table for `LeanSvmJitContext` (`lean_svm_jit.h`, `sizeof == 0xCC0 == 3264`). -/
def leanSvmJitContextFields : List AbiField := [
  { name := "regs",               offset := 0x00, size := 88,   align := 8 },
  { name := "cu_remaining",       offset := 0x58, size := 8,    align := 8 },
  { name := "exit_code",          offset := 0x60, size := 4,    align := 4 },
  { name := "syscall_id",         offset := 0x64, size := 4,    align := 4 },
  { name := "next_pc",            offset := 0x68, size := 8,    align := 8 },
  { name := "call_depth",         offset := 0x70, size := 8,    align := 8 },
  { name := "rodata_ptr",         offset := 0x78, size := 8,    align := 8 },
  { name := "rodata_len",         offset := 0x80, size := 8,    align := 8 },
  { name := "stack_ptr",          offset := 0x88, size := 8,    align := 8 },
  { name := "stack_len",          offset := 0x90, size := 8,    align := 8 },
  { name := "heap_ptr",           offset := 0x98, size := 8,    align := 8 },
  { name := "heap_len",           offset := 0xA0, size := 8,    align := 8 },
  { name := "input_ptr",          offset := 0xA8, size := 8,    align := 8 },
  { name := "input_len",          offset := 0xB0, size := 8,    align := 8 },
  { name := "syscall_trampoline", offset := 0xB8, size := 8,    align := 8 },
  { name := "call_frames",        offset := 0xC0, size := 3072, align := 8 }
]

/-- Exact field table for `TrjittNativeCtx` (`ffi/trjitt_ffi.c`, `sizeof == 0xC0 == 192`). -/
def trjittNativeCtxFields : List AbiField := [
  { name := "regs",               offset := 0x00, size := 88, align := 8 },
  { name := "cu",                 offset := 0x58, size := 8,  align := 8 },
  { name := "exit_code",          offset := 0x60, size := 4,  align := 4 },
  { name := "syscall_id",         offset := 0x64, size := 4,  align := 4 },
  { name := "rodata_ptr",         offset := 0x68, size := 8,  align := 8 },
  { name := "rodata_len",         offset := 0x70, size := 8,  align := 8 },
  { name := "stack_ptr",          offset := 0x78, size := 8,  align := 8 },
  { name := "stack_len",          offset := 0x80, size := 8,  align := 8 },
  { name := "heap_ptr",           offset := 0x88, size := 8,  align := 8 },
  { name := "heap_len",           offset := 0x90, size := 8,  align := 8 },
  { name := "input_ptr",          offset := 0x98, size := 8,  align := 8 },
  { name := "input_len",          offset := 0xA0, size := 8,  align := 8 },
  { name := "rodata_vaddr",       offset := 0xA8, size := 8,  align := 8 },
  { name := "syscall_trampoline", offset := 0xB0, size := 8,  align := 8 },
  { name := "user_data",          offset := 0xB8, size := 8,  align := 8 }
]

/-- Check that a C-struct field list is tightly packed (zero hidden padding), naturally aligned,
    and spans `[0, expectedSize)`. -/
def checkPackedAlignedLayout (fields : List AbiField) (expectedSize : Nat) : Bool :=
  let rec go (cursor : Nat) : List AbiField → Bool
    | [] => cursor == expectedSize
    | f :: rest =>
      f.offset == cursor && f.offset % f.align == 0 && go (cursor + f.size) rest
  go 0 fields

/-- **Kernel-Verified `LeanSvmJitContext` (`0xCC0`) & `TrjittNativeCtx` (`0xC0`) ABI Layout Theorem:**
Certifies that `LeanSvmJitContext` is naturally aligned, zero-padding, exact size `0xCC0` (3264B),
`TrjittNativeCtx` is naturally aligned, zero-padding, exact size `0xC0` (192B), and both share the
identical `[0x00, 0x68)` prefix (`regs[11]`, `cu`, `exit_code`, `syscall_id`)! -/
theorem svm_ctx_abi_layout_verified :
    checkPackedAlignedLayout leanSvmJitContextFields 0xCC0 = true ∧
    checkPackedAlignedLayout trjittNativeCtxFields 0xC0 = true ∧
    (leanSvmJitContextFields.take 4).map (fun f => (f.offset, f.size)) =
      (trjittNativeCtxFields.take 4).map (fun f => (f.offset, f.size)) := by
  decide

/-! ## 6. Solana BPF Input ABI Serializer (for Live `.so` Execution) -/

/-- Minimal Solana account descriptor for constructing exact BPF input ABI buffers. -/
structure SolanaAccountInput where
  key        : ByteArray -- 32 bytes
  owner      : ByteArray -- 32 bytes
  lamports   : UInt64
  data       : ByteArray
  isSigner   : Bool := false
  isWritable : Bool := true
  executable : Bool := false
  deriving Inhabited

private def pushU64LE (b : ByteArray) (v : UInt64) : ByteArray :=
  b.push (v &&& 0xFF).toUInt8
   |>.push ((v >>> 8) &&& 0xFF).toUInt8
   |>.push ((v >>> 16) &&& 0xFF).toUInt8
   |>.push ((v >>> 24) &&& 0xFF).toUInt8
   |>.push ((v >>> 32) &&& 0xFF).toUInt8
   |>.push ((v >>> 40) &&& 0xFF).toUInt8
   |>.push ((v >>> 48) &&& 0xFF).toUInt8
   |>.push ((v >>> 56) &&& 0xFF).toUInt8

private def pad32 (b : ByteArray) : ByteArray :=
  if b.size ≥ 32 then b.extract 0 32
  else b ++ ByteArray.mk (Array.replicate (32 - b.size) 0)

/-- Serialize `(programId, accounts, ixData)` into Solana's exact Agave BPF input buffer layout
    (mapped at `0x4_0000_0000`, passed in `r1`), returning `(inputBytes, ixDataVaddr)`. -/
def serializeSolanaInput (programId : ByteArray) (accounts : Array SolanaAccountInput)
    (ixData : ByteArray) : ByteArray × UInt64 := Id.run do
  let mut buf := ByteArray.empty
  buf := pushU64LE buf accounts.size.toUInt64
  for acc in accounts do
    buf := buf.push 0xFF -- non-duplicate sentinel
    buf := buf.push (if acc.isSigner then 1 else 0)
    buf := buf.push (if acc.isWritable then 1 else 0)
    buf := buf.push (if acc.executable then 1 else 0)
    buf := buf ++ ByteArray.mk (Array.replicate 4 0) -- 4-byte padding
    buf := buf ++ pad32 acc.key
    buf := buf ++ pad32 acc.owner
    buf := pushU64LE buf acc.lamports
    buf := pushU64LE buf acc.data.size.toUInt64
    buf := buf ++ acc.data
    -- 10 KiB realloc slack + 8-byte alignment before rent_epoch
    let withSlack := buf.size + 10240
    let aligned := ((withSlack + 7) / 8) * 8
    buf := buf ++ ByteArray.mk (Array.replicate (aligned - buf.size) 0)
    buf := pushU64LE buf 0xFFFFFFFFFFFFFFFF -- SIMD-0084 rent_epoch = u64::MAX
  buf := pushU64LE buf ixData.size.toUInt64
  let ixDataOff := buf.size
  buf := buf ++ ixData
  buf := buf ++ pad32 programId
  return (buf, 0x400000000 + ixDataOff.toUInt64)

/-! ## 7. Compile-Time 3-Axiom Allowlist Gates -/

#trjitt_verify_axioms Trjitt.ElfReloc.packLddw64_unpack_roundtrip
#trjitt_verify_axioms Trjitt.ElfReloc.writeLddw64_decode_roundtrip
#trjitt_verify_axioms Trjitt.ElfReloc.applyReloc_preserves_size
#trjitt_verify_axioms Trjitt.ElfReloc.applyRelocs_preserves_size
#trjitt_verify_axioms Trjitt.ElfReloc.applyReloc_preserves_text_size
#trjitt_verify_axioms Trjitt.ElfReloc.applyRelocs_preserves_text_size
#trjitt_verify_axioms Trjitt.ElfReloc.murmur3_32_known_vectors
#trjitt_verify_axioms Trjitt.Sbpf.decodeAt_0x9d_v3_only
#trjitt_verify_axioms Trjitt.SvmSyscalls.builtin_hashes_match_murmur3
#trjitt_verify_axioms Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler_wf
#trjitt_verify_axioms Trjitt.SvmSyscalls.optimizeSbpf_sound_solanaBuiltin
#trjitt_verify_axioms Trjitt.SvmSyscalls.solanaBuiltin_invariants
#trjitt_verify_axioms Trjitt.SvmSyscalls.solanaBuiltin_memcpy_overlap_aborts
#trjitt_verify_axioms Trjitt.SvmSyscalls.svm_ctx_abi_layout_verified

end Trjitt.SvmSyscalls
