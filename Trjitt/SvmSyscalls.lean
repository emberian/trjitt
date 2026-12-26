import Trjitt.AxiomGate
import Trjitt.ElfReloc
import Trjitt.Sbpf
import Trjitt.SbpfSem

/-!
# Verified Solana Built-In Syscall Handler & `LeanSvmJitContext` (`0xCC0`) C-ABI Bridge (`Trjitt.SvmSyscalls`)

Provides:
1. **Pure, Total, Verified Solana Built-In Syscalls (`solanaBuiltinSyscallHandler : Sbpf.SyscallHandler`)**:
   - Supports `abort`, `sol_panic_` (with `[r1, r1 + r2)` readable-slice validation), `sol_log_`
     (with strict RFC 3629 UTF-8 validation), `sol_log_64_`, `sol_log_compute_units_`,
     `sol_log_pubkey`, `sol_log_data`, `sol_get_stack_height`, `sol_memcpy_` (non-overlapping),
     `sol_memmove_`, `sol_memset_`, `sol_memcmp_`, `sol_set_return_data` / `sol_get_return_data`
     (1024-byte cap), pure FIPS 180-4 `sol_sha256`, and sysvar syscalls (`sol_get_rent_sysvar`,
     `sol_get_clock_sysvar`, `sol_get_sysvar`) served from the slot's sysvar table
     (`SyscallCfg.sysvars`).
   - Takes a `SyscallCfg`: the program's `AgaveConfig` (syscall slices on a gapped v0 stack
     translate by `MemRegion.sliceOffset`, the runtime's rule), whether pointer alignment is
     checked, and the input buffer's host address modulo 16 (`sol_memcmp_`'s result, and the
     descriptor arrays of `sol_log_data` and `sol_sha256`, are alignment-checked on it).
   - A read slice reaches every input region, the further ones (`GuestMem.extRegions`, as
     current mainnet maps each account's data) after the four flat regions, as the runtime's
     translation does (Svm `Memory.translate` region 4).
   - The native C trampoline in `ffi/trjitt_ffi.c` implements the same syscalls, but translates a
     stack slice by plain offset and checks no alignment, and serves Agave's default rent and a
     fixed clock rather than a slot's sysvars.
2. **Mechanized Soundness Theorems (`#trjitt_verify_axioms`-gated)**:
   - `solanaBuiltinSyscallHandler_wf : SyscallWf solanaBuiltinSyscallHandler`
   - `solanaBuiltinSyscallHandler_pcWf : SyscallPcWf solanaBuiltinSyscallHandler`
   - `solanaBuiltin_invariants`: `MemLayoutEq`, `.rodata` immutability, and monotone non-wrapping CU.
   - `solanaBuiltin_memcpy_overlap_aborts`: overlapping `sol_memcpy_` always aborts without
     mutating guest memory.
   - `sha256_fips180_4_vectors` & `mainnet_syscalls_and_serializer_witness`: kernel-verified
     FIPS 180-4 SHA-256 vectors, UTF-8 / panic / return-data / stack-height / `sol_sha256` syscall
     semantics, and duplicate-account input ABI serialization.
3. **ABI-Locked `LeanSvmJitContext` (`0xCC0` = 3264B), `TrjittNativeCtx` (`0x918` = 2328B),
   `TrjittExtRegion` (`0x20` = 32B), & `TrjittHostConfig` (`0x20` = 32B) Layout Proofs**:
   - Machine-checked offset tables proving exact field alignment with `include/lean_svm_jit.h`
     and `include/trjitt_host.h`, plus the shared `[0x00, 0x68)` prefix (`regs[11]`, `cu`,
     `exit_code`, `syscall_id`).
4. **Solana BPF Input ABI Serializer (`serializeSolanaInput`)** for live end-to-end execution of
   compiled Solana `.so` contracts.

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO `bv_decide`,
ZERO `native_decide`.
-/

namespace Trjitt.SvmSyscalls

open Trjitt.Sbpf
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
abbrev SYS_SOL_SHA256            : UInt32 := 0x11f49d86 -- murmur3_32("sol_sha256")
abbrev SYS_SOL_SET_RETURN_DATA   : UInt32 := 0xa226d3eb -- murmur3_32("sol_set_return_data")
abbrev SYS_SOL_GET_RETURN_DATA   : UInt32 := 0x5d2245e4 -- murmur3_32("sol_get_return_data")
abbrev SYS_SOL_LOG_PUBKEY        : UInt32 := 0x7ef088ca -- murmur3_32("sol_log_pubkey")
abbrev SYS_SOL_LOG_DATA          : UInt32 := 0x7317b434 -- murmur3_32("sol_log_data")
abbrev SYS_SOL_GET_STACK_HEIGHT  : UInt32 := 0x85532d94 -- murmur3_32("sol_get_stack_height")
abbrev SYS_SOL_CREATE_PROGRAM_ADDRESS : UInt32 := 0x9377323c -- murmur3_32("sol_create_program_address")
abbrev SYS_SOL_TRY_FIND_PROGRAM_ADDRESS : UInt32 := 0x48504a38 -- murmur3_32("sol_try_find_program_address")

abbrev MAX_RETURN_DATA           : UInt64 := 1024
abbrev MAX_LOG_DATA_SLICES       : UInt64 := 10000
abbrev MAX_SHA256_SLICES         : UInt64 := 20000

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

theorem mainnet_hashes_match_murmur3 :
    SYS_SOL_GET_CLOCK_SYSVAR  = murmur3_32_str "sol_get_clock_sysvar" ∧
    SYS_SOL_GET_RENT_SYSVAR   = murmur3_32_str "sol_get_rent_sysvar" ∧
    SYS_SOL_GET_SYSVAR        = murmur3_32_str "sol_get_sysvar" ∧
    SYS_SOL_SHA256            = murmur3_32_str "sol_sha256" ∧
    SYS_SOL_SET_RETURN_DATA   = murmur3_32_str "sol_set_return_data" ∧
    SYS_SOL_GET_RETURN_DATA   = murmur3_32_str "sol_get_return_data" ∧
    SYS_SOL_LOG_PUBKEY        = murmur3_32_str "sol_log_pubkey" ∧
    SYS_SOL_LOG_DATA          = murmur3_32_str "sol_log_data" ∧
    SYS_SOL_GET_STACK_HEIGHT  = murmur3_32_str "sol_get_stack_height" ∧
    SYS_SOL_CREATE_PROGRAM_ADDRESS = murmur3_32_str "sol_create_program_address" ∧
    SYS_SOL_TRY_FIND_PROGRAM_ADDRESS = murmur3_32_str "sol_try_find_program_address" := by
  decide

/-! ## 2. Pure Guest-Memory Slice Helpers & Size-Preservation Lemmas -/

/-- Exact unsigned absolute difference `|a - b|` on `UInt64`. -/
@[inline] def absDiffU64 (a b : UInt64) : UInt64 :=
  if a ≥ b then a - b else b - a

/-- Exact Agave 4.x `mem_op_consume`: `max(10, len / 250)`. -/
@[inline] def memOpCuCost (len : UInt64) : UInt64 :=
  let scaled := len / 250
  if scaled ≥ 10 then scaled else 10

/-- Overflow-proof unboxed `Int64`/`UInt64` CU deduction (`0` GMP `Int`/`Nat` allocations).
    Returns `none` iff `st.cu < 0` or `cost > st.cu.toUInt64` (the call then ends the program with `.syscallAbort` and no units left). -/
@[inline] def consumeCu (st : VmState) (cost : UInt64) : Option VmState :=
  if st.cu < 0 || cost > st.cu.toUInt64 then
    none
  else
    some { st with cu := Int64.ofUInt64 (st.cu.toUInt64 - cost) }

/-! ## 2b. Pure Verified FIPS 180-4 SHA-256 (for `sol_sha256`) -/

/-- Canonical 32-byte all-zero pubkey (`default` return-data program ID). -/
def zeroPubkey32 : ByteArray := ByteArray.mk #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]

/-- FIPS 180-4 SHA-256 round constants `K[0..63]` (first 32 bits of fractional cube roots of primes). -/
private def sha256K : Array UInt32 := #[
  1116352408, 1899447441, 3049323471, 3921009573,  961987163, 1508970993, 2453635748, 2870763221,
  3624381080,  310598401,  607225278, 1426881987, 1925078388, 2162078206, 2614888103, 3248222580,
  3835390401, 4022224774,  264347078,  604807628,  770255983, 1249150122, 1555081692, 1996064986,
  2554220882, 2821834349, 2952996808, 3210313671, 3336571891, 3584528711,  113926993,  338241895,
   666307205,  773529912, 1294757372, 1396182291, 1695183700, 1986661051, 2177026350, 2456956037,
  2730485921, 2820302411, 3259730800, 3345764771, 3516065817, 3600352804, 4094571909,  275423344,
   430227734,  506948616,  659060556,  883997877,  958139571, 1322822218, 1537002063, 1747873779,
  1955562222, 2024104815, 2227730452, 2361852424, 2428436474, 2756734187, 3204031479, 3329325298
]

/-- 8-word SHA-256 chaining state. -/
structure Sha256Words where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32
  h5 : UInt32
  h6 : UInt32
  h7 : UInt32
  deriving Repr, BEq, DecidableEq

/-- Incremental FIPS 180-4 SHA-256 streaming state. -/
structure Sha256State where
  words    : Sha256Words
  buf      : ByteArray
  totalLen : UInt64

/-- Initial SHA-256 streaming state (FIPS 180-4 Section 5.3.3). -/
def sha256Init : Sha256State :=
  { words := {
      h0 := 0x6a09e667, h1 := 0xbb67ae85, h2 := 0x3c6ef372, h3 := 0xa54ff53a,
      h4 := 0x510e527f, h5 := 0x9b05688c, h6 := 0x1f83d9ab, h7 := 0x5be0cd19
    }
    buf := ByteArray.empty
    totalLen := 0 }

@[inline] private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def readU32BE (buf : ByteArray) (off : Nat) : UInt32 :=
  ((buf.get! off).toUInt32 <<< 24) |||
  ((buf.get! (off + 1)).toUInt32 <<< 16) |||
  ((buf.get! (off + 2)).toUInt32 <<< 8) |||
  (buf.get! (off + 3)).toUInt32

private def pushSliceBytes (dst src : ByteArray) (idx : Nat) : Nat → ByteArray
  | 0 => dst
  | k + 1 => pushSliceBytes (dst.push (src.get! idx)) src (idx + 1) k

private def pushZeroBytes (dst : ByteArray) : Nat → ByteArray
  | 0 => dst
  | k + 1 => pushZeroBytes (dst.push 0) k

/-- Pure FIPS 180-4 single 64-byte block compression function (`blk[off .. off + 64)`). -/
def sha256Compress (st : Sha256Words) (blk : ByteArray) (off : Nat) : Sha256Words :=
  let rec loadW (rem i : Nat) (acc : Array UInt32) : Array UInt32 :=
    match rem with
    | 0 => acc
    | k + 1 => loadW k (i + 1) (acc.push (readU32BE blk (off + i * 4)))
  let rec expandW (rem i : Nat) (w : Array UInt32) : Array UInt32 :=
    match rem with
    | 0 => w
    | k + 1 =>
      let w15 := w[i - 15]!
      let w2  := w[i - 2]!
      let s0  := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
      let s1  := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
      expandW k (i + 1) (w.push (w[i - 16]! + s0 + w[i - 7]! + s1))
  let w0 := loadW 16 0 (Array.emptyWithCapacity 64)
  let w  := expandW 48 16 w0
  let rec rounds (rem i : Nat) (a b c d e f g h : UInt32) : Sha256Words :=
    match rem with
    | 0 =>
      { h0 := st.h0 + a, h1 := st.h1 + b, h2 := st.h2 + c, h3 := st.h3 + d,
        h4 := st.h4 + e, h5 := st.h5 + f, h6 := st.h6 + g, h7 := st.h7 + h }
    | k + 1 =>
      let s1  := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch  := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1  := h + s1 + ch + sha256K[i]! + w[i]!
      let s0  := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2  := s0 + maj
      rounds k (i + 1) (t1 + t2) a b c (d + t1) e f g
  rounds 64 0 st.h0 st.h1 st.h2 st.h3 st.h4 st.h5 st.h6 st.h7

private def sha256FeedBlocks (st : Sha256Words) (src : ByteArray) (off : Nat) : Nat → Sha256Words
  | 0 => st
  | k + 1 => sha256FeedBlocks (sha256Compress st src off) src (off + 64) k

/-- Feed slice `src[srcOff .. srcOff + len)` into a streaming `Sha256State` without allocating
    an intermediate `.extract` slice. -/
def sha256UpdateSlice (st : Sha256State) (src : ByteArray) (srcOff len : Nat) : Sha256State :=
  let totalLen' := st.totalLen + len.toUInt64
  if st.buf.size + len < 64 then
    { st with buf := pushSliceBytes st.buf src srcOff len, totalLen := totalLen' }
  else if st.buf.size > 0 then
    let need := 64 - st.buf.size
    let blk := pushSliceBytes st.buf src srcOff need
    let w1 := sha256Compress st.words blk 0
    let remAfter := len - need
    let offAfter := srcOff + need
    let nFull := remAfter / 64
    let tail := remAfter % 64
    let w2 := sha256FeedBlocks w1 src offAfter nFull
    let buf' := pushSliceBytes (ByteArray.emptyWithCapacity tail) src (offAfter + nFull * 64) tail
    { words := w2, buf := buf', totalLen := totalLen' }
  else
    let nFull := len / 64
    let tail := len % 64
    let w2 := sha256FeedBlocks st.words src srcOff nFull
    let buf' := pushSliceBytes (ByteArray.emptyWithCapacity tail) src (srcOff + nFull * 64) tail
    { words := w2, buf := buf', totalLen := totalLen' }

@[inline] private def pushU32BE (dst : ByteArray) (w : UInt32) : ByteArray :=
  (((dst.push (w >>> 24).toUInt8).push (w >>> 16).toUInt8).push (w >>> 8).toUInt8).push w.toUInt8

/-- Finalize a `Sha256State` (FIPS 180-4 padding + 64-bit big-endian bit length) into a 32-byte digest. -/
def sha256Final (st : Sha256State) : ByteArray :=
  let n := st.buf.size
  -- `(119 - (n % 64)) % 64` never underflows in `Nat` and yields 55 for n=0, 0 for n=55, 63 for n=56.
  let padZeros := (119 - (n % 64)) % 64
  let bitLen : UInt64 := st.totalLen <<< 3
  let p1 := (pushZeroBytes (st.buf.push 0x80) padZeros)
  let p2 := pushU32BE (pushU32BE p1 (bitLen >>> 32).toUInt32) bitLen.toUInt32
  let fin := sha256FeedBlocks st.words p2 0 (p2.size / 64)
  let out := ByteArray.emptyWithCapacity 32
  pushU32BE (pushU32BE (pushU32BE (pushU32BE (pushU32BE (pushU32BE (pushU32BE (pushU32BE
    out fin.h0) fin.h1) fin.h2) fin.h3) fin.h4) fin.h5) fin.h6) fin.h7

/-- One-shot pure FIPS 180-4 SHA-256 over `msg`. -/
def sha256 (msg : ByteArray) : ByteArray :=
  sha256Final (sha256UpdateSlice sha256Init msg 0 msg.size)

/-- Kernel-verified NIST FIPS 180-4 SHA-256 test vectors (empty `""`, `"abc"`, and the 56-byte
    2-block padding-boundary vector `"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"`). -/
theorem sha256_fips180_4_vectors :
    sha256 ByteArray.empty = ByteArray.mk #[
      227, 176, 196, 66, 152, 252, 28, 20, 154, 251, 244, 200, 153, 111, 185, 36,
      39, 174, 65, 228, 100, 155, 147, 76, 164, 149, 153, 27, 120, 82, 184, 85] ∧
    sha256 "abc".toUTF8 = ByteArray.mk #[
      186, 120, 22, 191, 143, 1, 207, 234, 65, 65, 64, 222, 93, 174, 34, 35,
      176, 3, 97, 163, 150, 23, 122, 156, 180, 16, 255, 97, 242, 0, 21, 173] ∧
    sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 = ByteArray.mk #[
      36, 141, 106, 97, 210, 6, 56, 184, 229, 192, 38, 147, 12, 62, 96, 57,
      163, 60, 228, 89, 100, 255, 33, 103, 246, 236, 237, 212, 25, 219, 6, 193] := by
  decide +kernel

/-- The prime of Ed25519's field, `2 ^ 255 - 19`. -/
def ed25519P : Nat := 2 ^ 255 - 19

/-- Whether 32 bytes are the encoding of an Ed25519 point (Firedancer `fd_ed25519_point_validate`,
    curve25519-dalek `CompressedEdwardsY::decompress().is_some()`): the top bit (the sign of `x`) is
    ignored and `y` is taken modulo `p`; a point exists iff `(y² − 1)(d·y² + 1)` is a square
    modulo `p` (Euler's criterion, zero included), `d = −121665 / 121666`. -/
def ed25519OnCurve (b : ByteArray) : Bool :=
  let p := ed25519P
  let y := ((List.range 32).foldl (fun acc i => acc + (b.get! i).toNat * 256 ^ i) 0 % 2 ^ 255) % p
  let d := (p - 121665) * Nat.powMod 121666 (p - 2) p % p
  let y2 := y * y % p
  let x := (y2 + p - 1) % p * ((d * y2 + 1) % p) % p
  x == 0 || Nat.powMod x ((p - 1) / 2) p == 1

-- The base point's encoding is a point.
#guard ed25519OnCurve ⟨#[0x58, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
    0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
    0x66, 0x66, 0x66, 0x66]⟩

/-- The hash and the curve decision the program-derived-address syscalls compute: SHA-256 and
    whether 32 bytes are an Ed25519 point. The defaults are trjitt's own (`sha256`,
    `ed25519OnCurve`). A configuration related to another runtime carries that runtime's functions
    (solana-lift's carries Svm's `Crypto.Sha256.hash` and `Crypto.Ed25519.isOnCurve`), and the
    symbolic executor never computes them: a path keeps each call as a record
    (`Decompile.Sym.Call`) whose outputs are values of the run. -/
structure Crypto where
  sha256 : ByteArray → ByteArray := SvmSyscalls.sha256
  onCurve : ByteArray → Bool := ed25519OnCurve

instance : Inhabited Crypto := ⟨{}⟩

/-- The slot's sysvars as programs read them: each sysvar's 32-byte id and the account data the
    runtime's sysvar cache serves for it (Agave `SysvarCache`, Svm `SysvarCache.byId`). It is data
    of the bank a run executes in, carried by the run's syscall configuration
    (`SyscallCfg.sysvars`); a lifted path reads its bytes as values, never as constants. -/
abbrev SysvarTable := List (ByteArray × ByteArray)

/-- The data the table holds for `id` (its first entry for `id`). -/
def SysvarTable.find : SysvarTable → ByteArray → Option ByteArray
  | [], _ => none
  | (k, d) :: rest, id => if k == id then some d else SysvarTable.find rest id

/-- What the built-in syscalls read beyond the VM state: the program's VM configuration (its
    stack frame size and gaps), whether pointer alignment is checked, and where the input
    buffer starts on the host.

    `checkAligned` is `false` exactly for programs owned by the deprecated loader (Agave
    `InvokeContext::get_check_aligned`, Firedancer `fd_vm_is_check_align_enabled`).
    `inputHostBase` is the host address of the input buffer's first byte modulo 16 (Svm
    `InputRegion.hostBase`): Agave serializes the input into one `AlignedMemory<16>` buffer, so a
    whole-buffer input region starts at 0 modulo 16; the stack, heap and read-only buffers are
    16-aligned on the host as well. `extHostBase` holds the same residue for each further input
    region (`GuestMem.extRegions`, in order; a missing entry is 0): Svm `InputRegion.hostBase`,
    0 for an account's directly mapped data and the buffer offset for a serialized piece.

    `sysvars` is the slot's sysvar table the sysvar getters serve (`SysvarTable`), and
    `paramAddrRestrict` whether feature `syscall_parameter_address_restrictions` is active (a
    sysvar getter then refuses a destination at or above the input region). -/
structure SyscallCfg where
  vm            : AgaveConfig
  checkAligned  : Bool := true
  inputHostBase : Nat := 0
  extHostBase   : Array Nat := #[]
  sysvars       : SysvarTable := []
  paramAddrRestrict : Bool := false
  /-- The invocation depth `sol_get_stack_height` returns: 1 for a transaction's own
      instruction, one more for each cross-program invocation below it. -/
  stackHeight   : Nat := 1
  /-- The hash and curve decision of `sol_create_program_address` and
      `sol_try_find_program_address`. -/
  crypto        : Crypto := {}
  deriving Inhabited

/-- The syscall configuration of a verified program run by a non-deprecated loader from a
    whole-buffer input region. -/
def SyscallCfg.ofProgram (p : VerifiedProgram) : SyscallCfg := { vm := p.cfg }

/-- Offset into `r.data` of the syscall slice `[vaddr, vaddr + len)` (`len ≠ 0`) when `r` is the
    stack region of a configuration `cfg`.

    Without stack frame gaps this is `MemRegion.offsetOf`. With gaps (sBPF v0) it is the rule
    every runtime applies to a slice on the gapped stack: Agave `solana-sbpf` 0.28.0
    `MemoryRegion::vm_to_host_buffer` (`memory_region.rs` lines 384-404), Firedancer
    `fd_vm_mem_haddr`, Svm `Memory.translate` region 2. A slice whose first byte lies in a gap
    (an odd virtual frame) faults; otherwise the gap frames below it are squeezed out of the
    offset and the slice is the contiguous physical range from there, so a slice that runs past
    the end of its frame continues into the next physical frame and faults only past the end of
    the stack buffer. -/
def _root_.Trjitt.Sbpf.MemRegion.sliceOffset (r : MemRegion) (cfg : AgaveConfig) (vaddr len : UInt64) : Option Nat :=
  if cfg.enableStackFrameGaps && cfg.stackFrameSize != 0 then
    if vaddr ≥ r.vaddr then
      let off := (vaddr - r.vaddr).toNat
      let frameIdx := off / cfg.stackFrameSize
      if frameIdx % 2 == 1 then none
      else
        let physOff := (frameIdx / 2) * cfg.stackFrameSize + off % cfg.stackFrameSize
        if physOff + len.toNat ≤ r.data.size then some physOff else none
    else none
  else r.offsetOf vaddr len

theorem _root_.Trjitt.Sbpf.MemRegion.sliceOffset_fit {r : MemRegion} {cfg : AgaveConfig} {vaddr len : UInt64} {off : Nat}
    (h : r.sliceOffset cfg vaddr len = some off) : off + len.toNat ≤ r.data.size := by
  unfold MemRegion.sliceOffset at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h; assumption
        · cases h
    · cases h
  · unfold MemRegion.offsetOf at h
    split at h
    · dsimp only at h
      split at h
      · cases h; assumption
      · cases h
    · cases h

/-- Resolve a readable guest slice `[vaddr, vaddr + len)` to `(backingBuf, byteOff)` with
    ZERO `.extract` allocation (exact priority: `stack → input → heap → rodata → extRegions`,
    the order of `GuestMem.load`; the stack is translated by `MemRegion.sliceOffset`). -/
def resolveReadSlice (cfg : AgaveConfig) (m : GuestMem) (vaddr len : UInt64) : Option (ByteArray × Nat) :=
  if len == 0 then
    some (ByteArray.empty, 0)
  else
    match m.stack.sliceOffset cfg vaddr len with
    | some off => some (m.stack.data, off)
    | none =>
      match m.input.offsetOf vaddr len with
      | some off => some (m.input.data, off)
      | none =>
        match m.heap.offsetOf vaddr len with
        | some off => some (m.heap.data, off)
        | none =>
          match m.rodata.offsetOf vaddr len with
          | some off => some (m.rodata.data, off)
          | none =>
            match findExtRegionIdx m.extRegions vaddr len with
            | some (i, off) => some ((m.extRegions[i]!).data, off)
            | none => none

/-- Read a contiguous slice `[vaddr, vaddr + len)` from guest memory (exact priority:
    `stack → input → heap → rodata → extRegions`). Zero-length slices always succeed (matching
    `solana-sbpf`). -/
def readGuestSlice (cfg : AgaveConfig) (m : GuestMem) (vaddr len : UInt64) : Option ByteArray :=
  match resolveReadSlice cfg m vaddr len with
  | none => none
  | some (buf, off) =>
    if len == 0 then some ByteArray.empty
    else some (buf.extract off (off + len.toNat))

/-- Size-preserving byte-range copy from `src[srcOff .. srcOff + len)` into `dst[dstOff ..)`
    using C-speed `ByteArray.copySlice` (`0` byte-by-byte `.set!` recursion). -/
@[inline] def blitBytesSlice (dst : ByteArray) (dstOff : Nat) (src : ByteArray) (srcOff len : Nat) :
    ByteArray :=
  if srcOff + len ≤ src.size && dstOff + len ≤ dst.size then
    src.copySlice srcOff dst dstOff len false
  else dst

theorem blitBytesSlice_size (dst : ByteArray) (dstOff : Nat) (src : ByteArray) (srcOff len : Nat) :
    (blitBytesSlice dst dstOff src srcOff len).size = dst.size := by
  unfold blitBytesSlice
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    change ((dst.data.extract 0 dstOff ++ src.data.extract srcOff (srcOff + len) ++
             dst.data.extract (dstOff + min len (src.data.size - srcOff))).size) = dst.data.size
    simp only [Array.size_append, Array.size_extract]
    have hsrc : src.data.size = src.size := rfl
    have hdst : dst.data.size = dst.size := rfl
    omega
  · rfl

/-- Size-preserving byte-range overwrite into `dst` starting at `off` via `ByteArray.copySlice`. -/
@[inline] def blitBytes (dst : ByteArray) (off : Nat) (src : ByteArray) : ByteArray :=
  blitBytesSlice dst off src 0 src.size

theorem blitBytes_size (dst : ByteArray) (off : Nat) (src : ByteArray) :
    (blitBytes dst off src).size = dst.size :=
  blitBytesSlice_size dst off src 0 src.size

/-- Pure kernel specification for size-preserving byte-range fill. -/
def fillBytesSpec (dst : ByteArray) (off len : Nat) (val : UInt8) : ByteArray :=
  let rec go (k : Nat) (acc : ByteArray) : ByteArray :=
    match k with
    | 0 => acc
    | j + 1 => go j (acc.set! (off + j) val)
  go len dst

theorem fillBytesSpec_go_size (off : Nat) (val : UInt8) :
    ∀ k (acc : ByteArray), (fillBytesSpec.go off val k acc).size = acc.size := by
  intro k
  induction k with
  | zero => intro acc; rfl
  | succ j ih =>
    intro acc
    simp only [fillBytesSpec.go]
    rw [ih, ByteArray.size_set!]

/-- Fast size-preserving byte-range fill (`@[extern "trjitt_fill_bytes"]` SIMD `memset` in-place
    when `RC = 1`, backed by pure kernel specification `fillBytesSpec`). -/
@[extern "trjitt_fill_bytes"]
def fillBytes (dst : ByteArray) (off len : @& Nat) (val : UInt8) : ByteArray :=
  fillBytesSpec dst off len val

theorem fillBytes_size (dst : ByteArray) (off len : Nat) (val : UInt8) :
    (fillBytes dst off len val).size = dst.size :=
  fillBytesSpec_go_size off val len dst

/-- Where a syscall writes: one of the writable flat regions, or further input region `i`
    (`GuestMem.extRegions[i]`, as current mainnet maps an account's data). -/
inductive SliceDst where
  | stack | input | heap
  | ext (i : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The region a write destination names. -/
def SliceDst.region (m : GuestMem) : SliceDst → MemRegion
  | .stack => m.stack
  | .input => m.input
  | .heap => m.heap
  | .ext i => m.extRegions[i]!

/-- `m` with the bytes of the region `d` names replaced by `data`. -/
def _root_.Trjitt.Sbpf.GuestMem.setSlice (m : GuestMem) : SliceDst → ByteArray → GuestMem
  | .stack, d => { m with stack := { m.stack with data := d } }
  | .input, d => { m with input := { m.input with data := d } }
  | .heap, d => { m with heap := { m.heap with data := d } }
  | .ext i, d => { m with extRegions := m.extRegions.set! i { m.extRegions[i]! with data := d } }

/-- Where a syscall's write of `len` bytes at `vaddr` lands and at which offset: the stack
    (translated by `MemRegion.sliceOffset`), the input, the heap, then the first further input
    region holding it, never through the read-only image (the order of `GuestMem.store`; Svm
    `Memory.translate` for a store reaches every input region). Writability is not checked here. -/
def locateWrite (cfg : AgaveConfig) (m : GuestMem) (vaddr len : UInt64) : Option (SliceDst × Nat) :=
  match m.stack.sliceOffset cfg vaddr len with
  | some off => some (.stack, off)
  | none =>
    match m.input.offsetOf vaddr len with
    | some off => some (.input, off)
    | none =>
      match m.heap.offsetOf vaddr len with
      | some off => some (.heap, off)
      | none =>
        match m.rodata.offsetOf vaddr len with
        | some _ => none
        | none => (findExtRegionIdx m.extRegions vaddr len).map fun (i, off) => (.ext i, off)

/-- Copy `[srcOff, srcOff + len)` from `srcBuf` directly into writable guest memory at `dstVaddr`
    with ZERO intermediate `.extract` allocation, at the place `locateWrite` finds. -/
def blitGuestSliceFrom (cfg : AgaveConfig) (m : GuestMem) (dstVaddr : UInt64) (srcBuf : ByteArray)
    (srcOff : Nat) (len : UInt64) : Option GuestMem :=
  if len == 0 then
    some m
  else
    match locateWrite cfg m dstVaddr len with
    | some (d, off) =>
      if (d.region m).writable then
        some (m.setSlice d (blitBytesSlice (d.region m).data off srcBuf srcOff len.toNat))
      else none
    | none => none

/-- Write `src` into writable guest memory at `[vaddr, vaddr + src.size)` (`locateWrite`).
    Writes to `rodata` or out-of-bounds always fail with `none`. Zero-length writes succeed. -/
def writeGuestSlice (cfg : AgaveConfig) (m : GuestMem) (vaddr : UInt64) (src : ByteArray) : Option GuestMem :=
  if src.size == 0 then
    some m
  else if src.size ≥ UInt64.size then
    none
  else
    blitGuestSliceFrom cfg m vaddr src 0 (UInt64.ofNat src.size)

/-- Fill writable guest memory `[vaddr, vaddr + len)` with byte `val` (`locateWrite`). -/
def fillGuestSlice (cfg : AgaveConfig) (m : GuestMem) (vaddr len : UInt64) (val : UInt8) : Option GuestMem :=
  if len == 0 then
    some m
  else
    match locateWrite cfg m vaddr len with
    | some (d, off) =>
      if (d.region m).writable then
        some (m.setSlice d (fillBytes (d.region m).data off len.toNat val))
      else none
    | none => none

/-- Check whether `[vaddr, vaddr + len)` lies inside a writable guest region (`locateWrite`). -/
def canWriteGuestSlice (cfg : AgaveConfig) (m : GuestMem) (vaddr len : UInt64) : Bool :=
  if len == 0 then true
  else
    match locateWrite cfg m vaddr len with
    | some (d, _) => (d.region m).writable
    | none => false

/-- Host address, up to a multiple of 16, of the first byte of the slice `[vaddr, vaddr + len)`
    in the region the read dispatch resolves it to (Svm `Memory.hostAddr`): its offset in the
    stack or heap; in the read-only image, its offset in the image's 4 GiB region (the image's
    host buffer starts at the region's start, and trjitt's `rodata` may begin past it, at the
    first read-only section); `c.inputHostBase` plus its offset in the input buffer; and the
    region's `c.extHostBase` entry plus its offset in a further input region. -/
def hostOffset (c : SyscallCfg) (m : GuestMem) (vaddr len : UInt64) : Nat :=
  match m.stack.sliceOffset c.vm vaddr len with
  | some off => off
  | none =>
    match m.input.offsetOf vaddr len with
    | some off => c.inputHostBase + off
    | none =>
      match m.heap.offsetOf vaddr len with
      | some off => off
      | none =>
        match m.rodata.offsetOf vaddr len with
        | some _ => (vaddr &&& 0xffffffff).toNat
        | none =>
          match findExtRegionIdx m.extRegions vaddr len with
          | some (i, off) => c.extHostBase.getD i 0 + off
          | none => 0

/-- The host offset (`hostOffset`) of a slice the read dispatch places on the stack, the heap or
    the read-only image, the placements whose host address does not depend on where the input
    regions lie on the host; `none` for a slice in an input region or outside memory. -/
def fixedHostOffset (cfg : AgaveConfig) (m : GuestMem) (vaddr len : UInt64) : Option Nat :=
  match m.stack.sliceOffset cfg vaddr len with
  | some off => some off
  | none =>
    match m.input.offsetOf vaddr len with
    | some _ => none
    | none =>
      match m.heap.offsetOf vaddr len with
      | some off => some off
      | none => (m.rodata.offsetOf vaddr len).map fun _ => (vaddr &&& 0xffffffff).toNat

theorem hostOffset_of_fixed {c : SyscallCfg} {m : GuestMem} {vaddr len : UInt64} {o : Nat}
    (h : fixedHostOffset c.vm m vaddr len = some o) : hostOffset c m vaddr len = o := by
  unfold fixedHostOffset at h
  unfold hostOffset
  cases h1 : m.stack.sliceOffset c.vm vaddr len with
  | some _ => rw [h1] at h; cases h; rfl
  | none =>
    rw [h1] at h
    cases h2 : m.input.offsetOf vaddr len with
    | some _ => rw [h2] at h; cases h
    | none =>
      rw [h2] at h
      cases h3 : m.heap.offsetOf vaddr len with
      | some _ => rw [h3] at h; cases h; rfl
      | none =>
        rw [h3] at h
        cases h4 : m.rodata.offsetOf vaddr len with
        | none => rw [h4] at h; cases h
        | some _ => rw [h4] at h; cases h; rfl

/-- The runtime's alignment check on a translated syscall pointer (Agave `translate_type_inner!`
    and `translate_slice_inner!` under `check_aligned`, Svm `finishTranslate`): where alignment is
    checked, a non-empty slice must start at a host address that is a multiple of `align`
    (a divisor of 16). -/
def hostAligned (c : SyscallCfg) (m : GuestMem) (vaddr len : UInt64) (align : Nat) : Bool :=
  !c.checkAligned || len == 0 || hostOffset c m vaddr len % align == 0

/-- Little-endian bytes of a 32-bit word. -/
def le32Bytes (v : UInt32) : ByteArray :=
  ByteArray.mk #[v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

/-- Zero-allocation in-place lexicographic byte comparison over `(s1, off1)` and `(s2, off2)`
    returning the first signed byte difference `(s1[off1+i] - s2[off2+i]) : Int32`. -/
def compareBytesDiffAt (s1 : ByteArray) (off1 : Nat) (s2 : ByteArray) (off2 : Nat) (n : Nat) : Int32 :=
  let rec go (i1 i2 rem : Nat) : Int32 :=
    match rem with
    | 0 => 0
    | k + 1 =>
      let b1 := s1.get! i1
      let b2 := s2.get! i2
      if b1 != b2 then
        Int32.ofUInt32 (b1.toUInt32 - b2.toUInt32)
      else
        go (i1 + 1) (i2 + 1) k
  go off1 off2 n

/-- Lexicographic byte comparison returning first signed byte difference `(s1[i] - s2[i]) : Int32`. -/
@[inline] def compareBytesDiff (s1 s2 : ByteArray) (n : Nat) : Int32 :=
  compareBytesDiffAt s1 0 s2 0 n

/-- Strict RFC 3629 UTF-8 validation directly over slice `[off, off + len)` of `buf`
    (`0` `.extract` allocations; matches `trjitt_is_valid_utf8` and Agave `sol_log_` bit-for-bit). -/
def isValidUtf8Slice (buf : ByteArray) (off len : Nat) : Bool :=
  let rec go (rem idx : Nat) : Bool :=
    match rem with
    | 0 => true
    | r + 1 =>
      let b0 := buf.get! idx
      if b0 ≤ 0x7F then
        go r (idx + 1)
      else if b0 ≥ 0xC2 && b0 ≤ 0xDF then
        match r with
        | 0 => false
        | r1 + 1 =>
          let b1 := buf.get! (idx + 1)
          if (b1 &&& 0xC0) == 0x80 then go r1 (idx + 2) else false
      else if b0 == 0xE0 then
        match r with
        | r2 + 2 =>
          let b1 := buf.get! (idx + 1)
          let b2 := buf.get! (idx + 2)
          if b1 ≥ 0xA0 && b1 ≤ 0xBF && (b2 &&& 0xC0) == 0x80 then go r2 (idx + 3) else false
        | _ => false
      else if (b0 ≥ 0xE1 && b0 ≤ 0xEC) || (b0 ≥ 0xEE && b0 ≤ 0xEF) then
        match r with
        | r2 + 2 =>
          let b1 := buf.get! (idx + 1)
          let b2 := buf.get! (idx + 2)
          if (b1 &&& 0xC0) == 0x80 && (b2 &&& 0xC0) == 0x80 then go r2 (idx + 3) else false
        | _ => false
      else if b0 == 0xED then
        match r with
        | r2 + 2 =>
          let b1 := buf.get! (idx + 1)
          let b2 := buf.get! (idx + 2)
          if b1 ≥ 0x80 && b1 ≤ 0x9F && (b2 &&& 0xC0) == 0x80 then go r2 (idx + 3) else false
        | _ => false
      else if b0 == 0xF0 then
        match r with
        | r3 + 3 =>
          let b1 := buf.get! (idx + 1)
          let b2 := buf.get! (idx + 2)
          let b3 := buf.get! (idx + 3)
          if b1 ≥ 0x90 && b1 ≤ 0xBF && (b2 &&& 0xC0) == 0x80 && (b3 &&& 0xC0) == 0x80 then
            go r3 (idx + 4)
          else false
        | _ => false
      else if b0 ≥ 0xF1 && b0 ≤ 0xF3 then
        match r with
        | r3 + 3 =>
          let b1 := buf.get! (idx + 1)
          let b2 := buf.get! (idx + 2)
          let b3 := buf.get! (idx + 3)
          if (b1 &&& 0xC0) == 0x80 && (b2 &&& 0xC0) == 0x80 && (b3 &&& 0xC0) == 0x80 then
            go r3 (idx + 4)
          else false
        | _ => false
      else if b0 == 0xF4 then
        match r with
        | r3 + 3 =>
          let b1 := buf.get! (idx + 1)
          let b2 := buf.get! (idx + 2)
          let b3 := buf.get! (idx + 3)
          if b1 ≥ 0x80 && b1 ≤ 0x8F && (b2 &&& 0xC0) == 0x80 && (b3 &&& 0xC0) == 0x80 then
            go r3 (idx + 4)
          else false
        | _ => false
      else
        false
  go len off

theorem memLayoutEq_setSlice (m : GuestMem) (d : SliceDst) (data : ByteArray)
    (hsz : data.size = (d.region m).data.size) :
    MemLayoutEq m (m.setSlice d data) ∧ (m.setSlice d data).rodata = m.rodata := by
  cases d <;> simp_all [MemLayoutEq, GuestMem.setSlice, SliceDst.region]

theorem memLayoutEq_blitGuestSliceFrom {cfg : AgaveConfig} {m m' : GuestMem} {vaddr : UInt64}
    {srcBuf : ByteArray} {srcOff : Nat} {len : UInt64}
    (h : blitGuestSliceFrom cfg m vaddr srcBuf srcOff len = some m') :
    MemLayoutEq m m' ∧ m'.rodata = m.rodata := by
  unfold blitGuestSliceFrom at h
  split at h
  · injection h with h; subst h; exact ⟨memLayoutEq_refl m, rfl⟩
  · split at h
    · split at h
      · injection h with h; subst h
        exact memLayoutEq_setSlice _ _ _ (blitBytesSlice_size ..)
      · cases h
    · cases h

theorem memLayoutEq_writeGuestSlice {cfg : AgaveConfig} {m m' : GuestMem} {vaddr : UInt64} {src : ByteArray}
    (h : writeGuestSlice cfg m vaddr src = some m') :
    MemLayoutEq m m' ∧ m'.rodata = m.rodata := by
  unfold writeGuestSlice at h
  split at h
  · injection h with h; subst h; exact ⟨by simp [MemLayoutEq], rfl⟩
  · split at h
    · cases h
    · exact memLayoutEq_blitGuestSliceFrom h

theorem memLayoutEq_fillGuestSlice {cfg : AgaveConfig} {m m' : GuestMem} {vaddr len : UInt64} {val : UInt8}
    (h : fillGuestSlice cfg m vaddr len val = some m') :
    MemLayoutEq m m' ∧ m'.rodata = m.rodata := by
  unfold fillGuestSlice at h
  split at h
  · injection h with h; subst h; exact ⟨memLayoutEq_refl m, rfl⟩
  · split at h
    · split at h
      · injection h with h; subst h
        exact memLayoutEq_setSlice _ _ _ (fillBytes_size ..)
      · cases h
    · cases h

/-! ## 3. Pure Verified Solana Built-In Syscall Handler (`solanaBuiltinSyscallHandler`) -/

/-- Whether a sysvar getter may write at `out` (Svm `Sys.sysvarOut`, after the charge): programs of
    the deprecated loader (`checkAligned = false`) have no sysvar syscalls, and with feature
    `syscall_parameter_address_restrictions` the destination lies below the input region. -/
def sysvarOutOk (c : SyscallCfg) (out : UInt64) : Bool :=
  c.checkAligned && !(c.paramAddrRestrict && out ≥ 0x400000000)

/-- How every sysvar getter that continues ends: `bytes` written at `dst` and `r0` set. -/
def sysvarWrite (c : SyscallCfg) (st1 : VmState) (dst : UInt64) (bytes : ByteArray) (r0 : UInt64) :
    StepOutcome :=
  match writeGuestSlice c.vm st1.mem dst bytes with
  | none => .halt .syscallAbort st1
  | some mem' => .cont ({ st1 with mem := mem' }.setReg 0 r0)

/-- `n` zero bytes (Svm `Bytes.zeros`). -/
def zeroBytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- A typed sysvar getter (`sol_get_clock_sysvar`, `sol_get_rent_sysvar`; Svm `Sys.getClock`,
    `Sys.getRent`): `cost` units, then at `r1`, 8-aligned, the `size` bytes the table holds for `id`
    followed by `n - size` zero bytes of the `#[repr(C)]` struct's padding, and `r0 = 0`. A sysvar
    the table lacks, or holds at another size, stops the program, as the runtime's absent sysvar
    does. -/
def typedSysvar (c : SyscallCfg) (id : ByteArray) (size n : Nat) (cost : UInt64) (st : VmState) :
    StepOutcome :=
  match consumeCu st cost with
  | none => .halt .syscallAbort { st with cu := 0 }
  | some st1 =>
    if !sysvarOutOk c (st.getReg 1) || !hostAligned c st1.mem (st.getReg 1) n.toUInt64 8 then
      .halt .syscallAbort st1
    else
      match c.sysvars.find id with
      | none => .halt .syscallAbort st1
      | some d =>
        if d.size != size then .halt .syscallAbort st1
        else sysvarWrite c st1 (st.getReg 1) (d ++ zeroBytes (n - size)) 0

/-- `sol_get_sysvar(id = r1, out = r2, offset = r3, len = r4)` (SIMD-0127; Svm `Sys.getSysvar`):
    `len` bytes of the table's data for `id` from `offset` and `r0 = 0`; `r0 = 2`, writing nothing,
    for an id the table lacks, and `r0 = 1` for a range past the data's end. The destination must
    be writable whatever the result. -/
def getSysvar (c : SyscallCfg) (st : VmState) : StepOutcome :=
  let r1 := st.getReg 1
  let r2 := st.getReg 2
  let r3 := st.getReg 3
  let r4 := st.getReg 4
  match consumeCu st (100 + memOpCuCost r4) with
  | none => .halt .syscallAbort { st with cu := 0 }
  | some st1 =>
    if !sysvarOutOk c r2 then .halt .syscallAbort st1
    else if !canWriteGuestSlice c.vm st1.mem r2 r4 then .halt .syscallAbort st1
    else
      match readGuestSlice c.vm st1.mem r1 32 with
      | none => .halt .syscallAbort st1
      | some id =>
        if r3 + r4 < r3 then .halt .syscallAbort st1
        else
          match c.sysvars.find id with
          | none => sysvarWrite c st1 r2 ByteArray.empty 2
          | some d =>
            if d.size < (r3 + r4).toNat then sysvarWrite c st1 r2 ByteArray.empty 1
            else sysvarWrite c st1 r2 (d.extract r3.toNat (r3 + r4).toNat) 0

/-- The marker every program-derived address hashes last. -/
def pdaMarker : ByteArray := "ProgramDerivedAddress".toUTF8

/-- `FD_VM_CREATE_PROGRAM_ADDRESS_UNITS`: a derivation's units, charged once more for every bump
    `sol_try_find_program_address` tries in vain. -/
def pdaUnits : UInt64 := 1500

/-- The seeds of a derivation, concatenated: the `k` slices whose `(vaddr, len)` descriptors start at
    `descs[dOff + 16 * idx]`, each at most 32 bytes and readable, appended to `acc` in order
    (Svm `Sys.translatePdaInputs`). -/
def pdaSeedBytes (cfg : AgaveConfig) (m : GuestMem) (descs : ByteArray) (dOff : Nat) :
    Nat → Nat → ByteArray → Option ByteArray
  | 0, _, acc => some acc
  | k + 1, idx, acc =>
    let sptr := Sbpf.readU64LE descs (dOff + idx * 16)
    let slen := Sbpf.readU64LE descs (dOff + idx * 16 + 8)
    if slen > 32 then none
    else
      match readGuestSlice cfg m sptr slen with
      | none => none
      | some b => pdaSeedBytes cfg m descs dOff k (idx + 1) (acc ++ b)

/-- The inputs of a derivation at `r1` (descriptors), `r2` (their count, at most `maxSeeds`) and
    `r3` (the program id): the seeds concatenated and the 32 id bytes. -/
def pdaRead (cfg : AgaveConfig) (st : VmState) (maxSeeds : UInt64) : Option (ByteArray × ByteArray) :=
  if st.getReg 2 > maxSeeds then none
  else
    match resolveReadSlice cfg st.mem (st.getReg 1) (st.getReg 2 * 16) with
    | none => none
    | some (descs, dOff) =>
      match pdaSeedBytes cfg st.mem descs dOff (st.getReg 2).toNat 0 ByteArray.empty with
      | none => none
      | some seeds => (readGuestSlice cfg st.mem (st.getReg 3) 32).map (seeds, ·)

/-- `pdaRead`, with the descriptor array 8-aligned on the host as the runtime's translation
    requires. -/
def pdaInputs (c : SyscallCfg) (st : VmState) (maxSeeds : UInt64) : Option (ByteArray × ByteArray) :=
  if st.getReg 2 != 0 && !hostAligned c st.mem (st.getReg 1) (st.getReg 2 * 16) 8 then none
  else pdaRead c.vm st maxSeeds

/-- The message of the candidate with bump `255 - i` (Svm `derivePda` with `some bump`). -/
def pdaBumpMsg (seeds pid : ByteArray) (i : Nat) : ByteArray :=
  seeds ++ ByteArray.mk #[(255 - i).toUInt8] ++ pid ++ pdaMarker

/-- The bump search of `sol_try_find_program_address` from candidate `i` (bump `255 - i`) with `n`
    candidates left: the first candidate whose digest is not a curve point, and that digest. -/
def pdaFind (cr : Crypto) (seeds pid : ByteArray) : Nat → Nat → Option (Nat × ByteArray)
  | _, 0 => none
  | i, n + 1 =>
    let h := cr.sha256 (pdaBumpMsg seeds pid i)
    if cr.onCurve h then pdaFind cr seeds pid (i + 1) n else some (i, h)

/-- Whether two writes of 32 bytes at `r4` and one byte at `r5` land on disjoint offsets, as the
    runtime's `translate_mut!` requires of them. -/
def pdaOutsApart (cfg : AgaveConfig) (m : GuestMem) (out bump : UInt64) : Bool :=
  match locateWrite cfg m out 32, locateWrite cfg m bump 1 with
  | some (_, o1), some (_, o2) => o2 + 1 ≤ o1 || o1 + 32 ≤ o2
  | _, _ => false

/-- `sol_create_program_address(seeds = r1, count = r2, program id = r3, out = r4)` and
    `sol_try_find_program_address(.., bump out = r5)` (Svm `Sys.createProgramAddress`,
    `Sys.tryFindProgramAddress`), computing the hash and the curve decision with `c.crypto`.
    A derivation whose digest is a curve point gives no address: `r0 = 1` and nothing written;
    otherwise the digest is written at `r4` and `r0 = 0`. The search tries bumps 255, 254, …,
    charging `pdaUnits` for the call and again for every bump that gives no address, and writes
    the bump it took at `r5`. The handler stops the program on every input the runtime refuses, and
    also on the few it does not model: an unaligned descriptor array, seeds the runtime would refuse
    at another step, and a search with 16 seeds (none of its bumps can give an address). -/
def handlePdaSyscall (c : SyscallCfg) (hash : UInt32) (st : VmState) : StepOutcome :=
  if hash == SYS_SOL_CREATE_PROGRAM_ADDRESS then
    match pdaInputs c st 16 with
    | none => .halt .syscallAbort st
    | some (seeds, pid) =>
      match consumeCu st pdaUnits with
      | none => .halt .syscallAbort { st with cu := 0 }
      | some st1 =>
        let h := c.crypto.sha256 (seeds ++ pid ++ pdaMarker)
        if c.crypto.onCurve h then sysvarWrite c st1 (st.getReg 4) ByteArray.empty 1
        else sysvarWrite c st1 (st.getReg 4) h 0
  else if hash == SYS_SOL_TRY_FIND_PROGRAM_ADDRESS then
    match pdaInputs c st 15 with
    | none => .halt .syscallAbort st
    | some (seeds, pid) =>
      match pdaFind c.crypto seeds pid 0 255 with
      | none =>
        match consumeCu st (pdaUnits * 256) with
        | none => .halt .syscallAbort { st with cu := 0 }
        | some st1 => sysvarWrite c st1 (st.getReg 4) ByteArray.empty 1
      | some (k, h) =>
        match consumeCu st (pdaUnits * (k.toUInt64 + 1)) with
        | none => .halt .syscallAbort { st with cu := 0 }
        | some st1 =>
          if !pdaOutsApart c.vm st1.mem (st.getReg 4) (st.getReg 5) then .halt .syscallAbort st1
          else
            match writeGuestSlice c.vm st1.mem (st.getReg 4) h with
            | none => .halt .syscallAbort st1
            | some m1 =>
              sysvarWrite c { st1 with mem := m1 } (st.getReg 5) (ByteArray.mk #[(255 - k).toUInt8]) 0
  else .halt .syscallAbort st

/-- The sysvar syscalls: `sol_get_rent_sysvar`, `sol_get_clock_sysvar`, `sol_get_sysvar`, all
    served from the slot's table `c.sysvars`; then the derivations (`handlePdaSyscall`). -/
def handleSysvarSyscall (c : SyscallCfg) (hash : UInt32) (st : VmState) : StepOutcome :=
  if hash == SYS_SOL_GET_RENT_SYSVAR then typedSysvar c SYSVAR_RENT_ID 17 24 124 st
  else if hash == SYS_SOL_GET_CLOCK_SYSVAR then typedSysvar c SYSVAR_CLOCK_ID 40 40 140 st
  else if hash == SYS_SOL_GET_SYSVAR then getSysvar c st
  else handlePdaSyscall c hash st

/-- Overflow-safe sum of `rem` `(ptr, len)` 16-byte slice lengths for `sol_log_data`. -/
def logDataSumLengths (descs : ByteArray) (dOff : Nat) : Nat → Nat → UInt64 → Option UInt64
  | 0, _, acc => some acc
  | k + 1, idx, acc =>
    let slen := Sbpf.readU64LE descs (dOff + idx * 16 + 8)
    if slen > 0xFFFFFFFFFFFFFFFF - acc then none
    else logDataSumLengths descs dOff k (idx + 1) (acc + slen)

/-- Validate every non-empty slice descriptor `[sptr, sptr + slen)` for `sol_log_data`. -/
def logDataValidateSlices (cfg : AgaveConfig) (m : GuestMem) (descs : ByteArray) (dOff : Nat) :
    Nat → Nat → Bool
  | 0, _ => true
  | k + 1, idx =>
    let sptr := Sbpf.readU64LE descs (dOff + idx * 16)
    let slen := Sbpf.readU64LE descs (dOff + idx * 16 + 8)
    if slen > 0 && (resolveReadSlice cfg m sptr slen).isNone then false
    else logDataValidateSlices cfg m descs dOff k (idx + 1)

/-- Stream `rem` guest byte-slice descriptors through FIPS 180-4 SHA-256 with Agave per-slice CU
    charging (`max(10, slen / 2)` per slice). -/
def sha256FeedSlices (cfg : AgaveConfig) (descs : ByteArray) (dOff : Nat) :
    Nat → Nat → VmState → Sha256State → Except (ExitCode × VmState) (VmState × Sha256State)
  | 0, _, stCur, sha => .ok (stCur, sha)
  | k + 1, idx, stCur, sha =>
    let sptr := Sbpf.readU64LE descs (dOff + idx * 16)
    let slen := Sbpf.readU64LE descs (dOff + idx * 16 + 8)
    let half := slen / 2
    let scost : UInt64 := if half ≥ 10 then half else 10
    match consumeCu stCur scost with
    | none => .error (ExitCode.syscallAbort, { stCur with cu := 0 })
    | some stNext =>
      if slen == 0 then
        sha256FeedSlices cfg descs dOff k (idx + 1) stNext sha
      else
        match resolveReadSlice cfg stNext.mem sptr slen with
        | none => .error (ExitCode.syscallAbort, stNext)
        | some (sbuf, soff) =>
          sha256FeedSlices cfg descs dOff k (idx + 1) stNext (sha256UpdateSlice sha sbuf soff slen.toNat)

/-- Pure, total mainnet syscall sub-handler (`sol_log_pubkey`, `sol_log_data`,
    `sol_get_stack_height`, `sol_set_return_data`, `sol_get_return_data`, pure FIPS 180-4
    `sol_sha256`, falling through to `handleSysvarSyscall`). -/
def handleMainnetSyscall (c : SyscallCfg) (hash : UInt32) (st : VmState) : StepOutcome :=
  let r1 := st.getReg 1
  let r2 := st.getReg 2
  let r3 := st.getReg 3
  if hash == SYS_SOL_LOG_PUBKEY then
    match consumeCu st 100 with
    | none => .halt .syscallAbort { st with cu := 0 }
    | some st1 =>
      match resolveReadSlice c.vm st1.mem r1 32 with
      | none => .halt .syscallAbort st1
      | some _ => .cont (st1.setReg 0 0)
  else if hash == SYS_SOL_LOG_DATA then
    match consumeCu st 100 with
    | none => .halt .syscallAbort { st with cu := 0 }
    | some st1 =>
      if r2 > MAX_LOG_DATA_SLICES then
        .halt .syscallAbort st1
      else
        match resolveReadSlice c.vm st1.mem r1 (r2 * 16) with
        | none => .halt .syscallAbort st1
        | some (descs, dOff) =>
          if !hostAligned c st1.mem r1 (r2 * 16) 8 then .halt .syscallAbort st1 else
          match logDataSumLengths descs dOff r2.toNat 0 0 with
          | none => .halt .syscallAbort { st1 with cu := 0 }
          | some totalBytes =>
            let baseSlicesCost : UInt64 := r2 * 100
            if totalBytes > 0xFFFFFFFFFFFFFFFF - baseSlicesCost then
              .halt .syscallAbort { st1 with cu := 0 }
            else
              match consumeCu st1 (baseSlicesCost + totalBytes) with
              | none => .halt .syscallAbort { st1 with cu := 0 }
              | some st2 =>
                if !logDataValidateSlices c.vm st2.mem descs dOff r2.toNat 0 then
                  .halt .syscallAbort st2
                else
                  .cont (st2.setReg 0 0)
  else if hash == SYS_SOL_GET_STACK_HEIGHT then
    match consumeCu st 100 with
    | none => .halt .syscallAbort { st with cu := 0 }
    | some st1 => .cont (st1.setReg 0 c.stackHeight.toUInt64)
  else if hash == SYS_SOL_SET_RETURN_DATA then
    let cost : UInt64 := r2 / 250 + 100
    match consumeCu st cost with
    | none => .halt .syscallAbort { st with cu := 0 }
    | some st1 =>
      if r2 > MAX_RETURN_DATA then
        .halt .syscallAbort st1
      else
        match readGuestSlice c.vm st1.mem r1 r2 with
        | none => .halt .syscallAbort st1
        | some payload =>
          let pid := if st1.returnProgramId.size == 32 then st1.returnProgramId else zeroPubkey32
          .cont ({ st1 with returnData := payload, returnProgramId := pid }.setReg 0 0)
  else if hash == SYS_SOL_GET_RETURN_DATA then
    match consumeCu st 100 with
    | none => .halt .syscallAbort { st with cu := 0 }
    | some st1 =>
      let avail : UInt64 := st1.returnData.size.toUInt64
      let copyLen : UInt64 := if avail < r2 then avail else r2
      if copyLen == 0 then
        .cont (st1.setReg 0 avail)
      else
        match consumeCu st1 ((copyLen + 32) / 250) with
        | none => .halt .syscallAbort { st1 with cu := 0 }
        | some st2 =>
          match blitGuestSliceFrom c.vm st2.mem r1 st2.returnData 0 copyLen with
          | none => .halt .syscallAbort st2
          | some mem1 =>
            let pid := if st2.returnProgramId.size == 32 then st2.returnProgramId else zeroPubkey32
            match writeGuestSlice c.vm mem1 r3 pid with
            | none => .halt .syscallAbort st2
            | some mem2 => .cont ({ st2 with mem := mem2 }.setReg 0 avail)
  else if hash == SYS_SOL_SHA256 then
    if r2 > MAX_SHA256_SLICES then
      .halt .syscallAbort st
    else
      match consumeCu st 85 with
      | none => .halt .syscallAbort { st with cu := 0 }
      | some st1 =>
        if !canWriteGuestSlice c.vm st1.mem r3 32 then
          .halt .syscallAbort st1
        else
          match resolveReadSlice c.vm st1.mem r1 (r2 * 16) with
          | none => .halt .syscallAbort st1
          | some (descs, dOff) =>
            if !hostAligned c st1.mem r1 (r2 * 16) 8 then .halt .syscallAbort st1 else
            match sha256FeedSlices c.vm descs dOff r2.toNat 0 st1 sha256Init with
            | .error (reason, stErr) => .halt reason stErr
            | .ok (stEnd, shaEnd) =>
              let digest := sha256Final shaEnd
              match writeGuestSlice c.vm stEnd.mem r3 digest with
              | none => .halt .syscallAbort stEnd
              | some mem' => .cont ({ stEnd with mem := mem' }.setReg 0 0)
  else
    handleSysvarSyscall c hash st

/-- Every call that fails ends the program with `.syscallAbort`, whatever the reason. A call without the units for it leaves none.
Hosts report just this (exit code 7, and 0 units when the budget was too small), and the runtime tells it apart from the program's own
faults: `EbpfError::SyscallError` keeps the units that are left and gives the call's error, where a program that runs out of units or
faults itself loses them all and gives `ProgramFailedToComplete`.

Pure, total Solana SVM built-in syscall handler implementing core runtime syscalls with
exact Agave 4.x CU charging, overflow-safe zero-extract slice translation, strict `sol_panic_`
slice checks, strict RFC 3629 UTF-8 `sol_log_` checks, non-overlapping `sol_memcpy_`
enforcement, the runtime's stack-gap translation of every slice, and its host-address alignment
checks on `sol_memcmp_`'s result and on the slice-descriptor arrays of `sol_log_data` and
`sol_sha256`. -/
def solanaBuiltinSyscallHandler (c : SyscallCfg) : SyscallHandler := fun hash st =>
  let r1 := st.getReg 1
  let r2 := st.getReg 2
  let r3 := st.getReg 3
  let r4 := st.getReg 4
  if hash == SYS_ABORT then
    .halt .syscallAbort st
  else if hash == SYS_SOL_PANIC then
    match consumeCu st r2 with
    | none => .halt .syscallAbort { st with cu := 0 }
    | some st1 =>
      match resolveReadSlice c.vm st1.mem r1 r2 with
      | none => .halt .syscallAbort st1
      | some _ => .halt .syscallAbort st1
  else if hash == SYS_SOL_LOG then
    let cost : UInt64 := if r2 ≥ 100 then r2 else 100
    match consumeCu st cost with
    | none => .halt .syscallAbort { st with cu := 0 }
    | some st1 =>
      match resolveReadSlice c.vm st1.mem r1 r2 with
      | none => .halt .syscallAbort st1
      | some (buf, off) =>
        if !isValidUtf8Slice buf off r2.toNat then
          .halt .syscallAbort st1
        else
          .cont (st1.setReg 0 0)
  else if hash == SYS_SOL_LOG_64 || hash == SYS_SOL_LOG_COMPUTE_UNITS then
    match consumeCu st 100 with
    | none => .halt .syscallAbort { st with cu := 0 }
    | some st1 => .cont (st1.setReg 0 0)
  else if hash == SYS_SOL_MEMCPY then
    match consumeCu st (memOpCuCost r3) with
    | none => .halt .syscallAbort { st with cu := 0 }
    | some st1 =>
      if r3 > 0 && absDiffU64 r1 r2 < r3 then
        .halt .syscallAbort st1
      else
        match resolveReadSlice c.vm st1.mem r2 r3 with
        | none => .halt .syscallAbort st1
        | some (srcBuf, srcOff) =>
          match blitGuestSliceFrom c.vm st1.mem r1 srcBuf srcOff r3 with
          | none => .halt .syscallAbort st1
          | some mem' => .cont ({ st1 with mem := mem' }.setReg 0 0)
  else if hash == SYS_SOL_MEMMOVE then
    match consumeCu st (memOpCuCost r3) with
    | none => .halt .syscallAbort { st with cu := 0 }
    | some st1 =>
      match resolveReadSlice c.vm st1.mem r2 r3 with
      | none => .halt .syscallAbort st1
      | some (srcBuf, srcOff) =>
        match blitGuestSliceFrom c.vm st1.mem r1 srcBuf srcOff r3 with
        | none => .halt .syscallAbort st1
        | some mem' => .cont ({ st1 with mem := mem' }.setReg 0 0)
  else if hash == SYS_SOL_MEMSET then
    match consumeCu st (memOpCuCost r3) with
    | none => .halt .syscallAbort { st with cu := 0 }
    | some st1 =>
      match fillGuestSlice c.vm st1.mem r1 r3 r2.toUInt8 with
      | none => .halt .syscallAbort st1
      | some mem' => .cont ({ st1 with mem := mem' }.setReg 0 0)
  else if hash == SYS_SOL_MEMCMP then
    match consumeCu st (memOpCuCost r3) with
    | none => .halt .syscallAbort { st with cu := 0 }
    | some st1 =>
      match resolveReadSlice c.vm st1.mem r1 r3 with
      | none => .halt .syscallAbort st1
      | some (b1, off1) =>
        match resolveReadSlice c.vm st1.mem r2 r3 with
        | none => .halt .syscallAbort st1
        | some (b2, off2) =>
          let diff := compareBytesDiffAt b1 off1 b2 off2 r3.toNat
          match writeGuestSlice c.vm st1.mem r4 (le32Bytes diff.toUInt32) with
          | none => .halt .syscallAbort st1
          | some mem' =>
            if !hostAligned c st1.mem r4 4 4 then .halt .syscallAbort st1
            else .cont ({ st1 with mem := mem' }.setReg 0 0)
  else
    handleMainnetSyscall c hash st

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
    have hge0 : 0 ≤ st.cu.toInt := by
      have h0 : ¬ (st.cu.toInt < (0 : Int64).toInt) := by
        simpa [Int64.lt_iff_toInt_lt] using hok.1
      change ¬ (st.cu.toInt < 0) at h0
      omega
    have hleU : cost.toNat ≤ st.cu.toUInt64.toNat := by
      have hgt : ¬ (st.cu.toUInt64.toNat < cost.toNat) := by
        simpa [UInt64.lt_iff_toNat_lt] using hok.2
      omega
    have hbv : st.cu.toBitVec.toNat = st.cu.toUInt64.toNat := rfl
    have hcuInt : st.cu.toInt = st.cu.toBitVec.toInt := rfl
    have hcond := BitVec.toInt_eq_toNat_cond st.cu.toBitVec
    have hltHalf : 2 * st.cu.toBitVec.toNat < 2 ^ 64 := by
      by_cases hlt : 2 * st.cu.toBitVec.toNat < 2 ^ 64
      · exact hlt
      · simp only [hlt, ↓reduceIte] at hcond
        have hbound : st.cu.toBitVec.toNat < 2 ^ 64 := st.cu.toBitVec.isLt
        omega
    have hstEq : st.cu.toInt = (st.cu.toUInt64.toNat : Int) := by
      rw [hcuInt, hcond]
      simp only [hltHalf, ↓reduceIte]
      rw [hbv]
    have hsubNat : (st.cu.toUInt64 - cost).toNat = st.cu.toUInt64.toNat - cost.toNat := by
      exact UInt64.toNat_sub_of_le st.cu.toUInt64 cost (by rw [UInt64.le_iff_toNat_le]; exact hleU)
    have hsubBv : (Int64.ofUInt64 (st.cu.toUInt64 - cost)).toBitVec.toNat =
        st.cu.toUInt64.toNat - cost.toNat := by
      change (st.cu.toUInt64 - cost).toNat = _
      exact hsubNat
    have hlt2 : 2 * (Int64.ofUInt64 (st.cu.toUInt64 - cost)).toBitVec.toNat < 2 ^ 64 := by
      rw [hsubBv]; omega
    have hnewEq : (Int64.ofUInt64 (st.cu.toUInt64 - cost)).toInt =
        ((st.cu.toUInt64.toNat - cost.toNat : Nat) : Int) := by
      change (Int64.ofUInt64 (st.cu.toUInt64 - cost)).toBitVec.toInt = _
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [hlt2, ↓reduceIte]
      rw [hsubBv]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · dsimp only; rw [hnewEq]; omega
    · dsimp only; rw [hnewEq, hstEq]; omega

private theorem setReg_preserves_regsWf (vm : VmState) (r : Reg) (v : UInt64) (hwf : RegsWf vm) :
    RegsWf (vm.setReg r v) := by
  unfold RegsWf at hwf ⊢
  unfold VmState.setReg
  simpa [Array.size_set!] using hwf

theorem sysvarWrite_cont {c : SyscallCfg} {st1 st' : VmState} {dst : UInt64} {bytes : ByteArray}
    {r0 : UInt64} (h : sysvarWrite c st1 dst bytes r0 = .cont st') :
    ∃ mem', writeGuestSlice c.vm st1.mem dst bytes = some mem' ∧
      st' = { st1 with mem := mem' }.setReg 0 r0 := by
  unfold sysvarWrite at h
  split at h
  · cases h
  · rename_i mem' hw
    cases h
    exact ⟨mem', hw, rfl⟩

/-- Every sysvar getter and derivation that continues has charged its units, rewritten bytes of
    its memory without changing its layout, and set `r0`. -/
private theorem handleSysvarSyscall_cont {c : SyscallCfg} {hash : UInt32} {st st' : VmState}
    (h : handleSysvarSyscall c hash st = .cont st') :
    ∃ cost st1 r0 mem', consumeCu st cost = some st1 ∧
      MemLayoutEq st1.mem mem' ∧ mem'.rodata = st1.mem.rodata ∧
      st' = { st1 with mem := mem' }.setReg 0 r0 := by
  have one : ∀ {cost st1 dst bytes r0}, consumeCu st cost = some st1 →
      sysvarWrite c st1 dst bytes r0 = .cont st' →
      ∃ cost st1 r0 mem', consumeCu st cost = some st1 ∧
        MemLayoutEq st1.mem mem' ∧ mem'.rodata = st1.mem.rodata ∧
        st' = { st1 with mem := mem' }.setReg 0 r0 := by
    intro cost st1 dst bytes r0 hc h
    obtain ⟨mem', hw, rfl⟩ := sysvarWrite_cont h
    obtain ⟨hlay, hro⟩ := memLayoutEq_writeGuestSlice hw
    exact ⟨_, _, _, _, hc, hlay, hro, rfl⟩
  have typed : ∀ {id size n cost}, typedSysvar c id size n cost st = .cont st' →
      ∃ cost st1 r0 mem', consumeCu st cost = some st1 ∧
        MemLayoutEq st1.mem mem' ∧ mem'.rodata = st1.mem.rodata ∧
        st' = { st1 with mem := mem' }.setReg 0 r0 := by
    intro id size n cost h
    unfold typedSysvar at h
    split at h
    · cases h
    · rename_i st1 hc
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · exact one hc h
  unfold handleSysvarSyscall at h
  split at h
  · exact typed h
  split at h
  · exact typed h
  split at h
  · unfold getSysvar at h
    dsimp only at h
    split at h
    · cases h
    · rename_i st1 hc
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · exact one hc h
      split at h
      · exact one hc h
      · exact one hc h
  · unfold handlePdaSyscall at h
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i st1 hc
          dsimp only at h
          split at h
          · exact one hc h
          · exact one hc h
    split at h
    · split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · rename_i st1 hc
            exact one hc h
        · split at h
          · cases h
          · rename_i st1 hc
            split at h
            · cases h
            split at h
            · cases h
            · rename_i m1 hw1
              obtain ⟨mem', hw2, rfl⟩ := sysvarWrite_cont h
              obtain ⟨hlay1, hro1⟩ := memLayoutEq_writeGuestSlice hw1
              obtain ⟨hlay2, hro2⟩ := memLayoutEq_writeGuestSlice hw2
              exact ⟨_, _, _, _, hc, memLayoutEq_trans hlay1 hlay2, hro2.trans hro1, rfl⟩
    · cases h

private theorem handleSysvarSyscall_wf (c : SyscallCfg) : SyscallWf (handleSysvarSyscall c) := by
  intro hash st st' hwf hsys
  obtain ⟨cost, st1, r0, mem', hc, -, -, rfl⟩ := handleSysvarSyscall_cont hsys
  have h1 := (consumeCu_preserves_regs_mem hc).1
  exact setReg_preserves_regsWf { st1 with mem := mem' } 0 r0
    (by unfold RegsWf at hwf ⊢; simpa [h1] using hwf)

private theorem handleSysvarSyscall_invariants (c : SyscallCfg) (hash : UInt32) (st st' : VmState)
    (hsys : handleSysvarSyscall c hash st = .cont st') :
    MemLayoutEq st.mem st'.mem ∧
    st'.mem.rodata = st.mem.rodata ∧
    0 ≤ st'.cu.toInt ∧
    st'.cu.toInt ≤ st.cu.toInt := by
  obtain ⟨cost, st1, r0, mem', hc, hlay, hro, rfl⟩ := handleSysvarSyscall_cont hsys
  obtain ⟨_, hmem, hge0, hle⟩ := consumeCu_preserves_regs_mem hc
  rw [hmem] at hlay hro
  exact ⟨hlay, hro, hge0, hle⟩

private theorem consumeCu_pc_frames {st st1 : VmState} {cost : UInt64}
    (h : consumeCu st cost = some st1) : st1.pc = st.pc ∧ st1.frames = st.frames := by
  unfold consumeCu at h
  split at h
  · cases h
  · injection h with h; subst h; exact ⟨rfl, rfl⟩

private theorem sha256FeedSlices_props (cfg : AgaveConfig) (descs : ByteArray) (dOff : Nat) :
    ∀ rem idx stCur sha stEnd shaEnd,
      sha256FeedSlices cfg descs dOff rem idx stCur sha = .ok (stEnd, shaEnd) →
      stEnd.regs = stCur.regs ∧
      stEnd.mem = stCur.mem ∧
      stEnd.pc = stCur.pc ∧
      stEnd.frames = stCur.frames ∧
      (0 ≤ stCur.cu.toInt → 0 ≤ stEnd.cu.toInt) ∧
      stEnd.cu.toInt ≤ stCur.cu.toInt := by
  intro rem
  induction rem with
  | zero =>
    intro idx stCur sha stEnd shaEnd h
    simp only [sha256FeedSlices] at h
    injection h with h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, id, Int.le_refl _⟩
  | succ k ih =>
    intro idx stCur sha stEnd shaEnd h
    unfold sha256FeedSlices at h
    dsimp only at h
    cases hc : consumeCu stCur (if Sbpf.readU64LE descs (dOff + idx * 16 + 8) / 2 ≥ 10 then
        Sbpf.readU64LE descs (dOff + idx * 16 + 8) / 2 else 10) with
    | none => simp only [hc] at h; cases h
    | some stNext =>
      simp only [hc] at h
      obtain ⟨hregs1, hmem1, hge01, hle1⟩ := consumeCu_preserves_regs_mem hc
      obtain ⟨hpc1, hfr1⟩ := consumeCu_pc_frames hc
      split at h
      · obtain ⟨hregs2, hmem2, hpc2, hfr2, hge02, hle2⟩ := ih (idx + 1) stNext sha stEnd shaEnd h
        exact ⟨hregs2.trans hregs1, hmem2.trans hmem1, hpc2.trans hpc1, hfr2.trans hfr1,
               fun _ => hge02 hge01, Int.le_trans hle2 hle1⟩
      · cases hr : resolveReadSlice cfg stNext.mem (Sbpf.readU64LE descs (dOff + idx * 16))
            (Sbpf.readU64LE descs (dOff + idx * 16 + 8)) with
        | none => simp only [hr] at h; cases h
        | some s =>
          cases s with
          | mk sbuf soff =>
            simp only [hr] at h
            obtain ⟨hregs2, hmem2, hpc2, hfr2, hge02, hle2⟩ :=
              ih (idx + 1) stNext
                (sha256UpdateSlice sha sbuf soff (Sbpf.readU64LE descs (dOff + idx * 16 + 8)).toNat)
                stEnd shaEnd h
            exact ⟨hregs2.trans hregs1, hmem2.trans hmem1, hpc2.trans hpc1, hfr2.trans hfr1,
                   fun _ => hge02 hge01, Int.le_trans hle2 hle1⟩

private theorem handleSysvarSyscall_pc_frames (c : SyscallCfg) (hash : UInt32) (st st' : VmState)
    (hsys : handleSysvarSyscall c hash st = .cont st') :
    st'.pc = st.pc ∧ st'.frames = st.frames := by
  obtain ⟨cost, st1, r0, mem', hc, -, -, rfl⟩ := handleSysvarSyscall_cont hsys
  exact consumeCu_pc_frames (st1 := st1) hc

private theorem handleMainnetSyscall_props (c : SyscallCfg) (hash : UInt32) (st st' : VmState)
    (hsys : handleMainnetSyscall c hash st = .cont st') :
    (∃ r0, st'.regs = st.regs.set! 0 r0) ∧
    st'.pc = st.pc ∧
    st'.frames = st.frames ∧
    MemLayoutEq st.mem st'.mem ∧
    st'.mem.rodata = st.mem.rodata ∧
    0 ≤ st'.cu.toInt ∧
    st'.cu.toInt ≤ st.cu.toInt := by
  have hrefl : MemLayoutEq st.mem st.mem := by simp [MemLayoutEq]
  unfold handleMainnetSyscall at hsys
  dsimp only at hsys
  split at hsys
  · -- SYS_SOL_LOG_PUBKEY
    cases hc : consumeCu st 100 with
    | none => simp only [hc] at hsys; cases hsys
    | some st1 =>
      simp only [hc] at hsys
      cases hr : resolveReadSlice c.vm st1.mem (st.getReg 1) 32 with
      | none => simp only [hr] at hsys; cases hsys
      | some _ =>
        simp only [hr] at hsys; injection hsys with hsys; subst hsys
        obtain ⟨hregs, hmem, hge0, hle⟩ := consumeCu_preserves_regs_mem hc
        obtain ⟨hpc, hfr⟩ := consumeCu_pc_frames hc
        exact ⟨⟨_, by simp only [VmState.setReg, hregs]; rfl⟩,
               hpc, hfr, by simpa [VmState.setReg, hmem] using hrefl,
               by simp [VmState.setReg, hmem], hge0, hle⟩
  · split at hsys
    · -- SYS_SOL_LOG_DATA
      cases hc1 : consumeCu st 100 with
      | none => simp only [hc1] at hsys; cases hsys
      | some st1 =>
        simp only [hc1] at hsys
        split at hsys
        · cases hsys
        · cases hr : resolveReadSlice c.vm st1.mem (st.getReg 1) (st.getReg 2 * 16) with
          | none => simp only [hr] at hsys; cases hsys
          | some ds =>
            cases ds with
            | mk descs dOff =>
              simp only [hr] at hsys
              split at hsys
              · cases hsys
              cases hsum : logDataSumLengths descs dOff (st.getReg 2).toNat 0 0 with
              | none => simp only [hsum] at hsys; cases hsys
              | some totalBytes =>
                simp only [hsum] at hsys
                split at hsys
                · cases hsys
                · cases hc2 : consumeCu st1 (st.getReg 2 * 100 + totalBytes) with
                  | none => simp only [hc2] at hsys; cases hsys
                  | some st2 =>
                    simp only [hc2] at hsys
                    split at hsys
                    · cases hsys
                    · injection hsys with hsys; subst hsys
                      obtain ⟨hregs1, hmem1, _, hle1⟩ := consumeCu_preserves_regs_mem hc1
                      obtain ⟨hpc1, hfr1⟩ := consumeCu_pc_frames hc1
                      obtain ⟨hregs2, hmem2, hge02, hle2⟩ := consumeCu_preserves_regs_mem hc2
                      obtain ⟨hpc2, hfr2⟩ := consumeCu_pc_frames hc2
                      have hmem : st2.mem = st.mem := hmem2.trans hmem1
                      have hregs : st2.regs = st.regs := hregs2.trans hregs1
                      exact ⟨⟨_, by simp only [VmState.setReg, hregs]; rfl⟩,
                             hpc2.trans hpc1, hfr2.trans hfr1,
                             by simpa [VmState.setReg, hmem] using hrefl,
                             by simp [VmState.setReg, hmem], hge02, Int.le_trans hle2 hle1⟩
    · split at hsys
      · -- SYS_SOL_GET_STACK_HEIGHT
        cases hc : consumeCu st 100 with
        | none => simp only [hc] at hsys; cases hsys
        | some st1 =>
          simp only [hc] at hsys; injection hsys with hsys; subst hsys
          obtain ⟨hregs, hmem, hge0, hle⟩ := consumeCu_preserves_regs_mem hc
          obtain ⟨hpc, hfr⟩ := consumeCu_pc_frames hc
          exact ⟨⟨_, by simp only [VmState.setReg, hregs]; rfl⟩,
                 hpc, hfr, by simpa [VmState.setReg, hmem] using hrefl,
                 by simp [VmState.setReg, hmem], hge0, hle⟩
      · split at hsys
        · -- SYS_SOL_SET_RETURN_DATA
          cases hc : consumeCu st (st.getReg 2 / 250 + 100) with
          | none => simp only [hc] at hsys; cases hsys
          | some st1 =>
            simp only [hc] at hsys
            split at hsys
            · cases hsys
            · cases hr : readGuestSlice c.vm st1.mem (st.getReg 1) (st.getReg 2) with
              | none => simp only [hr] at hsys; cases hsys
              | some payload =>
                simp only [hr] at hsys; injection hsys with hsys; subst hsys
                obtain ⟨hregs, hmem, hge0, hle⟩ := consumeCu_preserves_regs_mem hc
                obtain ⟨hpc, hfr⟩ := consumeCu_pc_frames hc
                exact ⟨⟨_, by simp only [VmState.setReg, hregs]; rfl⟩,
                       hpc, hfr, by simpa [VmState.setReg, hmem] using hrefl,
                       by simp [VmState.setReg, hmem], hge0, hle⟩
        · split at hsys
          · -- SYS_SOL_GET_RETURN_DATA
            cases hc1 : consumeCu st 100 with
            | none => simp only [hc1] at hsys; cases hsys
            | some st1 =>
              simp only [hc1] at hsys
              generalize (if st1.returnData.size.toUInt64 < st.getReg 2 then
                st1.returnData.size.toUInt64 else st.getReg 2) = copyLen at hsys
              split at hsys
              · injection hsys with hsys; subst hsys
                obtain ⟨hregs1, hmem1, hge01, hle1⟩ := consumeCu_preserves_regs_mem hc1
                obtain ⟨hpc1, hfr1⟩ := consumeCu_pc_frames hc1
                exact ⟨⟨_, by simp only [VmState.setReg, hregs1]; rfl⟩,
                       hpc1, hfr1, by simpa [VmState.setReg, hmem1] using hrefl,
                       by simp [VmState.setReg, hmem1], hge01, hle1⟩
              · cases hc2 : consumeCu st1 ((copyLen + 32) / 250) with
                | none => simp only [hc2] at hsys; cases hsys
                | some st2 =>
                  simp only [hc2] at hsys
                  cases hb : blitGuestSliceFrom c.vm st2.mem (st.getReg 1) st2.returnData 0 copyLen with
                  | none => simp only [hb] at hsys; cases hsys
                  | some mem1 =>
                    simp only [hb] at hsys
                    cases hw : writeGuestSlice c.vm mem1 (st.getReg 3)
                        (if st2.returnProgramId.size == 32 then st2.returnProgramId else zeroPubkey32) with
                    | none => simp only [hw] at hsys; cases hsys
                    | some mem2 =>
                      simp only [hw] at hsys; injection hsys with hsys; subst hsys
                      obtain ⟨hregs1, hmem1, _, hle1⟩ := consumeCu_preserves_regs_mem hc1
                      obtain ⟨hpc1, hfr1⟩ := consumeCu_pc_frames hc1
                      obtain ⟨hregs2, hmem2, hge02, hle2⟩ := consumeCu_preserves_regs_mem hc2
                      obtain ⟨hpc2, hfr2⟩ := consumeCu_pc_frames hc2
                      obtain ⟨hlay1, hro1⟩ := memLayoutEq_blitGuestSliceFrom hb
                      obtain ⟨hlay2, hro2⟩ := memLayoutEq_writeGuestSlice hw
                      have hmem : st2.mem = st.mem := hmem2.trans hmem1
                      have hregs : st2.regs = st.regs := hregs2.trans hregs1
                      rw [hmem] at hlay1 hro1
                      exact ⟨⟨_, by simp only [VmState.setReg, hregs]; rfl⟩,
                             hpc2.trans hpc1, hfr2.trans hfr1,
                             memLayoutEq_trans hlay1 hlay2, hro2.trans hro1,
                             hge02, Int.le_trans hle2 hle1⟩
          · split at hsys
            · -- SYS_SOL_SHA256
              split at hsys
              · cases hsys
              · cases hc : consumeCu st 85 with
                | none => simp only [hc] at hsys; cases hsys
                | some st1 =>
                  simp only [hc] at hsys
                  split at hsys
                  · cases hsys
                  · cases hr : resolveReadSlice c.vm st1.mem (st.getReg 1) (st.getReg 2 * 16) with
                    | none => simp only [hr] at hsys; cases hsys
                    | some ds =>
                      cases ds with
                      | mk descs dOff =>
                        simp only [hr] at hsys
                        split at hsys
                        · cases hsys
                        cases hf : sha256FeedSlices c.vm descs dOff (st.getReg 2).toNat 0 st1 sha256Init with
                        | error e => simp only [hf] at hsys; cases hsys
                        | ok res =>
                          cases res with
                          | mk stEnd shaEnd =>
                            simp only [hf] at hsys
                            cases hw : writeGuestSlice c.vm stEnd.mem (st.getReg 3) (sha256Final shaEnd) with
                            | none => simp only [hw] at hsys; cases hsys
                            | some mem' =>
                              simp only [hw] at hsys; injection hsys with hsys; subst hsys
                              obtain ⟨hregs1, hmem1, hge01, hle1⟩ := consumeCu_preserves_regs_mem hc
                              obtain ⟨hpc1, hfr1⟩ := consumeCu_pc_frames hc
                              obtain ⟨hregs2, hmem2, hpc2, hfr2, hge02, hle2⟩ :=
                                sha256FeedSlices_props c.vm descs dOff (st.getReg 2).toNat 0 st1 sha256Init stEnd shaEnd hf
                              obtain ⟨hlay, hro⟩ := memLayoutEq_writeGuestSlice hw
                              have hmem : stEnd.mem = st.mem := hmem2.trans hmem1
                              have hregs : stEnd.regs = st.regs := hregs2.trans hregs1
                              rw [hmem] at hlay hro
                              exact ⟨⟨_, by simp only [VmState.setReg, hregs]; rfl⟩,
                                     hpc2.trans hpc1, hfr2.trans hfr1, hlay, hro,
                                     hge02 hge01, Int.le_trans hle2 hle1⟩
            · -- Fallback to handleSysvarSyscall
              have hwf : ∃ r0, st'.regs = st.regs.set! 0 r0 := by
                obtain ⟨cost, st1, r0, mem', hc, -, -, rfl⟩ := handleSysvarSyscall_cont hsys
                exact ⟨r0, by simp only [VmState.setReg, (consumeCu_preserves_regs_mem hc).1]; rfl⟩
              obtain ⟨hpc, hfr⟩ := handleSysvarSyscall_pc_frames c hash st st' hsys
              obtain ⟨hlay, hro, hge0, hle⟩ := handleSysvarSyscall_invariants c hash st st' hsys
              exact ⟨hwf, hpc, hfr, hlay, hro, hge0, hle⟩

/-- **Syscall Well-Formedness Theorem (`solanaBuiltinSyscallHandler_wf`):**
Every continuing invocation of `solanaBuiltinSyscallHandler` preserves the 11-register sBPF
register file (`RegsWf`), unlocking `optimizeSbpf_sound` for all real Solana programs! -/
theorem solanaBuiltinSyscallHandler_wf (c : SyscallCfg) : SyscallWf (solanaBuiltinSyscallHandler c) := by
  intro hash st st' hwf hsys
  unfold solanaBuiltinSyscallHandler at hsys
  dsimp only at hsys
  split at hsys
  · cases hsys
  · split at hsys
    · cases hc : consumeCu st (st.getReg 2) with
      | none => simp only [hc] at hsys; cases hsys
      | some st1 =>
        simp only [hc] at hsys
        cases hr : resolveReadSlice c.vm st1.mem (st.getReg 1) (st.getReg 2) <;> simp [hr] at hsys
    · split at hsys
      · cases hc : consumeCu st (if st.getReg 2 ≥ 100 then st.getReg 2 else 100) with
        | none => simp [hc] at hsys
        | some st1 =>
          simp only [hc] at hsys
          cases hr : resolveReadSlice c.vm st1.mem (st.getReg 1) (st.getReg 2) with
          | none => simp [hr] at hsys
          | some s =>
            cases s with
            | mk buf off =>
              simp only [hr] at hsys
              split at hsys
              · cases hsys
              · injection hsys with hsys; subst hsys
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
              · cases hr : resolveReadSlice c.vm st1.mem (st.getReg 2) (st.getReg 3) with
                | none => simp [hr] at hsys
                | some s =>
                  cases s with
                  | mk srcBuf srcOff =>
                    simp only [hr] at hsys
                    cases hw : blitGuestSliceFrom c.vm st1.mem (st.getReg 1) srcBuf srcOff (st.getReg 3) with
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
                cases hr : resolveReadSlice c.vm st1.mem (st.getReg 2) (st.getReg 3) with
                | none => simp [hr] at hsys
                | some s =>
                  cases s with
                  | mk srcBuf srcOff =>
                    simp only [hr] at hsys
                    cases hw : blitGuestSliceFrom c.vm st1.mem (st.getReg 1) srcBuf srcOff (st.getReg 3) with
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
                  cases hf : fillGuestSlice c.vm st1.mem (st.getReg 1) (st.getReg 3) (st.getReg 2).toUInt8 with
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
                    cases hr1 : resolveReadSlice c.vm st1.mem (st.getReg 1) (st.getReg 3) with
                    | none => simp [hr1] at hsys
                    | some s1 =>
                      cases s1 with
                      | mk b1 off1 =>
                        simp only [hr1] at hsys
                        cases hr2 : resolveReadSlice c.vm st1.mem (st.getReg 2) (st.getReg 3) with
                        | none => simp [hr2] at hsys
                        | some s2 =>
                          cases s2 with
                          | mk b2 off2 =>
                            simp only [hr2] at hsys
                            cases hs : writeGuestSlice c.vm st1.mem (st.getReg 4)
                                (le32Bytes (compareBytesDiffAt b1 off1 b2 off2 (st.getReg 3).toNat).toUInt32) with
                            | none => simp [hs] at hsys
                            | some mem' =>
                              simp only [hs] at hsys
                              split at hsys
                              · cases hsys
                              injection hsys with hsys; subst hsys
                              have h1 := (consumeCu_preserves_regs_mem hc).1
                              exact setReg_preserves_regsWf { st1 with mem := mem' } 0 0 (by unfold RegsWf at hwf ⊢; simpa [h1] using hwf)
                · obtain ⟨r0, hr⟩ := (handleMainnetSyscall_props c hash st st' hsys).1
                  unfold RegsWf at hwf ⊢
                  rw [hr, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
                  exact hwf

private theorem solanaBuiltinSyscallHandler_pc_frames (c : SyscallCfg) (hash : UInt32) (st st' : VmState)
    (hsys : solanaBuiltinSyscallHandler c hash st = .cont st') :
    st'.pc = st.pc ∧ st'.frames = st.frames := by
  unfold solanaBuiltinSyscallHandler at hsys
  dsimp only at hsys
  split at hsys
  · cases hsys
  · split at hsys
    · cases hc : consumeCu st (st.getReg 2) with
      | none => simp only [hc] at hsys; cases hsys
      | some st1 =>
        simp only [hc] at hsys
        cases hr : resolveReadSlice c.vm st1.mem (st.getReg 1) (st.getReg 2) <;> simp [hr] at hsys
    · split at hsys
      · cases hc : consumeCu st (if st.getReg 2 ≥ 100 then st.getReg 2 else 100) with
        | none => simp [hc] at hsys
        | some st1 =>
          simp only [hc] at hsys
          cases hr : resolveReadSlice c.vm st1.mem (st.getReg 1) (st.getReg 2) with
          | none => simp [hr] at hsys
          | some s =>
            cases s with
            | mk buf off =>
              simp only [hr] at hsys
              split at hsys
              · cases hsys
              · injection hsys with hsys; subst hsys
                exact consumeCu_pc_frames (st1 := st1) hc
      · split at hsys
        · cases hc : consumeCu st 100 with
          | none => simp [hc] at hsys
          | some st1 =>
            simp only [hc] at hsys; injection hsys with hsys; subst hsys
            exact consumeCu_pc_frames (st1 := st1) hc
        · split at hsys
          · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
            | none => simp [hc] at hsys
            | some st1 =>
              simp only [hc] at hsys
              split at hsys
              · cases hsys
              · cases hr : resolveReadSlice c.vm st1.mem (st.getReg 2) (st.getReg 3) with
                | none => simp [hr] at hsys
                | some s =>
                  cases s with
                  | mk srcBuf srcOff =>
                    simp only [hr] at hsys
                    cases hw : blitGuestSliceFrom c.vm st1.mem (st.getReg 1) srcBuf srcOff (st.getReg 3) with
                    | none => simp [hw] at hsys
                    | some mem' =>
                      simp only [hw] at hsys; injection hsys with hsys; subst hsys
                      exact consumeCu_pc_frames (st1 := st1) hc
          · split at hsys
            · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
              | none => simp [hc] at hsys
              | some st1 =>
                simp only [hc] at hsys
                cases hr : resolveReadSlice c.vm st1.mem (st.getReg 2) (st.getReg 3) with
                | none => simp [hr] at hsys
                | some s =>
                  cases s with
                  | mk srcBuf srcOff =>
                    simp only [hr] at hsys
                    cases hw : blitGuestSliceFrom c.vm st1.mem (st.getReg 1) srcBuf srcOff (st.getReg 3) with
                    | none => simp [hw] at hsys
                    | some mem' =>
                      simp only [hw] at hsys; injection hsys with hsys; subst hsys
                      exact consumeCu_pc_frames (st1 := st1) hc
            · split at hsys
              · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
                | none => simp [hc] at hsys
                | some st1 =>
                  simp only [hc] at hsys
                  cases hf : fillGuestSlice c.vm st1.mem (st.getReg 1) (st.getReg 3) (st.getReg 2).toUInt8 with
                  | none => simp [hf] at hsys
                  | some mem' =>
                    simp only [hf] at hsys; injection hsys with hsys; subst hsys
                    exact consumeCu_pc_frames (st1 := st1) hc
              · split at hsys
                · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
                  | none => simp [hc] at hsys
                  | some st1 =>
                    simp only [hc] at hsys
                    cases hr1 : resolveReadSlice c.vm st1.mem (st.getReg 1) (st.getReg 3) with
                    | none => simp [hr1] at hsys
                    | some s1 =>
                      cases s1 with
                      | mk b1 off1 =>
                        simp only [hr1] at hsys
                        cases hr2 : resolveReadSlice c.vm st1.mem (st.getReg 2) (st.getReg 3) with
                        | none => simp [hr2] at hsys
                        | some s2 =>
                          cases s2 with
                          | mk b2 off2 =>
                            simp only [hr2] at hsys
                            cases hs : writeGuestSlice c.vm st1.mem (st.getReg 4)
                                (le32Bytes (compareBytesDiffAt b1 off1 b2 off2 (st.getReg 3).toNat).toUInt32) with
                            | none => simp [hs] at hsys
                            | some mem' =>
                              simp only [hs] at hsys
                              split at hsys
                              · cases hsys
                              injection hsys with hsys; subst hsys
                              exact consumeCu_pc_frames (st1 := st1) hc
                · have hp := handleMainnetSyscall_props c hash st st' hsys
                  exact ⟨hp.2.1, hp.2.2.1⟩

/-- Every continuing invocation of `solanaBuiltinSyscallHandler` preserves the register file,
    `pc`, and `frames`. -/
theorem solanaBuiltinSyscallHandler_pcWf (c : SyscallCfg) : SyscallPcWf (solanaBuiltinSyscallHandler c) :=
  SyscallPcWf.mk (solanaBuiltinSyscallHandler_wf c)
    (fun hash st st' _ hs => solanaBuiltinSyscallHandler_pc_frames c hash st st' hs)


private theorem consumeCu_regs {st st1 : VmState} {cost : UInt64}
    (h : consumeCu st cost = some st1) : st1.regs = st.regs :=
  (consumeCu_preserves_regs_mem h).1

/-- Writing `r0` on top of an unchanged register file keeps the frame pointer. -/
private theorem fp_of_regs {st st1 : VmState} (h : st1.regs = st.regs) (v : UInt64) :
    (st1.setReg 0 v).getReg 10 = st.getReg 10 := by
  rw [vmState_getReg_setReg_ne _ 0 10 v (by decide)]
  unfold VmState.getReg
  rw [h]

private theorem handleMainnetSyscall_fp (c : SyscallCfg) (hash : UInt32) (st st' : VmState)
    (hsys : handleMainnetSyscall c hash st = .cont st') : st'.getReg 10 = st.getReg 10 := by
  obtain ⟨r0, hr⟩ := (handleMainnetSyscall_props c hash st st' hsys).1
  unfold VmState.getReg
  rw [hr]
  exact getElem_bang_set_bang_ne st.regs 0 10 r0 (by decide)

/-- Every continuing invocation of `solanaBuiltinSyscallHandler` preserves the frame pointer. -/
theorem solanaBuiltinSyscallHandler_fp (c : SyscallCfg) (hash : UInt32) (st st' : VmState)
    (hsys : solanaBuiltinSyscallHandler c hash st = .cont st') :
    st'.getReg 10 = st.getReg 10 := by
  unfold solanaBuiltinSyscallHandler at hsys
  dsimp only at hsys
  repeat' split at hsys
  all_goals first
    | (cases hsys; done)
    | exact handleMainnetSyscall_fp c hash st st' hsys
    | (injection hsys with hsys; subst hsys
       have h := consumeCu_regs ‹consumeCu st _ = some _›
       exact fp_of_regs h _)

/-- **Memory Layout, `.rodata` Immutability, & CU Monotonicity Theorem (`solanaBuiltin_invariants`):**
Every continuing invocation of `solanaBuiltinSyscallHandler` preserves `MemLayoutEq`, leaves
`.rodata` bit-for-bit untouched, and monotonically decreases `cu` without wrapping negative! -/
theorem solanaBuiltin_invariants (c : SyscallCfg) (hash : UInt32) (st st' : VmState)
    (hsys : solanaBuiltinSyscallHandler c hash st = .cont st') :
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
    · cases hc : consumeCu st (st.getReg 2) with
      | none => simp only [hc] at hsys; cases hsys
      | some st1 =>
        simp only [hc] at hsys
        cases hr : resolveReadSlice c.vm st1.mem (st.getReg 1) (st.getReg 2) <;> simp [hr] at hsys
    · split at hsys
      · cases hc : consumeCu st (if st.getReg 2 ≥ 100 then st.getReg 2 else 100) with
        | none => simp [hc] at hsys
        | some st1 =>
          simp only [hc] at hsys
          cases hr : resolveReadSlice c.vm st1.mem (st.getReg 1) (st.getReg 2) with
          | none => simp [hr] at hsys
          | some s =>
            cases s with
            | mk buf off =>
              simp only [hr] at hsys
              split at hsys
              · cases hsys
              · injection hsys with hsys; subst hsys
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
              · cases hr : resolveReadSlice c.vm st1.mem (st.getReg 2) (st.getReg 3) with
                | none => simp [hr] at hsys
                | some s =>
                  cases s with
                  | mk srcBuf srcOff =>
                    simp only [hr] at hsys
                    cases hw : blitGuestSliceFrom c.vm st1.mem (st.getReg 1) srcBuf srcOff (st.getReg 3) with
                    | none => simp [hw] at hsys
                    | some mem' =>
                      simp only [hw] at hsys; injection hsys with hsys; subst hsys
                      obtain ⟨_, hmem, hge0, hle⟩ := consumeCu_preserves_regs_mem hc
                      obtain ⟨hlay, hro⟩ := memLayoutEq_blitGuestSliceFrom hw
                      rw [hmem] at hlay hro
                      exact ⟨hlay, hro, hge0, hle⟩
          · split at hsys
            · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
              | none => simp [hc] at hsys
              | some st1 =>
                simp only [hc] at hsys
                cases hr : resolveReadSlice c.vm st1.mem (st.getReg 2) (st.getReg 3) with
                | none => simp [hr] at hsys
                | some s =>
                  cases s with
                  | mk srcBuf srcOff =>
                    simp only [hr] at hsys
                    cases hw : blitGuestSliceFrom c.vm st1.mem (st.getReg 1) srcBuf srcOff (st.getReg 3) with
                    | none => simp [hw] at hsys
                    | some mem' =>
                      simp only [hw] at hsys; injection hsys with hsys; subst hsys
                      obtain ⟨_, hmem, hge0, hle⟩ := consumeCu_preserves_regs_mem hc
                      obtain ⟨hlay, hro⟩ := memLayoutEq_blitGuestSliceFrom hw
                      rw [hmem] at hlay hro
                      exact ⟨hlay, hro, hge0, hle⟩
            · split at hsys
              · cases hc : consumeCu st (memOpCuCost (st.getReg 3)) with
                | none => simp [hc] at hsys
                | some st1 =>
                  simp only [hc] at hsys
                  cases hf : fillGuestSlice c.vm st1.mem (st.getReg 1) (st.getReg 3) (st.getReg 2).toUInt8 with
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
                    cases hr1 : resolveReadSlice c.vm st1.mem (st.getReg 1) (st.getReg 3) with
                    | none => simp [hr1] at hsys
                    | some s1 =>
                      cases s1 with
                      | mk b1 off1 =>
                        simp only [hr1] at hsys
                        cases hr2 : resolveReadSlice c.vm st1.mem (st.getReg 2) (st.getReg 3) with
                        | none => simp [hr2] at hsys
                        | some s2 =>
                          cases s2 with
                          | mk b2 off2 =>
                            simp only [hr2] at hsys
                            cases hs : writeGuestSlice c.vm st1.mem (st.getReg 4)
                                (le32Bytes (compareBytesDiffAt b1 off1 b2 off2 (st.getReg 3).toNat).toUInt32) with
                            | none => simp [hs] at hsys
                            | some mem' =>
                              simp only [hs] at hsys
                              split at hsys
                              · cases hsys
                              injection hsys with hsys; subst hsys
                              obtain ⟨_, hmem, hge0, hle⟩ := consumeCu_preserves_regs_mem hc
                              obtain ⟨hlay, hro⟩ := memLayoutEq_writeGuestSlice hs
                              rw [hmem] at hlay hro
                              exact ⟨hlay, hro, hge0, hle⟩
                · exact (handleMainnetSyscall_props c hash st st' hsys).2.2.2

/-- **Overlapping `sol_memcpy_` Abort Soundness (`solanaBuiltin_memcpy_overlap_aborts`):**
Whenever `len > 0`, `|dst - src| < len`, and sufficient CU remain, `sol_memcpy_` halts with
`.syscallAbort` without mutating any guest memory! -/
theorem solanaBuiltin_memcpy_overlap_aborts (c : SyscallCfg) (st st1 : VmState)
    (hcu : consumeCu st (memOpCuCost (st.getReg 3)) = some st1)
    (hlen : st.getReg 3 > 0)
    (hov : absDiffU64 (st.getReg 1) (st.getReg 2) < st.getReg 3) :
    solanaBuiltinSyscallHandler c SYS_SOL_MEMCPY st = .halt .syscallAbort st1 ∧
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

/-! ## 5. ABI-Locked `LeanSvmJitContext` (`0xCC0`), `TrjittNativeCtx` (`0x918`), `TrjittExtRegion` (`0x20`), & `TrjittHostConfig` (`0x20`) Layout Proofs -/

structure AbiField where
  name   : String
  offset : Nat
  size   : Nat
  align  : Nat
  deriving Repr, BEq, DecidableEq

/-- Exact field table for `LeanSvmJitContext` (`include/lean_svm_jit.h`, `sizeof == 0xCC0 == 3264`). -/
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

/-- Exact field table for `TrjittNativeCtx` (`include/trjitt_host.h`, `sizeof == 0x918 == 2328`). -/
def trjittNativeCtxFields : List AbiField := [
  { name := "regs",               offset := 0x00,  size := 88, align := 8 },
  { name := "cu",                 offset := 0x58,  size := 8,  align := 8 },
  { name := "exit_code",          offset := 0x60,  size := 4,  align := 4 },
  { name := "syscall_id",         offset := 0x64,  size := 4,  align := 4 },
  { name := "rodata_ptr",         offset := 0x68,  size := 8,  align := 8 },
  { name := "rodata_len",         offset := 0x70,  size := 8,  align := 8 },
  { name := "stack_ptr",          offset := 0x78,  size := 8,  align := 8 },
  { name := "stack_len",          offset := 0x80,  size := 8,  align := 8 },
  { name := "heap_ptr",           offset := 0x88,  size := 8,  align := 8 },
  { name := "heap_len",           offset := 0x90,  size := 8,  align := 8 },
  { name := "input_ptr",          offset := 0x98,  size := 8,  align := 8 },
  { name := "input_len",          offset := 0xA0,  size := 8,  align := 8 },
  { name := "rodata_vaddr",       offset := 0xA8,  size := 8,  align := 8 },
  { name := "syscall_trampoline", offset := 0xB0,  size := 8,  align := 8 },
  { name := "user_data",          offset := 0xB8,  size := 8,  align := 8 },
  { name := "halt_pc",            offset := 0xC0,  size := 8,  align := 8 },
  { name := "stack_wptr",         offset := 0xC8,  size := 8,  align := 8 },
  { name := "stack_wlen",         offset := 0xD0,  size := 8,  align := 8 },
  { name := "heap_wptr",          offset := 0xD8,  size := 8,  align := 8 },
  { name := "heap_wlen",          offset := 0xE0,  size := 8,  align := 8 },
  { name := "input_wptr",         offset := 0xE8,  size := 8,  align := 8 },
  { name := "input_wlen",         offset := 0xF0,  size := 8,  align := 8 },
  { name := "fault_vaddr",        offset := 0xF8,  size := 8,  align := 8 },
  { name := "fault_len",          offset := 0x100, size := 4,  align := 4 },
  { name := "fault_kind",         offset := 0x104, size := 4,  align := 4 },
  { name := "ext_regions_ptr",    offset := 0x108, size := 8,  align := 8 },
  { name := "ext_regions_count",  offset := 0x110, size := 8,  align := 8 },
  { name := "region_guess",       offset := 0x118, size := 2048, align := 4 }
]

/-- Exact field table for `TrjittExtRegion` (`include/trjitt_host.h`, `sizeof == 0x20 == 32`). -/
def trjittExtRegionFields : List AbiField := [
  { name := "vm_addr",      offset := 0x00, size := 8, align := 8 },
  { name := "len",          offset := 0x08, size := 8, align := 8 },
  { name := "host_ptr",     offset := 0x10, size := 8, align := 8 },
  { name := "flags",        offset := 0x18, size := 4, align := 4 },
  { name := "region_index", offset := 0x1C, size := 4, align := 4 }
]

/-- Exact field table for `TrjittHostConfig` (`include/trjitt_host.h`, `sizeof == 0x20 == 32`). -/
def trjittHostConfigFields : List AbiField := [
  { name := "text_vaddr",              offset := 0x00, size := 8, align := 8 },
  { name := "max_call_depth",          offset := 0x08, size := 4, align := 4 },
  { name := "stack_frame_size",        offset := 0x0C, size := 4, align := 4 },
  { name := "enable_stack_frame_gaps", offset := 0x10, size := 4, align := 4 },
  { name := "flags",                   offset := 0x14, size := 4, align := 4 },
  { name := "reserved",                offset := 0x18, size := 8, align := 8 }
]

/-- Check that a C-struct field list is tightly packed (zero hidden padding), naturally aligned,
    and spans `[0, expectedSize)`. -/
def checkPackedAlignedLayout (fields : List AbiField) (expectedSize : Nat) : Bool :=
  let rec go (cursor : Nat) : List AbiField → Bool
    | [] => cursor == expectedSize
    | f :: rest =>
      f.offset == cursor && f.offset % f.align == 0 && go (cursor + f.size) rest
  go 0 fields

/-- **Kernel-Verified C-ABI Struct Layout Theorem:**
Certifies that `LeanSvmJitContext` (`0xCC0`), `TrjittNativeCtx` (`0x918`), `TrjittExtRegion`
(`0x20`), and `TrjittHostConfig` (`0x20`) are naturally aligned, zero-padding, exact-size C structs
sharing the identical `[0x00, 0x68)` prefix (`regs[11]`, `cu`, `exit_code`, `syscall_id`)! -/
theorem svm_ctx_abi_layout_verified :
    checkPackedAlignedLayout leanSvmJitContextFields 0xCC0 = true ∧
    checkPackedAlignedLayout trjittNativeCtxFields 0x918 = true ∧
    checkPackedAlignedLayout trjittExtRegionFields 0x20 = true ∧
    checkPackedAlignedLayout trjittHostConfigFields 0x20 = true ∧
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

/-- Compare two 32-byte zero-padded pubkeys in-place (`0` allocations). -/
@[inline] private def pubkey32Eq (a b : ByteArray) : Bool := Id.run do
  for i in [0:32] do
    let ba : UInt8 := if i < a.size then a.get! i else 0
    let bb : UInt8 := if i < b.size then b.get! i else 0
    if ba != bb then return false
  return true

/-- Offset of the rent epoch in a nonduplicate aligned account record. -/
@[inline] def rentOffset (header dataSize slack : Nat) :=
  header + 88 + dataSize + slack + (8 - dataSize % 8) % 8

/-- Serialize `(programId, accounts, ixData)` into Solana's exact Agave BPF input buffer layout
    with configurable per-account realloc slack (Agave default `10240`).
    Linear `O(totalBytes)` single-buffer serialization (`zeroByteArray totalBytes`, `0` quadratic
    `buf ++ ...` reallocations) with exact duplicate-account encoding (`1B dupIdx + 7B zero pad`). -/
def serializeSolanaInputWithSlack (reallocSlack : Nat) (programId : ByteArray)
    (accounts : Array SolanaAccountInput) (ixData : ByteArray) : ByteArray × UInt64 := Id.run do
  -- Pass 1: resolve duplicate account indices (< 255) and pre-compute exact serialized byte length.
  let nAcc := accounts.size
  let mut dupOf : Array (Option UInt8) := Array.emptyWithCapacity nAcc
  let mut totalBytes : Nat := 8 -- account count u64
  for i in [0:nAcc] do
    let acc := accounts[i]!
    let mut foundDup : Option UInt8 := none
    let searchLim := min i 255
    for j in [0:searchLim] do
      if foundDup.isNone && pubkey32Eq accounts[j]!.key acc.key then
        foundDup := some j.toUInt8
    dupOf := dupOf.push foundDup
    match foundDup with
    | some _ =>
      -- Duplicate account: 1-byte dup index + 7 zero pad bytes = 8 bytes
      totalBytes := totalBytes + 8
    | none =>
      -- Non-duplicate: 88B header + data + reallocSlack + align8 pad + 8B rent_epoch
      totalBytes := rentOffset totalBytes acc.data.size reallocSlack + 8
  totalBytes := totalBytes + 8 + ixData.size + 32

  -- Pass 2: allocate ONE zero-filled flat ByteArray and populate all fields in-place.
  let mut out := Trjitt.Sbpf.zeroByteArray totalBytes
  out := writeU64LE out 0 nAcc.toUInt64
  let mut cur : Nat := 8
  for i in [0:nAcc] do
    let acc := accounts[i]!
    match dupOf[i]! with
    | some dupIdx =>
      out := out.set! cur dupIdx
      cur := cur + 8
    | none =>
      out := out.set! cur 0xFF -- NON_DUP_MARKER
      out := out.set! (cur + 1) (if acc.isSigner then 1 else 0)
      out := out.set! (cur + 2) (if acc.isWritable then 1 else 0)
      out := out.set! (cur + 3) (if acc.executable then 1 else 0)
      -- bytes [cur+4 .. cur+7] are already 0
      let keyLen := min 32 acc.key.size
      if keyLen > 0 then
        out := blitBytesSlice out (cur + 8) acc.key 0 keyLen
      let ownerLen := min 32 acc.owner.size
      if ownerLen > 0 then
        out := blitBytesSlice out (cur + 40) acc.owner 0 ownerLen
      out := writeU64LE out (cur + 72) acc.lamports
      out := writeU64LE out (cur + 80) acc.data.size.toUInt64
      if acc.data.size > 0 then
        out := blitBytesSlice out (cur + 88) acc.data 0 acc.data.size
      cur := rentOffset cur acc.data.size reallocSlack
      out := writeU64LE out cur 0xFFFFFFFFFFFFFFFF -- SIMD-0084 rent_epoch = u64::MAX
      cur := cur + 8
  out := writeU64LE out cur ixData.size.toUInt64
  cur := cur + 8
  let ixDataOff := cur
  if ixData.size > 0 then
    out := blitBytesSlice out cur ixData 0 ixData.size
  cur := cur + ixData.size
  let pidLen := min 32 programId.size
  if pidLen > 0 then
    out := blitBytesSlice out cur programId 0 pidLen
  return (out, 0x400000000 + ixDataOff.toUInt64)

/-- Serialize `(programId, accounts, ixData)` into Solana's exact Agave BPF input buffer layout
    (mapped at `0x4_0000_0000`, passed in `r1`, 10240-byte realloc slack per unique account),
    returning `(inputBytes, ixDataVaddr)`. -/
@[inline] def serializeSolanaInput (programId : ByteArray) (accounts : Array SolanaAccountInput)
    (ixData : ByteArray) : ByteArray × UInt64 :=
  serializeSolanaInputWithSlack 10240 programId accounts ixData

/-! ## 7. Agave `solana-sbpf` Conformance Kernel Witnesses -/

/-- Kernel-verified conformance witnesses for all Agave `solana-sbpf` semantic fixes:
    1. `verifyProgramWithConfig` accepts `entryPc` in an `lddw` 2nd slot (`test_entrypoint_in_lddw`)
       and `stepInsn` consumes 1 CU and halts `.invalidCallTarget` with `FAULT_UNSUPPORTED_INSN`.
    2. `verifyProgramWithConfig` accepts v3 `call` with `src = 5` (`test_err_call_imm_unknown_src`)
       and `stepInsn` halts `.invalidCallTarget` with `FAULT_UNSUPPORTED_INSN` before call depth.
    3. `stepInsn .callReg` checks `frames.size + 1 ≥ maxCallDepth` FIRST, and computes target
       with truncating `(vaddr - textVaddr) / 8` without rejecting unaligned addresses.
    4. Gapped v0 stack (`enableStackFrameGaps := true`) maps virtual frame 2 (`+8192`) to physical
       offset `4096`, and faults on odd guard frame 1 (`+4096`) with `FAULT_STACK_GAP_AV`.
    5. `sdiv64` overflow (`INT64_MIN / -1`) records `FAULT_DIV_OVERFLOW`, while `/ 0` records
       `FAULT_DIV_BY_ZERO`.
    6. `sol_get_rent_sysvar` accepts writable destinations `≥ 0x400000000` (`MM_INPUT_START`)
       without `syscall_parameter_address_restrictions`, writing the table's rent. -/
theorem agave_conformance_witness :
    -- 1. Entry in LDDW 2nd slot: `stepInsn` consumes 1 CU and halts `FAULT_UNSUPPORTED_INSN`
    (let prog : VerifiedProgram := {
        version := .v0, entryPc := 1, numSlots := 3,
        insns := #[some (.lddw 0 1), none, some .exit],
        isLeader := #[true, true, false], blocks := #[], pcToBlock := #[none, none, none],
        cfg := AgaveConfig.forVersion .v0 }
      let st0 : VmState := { regs := Array.replicate 11 0, pc := 1, cu := 5, frames := #[], mem := default }
      match stepInsn prog defaultSyscallHandler st0 with
      | .halt .invalidCallTarget st1 => st1.cu == 4 && st1.faultKind == FAULT_UNSUPPORTED_INSN
      | _ => false) = true ∧
    -- 2. v3 call with unknown src=5: permissive decoder emits OOB `.callImm 2`, and `stepInsn`
    --    halts `FAULT_UNSUPPORTED_INSN` before `maxCallDepth = 1` check
    (let v3CallProg := ByteArray.mk #[
        0x85, 0x50, 0, 0, 100, 0, 0, 0,
        0x95, 0x00, 0, 0, 0, 0, 0, 0]
      let decOk :=
        (match decodeAtWithMode .v3 v3CallProg 0 true with
         | .ok (.callImm 2) => true
         | _ => false)
      let prog : VerifiedProgram := {
        version := .v3, entryPc := 0, numSlots := 2,
        insns := #[some (.callImm 2), some .exit],
        isLeader := #[true, true], blocks := #[], pcToBlock := #[none, none],
        cfg := { textVaddr := 0, maxCallDepth := 1 } }
      let st0 : VmState := { regs := Array.replicate 11 0, pc := 0, cu := 5, frames := #[], mem := default }
      let stepOk :=
        (match stepInsn prog defaultSyscallHandler st0 with
         | .halt .invalidCallTarget st1 => st1.cu == 4 && st1.faultKind == FAULT_UNSUPPORTED_INSN
         | _ => false)
      decOk && stepOk) = true ∧
    -- 3. callReg: depth check precedes target check, and target uses truncating `(vaddr - textVaddr) / 8`
    (let progDepth : VerifiedProgram := {
        version := .v0, entryPc := 0, numSlots := 2,
        insns := #[some (.callReg 1), some .exit],
        isLeader := #[true, true], blocks := #[], pcToBlock := #[none, none],
        cfg := { textVaddr := 0x100000120, maxCallDepth := 1 } }
      let stBad : VmState := { regs := Array.replicate 11 0, pc := 0, cu := 5, frames := #[], mem := default }
      let depthFirst :=
        (match stepInsn progDepth defaultSyscallHandler stBad with
         | .halt .callDepthExceeded _ => true
         | _ => false)
      let progCallx : VerifiedProgram := { progDepth with cfg := { textVaddr := 0x100000120, maxCallDepth := 64 } }
      let regs := (Array.replicate 11 (0 : UInt64)).set! 1 0x10000012b
      let stOk : VmState := { regs := regs, pc := 0, cu := 5, frames := #[], mem := default }
      let truncOk :=
        (match stepInsn progCallx defaultSyscallHandler stOk with
         | .cont st1 => st1.pc == 1 && st1.frames.size == 1
         | _ => false)
      depthFirst && truncOk) = true ∧
    -- 4. Gapped v0 stack: even frame 2 (+32) -> phys 16; odd frame 1 (+16) -> `FAULT_STACK_GAP_AV`
    (let zeros32 := ByteArray.mk #[
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      let stReg : MemRegion := { vaddr := 0x200000000, data := zeros32, writable := true }
      let cfg : AgaveConfig := { stackFrameSize := 16, enableStackFrameGaps := true }
      stReg.offsetOfGapped 16 0x200000020 8 == some 16 &&
      stReg.offsetOfGapped 16 0x200000010 8 == none &&
      stReg.isStackGapFault cfg 0x200000010 8 == true) = true ∧
    -- 5. divFaultKind64 distinguishes overflow vs div-by-zero
    (divFaultKind64 .sdiv 0x8000000000000000 0xFFFFFFFFFFFFFFFF == FAULT_DIV_OVERFLOW &&
     divFaultKind64 .sdiv 42 0 == FAULT_DIV_BY_ZERO) = true ∧
    -- 6. sol_get_rent_sysvar allows writable input region >= 0x400000000
    (let emptyReg : MemRegion := { vaddr := 0, data := ByteArray.empty, writable := false }
      let zeros32 := ByteArray.mk #[
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      let inReg : MemRegion := { vaddr := 0x400000000, data := zeros32, writable := true }
      let mem0 : GuestMem := { rodata := emptyReg, stack := emptyReg, heap := emptyReg, input := inReg }
      let regs := (Array.replicate 11 (0 : UInt64)).set! 1 0x400000000
      let st0 : VmState := { regs := regs, pc := 0, cu := 500, frames := #[], mem := mem0 }
      let rent : ByteArray := ByteArray.mk #[
        0x98, 0x0d, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x40, 0x32]
      match handleSysvarSyscall { vm := {}, sysvars := [(SYSVAR_RENT_ID, rent)] }
          SYS_SOL_GET_RENT_SYSVAR st0 with
      | .cont st1 => st1.getReg 0 == 0 && st1.mem.load .b8 0x400000000 == some 3480
      | _ => false) = true := by
  decide

/-- Kernel-verified conformance witnesses for mainnet syscalls & duplicate-account input serializer:
    1. Strict RFC 3629 UTF-8 (`isValidUtf8Slice`): accepts ASCII & valid multi-byte, rejects
       overlong `0xC0 0xAF`, UTF-16 surrogate `0xED 0xA0 0x80`, and `> U+10FFFF` `0xF4 0x90 0x80 0x80`.
    2. `sol_panic_` stops with `.syscallAbort` on unmapped `[r1, r1 + r2)` and halts
       `.syscallAbort` on valid readable message slices too.
    3. `sol_log_` halts `.syscallAbort` on invalid UTF-8 and continues with `r0 = 0` on valid UTF-8.
    4. `sol_get_stack_height` charges 100 CU and returns `r0 = stackHeight` (1 by default).
    5. `sol_set_return_data` / `sol_get_return_data` round-trip bytes + program ID and abort when
       `len > 1024`.
    6. `sol_sha256` syscall hashes a guest slice descriptor for `"abc"` and writes the exact
       32-byte FIPS 180-4 digest to guest memory.
    7. `serializeSolanaInput` encodes duplicate accounts as `1B dupIdx + 7B zero pad` (8B total)
       rather than duplicating the full 10 KiB account payload. -/
theorem mainnet_syscalls_and_serializer_witness :
    -- 1. Strict UTF-8 validation
    (isValidUtf8Slice "hi".toUTF8 0 2 == true &&
     isValidUtf8Slice (ByteArray.mk #[0xC0, 0xAF]) 0 2 == false &&
     isValidUtf8Slice (ByteArray.mk #[0xED, 0xA0, 0x80]) 0 3 == false &&
     isValidUtf8Slice (ByteArray.mk #[0xF4, 0x90, 0x80, 0x80]) 0 4 == false) = true ∧
    -- 2. sol_panic_ readable-slice check
    (let emptyReg : MemRegion := { vaddr := 0, data := ByteArray.empty, writable := false }
      let roReg : MemRegion := { vaddr := 0x100000000, data := "boom".toUTF8, writable := false }
      let mem0 : GuestMem := { rodata := roReg, stack := emptyReg, heap := emptyReg, input := emptyReg }
      let stBad : VmState := {
        regs := ((Array.replicate 11 (0 : UInt64)).set! 1 0x500000000).set! 2 4,
        pc := 0, cu := 500, frames := #[], mem := mem0 }
      let stOk : VmState := {
        regs := ((Array.replicate 11 (0 : UInt64)).set! 1 0x100000000).set! 2 4,
        pc := 0, cu := 500, frames := #[], mem := mem0 }
      (match solanaBuiltinSyscallHandler { vm := {} } SYS_SOL_PANIC stBad with
       | .halt .syscallAbort _ => true
       | _ => false) &&
      (match solanaBuiltinSyscallHandler { vm := {} } SYS_SOL_PANIC stOk with
       | .halt .syscallAbort _ => true
       | _ => false)) = true ∧
    -- 3. sol_log_ UTF-8 validation
    (let emptyReg : MemRegion := { vaddr := 0, data := ByteArray.empty, writable := false }
      let badUtf8 : MemRegion := { vaddr := 0x100000000, data := ByteArray.mk #[0xFF, 0xFE], writable := false }
      let memBad : GuestMem := { rodata := badUtf8, stack := emptyReg, heap := emptyReg, input := emptyReg }
      let stBad : VmState := {
        regs := ((Array.replicate 11 (0 : UInt64)).set! 1 0x100000000).set! 2 2,
        pc := 0, cu := 500, frames := #[], mem := memBad }
      let goodUtf8 : MemRegion := { vaddr := 0x100000000, data := "ok".toUTF8, writable := false }
      let memGood : GuestMem := { rodata := goodUtf8, stack := emptyReg, heap := emptyReg, input := emptyReg }
      let stGood : VmState := {
        regs := ((Array.replicate 11 (0 : UInt64)).set! 1 0x100000000).set! 2 2,
        pc := 0, cu := 500, frames := #[], mem := memGood }
      (match solanaBuiltinSyscallHandler { vm := {} } SYS_SOL_LOG stBad with
       | .halt .syscallAbort _ => true
       | _ => false) &&
      (match solanaBuiltinSyscallHandler { vm := {} } SYS_SOL_LOG stGood with
       | .cont st1 => st1.getReg 0 == 0 && st1.cu == 400
       | _ => false)) = true ∧
    -- 4. sol_get_stack_height returns 1
    (let st0 : VmState := { regs := Array.replicate 11 0, pc := 0, cu := 500, frames := #[], mem := default }
      match solanaBuiltinSyscallHandler { vm := {} } SYS_SOL_GET_STACK_HEIGHT st0 with
      | .cont st1 => st1.getReg 0 == 1 && st1.cu == 400
      | _ => false) = true ∧
    -- 5. sol_set_return_data (> 1024 abort + round-trip with sol_get_return_data)
    (let emptyReg : MemRegion := { vaddr := 0, data := ByteArray.empty, writable := false }
      let roReg : MemRegion := { vaddr := 0x100000000, data := "hello".toUTF8, writable := false }
      let heapReg : MemRegion := { vaddr := 0x300000000, data := zeroPubkey32 ++ zeroPubkey32, writable := true }
      let mem0 : GuestMem := { rodata := roReg, stack := emptyReg, heap := heapReg, input := emptyReg }
      let stBig : VmState := {
        regs := ((Array.replicate 11 (0 : UInt64)).set! 1 0x100000000).set! 2 1025,
        pc := 0, cu := 1000, frames := #[], mem := mem0 }
      let bigAbort :=
        match solanaBuiltinSyscallHandler { vm := {} } SYS_SOL_SET_RETURN_DATA stBig with
        | .halt .syscallAbort _ => true
        | _ => false
      let stSet : VmState := {
        regs := ((Array.replicate 11 (0 : UInt64)).set! 1 0x100000000).set! 2 5,
        pc := 0, cu := 1000, frames := #[], mem := mem0 }
      let roundTrip :=
        match solanaBuiltinSyscallHandler { vm := {} } SYS_SOL_SET_RETURN_DATA stSet with
        | .cont st1 =>
          let regs2 := (((Array.replicate 11 (0 : UInt64)).set! 1 0x300000000).set! 2 16).set! 3 0x300000010
          match solanaBuiltinSyscallHandler { vm := {} } SYS_SOL_GET_RETURN_DATA { st1 with regs := regs2 } with
          | .cont st2 =>
            st2.getReg 0 == 5 &&
            st2.mem.heap.data.extract 0 5 == "hello".toUTF8
          | _ => false
        | _ => false
      bigAbort && roundTrip) = true ∧
    -- 6. sol_sha256 syscall hashes "abc" via 1 guest descriptor into 32B digest
    (let emptyReg : MemRegion := { vaddr := 0, data := ByteArray.empty, writable := false }
      let roReg : MemRegion := { vaddr := 0x100000000, data := "abc".toUTF8, writable := false }
      -- Descriptor at 0x300000000: ptr = 0x100000000 (LE), len = 3 (LE); output at 0x300000010
      let heapInit := writeU64LE (writeU64LE (zeroPubkey32 ++ zeroPubkey32) 0 0x100000000) 8 3
      let heapReg : MemRegion := { vaddr := 0x300000000, data := heapInit, writable := true }
      let mem0 : GuestMem := { rodata := roReg, stack := emptyReg, heap := heapReg, input := emptyReg }
      let regs := (((Array.replicate 11 (0 : UInt64)).set! 1 0x300000000).set! 2 1).set! 3 0x300000010
      let st0 : VmState := { regs := regs, pc := 0, cu := 1000, frames := #[], mem := mem0 }
      match solanaBuiltinSyscallHandler { vm := {} } SYS_SOL_SHA256 st0 with
      | .cont st1 =>
        st1.getReg 0 == 0 &&
        st1.cu == 905 &&
        st1.mem.heap.data.extract 16 48 == ByteArray.mk #[
          186, 120, 22, 191, 143, 1, 207, 234, 65, 65, 64, 222, 93, 174, 34, 35,
          176, 3, 97, 163, 150, 23, 122, 156, 180, 16, 255, 97, 242, 0, 21, 173]
      | _ => false) = true ∧
    -- 7. serializeSolanaInput encodes duplicate account as 8 bytes (dupIdx=0 + 7 zero pad)
    (let k1 := ByteArray.mk #[1, 2, 3, 4]
      let acc : SolanaAccountInput := { key := k1, owner := ByteArray.empty, lamports := 7, data := ByteArray.empty }
      let (buf1, _) := serializeSolanaInputWithSlack 16 ByteArray.empty #[acc] ByteArray.empty
      let (buf2, _) := serializeSolanaInputWithSlack 16 ByteArray.empty #[acc, acc] ByteArray.empty
      -- Second account is duplicate of index 0: adds exactly 8 bytes, marker byte = 0x00 (not 0xFF)
      buf2.size == buf1.size + 8 &&
      buf2.get! 8 == 0xFF &&
      buf2.get! (8 + 88 + 16 + 8) == 0x00 &&
      buf2.get! (8 + 88 + 16 + 8 + 7) == 0x00) = true := by
  decide +kernel

/-- Syscall slices on a gapped stack (16-byte frames for the check): the third virtual frame is
    the second physical one, a slice starting in a gap faults, a slice running past its frame
    continues into the next physical frame, and a slice past the buffer's end faults. -/
example :
    (let cfg : AgaveConfig := { stackFrameSize := 16, enableStackFrameGaps := true }
      let stReg : MemRegion :=
        { vaddr := 0x200000000, data := ⟨(List.range 48).toArray.map fun _ => 0⟩, writable := true }
      stReg.sliceOffset cfg 0x200000020 8 == some 16 &&
      stReg.sliceOffset cfg 0x200000010 1 == none &&
      stReg.sliceOffset cfg 0x20000000C 8 == some 12 &&
      stReg.sliceOffset cfg 0x200000048 16 == none) = true := by
  decide +kernel

/-- `sol_memcmp_` with its result at input offset 1: the runtime's alignment check fails when the
    input buffer starts 16-aligned on the host, passes when it starts at 3 modulo 16, and is
    skipped for the deprecated loader. -/
example :
    (let emptyReg : MemRegion := { vaddr := 0, data := ByteArray.empty, writable := false }
      let inReg : MemRegion :=
        { vaddr := 0x400000000, data := ⟨(List.range 16).toArray.map fun _ => 0⟩, writable := true }
      let mem0 : GuestMem := { rodata := emptyReg, stack := emptyReg, heap := emptyReg, input := inReg }
      let regs := ((((Array.replicate 11 (0 : UInt64)).set! 1 0x400000000).set! 2 0x400000008).set! 3 4).set! 4
        0x400000001
      let st0 : VmState := { regs := regs, pc := 0, cu := 500, frames := #[], mem := mem0 }
      (match solanaBuiltinSyscallHandler { vm := {} } SYS_SOL_MEMCMP st0 with
       | .halt .syscallAbort _ => true
       | _ => false) &&
      (match solanaBuiltinSyscallHandler { vm := {}, inputHostBase := 3 } SYS_SOL_MEMCMP st0 with
       | .cont _ => true
       | _ => false) &&
      (match solanaBuiltinSyscallHandler { vm := {}, checkAligned := false } SYS_SOL_MEMCMP st0 with
       | .cont _ => true
       | _ => false)) = true := by
  decide +kernel

/-! ## 8. Compile-Time 3-Axiom Allowlist Gates -/

#trjitt_verify_axioms Trjitt.ElfReloc.packLddw64_unpack_roundtrip
#trjitt_verify_axioms Trjitt.ElfReloc.writeLddw64_decode_roundtrip
#trjitt_verify_axioms Trjitt.ElfReloc.applyReloc_preserves_size
#trjitt_verify_axioms Trjitt.ElfReloc.applyRelocs_preserves_size
#trjitt_verify_axioms Trjitt.ElfReloc.applyReloc_preserves_text_size
#trjitt_verify_axioms Trjitt.ElfReloc.applyRelocs_preserves_text_size
#trjitt_verify_axioms Trjitt.ElfReloc.tagLegacyInternalCallsGo_preserves_size
#trjitt_verify_axioms Trjitt.ElfReloc.tagLegacyInternalCallsGo_skips_lddw
#trjitt_verify_axioms Trjitt.ElfReloc.murmur3_32_known_vectors
#trjitt_verify_axioms Trjitt.Sbpf.decodeAt_0x9d_rejected
#trjitt_verify_axioms Trjitt.SvmSyscalls.builtin_hashes_match_murmur3
#trjitt_verify_axioms Trjitt.SvmSyscalls.mainnet_hashes_match_murmur3
#trjitt_verify_axioms Trjitt.SvmSyscalls.sha256_fips180_4_vectors
#trjitt_verify_axioms Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler_wf
#trjitt_verify_axioms Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler_pcWf
#trjitt_verify_axioms Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler_fp
#trjitt_verify_axioms Trjitt.SvmSyscalls.solanaBuiltin_invariants
#trjitt_verify_axioms Trjitt.SvmSyscalls.solanaBuiltin_memcpy_overlap_aborts
#trjitt_verify_axioms Trjitt.SvmSyscalls.svm_ctx_abi_layout_verified
#trjitt_verify_axioms Trjitt.SvmSyscalls.agave_conformance_witness
#trjitt_verify_axioms Trjitt.SvmSyscalls.mainnet_syscalls_and_serializer_witness

end Trjitt.SvmSyscalls
