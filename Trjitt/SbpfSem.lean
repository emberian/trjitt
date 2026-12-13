/-
  Trjitt.SbpfSem
  Formal executable operational semantics of Solana sBPF v0..v3 (zero external dependencies).

  Defines:
  - 4-region Solana VM guest memory (`0x0`/`0x1_0000_0000` rodata RO, `0x2_0000_0000` stack RW,
    `0x3_0000_0000` heap RW, `0x4_0000_0000` input RW) with exact bounds & RO checks.
  - 11 guest registers (`r0..r10`), PC, call-frame stack (depth `< 64`), and CU meter.
  - Exact deterministic single-step semantics `stepInsn` matching Agave 4.x / `solana-sbpf` 0.26.0.
  - Exact exit status codes shared 1:1 with the x86-64 JIT runtime (`ExitCode`).
-/

import Trjitt.Sbpf

namespace Trjitt.Sbpf

/-- Shared exit status codes between formal sBPF semantics, Lean x86-64 JIT, and Rust runtime. -/
inductive ExitCode where
  | ok                  -- 0: clean top-level `exit` (`r0` holds return value)
  | outOfCompute        -- 1: CU budget exhausted
  | divByZeroOrOverflow -- 2: divide/modulo by 0 or signed `INT_MIN / -1`
  | accessViolation     -- 3: out-of-bounds memory read/write or write to RO segment
  | callDepthExceeded   -- 4: internal call depth >= 64
  | invalidCallTarget   -- 5: `callx` to non-executable / unaligned / LDDW-mid target
  | executionOverrun    -- 6: fell off end of `.text`
  | syscallAbort        -- 7: syscall returned error / `abort` / `sol_panic_`
  deriving Repr, BEq, DecidableEq, Inhabited

def ExitCode.toUInt32 : ExitCode → UInt32
  | .ok                  => 0
  | .outOfCompute        => 1
  | .divByZeroOrOverflow => 2
  | .accessViolation     => 3
  | .callDepthExceeded   => 4
  | .invalidCallTarget   => 5
  | .executionOverrun    => 6
  | .syscallAbort        => 7

/-- Fine-grained fault classification carried in `VmState.faultKind` and
    `TrjittNativeCtx.fault_kind` (`include/trjitt_host.h` `TRJITT_FAULT_*`). -/
abbrev FAULT_NONE             : UInt8 := 0
abbrev FAULT_LOAD_AV          : UInt8 := 1
abbrev FAULT_STORE_AV         : UInt8 := 2
abbrev FAULT_STACK_GAP_AV     : UInt8 := 3
abbrev FAULT_DIV_BY_ZERO      : UInt8 := 4
abbrev FAULT_DIV_OVERFLOW     : UInt8 := 5
abbrev FAULT_UNSUPPORTED_INSN : UInt8 := 6

/-- Virtual memory region descriptor (4 regions: rodata, stack, heap, input). -/
structure MemRegion where
  vaddr    : UInt64
  data     : ByteArray
  writable : Bool
  deriving Inhabited

/-- Solana VM memory space: 4 canonical flat regions (`rodata`, `stack`, `heap`, `input`) plus
    optional non-contiguous multi-region subregions (`extRegions`, e.g. `direct_mapping`
    account subregions at `0x4_0000_0000 + account_off_i`, defaulting to `#[]`). -/
structure GuestMem where
  rodata     : MemRegion
  stack      : MemRegion
  heap       : MemRegion
  input      : MemRegion
  extRegions : Array MemRegion := #[]
  deriving Inhabited

/-- Translate `[vaddr, vaddr + len)` within a single region (overflow-safe). -/
def MemRegion.offsetOf (r : MemRegion) (vaddr len : UInt64) : Option Nat :=
  if vaddr ≥ r.vaddr then
    let off := vaddr - r.vaddr
    if off.toNat + len.toNat ≤ r.data.size then
      some off.toNat
    else none
  else none

/-- Translate `[vaddr, vaddr + len)` within a gapped v0 stack region where active frames of size
    `frameSz` alternate with `frameSz`-byte guard gaps (virtual stride `2 * frameSz`):
    even virtual frames `2k` map to physical frame `k`, while odd virtual frames `2k + 1` or
    accesses straddling a frame boundary fault (`none`). -/
def MemRegion.offsetOfGapped (r : MemRegion) (frameSz : Nat) (vaddr len : UInt64) : Option Nat :=
  if frameSz == 0 then r.offsetOf vaddr len
  else if vaddr ≥ r.vaddr then
    let off := (vaddr - r.vaddr).toNat
    let frameIdx := off / frameSz
    let inFrame := off % frameSz
    if frameIdx % 2 == 1 || inFrame + len.toNat > frameSz then
      none
    else
      let physOff := (frameIdx / 2) * frameSz + inFrame
      if physOff + len.toNat ≤ r.data.size then some physOff else none
  else none

/-- True iff `[vaddr, vaddr + len)` falls inside a v0 stack frame guard gap (odd virtual frame
    or straddling into an odd virtual frame within the `2 * r.data.size` gapped stack span). -/
def MemRegion.isStackGapFault (r : MemRegion) (cfg : AgaveConfig) (vaddr len : UInt64) : Bool :=
  if !cfg.enableStackFrameGaps || cfg.stackFrameSize == 0 then false
  else if vaddr ≥ r.vaddr then
    let off := (vaddr - r.vaddr).toNat
    if off < 2 * r.data.size then
      let frameIdx := off / cfg.stackFrameSize
      let inFrame := off % cfg.stackFrameSize
      frameIdx % 2 == 1 || inFrame + len.toNat > cfg.stackFrameSize
    else false
  else false

/-- Scan `exts` starting at `idx` for the first subregion containing `[vaddr, vaddr + len)`. -/
def findExtRegionIdxGo (exts : Array MemRegion) (vaddr len : UInt64) (idx : Nat) :
    Option (Nat × Nat) :=
  if h : idx < exts.size then
    match (exts[idx]).offsetOf vaddr len with
    | some off => some (idx, off)
    | none => findExtRegionIdxGo exts vaddr len (idx + 1)
  else none
termination_by exts.size - idx

/-- Return `(idx, off)` for the first subregion in `exts` covering `[vaddr, vaddr + len)`. -/
@[inline] def findExtRegionIdx (exts : Array MemRegion) (vaddr len : UInt64) :
    Option (Nat × Nat) :=
  findExtRegionIdxGo exts vaddr len 0

/-- Read `w` little-endian bytes from the first matching subregion in `exts`.
    Reduces definitionally to `none` when `exts = #[]`. -/
def loadExtRegions (exts : Array MemRegion) (w : MemWidth) (vaddr : UInt64) : Option UInt64 :=
  if exts.isEmpty then none
  else
    match findExtRegionIdx exts vaddr w.bytes with
    | none => none
    | some (idx, off) =>
      let r := exts[idx]!
      match w with
      | .b1 => some (r.data.get! off).toUInt64
      | .b2 => some (readU16LE r.data off).toUInt64
      | .b4 => some (readU32LE r.data off).toUInt64
      | .b8 => some (readU64LE r.data off)

/-- Read `w` little-endian bytes from guest memory, returning `none` on access violation.
    Priority: `stack → input → heap → rodata → extRegions`.
    When `m.extRegions = #[]`, the `extRegions` fallback reduces definitionally to `none`. -/
def GuestMem.load (m : GuestMem) (w : MemWidth) (vaddr : UInt64) : Option UInt64 :=
  let len := w.bytes
  let readFrom (r : MemRegion) : Option UInt64 :=
    match r.offsetOf vaddr len with
    | none => none
    | some off =>
      match w with
      | .b1 => some (r.data.get! off).toUInt64
      | .b2 => some (readU16LE r.data off).toUInt64
      | .b4 => some (readU32LE r.data off).toUInt64
      | .b8 => some (readU64LE r.data off)
  match readFrom m.stack with
  | some v => some v
  | none =>
    match readFrom m.input with
    | some v => some v
    | none =>
      match readFrom m.heap with
      | some v => some v
      | none =>
        match readFrom m.rodata with
        | some v => some v
        | none =>
          if m.extRegions.isEmpty then none
          else loadExtRegions m.extRegions w vaddr

def writeBytesLE (b : ByteArray) (off : Nat) (w : MemWidth) (val : UInt64) : ByteArray :=
  match w with
  | .b1 => b.set! off (val &&& 0xFF).toUInt8
  | .b2 =>
    let b := b.set! off (val &&& 0xFF).toUInt8
    b.set! (off + 1) ((val >>> 8) &&& 0xFF).toUInt8
  | .b4 =>
    let b := b.set! off (val &&& 0xFF).toUInt8
    let b := b.set! (off + 1) ((val >>> 8) &&& 0xFF).toUInt8
    let b := b.set! (off + 2) ((val >>> 16) &&& 0xFF).toUInt8
    b.set! (off + 3) ((val >>> 24) &&& 0xFF).toUInt8
  | .b8 =>
    let b := b.set! off (val &&& 0xFF).toUInt8
    let b := b.set! (off + 1) ((val >>> 8) &&& 0xFF).toUInt8
    let b := b.set! (off + 2) ((val >>> 16) &&& 0xFF).toUInt8
    let b := b.set! (off + 3) ((val >>> 24) &&& 0xFF).toUInt8
    let b := b.set! (off + 4) ((val >>> 32) &&& 0xFF).toUInt8
    let b := b.set! (off + 5) ((val >>> 40) &&& 0xFF).toUInt8
    let b := b.set! (off + 6) ((val >>> 48) &&& 0xFF).toUInt8
    b.set! (off + 7) ((val >>> 56) &&& 0xFF).toUInt8

/-- Write `w` little-endian bytes to the first matching subregion in `exts` (enforcing `writable`).
    Reduces definitionally to `none` when `exts = #[]`. -/
def storeExtRegions (exts : Array MemRegion) (w : MemWidth) (vaddr val : UInt64) :
    Option (Array MemRegion) :=
  if exts.isEmpty then none
  else
    match findExtRegionIdx exts vaddr w.bytes with
    | none => none
    | some (idx, off) =>
      let r := exts[idx]!
      if r.writable then
        some (exts.set! idx { r with data := writeBytesLE r.data off w val })
      else none

/-- Write `w` little-endian bytes to a writable guest memory region; RO writes fail with `none`.
    Priority: `stack → input → heap → (rodata rejected) → extRegions`.
    When `m.extRegions = #[]`, the fallback reduces definitionally to `none`. -/
def GuestMem.store (m : GuestMem) (w : MemWidth) (vaddr val : UInt64) : Option GuestMem :=
  let len := w.bytes
  match m.stack.offsetOf vaddr len with
  | some off =>
    if m.stack.writable then
      some { m with stack := { m.stack with data := writeBytesLE m.stack.data off w val } }
    else none
  | none =>
    match m.input.offsetOf vaddr len with
    | some off =>
      if m.input.writable then
        some { m with input := { m.input with data := writeBytesLE m.input.data off w val } }
      else none
    | none =>
      match m.heap.offsetOf vaddr len with
      | some off =>
        if m.heap.writable then
          some { m with heap := { m.heap with data := writeBytesLE m.heap.data off w val } }
        else none
      | none =>
        if m.extRegions.isEmpty then none
        else
          match m.rodata.offsetOf vaddr len with
          | some _ => none -- rodata is never writable
          | none =>
            match storeExtRegions m.extRegions w vaddr val with
            | some exts' => some { m with extRegions := exts' }
            | none => none

/-- Config-aware guest memory load supporting optional v0 stack frame guard gaps and `extRegions`.
    Reduces definitionally to `m.load w vaddr` when `cfg.enableStackFrameGaps = false`. -/
def GuestMem.loadWithCfg (cfg : AgaveConfig) (m : GuestMem) (w : MemWidth) (vaddr : UInt64) :
    Option UInt64 :=
  if !cfg.enableStackFrameGaps then m.load w vaddr
  else
    let len := w.bytes
    let readOff (r : MemRegion) (off : Nat) : UInt64 :=
      match w with
      | .b1 => (r.data.get! off).toUInt64
      | .b2 => (readU16LE r.data off).toUInt64
      | .b4 => (readU32LE r.data off).toUInt64
      | .b8 => readU64LE r.data off
    match m.stack.offsetOfGapped cfg.stackFrameSize vaddr len with
    | some off => some (readOff m.stack off)
    | none =>
      if m.stack.isStackGapFault cfg vaddr len then none
      else
        match m.input.offsetOf vaddr len with
        | some off => some (readOff m.input off)
        | none =>
          match m.heap.offsetOf vaddr len with
          | some off => some (readOff m.heap off)
          | none =>
            match m.rodata.offsetOf vaddr len with
            | some off => some (readOff m.rodata off)
            | none =>
              if m.extRegions.isEmpty then none
              else loadExtRegions m.extRegions w vaddr

/-- Config-aware guest memory store supporting optional v0 stack frame guard gaps and `extRegions`.
    Reduces definitionally to `m.store w vaddr val` when `cfg.enableStackFrameGaps = false`. -/
def GuestMem.storeWithCfg (cfg : AgaveConfig) (m : GuestMem) (w : MemWidth) (vaddr val : UInt64) :
    Option GuestMem :=
  if !cfg.enableStackFrameGaps then m.store w vaddr val
  else
    let len := w.bytes
    match m.stack.offsetOfGapped cfg.stackFrameSize vaddr len with
    | some off =>
      if m.stack.writable then
        some { m with stack := { m.stack with data := writeBytesLE m.stack.data off w val } }
      else none
    | none =>
      if m.stack.isStackGapFault cfg vaddr len then none
      else
        match m.input.offsetOf vaddr len with
        | some off =>
          if m.input.writable then
            some { m with input := { m.input with data := writeBytesLE m.input.data off w val } }
          else none
        | none =>
          match m.heap.offsetOf vaddr len with
          | some off =>
            if m.heap.writable then
              some { m with heap := { m.heap with data := writeBytesLE m.heap.data off w val } }
            else none
          | none =>
            if m.extRegions.isEmpty then none
            else
              match m.rodata.offsetOf vaddr len with
              | some _ => none
              | none =>
                match storeExtRegions m.extRegions w vaddr val with
                | some exts' => some { m with extRegions := exts' }
                | none => none

/-- Saved sBPF call frame (mirrors `solana-sbpf` CallFrame). -/
structure CallFrame where
  savedR6  : UInt64
  savedR7  : UInt64
  savedR8  : UInt64
  savedR9  : UInt64
  savedR10 : UInt64
  returnPc : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Complete sBPF architectural VM state. -/
structure VmState where
  regs            : Array UInt64       -- length 11 (`r0..r10`)
  pc              : Nat                -- current sBPF instruction index
  cu              : Int64              -- remaining compute units
  frames          : Array CallFrame    -- active call stack (`size < maxCallDepth`)
  mem             : GuestMem
  faultVaddr      : UInt64 := 0        -- faulting guest vaddr on AV (0 otherwise)
  faultLen        : UInt32 := 0        -- faulting access width in bytes on AV (0 otherwise)
  faultKind       : UInt8  := 0        -- `FAULT_*` fine-grained halt reason (`0..6`)
  returnData      : ByteArray := ByteArray.empty -- `sol_set_return_data` / `sol_get_return_data` (≤ 1024B)
  returnProgramId : ByteArray := ByteArray.empty -- 32-byte program ID paired with `returnData`
  deriving Inhabited

def VmState.getReg (s : VmState) (r : Reg) : UInt64 :=
  s.regs[r.toNat]!

def VmState.setReg (s : VmState) (r : Reg) (v : UInt64) : VmState :=
  { s with regs := s.regs.set! r.toNat v }

/-! ### Exact 64-bit / 32-bit Arithmetic Helpers -/

/-- Sign-extend a 32-bit signed immediate to `UInt64` (standard BPF immediate widening). -/
def sext32To64 (x : Int32) : UInt64 :=
  Int64.toUInt64 (Int64.ofInt x.toInt)

/-- Zero-extend low 32 bits of `UInt64`. -/
def zext32 (x : UInt64) : UInt64 :=
  x &&& 0xFFFFFFFF

/-- Sign-extend low 32 bits of `UInt64` to `UInt64`. -/
def sextLow32 (x : UInt64) : UInt64 :=
  sext32To64 (Int32.ofUInt32 x.toUInt32)

/-- Arithmetic right shift on 64-bit value by `sh &&& 63`. -/
def arsh64 (x sh : UInt64) : UInt64 :=
  let s : Nat := (sh &&& 63).toNat
  let hi := x >>> s.toUInt64
  if (x &&& 0x8000000000000000) != 0 && s > 0 then
    let mask : UInt64 := ((0xFFFFFFFFFFFFFFFF : UInt64) <<< (64 - s).toUInt64)
    hi ||| mask
  else hi

/-- Arithmetic right shift on 32-bit value by `sh &&& 31`, zero-extended to 64 bits. -/
def arsh32 (x sh : UInt64) : UInt64 :=
  let x32 : UInt32 := x.toUInt32
  let s : Nat := (sh &&& 31).toNat
  let hi : UInt32 := x32 >>> s.toUInt32
  let res : UInt32 :=
    if (x32 &&& 0x80000000) != 0 && s > 0 then
      let mask : UInt32 := ((0xFFFFFFFF : UInt32) <<< (32 - s).toUInt32)
      hi ||| mask
    else hi
  res.toUInt64

/-- Signed 64-bit division matching Rust/x86-64 `idiv` (truncation toward zero);
    returns `none` on `divisor == 0` or `INT64_MIN / -1` (so hardware `#DE` never occurs). -/
def sdiv64Checked (a b : UInt64) : Option UInt64 :=
  let sa : Int := (Int64.ofUInt64 a).toInt
  let sb : Int := (Int64.ofUInt64 b).toInt
  if sb == 0 then none
  else if a == 0x8000000000000000 && b == 0xFFFFFFFFFFFFFFFF then none
  else some (Int64.toUInt64 (Int64.ofInt (Int.tdiv sa sb)))

/-- Signed 64-bit remainder matching Rust/x86-64 `idiv` (truncation toward zero);
    returns `none` on `divisor == 0` or `INT64_MIN % -1`. -/
def smod64Checked (a b : UInt64) : Option UInt64 :=
  let sa : Int := (Int64.ofUInt64 a).toInt
  let sb : Int := (Int64.ofUInt64 b).toInt
  if sb == 0 then none
  else if a == 0x8000000000000000 && b == 0xFFFFFFFFFFFFFFFF then none
  else some (Int64.toUInt64 (Int64.ofInt (Int.tmod sa sb)))

/-- Signed 32-bit division; returns `none` on `0` or `INT32_MIN / -1`. -/
def sdiv32Checked (a b : UInt32) : Option UInt32 :=
  let sa : Int := (Int32.ofUInt32 a).toInt
  let sb : Int := (Int32.ofUInt32 b).toInt
  if sb == 0 then none
  else if a == 0x80000000 && b == 0xFFFFFFFF then none
  else some (Int32.toUInt32 (Int32.ofInt (Int.tdiv sa sb)))

/-- Signed 32-bit remainder; returns `none` on `0` or `INT32_MIN % -1`. -/
def smod32Checked (a b : UInt32) : Option UInt32 :=
  let sa : Int := (Int32.ofUInt32 a).toInt
  let sb : Int := (Int32.ofUInt32 b).toInt
  if sb == 0 then none
  else if a == 0x80000000 && b == 0xFFFFFFFF then none
  else some (Int32.toUInt32 (Int32.ofInt (Int.tmod sa sb)))

/-- Evaluate 64-bit ALU operation (returns `none` on divide-by-zero / signed divide overflow). -/
def evalAlu64 (ver : Version) (op : AluOp) (isImm : Bool) (a b : UInt64) : Option UInt64 :=
  match op with
  | .add   => some (a + b)
  | .sub   => if isImm && ver.swapSubImm then some (b - a) else some (a - b)
  | .mul   => some (a * b)
  | .div   =>
    let d := if isImm && ver.enablePqr then zext32 b else b
    if d == 0 then none else some (a / d)
  | .mod   =>
    let d := if isImm && ver.enablePqr then zext32 b else b
    if d == 0 then none else some (a % d)
  | .sdiv  => sdiv64Checked a b
  | .smod  => smod64Checked a b
  | .or    => some (a ||| b)
  | .and   => some (a &&& b)
  | .lsh   => some (a <<< (b &&& 63))
  | .rsh   => some (a >>> (b &&& 63))
  | .neg   => some (0 - a)
  | .xor   => some (a ^^^ b)
  | .mov   => some b
  | .arsh  => some (arsh64 a b)
  | .uhmul =>
    let d := if isImm then zext32 b else b
    let prod : Nat := a.toNat * d.toNat
    some (UInt64.ofNat (prod / (2 ^ 64)))
  | .shmul =>
    let sa : Int := (Int64.ofUInt64 a).toInt
    let sb : Int := (Int64.ofUInt64 b).toInt
    let prod : Int := sa * sb
    some (Int64.toUInt64 (Int64.ofInt (prod / (2 ^ 64 : Int))))
  | .hor64 => some (a ||| ((zext32 b) <<< 32))

/-- Evaluate 32-bit ALU operation matching Agave 4.x / `solana-sbpf` 0.26.0 sign/zero extension. -/
def evalAlu32 (ver : Version) (op : AluOp) (isImm : Bool) (a b : UInt64) : Option UInt64 :=
  let a32 : UInt32 := a.toUInt32
  let b32 : UInt32 := b.toUInt32
  let extRes (r : UInt32) : UInt64 :=
    if ver.explicitSignExt then r.toUInt64 else sext32To64 (Int32.ofUInt32 r)
  match op with
  | .add  => some (extRes (a32 + b32))
  | .sub  =>
    let r := if isImm && ver.swapSubImm then b32 - a32 else a32 - b32
    some (extRes r)
  | .mul  =>
    if ver.enablePqr then some ((a32 * b32).toUInt64)
    else some (extRes (a32 * b32))
  | .div  => if b32 == 0 then none else some ((a32 / b32).toUInt64)
  | .mod  => if b32 == 0 then none else some ((a32 % b32).toUInt64)
  | .sdiv => (sdiv32Checked a32 b32).map UInt32.toUInt64
  | .smod => (smod32Checked a32 b32).map UInt32.toUInt64
  | .or   => some ((a32 ||| b32).toUInt64)
  | .and  => some ((a32 &&& b32).toUInt64)
  | .lsh  => some ((a32 <<< (b32 &&& 31)).toUInt64)
  | .rsh  => some ((a32 >>> (b32 &&& 31)).toUInt64)
  | .neg  => some ((0 - a32).toUInt64)
  | .xor  => some ((a32 ^^^ b32).toUInt64)
  | .mov  =>
    if !isImm && ver.explicitSignExt then some (sext32To64 (Int32.ofUInt32 b32))
    else some b32.toUInt64
  | .arsh => some (arsh32 a b)
  | .uhmul | .shmul | .hor64 => none

/-- Byte-swap helpers for `BE`/`LE` endianness instructions. -/
def bswap16 (x : UInt64) : UInt64 :=
  ((x &&& 0x00FF) <<< 8) ||| ((x &&& 0xFF00) >>> 8)

def bswap32 (x : UInt64) : UInt64 :=
  ((x &&& 0x000000FF) <<< 24) |||
  ((x &&& 0x0000FF00) <<< 8) |||
  ((x &&& 0x00FF0000) >>> 8) |||
  ((x &&& 0xFF000000) >>> 24)

def bswap64 (x : UInt64) : UInt64 :=
  (bswap32 (x &&& 0xFFFFFFFF) <<< 32) ||| bswap32 (x >>> 32)

def evalEndian (k : EndianKind) (x : UInt64) : UInt64 :=
  match k with
  | .le16 => x &&& 0xFFFF
  | .le32 => x &&& 0xFFFFFFFF
  | .le64 => x
  | .be16 => bswap16 x
  | .be32 => bswap32 x
  | .be64 => bswap64 x

/-- Classify a 64-bit division/modulo fault as `FAULT_DIV_OVERFLOW` vs `FAULT_DIV_BY_ZERO`. -/
@[inline] def divFaultKind64 (op : AluOp) (a b : UInt64) : UInt8 :=
  match op with
  | .sdiv | .smod =>
    if a == 0x8000000000000000 && b == 0xFFFFFFFFFFFFFFFF then FAULT_DIV_OVERFLOW
    else FAULT_DIV_BY_ZERO
  | _ => FAULT_DIV_BY_ZERO

/-- Classify a 32-bit division/modulo fault as `FAULT_DIV_OVERFLOW` vs `FAULT_DIV_BY_ZERO`. -/
@[inline] def divFaultKind32 (op : AluOp) (a b : UInt64) : UInt8 :=
  match op with
  | .sdiv | .smod =>
    if a.toUInt32 == 0x80000000 && b.toUInt32 == 0xFFFFFFFF then FAULT_DIV_OVERFLOW
    else FAULT_DIV_BY_ZERO
  | _ => FAULT_DIV_BY_ZERO

/-- Frame-pointer bump on internal call according to version & `AgaveConfig`. -/
@[inline] def callFrameBump (ver : Version) (cfg : AgaveConfig) : UInt64 :=
  if ver.manualStackFrameBump then 0
  else if cfg.enableStackFrameGaps then (2 * cfg.stackFrameSize).toUInt64
  else cfg.stackFrameSize.toUInt64

/-- Evaluate 64-bit branch condition (pure unboxed `UInt64` / `Int64` comparisons — zero GMP `Int`). -/
def evalJcc64 (c : JmpCond) (a b : UInt64) : Bool :=
  match c with
  | .eq  => a == b
  | .gt  => a > b
  | .ge  => a ≥ b
  | .set => (a &&& b) != 0
  | .ne  => a != b
  | .sgt => decide (Int64.ofUInt64 a > Int64.ofUInt64 b)
  | .sge => decide (Int64.ofUInt64 a ≥ Int64.ofUInt64 b)
  | .lt  => a < b
  | .le  => a ≤ b
  | .slt => decide (Int64.ofUInt64 a < Int64.ofUInt64 b)
  | .sle => decide (Int64.ofUInt64 a ≤ Int64.ofUInt64 b)

/-- Evaluate 32-bit branch condition (pure unboxed `UInt32` / `Int32` comparisons — zero GMP `Int`). -/
def evalJcc32 (c : JmpCond) (a b : UInt64) : Bool :=
  let a32 := a.toUInt32
  let b32 := b.toUInt32
  match c with
  | .eq  => a32 == b32
  | .gt  => a32 > b32
  | .ge  => a32 ≥ b32
  | .set => (a32 &&& b32) != 0
  | .ne  => a32 != b32
  | .sgt => decide (Int32.ofUInt32 a32 > Int32.ofUInt32 b32)
  | .sge => decide (Int32.ofUInt32 a32 ≥ Int32.ofUInt32 b32)
  | .lt  => a32 < b32
  | .le  => a32 ≤ b32
  | .slt => decide (Int32.ofUInt32 a32 < Int32.ofUInt32 b32)
  | .sle => decide (Int32.ofUInt32 a32 ≤ Int32.ofUInt32 b32)

@[simp] theorem evalJcc64_sgt_toInt (a b : UInt64) :
    evalJcc64 .sgt a b = decide ((Int64.ofUInt64 a).toInt > (Int64.ofUInt64 b).toInt) :=
  decide_eq_decide.mpr Int64.lt_iff_toInt_lt

@[simp] theorem evalJcc64_sge_toInt (a b : UInt64) :
    evalJcc64 .sge a b = decide ((Int64.ofUInt64 a).toInt ≥ (Int64.ofUInt64 b).toInt) :=
  decide_eq_decide.mpr Int64.le_iff_toInt_le

@[simp] theorem evalJcc64_slt_toInt (a b : UInt64) :
    evalJcc64 .slt a b = decide ((Int64.ofUInt64 a).toInt < (Int64.ofUInt64 b).toInt) :=
  decide_eq_decide.mpr Int64.lt_iff_toInt_lt

@[simp] theorem evalJcc64_sle_toInt (a b : UInt64) :
    evalJcc64 .sle a b = decide ((Int64.ofUInt64 a).toInt ≤ (Int64.ofUInt64 b).toInt) :=
  decide_eq_decide.mpr Int64.le_iff_toInt_le

@[simp] theorem evalJcc32_sgt_toInt (a b : UInt64) :
    evalJcc32 .sgt a b = decide ((Int32.ofUInt32 a.toUInt32).toInt > (Int32.ofUInt32 b.toUInt32).toInt) :=
  decide_eq_decide.mpr Int32.lt_iff_toInt_lt

@[simp] theorem evalJcc32_sge_toInt (a b : UInt64) :
    evalJcc32 .sge a b = decide ((Int32.ofUInt32 a.toUInt32).toInt ≥ (Int32.ofUInt32 b.toUInt32).toInt) :=
  decide_eq_decide.mpr Int32.le_iff_toInt_le

@[simp] theorem evalJcc32_slt_toInt (a b : UInt64) :
    evalJcc32 .slt a b = decide ((Int32.ofUInt32 a.toUInt32).toInt < (Int32.ofUInt32 b.toUInt32).toInt) :=
  decide_eq_decide.mpr Int32.lt_iff_toInt_lt

@[simp] theorem evalJcc32_sle_toInt (a b : UInt64) :
    evalJcc32 .sle a b = decide ((Int32.ofUInt32 a.toUInt32).toInt ≤ (Int32.ofUInt32 b.toUInt32).toInt) :=
  decide_eq_decide.mpr Int32.le_iff_toInt_le

/-- Result of executing a single sBPF instruction or a full program. -/
inductive StepOutcome where
  | cont (st : VmState)
  | halt (code : ExitCode) (st : VmState)
  deriving Inhabited

/-- Syscall hook signature (`hash → VmState → StepOutcome`). -/
abbrev SyscallHandler := UInt32 → VmState → StepOutcome

/-- Default no-op syscall handler (aborts unknown syscalls). -/
def defaultSyscallHandler : SyscallHandler := fun _ st => .halt .syscallAbort st

/-- Execute one sBPF instruction at `st.pc` (deducting 1 CU). As in solana-sbpf's interpreter, a
halt reports the pc of the instruction that halted (a failing syscall included), and running past
the last slot charges one CU before `executionOverrun`. -/
def stepInsn (prog : VerifiedProgram) (sys : SyscallHandler) (st : VmState) : StepOutcome :=
  if st.cu ≤ 0 then
    .halt .outOfCompute st
  else if st.pc ≥ prog.numSlots then
    .halt .executionOverrun { st with cu := st.cu - 1 }
  else
    match prog.insns[st.pc]! with
    | none =>
      -- Executing an LDDW 2nd slot charges 1 CU and halts `UnsupportedInstruction`.
      .halt .invalidCallTarget { st with cu := st.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN }
    | some insn =>
      let st := { st with cu := st.cu - 1 }
      let nextPc := st.pc + insn.slots
      match insn with
      | .alu64Imm op dst imm =>
        let b := sext32To64 imm
        match evalAlu64 prog.version op true (st.getReg dst) b with
        | none => .halt .divByZeroOrOverflow { st with faultKind := divFaultKind64 op (st.getReg dst) b }
        | some v => .cont { st.setReg dst v with pc := nextPc }
      | .alu64Reg op dst src =>
        match evalAlu64 prog.version op false (st.getReg dst) (st.getReg src) with
        | none => .halt .divByZeroOrOverflow { st with faultKind := divFaultKind64 op (st.getReg dst) (st.getReg src) }
        | some v => .cont { st.setReg dst v with pc := nextPc }
      | .alu32Imm op dst imm =>
        let b := sext32To64 imm
        match evalAlu32 prog.version op true (st.getReg dst) b with
        | none => .halt .divByZeroOrOverflow { st with faultKind := divFaultKind32 op (st.getReg dst) b }
        | some v => .cont { st.setReg dst v with pc := nextPc }
      | .alu32Reg op dst src =>
        match evalAlu32 prog.version op false (st.getReg dst) (st.getReg src) with
        | none => .halt .divByZeroOrOverflow { st with faultKind := divFaultKind32 op (st.getReg dst) (st.getReg src) }
        | some v => .cont { st.setReg dst v with pc := nextPc }
      | .endian k dst =>
        .cont { st.setReg dst (evalEndian k (st.getReg dst)) with pc := nextPc }
      | .lddw dst imm =>
        .cont { st.setReg dst imm with pc := nextPc }
      | .ldx w dst src off =>
        let addr := st.getReg src + Int64.toUInt64 (Int64.ofInt off.toInt)
        match st.mem.loadWithCfg prog.cfg w addr with
        | none =>
          let fk := if st.mem.stack.isStackGapFault prog.cfg addr w.bytes
                    then FAULT_STACK_GAP_AV else FAULT_LOAD_AV
          .halt .accessViolation { st with faultVaddr := addr, faultLen := w.bytes.toUInt32, faultKind := fk }
        | some v => .cont { st.setReg dst v with pc := nextPc }
      | .stx w dst src off =>
        let addr := st.getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt)
        match st.mem.storeWithCfg prog.cfg w addr (st.getReg src) with
        | none =>
          let fk := if st.mem.stack.isStackGapFault prog.cfg addr w.bytes
                    then FAULT_STACK_GAP_AV else FAULT_STORE_AV
          .halt .accessViolation { st with faultVaddr := addr, faultLen := w.bytes.toUInt32, faultKind := fk }
        | some mem' => .cont { st with mem := mem', pc := nextPc }
      | .stImm w dst off imm =>
        let addr := st.getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt)
        match st.mem.storeWithCfg prog.cfg w addr (sext32To64 imm) with
        | none =>
          let fk := if st.mem.stack.isStackGapFault prog.cfg addr w.bytes
                    then FAULT_STACK_GAP_AV else FAULT_STORE_AV
          .halt .accessViolation { st with faultVaddr := addr, faultLen := w.bytes.toUInt32, faultKind := fk }
        | some mem' => .cont { st with mem := mem', pc := nextPc }
      | .ja off =>
        .cont { st with pc := jumpTargetPc st.pc off }
      | .jcc64Imm cond dst off imm =>
        let taken := evalJcc64 cond (st.getReg dst) (sext32To64 imm)
        .cont { st with pc := if taken then jumpTargetPc st.pc off else nextPc }
      | .jcc64Reg cond dst src off =>
        let taken := evalJcc64 cond (st.getReg dst) (st.getReg src)
        .cont { st with pc := if taken then jumpTargetPc st.pc off else nextPc }
      | .jcc32Imm cond dst off imm =>
        let taken := evalJcc32 cond (st.getReg dst) (sext32To64 imm)
        .cont { st with pc := if taken then jumpTargetPc st.pc off else nextPc }
      | .jcc32Reg cond dst src off =>
        let taken := evalJcc32 cond (st.getReg dst) (st.getReg src)
        .cont { st with pc := if taken then jumpTargetPc st.pc off else nextPc }
      | .callImm tgt =>
        -- Unresolved/OOB v3 `callImm` takes precedence over call depth (`UnsupportedInstruction`).
        if tgt ≥ prog.numSlots || prog.insns[tgt]!.isNone then
          .halt .invalidCallTarget { st with faultKind := FAULT_UNSUPPORTED_INSN }
        else if st.frames.size + 1 ≥ prog.cfg.maxCallDepth then
          .halt .callDepthExceeded st
        else
          let frame : CallFrame := {
            savedR6 := st.getReg 6
            savedR7 := st.getReg 7
            savedR8 := st.getReg 8
            savedR9 := st.getReg 9
            savedR10 := st.getReg 10
            returnPc := nextPc
          }
          let bump := callFrameBump prog.version prog.cfg
          let st' := { st.setReg 10 (st.getReg 10 + bump) with
                       frames := st.frames.push frame, pc := tgt }
          .cont st'
      | .callSyscall hash =>
        match sys hash { st with pc := nextPc } with
        | .cont st' => .cont st'
        | .halt c st' => .halt c { st' with pc := st.pc }
      | .callReg r =>
        -- Agave `solana-sbpf`: push_frame (call depth check) FIRST, then truncating `/ 8` from `textVaddr`.
        if st.frames.size + 1 ≥ prog.cfg.maxCallDepth then
          .halt .callDepthExceeded st
        else
          let vaddr := st.getReg r
          if vaddr < prog.cfg.textVaddr then .halt .invalidCallTarget st
          else
            let tgt := (vaddr - prog.cfg.textVaddr).toNat / 8
            if tgt ≥ prog.numSlots then
              .halt .invalidCallTarget st
            else
              let frame : CallFrame := {
                savedR6 := st.getReg 6
                savedR7 := st.getReg 7
                savedR8 := st.getReg 8
                savedR9 := st.getReg 9
                savedR10 := st.getReg 10
                returnPc := nextPc
              }
              let bump := callFrameBump prog.version prog.cfg
              let st' := { st.setReg 10 (st.getReg 10 + bump) with
                           frames := st.frames.push frame, pc := tgt }
              .cont st'
      | .exit =>
        if st.frames.size > 0 then
          let frame := st.frames.back!
          let st' := st.setReg 6 frame.savedR6
            |>.setReg 7 frame.savedR7
            |>.setReg 8 frame.savedR8
            |>.setReg 9 frame.savedR9
            |>.setReg 10 frame.savedR10
          .cont { st' with frames := st.frames.pop, pc := frame.returnPc }
        else
          .halt .ok st

/-- Run up to `fuel` steps of sBPF execution. -/
def runFuel (prog : VerifiedProgram) (sys : SyscallHandler) : Nat → VmState → StepOutcome
  | 0, st => .halt .outOfCompute st
  | n + 1, st =>
    match stepInsn prog sys st with
    | .halt c st' => .halt c st'
    | .cont st'   => runFuel prog sys n st'


/-! ### Canonical Region Helpers, VM Well-Formedness & Observable Equivalence -/

@[inline] def getRegion (m : GuestMem) : MemRegionId → MemRegion
  | .stack  => m.stack
  | .input  => m.input
  | .heap   => m.heap
  | .rodata => m.rodata

@[inline] def readRegionBytes (r : MemRegion) (w : MemWidth) (off : Nat) : UInt64 :=
  match w with
  | .b1 => (r.data.get! off).toUInt64
  | .b2 => (readU16LE r.data off).toUInt64
  | .b4 => (readU32LE r.data off).toUInt64
  | .b8 => readU64LE r.data off

@[inline] def writeRegionBytes (m : GuestMem) (rid : MemRegionId) (off : Nat)
    (w : MemWidth) (val : UInt64) : GuestMem :=
  match rid with
  | .stack  => { m with stack  := { m.stack  with data := writeBytesLE m.stack.data  off w val } }
  | .input  => { m with input  := { m.input  with data := writeBytesLE m.input.data  off w val } }
  | .heap   => { m with heap   := { m.heap   with data := writeBytesLE m.heap.data   off w val } }
  | .rodata => m

@[inline] def writeExtRegionBytes (m : GuestMem) (idx off : Nat)
    (w : MemWidth) (val : UInt64) : GuestMem :=
  let r := m.extRegions[idx]!
  { m with extRegions := m.extRegions.set! idx { r with data := writeBytesLE r.data off w val } }

theorem writeBytesLE_size (b : ByteArray) (off : Nat) (w : MemWidth) (val : UInt64) :
    (writeBytesLE b off w val).size = b.size := by
  cases w <;> simp [writeBytesLE, ByteArray.size_set!]

@[simp] theorem loadExtRegions_empty (w : MemWidth) (vaddr : UInt64) :
    loadExtRegions #[] w vaddr = none := rfl

@[simp] theorem storeExtRegions_empty (w : MemWidth) (vaddr val : UInt64) :
    storeExtRegions #[] w vaddr val = none := rfl

theorem findExtRegionIdxGo_bounds (exts : Array MemRegion) (vaddr len : UInt64) :
    ∀ (start idx off : Nat),
      findExtRegionIdxGo exts vaddr len start = some (idx, off) →
      start ≤ idx ∧ idx < exts.size ∧
      (exts[idx]!).offsetOf vaddr len = some off ∧
      ∀ j, start ≤ j → j < idx → (exts[j]!).offsetOf vaddr len = none := by
  intro start idx off h
  fun_induction findExtRegionIdxGo exts vaddr len start with
  | case1 i hi off' hmatch =>
    injection h with hpair
    injection hpair with hidx hoff
    subst hidx; subst hoff
    refine ⟨Nat.le_refl _, hi, ?_, fun j hj1 hj2 => by omega⟩
    simpa [getElem!_pos, hi] using hmatch
  | case2 i hi hnone ih =>
    obtain ⟨hge, hlt, hhit, hmiss⟩ := ih h
    refine ⟨by omega, hlt, hhit, fun j hj1 hj2 => ?_⟩
    by_cases hjeq : j = i
    · subst hjeq; simpa [getElem!_pos, hi] using hnone
    · exact hmiss j (by omega) hj2
  | case3 i hni => cases h

theorem findExtRegionIdx_bounds {exts : Array MemRegion} {vaddr len : UInt64} {idx off : Nat}
    (h : findExtRegionIdx exts vaddr len = some (idx, off)) :
    idx < exts.size ∧ (exts[idx]!).offsetOf vaddr len = some off ∧
    ∀ j, j < idx → (exts[j]!).offsetOf vaddr len = none := by
  obtain ⟨_, hlt, hhit, hmiss⟩ := findExtRegionIdxGo_bounds exts vaddr len 0 idx off h
  exact ⟨hlt, hhit, fun j hj => hmiss j (Nat.zero_le j) hj⟩

/-- Layout equality on `extRegions` arrays: same length and matching `(vaddr, data.size, writable)`
    at every index. -/
def ExtRegionsLayoutEq (e1 e2 : Array MemRegion) : Prop :=
  e1.size = e2.size ∧
  ∀ (i : Nat), (hi1 : i < e1.size) → (hi2 : i < e2.size) →
    (e1[i]).vaddr = (e2[i]).vaddr ∧
    (e1[i]).data.size = (e2[i]).data.size ∧
    (e1[i]).writable = (e2[i]).writable

@[simp] theorem extRegionsLayoutEq_refl (e : Array MemRegion) : ExtRegionsLayoutEq e e :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem extRegionsLayoutEq_trans {e1 e2 e3 : Array MemRegion}
    (h12 : ExtRegionsLayoutEq e1 e2) (h23 : ExtRegionsLayoutEq e2 e3) :
    ExtRegionsLayoutEq e1 e3 := by
  refine ⟨h12.1.trans h23.1, fun i hi1 hi3 => ?_⟩
  have hi2 : i < e2.size := h12.1 ▸ hi1
  obtain ⟨a1, a2, a3⟩ := h12.2 i hi1 hi2
  obtain ⟨b1, b2, b3⟩ := h23.2 i hi2 hi3
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩

theorem extRegionsLayoutEq_set_data (e : Array MemRegion) (idx : Nat) (newData : ByteArray)
    (hsz : newData.size = (e[idx]!).data.size) :
    ExtRegionsLayoutEq e (e.set! idx { e[idx]! with data := newData }) := by
  let r' : MemRegion := { e[idx]! with data := newData }
  refine ⟨by simp [Array.set!_eq_setIfInBounds], fun i hi1 hi2 => ?_⟩
  have heq_bang : (e.set! idx r')[i] = (e.set! idx r')[i]! :=
    (getElem!_pos (e.set! idx r') i hi2).symm
  have heq_e : e[i] = e[i]! := (getElem!_pos e i hi1).symm
  rw [heq_bang]
  by_cases hEq : i = idx
  · subst hEq
    rw [Array.set!_eq_setIfInBounds]
    have hself : (e.setIfInBounds i r')[i]! = r' := by
      simp [getElem!_pos, hi1]
    rw [hself, heq_e]
    exact ⟨rfl, hsz.symm, rfl⟩
  · have hne : (e.set! idx r')[i]! = e[i]! := by
      rw [Array.set!_eq_setIfInBounds]
      by_cases hidx : idx < e.size
      · simp [getElem!_pos, hi1, Ne.symm hEq]
      · simp [Array.setIfInBounds, hidx, getElem!_pos, hi1]
    rw [hne, ← heq_e]
    exact ⟨rfl, rfl, rfl⟩

theorem memRegion_offsetOf_congr_layout {r1 r2 : MemRegion} {vaddr len : UInt64}
    (hv : r1.vaddr = r2.vaddr) (hsz : r1.data.size = r2.data.size) :
    r1.offsetOf vaddr len = r2.offsetOf vaddr len := by
  unfold MemRegion.offsetOf; rw [hv, hsz]

theorem findExtRegionIdxGo_congr_layout {e1 e2 : Array MemRegion} (hlay : ExtRegionsLayoutEq e1 e2)
    (vaddr len : UInt64) :
    ∀ start, findExtRegionIdxGo e1 vaddr len start = findExtRegionIdxGo e2 vaddr len start := by
  intro start
  fun_induction findExtRegionIdxGo e1 vaddr len start with
  | case1 i hi off hmatch =>
    have hi2 : i < e2.size := hlay.1 ▸ hi
    obtain ⟨hv, hsz, _⟩ := hlay.2 i hi hi2
    conv => rhs; unfold findExtRegionIdxGo
    simp only [hi2, ↓reduceDIte]
    rw [← memRegion_offsetOf_congr_layout hv hsz, hmatch]
  | case2 i hi hnone ih =>
    have hi2 : i < e2.size := hlay.1 ▸ hi
    obtain ⟨hv, hsz, _⟩ := hlay.2 i hi hi2
    conv => rhs; unfold findExtRegionIdxGo
    simp only [hi2, ↓reduceDIte]
    rw [← memRegion_offsetOf_congr_layout hv hsz, hnone]
    exact ih
  | case3 i hni =>
    have hni2 : ¬ i < e2.size := by rw [← hlay.1]; exact hni
    conv => rhs; unfold findExtRegionIdxGo
    simp only [hni2, ↓reduceDIte]

theorem findExtRegionIdx_congr_layout {e1 e2 : Array MemRegion} (hlay : ExtRegionsLayoutEq e1 e2)
    (vaddr len : UInt64) :
    findExtRegionIdx e1 vaddr len = findExtRegionIdx e2 vaddr len :=
  findExtRegionIdxGo_congr_layout hlay vaddr len 0

theorem storeExtRegions_layout {exts exts' : Array MemRegion} {w : MemWidth} {vaddr val : UInt64}
    (h : storeExtRegions exts w vaddr val = some exts') :
    ExtRegionsLayoutEq exts exts' := by
  unfold storeExtRegions at h
  split at h
  · cases h
  · cases hf : findExtRegionIdx exts vaddr w.bytes with
    | none => simp only [hf] at h; cases h
    | some p =>
      rcases p with ⟨idx, off⟩
      simp only [hf] at h
      split at h
      · injection h with h; subst h
        exact extRegionsLayoutEq_set_data exts idx _ (writeBytesLE_size _ _ _ _)
      · cases h

/-! ### 1. Exact 64-bit Offset & Window Arithmetic -/

/-- Sign-extend an arbitrary integer offset to `UInt64` (two's-complement wrap mod `2^64`).
    Matches `SbpfSem.lean`'s `Int64.toUInt64 (Int64.ofInt off.toInt)` definitionally. -/
@[inline] def sextInt64 (x : Int) : UInt64 :=
  Int64.toUInt64 (Int64.ofInt x)

/-- Check that `[start, start + span)` does not wrap around 64-bit unsigned address space. -/
@[inline] def noWrap64 (start : UInt64) (span : Nat) : Bool :=
  decide (start.toNat + span < UInt64.size)

/-- Check that virtual interval `[winStart, winStart + span)` is completely disjoint from
    region `[r.vaddr, r.vaddr + r.data.size)`. -/
@[inline] def regionDisjoint (r : MemRegion) (winStart : UInt64) (span : Nat) : Bool :=
  decide (winStart.toNat + span ≤ r.vaddr.toNat ∨ r.vaddr.toNat + r.data.size ≤ winStart.toNat)

/-- Modular 64-bit homomorphism: shifting a signed offset by a non-negative `delta`
    is identical to unsigned `UInt64` addition by `UInt64.ofNat delta`. -/
theorem sextInt64_add_nat (x : Int) (d : Nat) :
    sextInt64 (x + (d : Int)) = sextInt64 x + UInt64.ofNat d := by
  apply UInt64.eq_of_toBitVec_eq
  change (BitVec.ofInt 64 (x + (d : Int))) = BitVec.ofInt 64 x + BitVec.ofNat 64 d
  rw [BitVec.ofInt_add, BitVec.ofInt_natCast]

/-- Re-associating `baseVal + sextInt64 off` relative to window base `baseVal + sextInt64 minOff`. -/
theorem add_sextInt64_eq_winStart_add (baseVal : UInt64) (minOff off : Int) (hlo : minOff ≤ off) :
    baseVal + sextInt64 off = (baseVal + sextInt64 minOff) + UInt64.ofNat (off - minOff).toNat := by
  have hdecomp : off = minOff + ((off - minOff).toNat : Int) := by omega
  calc baseVal + sextInt64 off
      = baseVal + sextInt64 (minOff + ((off - minOff).toNat : Int)) := by rw [← hdecomp]
    _ = baseVal + (sextInt64 minOff + UInt64.ofNat (off - minOff).toNat) := by rw [sextInt64_add_nat]
    _ = (baseVal + sextInt64 minOff) + UInt64.ofNat (off - minOff).toNat := by rw [UInt64.add_assoc]

/-- Width in bytes of every `MemWidth` is in `[1, 8]`. -/
theorem memWidth_bytes_pos (w : MemWidth) : 1 ≤ w.bytes.toNat ∧ w.bytes.toNat ≤ 8 := by
  cases w <;> decide

/-- Exact `toNat` for non-wrapping `UInt64` addition. -/
theorem uint64_add_toNat_of_lt (a : UInt64) (d : Nat) (hlt : a.toNat + d < UInt64.size) :
    (a + UInt64.ofNat d).toNat = a.toNat + d := by
  have hd : d < UInt64.size := by omega
  have hof : (UInt64.ofNat d).toNat = d := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hd]
  rw [UInt64.toNat_add, hof]
  exact Nat.mod_eq_of_lt hlt

/-- Exact `toNat` for `UInt64` subtraction when `b ≤ a`. -/
theorem uint64_sub_toNat_of_le {a b : UInt64} (hle : b ≤ a) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [UInt64.toNat_sub_of_le a b hle]

/-- **Universal 64-bit Window Subsumption Theorem (`memRegion_window_subsumes`):**
    If `[baseVal + minOff, baseVal + minOff + span)` does not wrap around 64 bits and
    translates to `some baseHostOff` in region `r`, then EVERY inner access
    `[off, off + w.bytes) ⊆ [minOff, minOff + span)` translates to
    `some (baseHostOff + (off - minOff).toNat)` with zero 64-bit wraparound hazards! -/
theorem memRegion_window_subsumes (r : MemRegion) (baseVal : UInt64)
    (minOff off : Int) (span : Nat) (w : MemWidth) (baseHostOff : Nat)
    (hspan : span < UInt64.size)
    (hnowrap : (baseVal + sextInt64 minOff).toNat + span < UInt64.size)
    (hwin : r.offsetOf (baseVal + sextInt64 minOff) (UInt64.ofNat span) = some baseHostOff)
    (hlo : minOff ≤ off)
    (hhi : off + (w.bytes.toNat : Int) ≤ minOff + (span : Int)) :
    r.offsetOf (baseVal + sextInt64 off) w.bytes =
      some (baseHostOff + (off - minOff).toNat) := by
  let winStart := baseVal + sextInt64 minOff
  let delta := (off - minOff).toNat
  have hdelta_w : delta + w.bytes.toNat ≤ span := by omega
  have haddr_eq : baseVal + sextInt64 off = winStart + UInt64.ofNat delta :=
    add_sextInt64_eq_winStart_add baseVal minOff off hlo
  rw [haddr_eq]
  have haddr_toNat : ((baseVal + sextInt64 minOff) + UInt64.ofNat delta).toNat =
      (baseVal + sextInt64 minOff).toNat + delta :=
    uint64_add_toNat_of_lt (baseVal + sextInt64 minOff) delta (by omega)
  unfold MemRegion.offsetOf at hwin ⊢
  by_cases hge : (baseVal + sextInt64 minOff) ≥ r.vaddr
  · simp only [hge, ↓reduceIte] at hwin
    have hge_nat : r.vaddr.toNat ≤ (baseVal + sextInt64 minOff).toNat := UInt64.le_iff_toNat_le.mp hge
    have hsub_win : ((baseVal + sextInt64 minOff) - r.vaddr).toNat =
        (baseVal + sextInt64 minOff).toNat - r.vaddr.toNat :=
      uint64_sub_toNat_of_le hge
    have hspan_toNat : (UInt64.ofNat span).toNat = span := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hspan]
    rw [hspan_toNat] at hwin
    split at hwin
    · rename_i hbounds
      injection hwin with hbase
      have hge' : (baseVal + sextInt64 minOff) + UInt64.ofNat delta ≥ r.vaddr :=
        UInt64.le_iff_toNat_le.mpr (by omega)
      have hsub' : (((baseVal + sextInt64 minOff) + UInt64.ofNat delta) - r.vaddr).toNat = baseHostOff + delta := by
        rw [uint64_sub_toNat_of_le hge', haddr_toNat, ← hbase, hsub_win]
        omega
      dsimp only [winStart]
      simp only [hge', ↓reduceIte, hsub']
      have hbounds' : baseHostOff + delta + w.bytes.toNat ≤ r.data.size := by omega
      simp only [hbounds', ↓reduceIte]
      rfl
    · cases hwin
  · simp [hge] at hwin

/-- **Universal Window Disjointness Theorem:**
    If `[baseVal + minOff, baseVal + minOff + span)` does not wrap around 64 bits and is
    disjoint from region `r`, then EVERY inner access `[off, off + w.bytes) ⊆ [minOff, minOff + span)`
    misses `r` (`r.offsetOf ... = none`). -/
theorem memRegion_disjoint_offsetOf_none (r : MemRegion) (baseVal : UInt64)
    (minOff off : Int) (span : Nat) (w : MemWidth)
    (hnowrap : (baseVal + sextInt64 minOff).toNat + span < UInt64.size)
    (hdisj : regionDisjoint r (baseVal + sextInt64 minOff) span = true)
    (hlo : minOff ≤ off)
    (hhi : off + (w.bytes.toNat : Int) ≤ minOff + (span : Int)) :
    r.offsetOf (baseVal + sextInt64 off) w.bytes = none := by
  let delta := (off - minOff).toNat
  have hwpos := (memWidth_bytes_pos w).1
  have hdelta_w : delta + w.bytes.toNat ≤ span := by omega
  have haddr_eq : baseVal + sextInt64 off = (baseVal + sextInt64 minOff) + UInt64.ofNat delta :=
    add_sextInt64_eq_winStart_add baseVal minOff off hlo
  rw [haddr_eq]
  have haddr_toNat : ((baseVal + sextInt64 minOff) + UInt64.ofNat delta).toNat =
      (baseVal + sextInt64 minOff).toNat + delta :=
    uint64_add_toNat_of_lt (baseVal + sextInt64 minOff) delta (by omega)
  unfold regionDisjoint at hdisj
  simp only [decide_eq_true_eq] at hdisj
  unfold MemRegion.offsetOf
  by_cases hge : (baseVal + sextInt64 minOff) + UInt64.ofNat delta ≥ r.vaddr
  · have hge_nat : r.vaddr.toNat ≤ ((baseVal + sextInt64 minOff) + UInt64.ofNat delta).toNat :=
      UInt64.le_iff_toNat_le.mp hge
    have hsub : (((baseVal + sextInt64 minOff) + UInt64.ofNat delta) - r.vaddr).toNat =
        (baseVal + sextInt64 minOff).toNat + delta - r.vaddr.toNat := by
      rw [uint64_sub_toNat_of_le hge, haddr_toNat]
    simp only [hge, ↓reduceIte, hsub]
    have hnot : ¬ ((baseVal + sextInt64 minOff).toNat + delta - r.vaddr.toNat + w.bytes.toNat ≤ r.data.size) := by
      rcases hdisj with hleft | hright <;> omega
    simp only [hnot, ↓reduceIte]
  · simp [hge]


def MemLayoutEq (m1 m2 : GuestMem) : Prop :=
  m1.stack.vaddr = m2.stack.vaddr ∧ m1.stack.data.size = m2.stack.data.size ∧ m1.stack.writable = m2.stack.writable ∧
  m1.input.vaddr = m2.input.vaddr ∧ m1.input.data.size = m2.input.data.size ∧ m1.input.writable = m2.input.writable ∧
  m1.heap.vaddr = m2.heap.vaddr ∧ m1.heap.data.size = m2.heap.data.size ∧ m1.heap.writable = m2.heap.writable ∧
  m1.rodata.vaddr = m2.rodata.vaddr ∧ m1.rodata.data.size = m2.rodata.data.size ∧ m1.rodata.writable = m2.rodata.writable

theorem memLayoutEq_refl (m : GuestMem) : MemLayoutEq m m :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem memLayoutEq_trans {m1 m2 m3 : GuestMem} (h12 : MemLayoutEq m1 m2) (h23 : MemLayoutEq m2 m3) :
    MemLayoutEq m1 m3 := by
  unfold MemLayoutEq at *
  rcases h12 with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩
  rcases h23 with ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12⟩
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6,
         a7.trans b7, a8.trans b8, a9.trans b9, a10.trans b10, a11.trans b11, a12.trans b12⟩

theorem memLayoutEq_writeRegionBytes (m : GuestMem) (rid : MemRegionId) (off : Nat)
    (w : MemWidth) (val : UInt64) :
    MemLayoutEq m (writeRegionBytes m rid off w val) := by
  cases rid <;> simp [MemLayoutEq, writeRegionBytes, writeBytesLE_size]

theorem memLayoutEq_guestMem_store {m m' : GuestMem} {w : MemWidth} {vaddr val : UInt64}
    (h : m.store w vaddr val = some m') :
    MemLayoutEq m m' := by
  unfold GuestMem.store at h
  cases h1 : m.stack.offsetOf vaddr w.bytes with
  | some off =>
    simp only [h1] at h
    split at h
    · injection h with h; subst h; simp [MemLayoutEq, writeBytesLE_size]
    · cases h
  | none =>
    simp only [h1] at h
    cases h2 : m.input.offsetOf vaddr w.bytes with
    | some off =>
      simp only [h2] at h
      split at h
      · injection h with h; subst h; simp [MemLayoutEq, writeBytesLE_size]
      · cases h
    | none =>
      simp only [h2] at h
      cases h3 : m.heap.offsetOf vaddr w.bytes with
      | some off =>
        simp only [h3] at h
        split at h
        · injection h with h; subst h; simp [MemLayoutEq, writeBytesLE_size]
        · cases h
      | none =>
        simp only [h3] at h
        split at h
        · cases h
        · cases h4 : m.rodata.offsetOf vaddr w.bytes with
          | some _ => simp only [h4] at h; cases h
          | none =>
            simp only [h4] at h
            cases h5 : storeExtRegions m.extRegions w vaddr val with
            | none => simp only [h5] at h; cases h
            | some exts' =>
              simp only [h5] at h
              injection h with h; subst h
              exact memLayoutEq_refl m

/-- Full multi-region layout equality (4 canonical regions + all `extRegions` subregions). -/
def ExtMemLayoutEq (m1 m2 : GuestMem) : Prop :=
  MemLayoutEq m1 m2 ∧ ExtRegionsLayoutEq m1.extRegions m2.extRegions

@[simp] theorem extMemLayoutEq_refl (m : GuestMem) : ExtMemLayoutEq m m :=
  ⟨memLayoutEq_refl m, extRegionsLayoutEq_refl m.extRegions⟩

theorem extMemLayoutEq_trans {m1 m2 m3 : GuestMem}
    (h12 : ExtMemLayoutEq m1 m2) (h23 : ExtMemLayoutEq m2 m3) :
    ExtMemLayoutEq m1 m3 :=
  ⟨memLayoutEq_trans h12.1 h23.1, extRegionsLayoutEq_trans h12.2 h23.2⟩

theorem extMemLayoutEq_writeRegionBytes (m : GuestMem) (rid : MemRegionId) (off : Nat)
    (w : MemWidth) (val : UInt64) :
    ExtMemLayoutEq m (writeRegionBytes m rid off w val) := by
  refine ⟨memLayoutEq_writeRegionBytes m rid off w val, ?_⟩
  cases rid <;> exact extRegionsLayoutEq_refl m.extRegions

theorem extMemLayoutEq_writeExtRegionBytes (m : GuestMem) (idx off : Nat)
    (w : MemWidth) (val : UInt64) :
    ExtMemLayoutEq m (writeExtRegionBytes m idx off w val) :=
  ⟨memLayoutEq_refl m, extRegionsLayoutEq_set_data m.extRegions idx _ (writeBytesLE_size _ _ _ _)⟩

theorem extMemLayoutEq_guestMem_store {m m' : GuestMem} {w : MemWidth} {vaddr val : UInt64}
    (h : m.store w vaddr val = some m') :
    ExtMemLayoutEq m m' := by
  unfold GuestMem.store at h
  cases h1 : m.stack.offsetOf vaddr w.bytes with
  | some off =>
    simp only [h1] at h
    split at h
    · injection h with h; subst h; exact ⟨by simp [MemLayoutEq, writeBytesLE_size], extRegionsLayoutEq_refl _⟩
    · cases h
  | none =>
    simp only [h1] at h
    cases h2 : m.input.offsetOf vaddr w.bytes with
    | some off =>
      simp only [h2] at h
      split at h
      · injection h with h; subst h; exact ⟨by simp [MemLayoutEq, writeBytesLE_size], extRegionsLayoutEq_refl _⟩
      · cases h
    | none =>
      simp only [h2] at h
      cases h3 : m.heap.offsetOf vaddr w.bytes with
      | some off =>
        simp only [h3] at h
        split at h
        · injection h with h; subst h; exact ⟨by simp [MemLayoutEq, writeBytesLE_size], extRegionsLayoutEq_refl _⟩
        · cases h
      | none =>
        simp only [h3] at h
        split at h
        · cases h
        · cases h4 : m.rodata.offsetOf vaddr w.bytes with
          | some _ => simp only [h4] at h; cases h
          | none =>
            simp only [h4] at h
            cases h5 : storeExtRegions m.extRegions w vaddr val with
            | none => simp only [h5] at h; cases h
            | some exts' =>
              simp only [h5] at h
              injection h with h; subst h
              exact ⟨memLayoutEq_refl m, storeExtRegions_layout h5⟩

theorem extMemLayoutEq_guestMem_storeWithCfg {cfg : AgaveConfig} {m m' : GuestMem} {w : MemWidth}
    {vaddr val : UInt64} (h : m.storeWithCfg cfg w vaddr val = some m') :
    ExtMemLayoutEq m m' := by
  unfold GuestMem.storeWithCfg at h
  split at h
  · exact extMemLayoutEq_guestMem_store h
  · dsimp only at h
    cases h1 : m.stack.offsetOfGapped cfg.stackFrameSize vaddr w.bytes with
    | some off =>
      rw [h1] at h; dsimp only at h
      split at h
      · injection h with h; subst h; exact ⟨by simp [MemLayoutEq, writeBytesLE_size], extRegionsLayoutEq_refl _⟩
      · cases h
    | none =>
      rw [h1] at h; dsimp only at h
      split at h; · cases h
      cases h2 : m.input.offsetOf vaddr w.bytes with
      | some off =>
        rw [h2] at h; dsimp only at h
        split at h
        · injection h with h; subst h; exact ⟨by simp [MemLayoutEq, writeBytesLE_size], extRegionsLayoutEq_refl _⟩
        · cases h
      | none =>
        rw [h2] at h; dsimp only at h
        cases h3 : m.heap.offsetOf vaddr w.bytes with
        | some off =>
          rw [h3] at h; dsimp only at h
          split at h
          · injection h with h; subst h; exact ⟨by simp [MemLayoutEq, writeBytesLE_size], extRegionsLayoutEq_refl _⟩
          · cases h
        | none =>
          rw [h3] at h; dsimp only at h
          split at h; · cases h
          cases h4 : m.rodata.offsetOf vaddr w.bytes with
          | some _ => rw [h4] at h; cases h
          | none =>
            rw [h4] at h; dsimp only at h
            cases h5 : storeExtRegions m.extRegions w vaddr val with
            | none => rw [h5] at h; cases h
            | some exts' =>
              rw [h5] at h; injection h with h; subst h
              exact ⟨memLayoutEq_refl m, storeExtRegions_layout h5⟩

theorem guestMem_store_preserves_rodata_all {m m' : GuestMem} {w : MemWidth} {vaddr val : UInt64}
    (h : m.store w vaddr val = some m') : m'.rodata = m.rodata := by
  unfold GuestMem.store at h
  cases h1 : m.stack.offsetOf vaddr w.bytes with
  | some off =>
    simp only [h1] at h; split at h
    · injection h with h; subst h; rfl
    · cases h
  | none =>
    simp only [h1] at h
    cases h2 : m.input.offsetOf vaddr w.bytes with
    | some off =>
      simp only [h2] at h; split at h
      · injection h with h; subst h; rfl
      · cases h
    | none =>
      simp only [h2] at h
      cases h3 : m.heap.offsetOf vaddr w.bytes with
      | some off =>
        simp only [h3] at h; split at h
        · injection h with h; subst h; rfl
        · cases h
      | none =>
        simp only [h3] at h
        split at h
        · cases h
        · cases h4 : m.rodata.offsetOf vaddr w.bytes with
          | some _ => simp only [h4] at h; cases h
          | none =>
            simp only [h4] at h
            cases h5 : storeExtRegions m.extRegions w vaddr val with
            | none => simp only [h5] at h; cases h
            | some exts' => simp only [h5] at h; injection h with h; subst h; rfl

/-- Architectural register-file well-formedness: all 11 sBPF registers `r0..r10` are present. -/
def RegsWf (st : VmState) : Prop :=
  11 ≤ st.regs.size

theorem array_set_bang_size {α : Type} (a : Array α) (i : Nat) (v : α) :
    (a.set! i v).size = a.size := by
  simp [Array.set!_eq_setIfInBounds]

theorem getElem_bang_set_bang_self {α : Type} [Inhabited α] (a : Array α) (i : Nat) (v : α)
    (hi : i < a.size) : (a.set! i v)[i]! = v := by
  simp [Array.set!_eq_setIfInBounds, getElem!_pos, hi]

theorem getElem_bang_set_bang_ne {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α)
    (hne : i ≠ j) : (a.set! i v)[j]! = a[j]! := by
  by_cases hi : i < a.size
  · by_cases hj : j < a.size
    · simp [Array.set!_eq_setIfInBounds, getElem!_pos, hj, hne]
    · simp [Array.set!_eq_setIfInBounds, getElem!_neg, hj]
  · have hnoop : a.set! i v = a := by
      simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hi]
    rw [hnoop]

theorem vmState_getReg_setReg_self (vm : VmState) (r : Reg) (v : UInt64)
    (hlt : r.toNat < vm.regs.size) : (vm.setReg r v).getReg r = v :=
  getElem_bang_set_bang_self vm.regs r.toNat v hlt

theorem vmState_getReg_setReg_ne (vm : VmState) (r1 r2 : Reg) (v : UInt64)
    (hne : r2 ≠ r1) : (vm.setReg r1 v).getReg r2 = vm.getReg r2 := by
  have hneNat : r1.toNat ≠ r2.toNat := fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm))
  exact getElem_bang_set_bang_ne vm.regs r1.toNat r2.toNat v hneNat

/-- Verified live memory window capability covering `[baseVal + minOff, baseVal + minOff + span)`. -/
structure LiveWindow where
  region   : MemRegionId
  baseReg  : Reg
  baseVal  : UInt64
  minOff   : Int
  span     : Nat
  hostOff  : Nat
  writable : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

def WinValid (vm : VmState) (w : LiveWindow) : Prop :=
  w.baseVal = vm.getReg w.baseReg ∧
  w.span < UInt64.size ∧
  (w.baseVal + sextInt64 w.minOff).toNat + w.span < UInt64.size ∧
  (getRegion vm.mem w.region).offsetOf (w.baseVal + sextInt64 w.minOff) (UInt64.ofNat w.span) = some w.hostOff ∧
  (w.writable = true → (getRegion vm.mem w.region).writable = true ∧ w.region ≠ .rodata) ∧
  (match w.region with
   | .stack  => True
   | .input  => regionDisjoint vm.mem.stack (w.baseVal + sextInt64 w.minOff) w.span = true
   | .heap   => regionDisjoint vm.mem.stack (w.baseVal + sextInt64 w.minOff) w.span = true ∧
                regionDisjoint vm.mem.input (w.baseVal + sextInt64 w.minOff) w.span = true
   | .rodata => regionDisjoint vm.mem.stack (w.baseVal + sextInt64 w.minOff) w.span = true ∧
                regionDisjoint vm.mem.input (w.baseVal + sextInt64 w.minOff) w.span = true ∧
                regionDisjoint vm.mem.heap  (w.baseVal + sextInt64 w.minOff) w.span = true)


theorem setReg_preserves_regsWf (st : VmState) (r : Reg) (v : UInt64) (h : RegsWf st) :
    RegsWf (st.setReg r v) := by
  unfold RegsWf VmState.setReg at *
  simpa [Array.set!_eq_setIfInBounds] using h

/-- Syscall well-formedness: any continuing syscall preserves the 11-register sBPF register file. -/
def SyscallWf (sys : SyscallHandler) : Prop :=
  ∀ hash st st', RegsWf st → sys hash st = .cont st' → RegsWf st'

/-- Strong syscall contract: any continuing syscall preserves `RegsWf`, `pc`, and `frames`. -/
def SyscallPcWf (sys : SyscallHandler) : Prop :=
  ∀ hash st st', RegsWf st → sys hash st = .cont st' →
    RegsWf st' ∧ st'.pc = st.pc ∧ st'.frames = st.frames

theorem SyscallPcWf.toSyscallWf {sys : SyscallHandler} (h : SyscallPcWf sys) : SyscallWf sys :=
  fun hash st st' hwf hs => (h hash st st' hwf hs).1

theorem SyscallPcWf.mk {sys : SyscallHandler} (hregs : SyscallWf sys)
    (hpc : ∀ (hash : UInt32) (st st' : VmState), RegsWf st → sys hash st = .cont st' →
      st'.pc = st.pc ∧ st'.frames = st.frames) : SyscallPcWf sys :=
  fun hash st st' hwf hs => ⟨hregs hash st st' hwf hs, hpc hash st st' hwf hs⟩

theorem defaultSyscallHandler_wf : SyscallWf defaultSyscallHandler :=
  fun _ _ _ _ h => nomatch h

theorem defaultSyscallHandler_pcWf : SyscallPcWf defaultSyscallHandler :=
  fun _ _ _ _ h => nomatch h

/-- Transitive observable execution equivalence on `StepOutcome`. -/
def OutcomeObsEq : StepOutcome → StepOutcome → Prop
  | .halt c1 s1, .halt c2 s2 =>
    c1 = c2 ∧ s1.pc = s2.pc ∧ s1.cu = s2.cu ∧ s1.frames = s2.frames ∧
    s1.mem = s2.mem ∧ (c1 = .ok → s1.getReg 0 = s2.getReg 0)
  | .cont s1, .cont s2 =>
    s1.pc = s2.pc ∧ s1.cu = s2.cu ∧ s1.frames = s2.frames ∧
    s1.mem = s2.mem
  | _, _ => False

theorem OutcomeObsEq.refl (o : StepOutcome) : OutcomeObsEq o o := by
  cases o with
  | cont _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | halt _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem OutcomeObsEq.of_eq {o1 o2 : StepOutcome} (h : o1 = o2) : OutcomeObsEq o1 o2 := by
  subst h; exact OutcomeObsEq.refl o1

theorem OutcomeObsEq.symm {o1 o2 : StepOutcome} (h : OutcomeObsEq o1 o2) : OutcomeObsEq o2 o1 := by
  cases o1 with
  | cont _ =>
    cases o2 with
    | cont _ => exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
    | halt _ _ => exact False.elim h
  | halt c1 _ =>
    cases o2 with
    | cont _ => exact False.elim h
    | halt c2 _ =>
      obtain ⟨hc, hpc, hcu, hfr, hmem, hr0⟩ := h
      exact ⟨hc.symm, hpc.symm, hcu.symm, hfr.symm, hmem.symm, fun hok => (hr0 (hc.trans hok)).symm⟩

theorem OutcomeObsEq.trans {o1 o2 o3 : StepOutcome}
    (h12 : OutcomeObsEq o1 o2) (h23 : OutcomeObsEq o2 o3) : OutcomeObsEq o1 o3 := by
  cases o1 with
  | cont _ =>
    cases o2 with
    | halt _ _ => exact False.elim h12
    | cont _ =>
      cases o3 with
      | halt _ _ => exact False.elim h23
      | cont _ =>
        exact ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1,
               h12.2.2.1.trans h23.2.2.1, h12.2.2.2.trans h23.2.2.2⟩
  | halt c1 _ =>
    cases o2 with
    | cont _ => exact False.elim h12
    | halt c2 _ =>
      cases o3 with
      | cont _ => exact False.elim h23
      | halt c3 _ =>
        obtain ⟨hc12, hpc12, hcu12, hfr12, hmem12, hr012⟩ := h12
        obtain ⟨hc23, hpc23, hcu23, hfr23, hmem23, hr023⟩ := h23
        exact ⟨hc12.trans hc23, hpc12.trans hpc23, hcu12.trans hcu23,
               hfr12.trans hfr23, hmem12.trans hmem23,
               fun hok => (hr012 hok).trans (hr023 (hc12.symm.trans hok))⟩

end Trjitt.Sbpf
