import Trjitt.Isa.Arm64
import Trjitt.SbpfSem
import Trjitt.Tactics.Core

/-!
# AArch64 (ARMv8-A) Executable Operational Semantics (`Trjitt.Isa.Arm64Sem`)

Deterministic operational semantics for the canonical `Arm64Insn` subset in `Trjitt.Isa.Arm64`:
- 31 general-purpose registers `x0..x30` with architectural `xzr` (`x31`) reading `0` and
  discarding writes, plus architectural `sp`, byte-addressed `pc`, PSTATE `NZCV` flags,
  and flat byte-addressed memory `mem : Nat → UInt8` (covering host stack, `TrjittNativeCtx`,
  and guest memory buffers).
- Exact ARMv8-A `UDIV`/`SDIV` semantics (returning `0` on division by zero and `INT_MIN` on
  `INT_MIN / -1` without trapping), making explicit `CBZ` + overflow guards in the sBPF JIT
  semantically essential and provably verified.
- Single-instruction `stepArm64`, straight-line slice execution `execArm64Slice`, and
  code-buffer fetch/decode execution `stepArm64Code` / `runArm64Code`.
-/

namespace Trjitt.Isa.Arm64

/-! ## 1. PSTATE NZCV Flags & Condition Code Evaluation -/

/-- ARMv8-A architectural PSTATE condition flags (`N`, `Z`, `C`, `V`). -/
structure Nzcv where
  n : Bool := false
  z : Bool := false
  c : Bool := false
  v : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

def Nzcv.ofBitVec (b : BitVec 4) : Nzcv where
  n := b.getLsbD 3
  z := b.getLsbD 2
  c := b.getLsbD 1
  v := b.getLsbD 0

/-- Evaluate an ARMv8-A condition code against PSTATE `NZCV`. -/
def evalCond (c : Cond) (f : Nzcv) : Bool :=
  match c with
  | .eq => f.z
  | .ne => !f.z
  | .hs => f.c
  | .lo => !f.c
  | .mi => f.n
  | .pl => !f.n
  | .vs => f.v
  | .vc => !f.v
  | .hi => f.c && !f.z
  | .ls => !f.c || f.z
  | .ge => f.n == f.v
  | .lt => f.n != f.v
  | .gt => !f.z && (f.n == f.v)
  | .le => f.z || (f.n != f.v)
  | .al => true
  | .nv => true

/-- Compute 64-bit `ADDS` / `CMN` flags for `a + b`. -/
def addFlags64 (a b : UInt64) : Nzcv :=
  let res := a + b
  { n := (res &&& 0x8000000000000000) != 0
    z := res == 0
    c := decide (2 ^ 64 ≤ a.toNat + b.toNat)
    v := (((a ^^^ res) &&& (b ^^^ res)) &&& 0x8000000000000000) != 0 }

/-- Compute 64-bit `SUBS` / `CMP` flags for `a - b` (`C = 1` iff unsigned `a ≥ b`). -/
def subFlags64 (a b : UInt64) : Nzcv :=
  let res := a - b
  { n := (res &&& 0x8000000000000000) != 0
    z := res == 0
    c := decide (b ≤ a)
    v := (((a ^^^ b) &&& (a ^^^ res)) &&& 0x8000000000000000) != 0 }

/-- Compute 32-bit `ADDS` / `CMN` flags for `a + b`. -/
def addFlags32 (a b : UInt32) : Nzcv :=
  let res := a + b
  { n := (res &&& 0x80000000) != 0
    z := res == 0
    c := decide (2 ^ 32 ≤ a.toNat + b.toNat)
    v := (((a ^^^ res) &&& (b ^^^ res)) &&& 0x80000000) != 0 }

/-- Compute 32-bit `SUBS` / `CMP` flags for `a - b` (`C = 1` iff unsigned `a ≥ b`). -/
def subFlags32 (a b : UInt32) : Nzcv :=
  let res := a - b
  { n := (res &&& 0x80000000) != 0
    z := res == 0
    c := decide (b ≤ a)
    v := (((a ^^^ b) &&& (a ^^^ res)) &&& 0x80000000) != 0 }

/-- Compute 64-bit `ANDS` / `TST` flags (`C = 0`, `V = 0`). -/
def logicFlags64 (res : UInt64) : Nzcv :=
  { n := (res &&& 0x8000000000000000) != 0
    z := res == 0
    c := false
    v := false }

/-- Compute 32-bit `ANDS` / `TST` flags (`C = 0`, `V = 0`). -/
def logicFlags32 (res : UInt32) : Nzcv :=
  { n := (res &&& 0x80000000) != 0
    z := res == 0
    c := false
    v := false }

/-! ## 2. Architectural Machine State & Register-Frame Lemmas -/

/-- Complete AArch64 architectural state (31 GPRs + `xzr`, `sp`, byte-addressed `pc`,
PSTATE `NZCV` flags, and flat little-endian byte memory). -/
structure Arm64State where
  regs  : Reg → UInt64
  sp    : UInt64
  pc    : Nat
  flags : Nzcv
  mem   : Nat → UInt8

instance : Inhabited Arm64State where
  default := {
    regs := fun _ => 0
    sp := 0
    pc := 0
    flags := {}
    mem := fun _ => 0
  }

/-- Read an architectural GPR; reading `xzr` (`31`) always returns `0`. -/
@[inline] def Arm64State.getReg (s : Arm64State) (r : Reg) : UInt64 :=
  if r == xzr then 0 else s.regs r

/-- Write an architectural GPR; writing `xzr` (`31`) is a no-op. -/
@[inline] def Arm64State.setReg (s : Arm64State) (r : Reg) (v : UInt64) : Arm64State :=
  if r == xzr then s
  else { s with regs := fun r' => if r' == r then v else s.regs r' }

/-- Read an architectural GPR where encoding `31` refers to `sp` (addressing / `ADD`/`SUB` imm). -/
@[inline] def Arm64State.getRegOrSp (s : Arm64State) (r : Reg) : UInt64 :=
  if r == Arm64.sp then s.sp else s.regs r

/-- Write an architectural GPR where encoding `31` refers to `sp`. -/
@[inline] def Arm64State.setRegOrSp (s : Arm64State) (r : Reg) (v : UInt64) : Arm64State :=
  if r == Arm64.sp then { s with sp := v }
  else { s with regs := fun r' => if r' == r then v else s.regs r' }

@[inline] def Arm64State.setPc (s : Arm64State) (pc' : Nat) : Arm64State :=
  { s with pc := pc' }

@[inline] def Arm64State.nextPc (s : Arm64State) : Arm64State :=
  { s with pc := s.pc + 4 }

@[inline] def Arm64State.setFlags (s : Arm64State) (f : Nzcv) : Arm64State :=
  { s with flags := f }

@[trjitt_reg_simp] theorem Arm64State.getReg_xzr (s : Arm64State) :
    s.getReg xzr = 0 := by
  simp [Arm64State.getReg]

@[trjitt_reg_simp] theorem Arm64State.setReg_xzr (s : Arm64State) (v : UInt64) :
    s.setReg xzr v = s := by
  simp [Arm64State.setReg]

@[trjitt_reg_simp] theorem Arm64State.getReg_setReg (s : Arm64State) (r1 r2 : Reg) (v : UInt64) :
    (s.setReg r1 v).getReg r2 =
      if r2 == xzr then 0 else if r2 == r1 then v else s.getReg r2 := by
  unfold Arm64State.setReg Arm64State.getReg
  by_cases h1 : r1 = xzr
  · subst h1
    by_cases h2 : r2 = xzr
    · subst h2; simp
    · simp [beq_eq_false_iff_ne.mpr h2]
  · by_cases h2 : r2 = xzr
    · subst h2; simp
    · simp [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]

theorem Arm64State.getReg_setReg_self (s : Arm64State) {r : Reg} (hr : r ≠ xzr) (v : UInt64) :
    (s.setReg r v).getReg r = v := by
  simp [Arm64State.getReg_setReg, beq_eq_false_iff_ne.mpr hr]

theorem Arm64State.getReg_setReg_ne (s : Arm64State) {r1 r2 : Reg} (hne : r2 ≠ r1) (v : UInt64) :
    (s.setReg r1 v).getReg r2 = s.getReg r2 := by
  rw [Arm64State.getReg_setReg]
  by_cases h2 : r2 = xzr
  · subst h2; simp [Arm64State.getReg]
  · simp [beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr hne]

@[trjitt_reg_simp] theorem Arm64State.getReg_setPc (s : Arm64State) (p : Nat) (r : Reg) :
    (s.setPc p).getReg r = s.getReg r := rfl

@[trjitt_reg_simp] theorem Arm64State.getReg_nextPc (s : Arm64State) (r : Reg) :
    s.nextPc.getReg r = s.getReg r := rfl

@[trjitt_reg_simp] theorem Arm64State.getReg_setFlags (s : Arm64State) (f : Nzcv) (r : Reg) :
    (s.setFlags f).getReg r = s.getReg r := rfl

@[trjitt_reg_simp] theorem Arm64State.pc_setReg (s : Arm64State) (r : Reg) (v : UInt64) :
    (s.setReg r v).pc = s.pc := by
  unfold Arm64State.setReg
  split <;> rfl

@[trjitt_reg_simp] theorem Arm64State.pc_setPc (s : Arm64State) (p : Nat) :
    (s.setPc p).pc = p := rfl

@[trjitt_reg_simp] theorem Arm64State.pc_nextPc (s : Arm64State) :
    s.nextPc.pc = s.pc + 4 := rfl

@[trjitt_reg_simp] theorem Arm64State.pc_setFlags (s : Arm64State) (f : Nzcv) :
    (s.setFlags f).pc = s.pc := rfl

@[trjitt_reg_simp] theorem Arm64State.sp_setReg (s : Arm64State) (r : Reg) (v : UInt64) :
    (s.setReg r v).sp = s.sp := by
  unfold Arm64State.setReg
  split <;> rfl

@[trjitt_reg_simp] theorem Arm64State.sp_setPc (s : Arm64State) (p : Nat) :
    (s.setPc p).sp = s.sp := rfl

@[trjitt_reg_simp] theorem Arm64State.sp_nextPc (s : Arm64State) :
    s.nextPc.sp = s.sp := rfl

@[trjitt_reg_simp] theorem Arm64State.sp_setFlags (s : Arm64State) (f : Nzcv) :
    (s.setFlags f).sp = s.sp := rfl

@[trjitt_reg_simp] theorem Arm64State.flags_setReg (s : Arm64State) (r : Reg) (v : UInt64) :
    (s.setReg r v).flags = s.flags := by
  unfold Arm64State.setReg
  split <;> rfl

@[trjitt_reg_simp] theorem Arm64State.flags_setPc (s : Arm64State) (p : Nat) :
    (s.setPc p).flags = s.flags := rfl

@[trjitt_reg_simp] theorem Arm64State.flags_nextPc (s : Arm64State) :
    s.nextPc.flags = s.flags := rfl

@[trjitt_reg_simp] theorem Arm64State.flags_setFlags (s : Arm64State) (f : Nzcv) :
    (s.setFlags f).flags = f := rfl

@[trjitt_reg_simp] theorem Arm64State.mem_setReg (s : Arm64State) (r : Reg) (v : UInt64) :
    (s.setReg r v).mem = s.mem := by
  unfold Arm64State.setReg
  split <;> rfl

@[trjitt_reg_simp] theorem Arm64State.mem_setPc (s : Arm64State) (p : Nat) :
    (s.setPc p).mem = s.mem := rfl

@[trjitt_reg_simp] theorem Arm64State.mem_nextPc (s : Arm64State) :
    s.nextPc.mem = s.mem := rfl

@[trjitt_reg_simp] theorem Arm64State.mem_setFlags (s : Arm64State) (f : Nzcv) :
    (s.setFlags f).mem = s.mem := rfl

/-! ## 3. Little-Endian Memory Load / Store & `TrjittNativeCtx` View -/

/- Byte offsets of `TrjittNativeCtx` matching `ffi/trjitt_ffi.c` exactly. -/
namespace NativeCtxOff
  def regs (i : Nat) : Nat := i * 8
  def cu        : Nat := 88
  def exitCode  : Nat := 96
  def rodataPtr : Nat := 104
  def rodataLen : Nat := 112
  def stackPtr  : Nat := 120
  def stackLen  : Nat := 128
  def heapPtr   : Nat := 136
  def heapLen   : Nat := 144
  def inputPtr  : Nat := 152
  def inputLen  : Nat := 160
end NativeCtxOff

/-- Read `w` little-endian bytes from flat byte memory `m` at byte address `addr`. -/
def memLoadLE (m : Nat → UInt8) (addr : Nat) : MemWidth → UInt64
  | .b1 => (m addr).toUInt64
  | .b2 => (m addr).toUInt64 ||| ((m (addr + 1)).toUInt64 <<< 8)
  | .b4 =>
    (m addr).toUInt64 |||
    ((m (addr + 1)).toUInt64 <<< 8) |||
    ((m (addr + 2)).toUInt64 <<< 16) |||
    ((m (addr + 3)).toUInt64 <<< 24)
  | .b8 =>
    (m addr).toUInt64 |||
    ((m (addr + 1)).toUInt64 <<< 8) |||
    ((m (addr + 2)).toUInt64 <<< 16) |||
    ((m (addr + 3)).toUInt64 <<< 24) |||
    ((m (addr + 4)).toUInt64 <<< 32) |||
    ((m (addr + 5)).toUInt64 <<< 40) |||
    ((m (addr + 6)).toUInt64 <<< 48) |||
    ((m (addr + 7)).toUInt64 <<< 56)

/-- Write a single byte at `addr`. -/
@[inline] def memWriteByte (m : Nat → UInt8) (addr : Nat) (b : UInt8) : Nat → UInt8 :=
  fun a => if a == addr then b else m a

/-- Write `w` little-endian bytes of `val` into flat byte memory `m` at `addr`. -/
def memStoreLE (m : Nat → UInt8) (addr : Nat) (w : MemWidth) (val : UInt64) : Nat → UInt8 :=
  match w with
  | .b1 => memWriteByte m addr (val &&& 0xFF).toUInt8
  | .b2 =>
    let m := memWriteByte m addr (val &&& 0xFF).toUInt8
    memWriteByte m (addr + 1) ((val >>> 8) &&& 0xFF).toUInt8
  | .b4 =>
    let m := memWriteByte m addr (val &&& 0xFF).toUInt8
    let m := memWriteByte m (addr + 1) ((val >>> 8) &&& 0xFF).toUInt8
    let m := memWriteByte m (addr + 2) ((val >>> 16) &&& 0xFF).toUInt8
    memWriteByte m (addr + 3) ((val >>> 24) &&& 0xFF).toUInt8
  | .b8 =>
    let m := memWriteByte m addr (val &&& 0xFF).toUInt8
    let m := memWriteByte m (addr + 1) ((val >>> 8) &&& 0xFF).toUInt8
    let m := memWriteByte m (addr + 2) ((val >>> 16) &&& 0xFF).toUInt8
    let m := memWriteByte m (addr + 3) ((val >>> 24) &&& 0xFF).toUInt8
    let m := memWriteByte m (addr + 4) ((val >>> 32) &&& 0xFF).toUInt8
    let m := memWriteByte m (addr + 5) ((val >>> 40) &&& 0xFF).toUInt8
    let m := memWriteByte m (addr + 6) ((val >>> 48) &&& 0xFF).toUInt8
    memWriteByte m (addr + 7) ((val >>> 56) &&& 0xFF).toUInt8

theorem memStoreLE_outside (m : Nat → UInt8) (addr : Nat) (w : MemWidth) (val : UInt64)
    {a : Nat} (hout : a < addr ∨ addr + w.bytes ≤ a) :
    memStoreLE m addr w val a = m a := by
  cases w <;> simp only [memStoreLE, memWriteByte, MemWidth.bytes] at hout ⊢ <;>
    repeat (rw [ite_eq_right (fun h => absurd (beq_iff_eq.mp h) (by omega))])

/-! ## 4. Shift, Bitfield, Division, Multiply & Byte-Swap Helpers -/

def ror64 (x : UInt64) (amt : Nat) : UInt64 :=
  let s := amt % 64
  if s == 0 then x else (x >>> s.toUInt64) ||| (x <<< (64 - s).toUInt64)

def ror32 (x : UInt32) (amt : Nat) : UInt32 :=
  let s := amt % 32
  if s == 0 then x else (x >>> s.toUInt32) ||| (x <<< (32 - s).toUInt32)

def applyShift64 (sh : ShiftType) (x : UInt64) (amt : Nat) : UInt64 :=
  match sh with
  | .lsl => x <<< (amt % 64).toUInt64
  | .lsr => x >>> (amt % 64).toUInt64
  | .asr => Sbpf.arsh64 x (amt % 64).toUInt64
  | .ror => ror64 x amt

def applyShift32 (sh : ShiftType) (x : UInt32) (amt : Nat) : UInt32 :=
  match sh with
  | .lsl => x <<< (amt % 32).toUInt32
  | .lsr => x >>> (amt % 32).toUInt32
  | .asr => (Sbpf.arsh32 x.toUInt64 (amt % 32).toUInt64).toUInt32
  | .ror => ror32 x amt

/-- Architectural ARMv8-A `UBFM` (64-bit) bitfield extraction / shift. -/
def evalUbfm64 (x : UInt64) (immr imms : BitVec 6) : UInt64 :=
  let r := immr.toNat
  let s := imms.toNat
  if s ≥ r then
    let width := s - r + 1
    let shifted := x >>> r.toUInt64
    if width == 64 then shifted
    else shifted &&& (((1 : UInt64) <<< width.toUInt64) - 1)
  else
    let width := s + 1
    let mask : UInt64 := if width == 64 then 0xFFFFFFFFFFFFFFFF else ((1 : UInt64) <<< width.toUInt64) - 1
    (x &&& mask) <<< (64 - r).toUInt64

/-- Architectural ARMv8-A `SBFM` (64-bit) signed bitfield extraction / shift (covers `SXTW`, `ASR`). -/
def evalSbfm64 (x : UInt64) (immr imms : BitVec 6) : UInt64 :=
  let r := immr.toNat
  let s := imms.toNat
  if s ≥ r then
    let width := s - r + 1
    let shifted := x >>> r.toUInt64
    if width == 64 then shifted
    else
      let low := shifted &&& (((1 : UInt64) <<< width.toUInt64) - 1)
      let signBit := (shifted >>> (width - 1).toUInt64) &&& 1
      if signBit != 0 then
        low ||| ((0xFFFFFFFFFFFFFFFF : UInt64) <<< width.toUInt64)
      else low
  else
    let width := s + 1
    let low := x &&& (((1 : UInt64) <<< width.toUInt64) - 1)
    let signBit := (x >>> s.toUInt64) &&& 1
    let ext := if signBit != 0 then low ||| ((0xFFFFFFFFFFFFFFFF : UInt64) <<< width.toUInt64) else low
    ext <<< (64 - r).toUInt64

/-- Architectural ARMv8-A `UBFM` (32-bit), result zero-extended to 64 bits. -/
def evalUbfm32 (x : UInt32) (immr imms : BitVec 5) : UInt64 :=
  let r := immr.toNat
  let s := imms.toNat
  let res : UInt32 :=
    if s ≥ r then
      let width := s - r + 1
      let shifted := x >>> r.toUInt32
      if width == 32 then shifted
      else shifted &&& (((1 : UInt32) <<< width.toUInt32) - 1)
    else
      let width := s + 1
      let mask : UInt32 := if width == 32 then 0xFFFFFFFF else ((1 : UInt32) <<< width.toUInt32) - 1
      (x &&& mask) <<< (32 - r).toUInt32
  res.toUInt64

/-- Architectural ARMv8-A `SBFM` (32-bit), result zero-extended to 64 bits. -/
def evalSbfm32 (x : UInt32) (immr imms : BitVec 5) : UInt64 :=
  let r := immr.toNat
  let s := imms.toNat
  let res : UInt32 :=
    if s ≥ r then
      let width := s - r + 1
      let shifted := x >>> r.toUInt32
      if width == 32 then shifted
      else
        let low := shifted &&& (((1 : UInt32) <<< width.toUInt32) - 1)
        let signBit := (shifted >>> (width - 1).toUInt32) &&& 1
        if signBit != 0 then
          low ||| ((0xFFFFFFFF : UInt32) <<< width.toUInt32)
        else low
    else
      let width := s + 1
      let low := x &&& (((1 : UInt32) <<< width.toUInt32) - 1)
      let signBit := (x >>> s.toUInt32) &&& 1
      let ext := if signBit != 0 then low ||| ((0xFFFFFFFF : UInt32) <<< width.toUInt32) else low
      ext <<< (32 - r).toUInt32
  res.toUInt64

/-- Architectural ARMv8-A `DecodeBitMasks` for logical immediates (`AND`/`ORR`/`EOR`/`ANDS` imm). -/
def decodeBitmask64 (n : BitVec 1) (immr imms : BitVec 6) : Option UInt64 :=
  let nVal := n.toNat
  let sVal := imms.toNat
  let rVal := immr.toNat
  let combined := (nVal <<< 6) ||| (63 - sVal)
  let highestSet : Option Nat :=
    if combined ≥ 64 then some 6
    else if combined ≥ 32 then some 5
    else if combined ≥ 16 then some 4
    else if combined ≥ 8 then some 3
    else if combined ≥ 4 then some 2
    else if combined ≥ 2 then some 1
    else none
  match highestSet with
  | none => none
  | some len =>
    let esize := 1 <<< len
    let levels := esize - 1
    let s := sVal &&& levels
    let r := rVal &&& levels
    if s == levels then none
    else
      let ones : UInt64 :=
        if s + 1 == 64 then 0xFFFFFFFFFFFFFFFF else ((1 : UInt64) <<< (s + 1).toUInt64) - 1
      let elemMask : UInt64 :=
        if esize == 64 then 0xFFFFFFFFFFFFFFFF else ((1 : UInt64) <<< esize.toUInt64) - 1
      let rMod := r % esize
      let rot : UInt64 :=
        if rMod == 0 then ones
        else ((ones >>> rMod.toUInt64) ||| (ones <<< (esize - rMod).toUInt64)) &&& elemMask
      -- Replicate `esize`-bit pattern across 64 bits
      let rep (pat : UInt64) (sz : Nat) : UInt64 :=
        let p1 := if sz < 64 then pat ||| (pat <<< sz.toUInt64) else pat
        let s1 := sz * 2
        let p2 := if s1 < 64 then p1 ||| (p1 <<< s1.toUInt64) else p1
        let s2 := s1 * 2
        let p3 := if s2 < 64 then p2 ||| (p2 <<< s2.toUInt64) else p2
        let s3 := s2 * 2
        let p4 := if s3 < 64 then p3 ||| (p3 <<< s3.toUInt64) else p3
        let s4 := s3 * 2
        let p5 := if s4 < 64 then p4 ||| (p4 <<< s4.toUInt64) else p4
        let s5 := s4 * 2
        if s5 < 64 then p5 ||| (p5 <<< s5.toUInt64) else p5
      some (rep rot esize)

/-- Architectural ARMv8-A 64-bit `UDIV`: returns `0` when divisor is `0` (never traps). -/
def arm64Udiv64 (a b : UInt64) : UInt64 :=
  if b == 0 then 0 else a / b

/-- Architectural ARMv8-A 64-bit `SDIV`: returns `0` on `/ 0`, and `INT64_MIN` on `INT64_MIN / -1`. -/
def arm64Sdiv64 (a b : UInt64) : UInt64 :=
  if b == 0 then 0
  else if a == 0x8000000000000000 && b == 0xFFFFFFFFFFFFFFFF then 0x8000000000000000
  else
    let sa : Int := (Int64.ofUInt64 a).toInt
    let sb : Int := (Int64.ofUInt64 b).toInt
    Int64.toUInt64 (Int64.ofInt (Int.tdiv sa sb))

/-- Architectural ARMv8-A 32-bit `UDIV`: returns `0` when divisor is `0`. -/
def arm64Udiv32 (a b : UInt32) : UInt32 :=
  if b == 0 then 0 else a / b

/-- Architectural ARMv8-A 32-bit `SDIV`: returns `0` on `/ 0`, and `INT32_MIN` on `INT32_MIN / -1`. -/
def arm64Sdiv32 (a b : UInt32) : UInt32 :=
  if b == 0 then 0
  else if a == 0x80000000 && b == 0xFFFFFFFF then 0x80000000
  else
    let sa : Int := (Int32.ofUInt32 a).toInt
    let sb : Int := (Int32.ofUInt32 b).toInt
    Int32.toUInt32 (Int32.ofInt (Int.tdiv sa sb))

/-- Architectural ARMv8-A `REV16 Wd, Wn` (byte-swap each 16-bit halfword in low 32 bits). -/
def arm64Rev16_32 (x : UInt32) : UInt32 :=
  ((x &&& 0x00FF00FF) <<< 8) ||| ((x &&& 0xFF00FF00) >>> 8)

/-- PC-relative signed word-offset target (`pc + wordOff * 4`), failing if negative. -/
def branchTarget (pc : Nat) (wordOff : Int) : Option Nat :=
  let t : Int := (pc : Int) + wordOff * 4
  if t < 0 then none else some t.toNat

/-! ## 5. Single-Instruction Operational Semantics (`stepArm64`) -/

/-- Execute a single decoded `Arm64Insn` on `Arm64State`. -/
def stepArm64 (insn : Arm64Insn) (st : Arm64State) : Option Arm64State :=
  match insn with
  -- Move wide immediate
  | .movz64 rd imm16 hw =>
    let v : UInt64 := imm16.toUInt64 <<< (hw.toNat * 16).toUInt64
    some (st.setReg rd v).nextPc
  | .movn64 rd imm16 hw =>
    let v : UInt64 := (imm16.toUInt64 <<< (hw.toNat * 16).toUInt64) ^^^ 0xFFFFFFFFFFFFFFFF
    some (st.setReg rd v).nextPc
  | .movk64 rd imm16 hw =>
    let sh : UInt64 := (hw.toNat * 16).toUInt64
    let mask : UInt64 := ((0xFFFF : UInt64) <<< sh) ^^^ 0xFFFFFFFFFFFFFFFF
    let v : UInt64 := (st.getReg rd &&& mask) ||| (imm16.toUInt64 <<< sh)
    some (st.setReg rd v).nextPc
  | .movz32 rd imm16 hw =>
    let v32 : UInt32 := imm16.toUInt32 <<< (hw.toNat * 16).toUInt32
    some (st.setReg rd v32.toUInt64).nextPc
  | .movn32 rd imm16 hw =>
    let v32 : UInt32 := (imm16.toUInt32 <<< (hw.toNat * 16).toUInt32) ^^^ 0xFFFFFFFF
    some (st.setReg rd v32.toUInt64).nextPc
  | .movk32 rd imm16 hw =>
    let sh : UInt32 := (hw.toNat * 16).toUInt32
    let mask : UInt32 := ((0xFFFF : UInt32) <<< sh) ^^^ 0xFFFFFFFF
    let v32 : UInt32 := ((st.getReg rd).toUInt32 &&& mask) ||| (imm16.toUInt32 <<< sh)
    some (st.setReg rd v32.toUInt64).nextPc
  -- Add / Subtract immediate
  | .addImm64 rd rn imm12 sh =>
    let a := st.getRegOrSp rn
    let b : UInt64 := UInt64.ofNat (if sh then imm12.toNat <<< 12 else imm12.toNat)
    some (st.setRegOrSp rd (a + b)).nextPc
  | .addsImm64 rd rn imm12 sh =>
    let a := st.getRegOrSp rn
    let b : UInt64 := UInt64.ofNat (if sh then imm12.toNat <<< 12 else imm12.toNat)
    some ((st.setReg rd (a + b)).setFlags (addFlags64 a b)).nextPc
  | .subImm64 rd rn imm12 sh =>
    let a := st.getRegOrSp rn
    let b : UInt64 := UInt64.ofNat (if sh then imm12.toNat <<< 12 else imm12.toNat)
    some (st.setRegOrSp rd (a - b)).nextPc
  | .subsImm64 rd rn imm12 sh =>
    let a := st.getRegOrSp rn
    let b : UInt64 := UInt64.ofNat (if sh then imm12.toNat <<< 12 else imm12.toNat)
    some ((st.setReg rd (a - b)).setFlags (subFlags64 a b)).nextPc
  | .addImm32 rd rn imm12 sh =>
    let a := (st.getRegOrSp rn).toUInt32
    let b : UInt32 := UInt32.ofNat (if sh then imm12.toNat <<< 12 else imm12.toNat)
    some (st.setRegOrSp rd (a + b).toUInt64).nextPc
  | .addsImm32 rd rn imm12 sh =>
    let a := (st.getRegOrSp rn).toUInt32
    let b : UInt32 := UInt32.ofNat (if sh then imm12.toNat <<< 12 else imm12.toNat)
    some ((st.setReg rd (a + b).toUInt64).setFlags (addFlags32 a b)).nextPc
  | .subImm32 rd rn imm12 sh =>
    let a := (st.getRegOrSp rn).toUInt32
    let b : UInt32 := UInt32.ofNat (if sh then imm12.toNat <<< 12 else imm12.toNat)
    some (st.setRegOrSp rd (a - b).toUInt64).nextPc
  | .subsImm32 rd rn imm12 sh =>
    let a := (st.getRegOrSp rn).toUInt32
    let b : UInt32 := UInt32.ofNat (if sh then imm12.toNat <<< 12 else imm12.toNat)
    some ((st.setReg rd (a - b).toUInt64).setFlags (subFlags32 a b)).nextPc
  -- Add / Subtract shifted register (LSL)
  | .addReg64 rd rn rm lsl =>
    let a := st.getReg rn
    let b := st.getReg rm <<< lsl.toNat.toUInt64
    some (st.setReg rd (a + b)).nextPc
  | .addsReg64 rd rn rm lsl =>
    let a := st.getReg rn
    let b := st.getReg rm <<< lsl.toNat.toUInt64
    some ((st.setReg rd (a + b)).setFlags (addFlags64 a b)).nextPc
  | .subReg64 rd rn rm lsl =>
    let a := st.getReg rn
    let b := st.getReg rm <<< lsl.toNat.toUInt64
    some (st.setReg rd (a - b)).nextPc
  | .subsReg64 rd rn rm lsl =>
    let a := st.getReg rn
    let b := st.getReg rm <<< lsl.toNat.toUInt64
    some ((st.setReg rd (a - b)).setFlags (subFlags64 a b)).nextPc
  | .addReg32 rd rn rm lsl =>
    let a := (st.getReg rn).toUInt32
    let b := (st.getReg rm).toUInt32 <<< lsl.toNat.toUInt32
    some (st.setReg rd (a + b).toUInt64).nextPc
  | .addsReg32 rd rn rm lsl =>
    let a := (st.getReg rn).toUInt32
    let b := (st.getReg rm).toUInt32 <<< lsl.toNat.toUInt32
    some ((st.setReg rd (a + b).toUInt64).setFlags (addFlags32 a b)).nextPc
  | .subReg32 rd rn rm lsl =>
    let a := (st.getReg rn).toUInt32
    let b := (st.getReg rm).toUInt32 <<< lsl.toNat.toUInt32
    some (st.setReg rd (a - b).toUInt64).nextPc
  | .subsReg32 rd rn rm lsl =>
    let a := (st.getReg rn).toUInt32
    let b := (st.getReg rm).toUInt32 <<< lsl.toNat.toUInt32
    some ((st.setReg rd (a - b).toUInt64).setFlags (subFlags32 a b)).nextPc
  -- Conditional compare register
  | .ccmpReg64 rn rm nzcv cond =>
    let f' := if evalCond cond st.flags then subFlags64 (st.getReg rn) (st.getReg rm) else Nzcv.ofBitVec nzcv
    some (st.setFlags f').nextPc
  -- Logical shifted register
  | .andReg64 rd rn rm sh amt =>
    let res := st.getReg rn &&& applyShift64 sh (st.getReg rm) amt.toNat
    some (st.setReg rd res).nextPc
  | .orrReg64 rd rn rm sh amt =>
    let res := st.getReg rn ||| applyShift64 sh (st.getReg rm) amt.toNat
    some (st.setReg rd res).nextPc
  | .eorReg64 rd rn rm sh amt =>
    let res := st.getReg rn ^^^ applyShift64 sh (st.getReg rm) amt.toNat
    some (st.setReg rd res).nextPc
  | .andsReg64 rd rn rm sh amt =>
    let res := st.getReg rn &&& applyShift64 sh (st.getReg rm) amt.toNat
    some ((st.setReg rd res).setFlags (logicFlags64 res)).nextPc
  | .andReg32 rd rn rm sh amt =>
    let res := (st.getReg rn).toUInt32 &&& applyShift32 sh (st.getReg rm).toUInt32 amt.toNat
    some (st.setReg rd res.toUInt64).nextPc
  | .orrReg32 rd rn rm sh amt =>
    let res := (st.getReg rn).toUInt32 ||| applyShift32 sh (st.getReg rm).toUInt32 amt.toNat
    some (st.setReg rd res.toUInt64).nextPc
  | .eorReg32 rd rn rm sh amt =>
    let res := (st.getReg rn).toUInt32 ^^^ applyShift32 sh (st.getReg rm).toUInt32 amt.toNat
    some (st.setReg rd res.toUInt64).nextPc
  | .andsReg32 rd rn rm sh amt =>
    let res := (st.getReg rn).toUInt32 &&& applyShift32 sh (st.getReg rm).toUInt32 amt.toNat
    some ((st.setReg rd res.toUInt64).setFlags (logicFlags32 res)).nextPc
  -- Logical immediate
  | .andImm64 rd rn n immr imms =>
    match decodeBitmask64 n immr imms with
    | none => none
    | some imm => some (st.setRegOrSp rd (st.getReg rn &&& imm)).nextPc
  | .orrImm64 rd rn n immr imms =>
    match decodeBitmask64 n immr imms with
    | none => none
    | some imm => some (st.setRegOrSp rd (st.getReg rn ||| imm)).nextPc
  | .eorImm64 rd rn n immr imms =>
    match decodeBitmask64 n immr imms with
    | none => none
    | some imm => some (st.setRegOrSp rd (st.getReg rn ^^^ imm)).nextPc
  | .andsImm64 rd rn n immr imms =>
    match decodeBitmask64 n immr imms with
    | none => none
    | some imm =>
      let res := st.getReg rn &&& imm
      some ((st.setReg rd res).setFlags (logicFlags64 res)).nextPc
  | .andImm32 rd rn immr imms =>
    match decodeBitmask64 0#1 immr imms with
    | none => none
    | some imm => some (st.setRegOrSp rd ((st.getReg rn).toUInt32 &&& imm.toUInt32).toUInt64).nextPc
  | .orrImm32 rd rn immr imms =>
    match decodeBitmask64 0#1 immr imms with
    | none => none
    | some imm => some (st.setRegOrSp rd ((st.getReg rn).toUInt32 ||| imm.toUInt32).toUInt64).nextPc
  | .eorImm32 rd rn immr imms =>
    match decodeBitmask64 0#1 immr imms with
    | none => none
    | some imm => some (st.setRegOrSp rd ((st.getReg rn).toUInt32 ^^^ imm.toUInt32).toUInt64).nextPc
  | .andsImm32 rd rn immr imms =>
    match decodeBitmask64 0#1 immr imms with
    | none => none
    | some imm =>
      let res := (st.getReg rn).toUInt32 &&& imm.toUInt32
      some ((st.setReg rd res.toUInt64).setFlags (logicFlags32 res)).nextPc
  -- Bitfield
  | .ubfm64 rd rn immr imms =>
    some (st.setReg rd (evalUbfm64 (st.getReg rn) immr imms)).nextPc
  | .sbfm64 rd rn immr imms =>
    some (st.setReg rd (evalSbfm64 (st.getReg rn) immr imms)).nextPc
  | .ubfm32 rd rn immr imms =>
    some (st.setReg rd (evalUbfm32 (st.getReg rn).toUInt32 immr imms)).nextPc
  | .sbfm32 rd rn immr imms =>
    some (st.setReg rd (evalSbfm32 (st.getReg rn).toUInt32 immr imms)).nextPc
  -- Variable shifts & hardware division
  | .lslv64 rd rn rm =>
    some (st.setReg rd (st.getReg rn <<< (st.getReg rm &&& 63))).nextPc
  | .lsrv64 rd rn rm =>
    some (st.setReg rd (st.getReg rn >>> (st.getReg rm &&& 63))).nextPc
  | .asrv64 rd rn rm =>
    some (st.setReg rd (Sbpf.arsh64 (st.getReg rn) (st.getReg rm))).nextPc
  | .udiv64 rd rn rm =>
    some (st.setReg rd (arm64Udiv64 (st.getReg rn) (st.getReg rm))).nextPc
  | .sdiv64 rd rn rm =>
    some (st.setReg rd (arm64Sdiv64 (st.getReg rn) (st.getReg rm))).nextPc
  | .lslv32 rd rn rm =>
    let res := (st.getReg rn).toUInt32 <<< ((st.getReg rm).toUInt32 &&& 31)
    some (st.setReg rd res.toUInt64).nextPc
  | .lsrv32 rd rn rm =>
    let res := (st.getReg rn).toUInt32 >>> ((st.getReg rm).toUInt32 &&& 31)
    some (st.setReg rd res.toUInt64).nextPc
  | .asrv32 rd rn rm =>
    some (st.setReg rd (Sbpf.arsh32 (st.getReg rn) (st.getReg rm))).nextPc
  | .udiv32 rd rn rm =>
    some (st.setReg rd (arm64Udiv32 (st.getReg rn).toUInt32 (st.getReg rm).toUInt32).toUInt64).nextPc
  | .sdiv32 rd rn rm =>
    some (st.setReg rd (arm64Sdiv32 (st.getReg rn).toUInt32 (st.getReg rm).toUInt32).toUInt64).nextPc
  -- Multiply / Multiply-Subtract / High-Multiply
  | .mul64 rd rn rm =>
    some (st.setReg rd (st.getReg rn * st.getReg rm)).nextPc
  | .mul32 rd rn rm =>
    some (st.setReg rd ((st.getReg rn).toUInt32 * (st.getReg rm).toUInt32).toUInt64).nextPc
  | .msub64 rd rn rm ra =>
    some (st.setReg rd (st.getReg ra - st.getReg rn * st.getReg rm)).nextPc
  | .msub32 rd rn rm ra =>
    let res := (st.getReg ra).toUInt32 - (st.getReg rn).toUInt32 * (st.getReg rm).toUInt32
    some (st.setReg rd res.toUInt64).nextPc
  | .umulh rd rn rm =>
    let prod : Nat := (st.getReg rn).toNat * (st.getReg rm).toNat
    some (st.setReg rd (UInt64.ofNat (prod / (2 ^ 64)))).nextPc
  | .smulh rd rn rm =>
    let sa : Int := (Int64.ofUInt64 (st.getReg rn)).toInt
    let sb : Int := (Int64.ofUInt64 (st.getReg rm)).toInt
    some (st.setReg rd (Int64.toUInt64 (Int64.ofInt ((sa * sb) / (2 ^ 64 : Int))))).nextPc
  -- Byte reversal
  | .rev16_32 rd rn =>
    some (st.setReg rd (arm64Rev16_32 (st.getReg rn).toUInt32).toUInt64).nextPc
  | .rev32 rd rn =>
    some (st.setReg rd (Sbpf.bswap32 (st.getReg rn))).nextPc
  | .rev64 rd rn =>
    some (st.setReg rd (Sbpf.bswap64 (st.getReg rn))).nextPc
  -- Loads & Stores
  | .ldrUoff w rt rn imm12 =>
    let addr := (st.getRegOrSp rn + UInt64.ofNat (imm12.toNat * w.bytes)).toNat
    some (st.setReg rt (memLoadLE st.mem addr w)).nextPc
  | .strUoff w rt rn imm12 =>
    let addr := (st.getRegOrSp rn + UInt64.ofNat (imm12.toNat * w.bytes)).toNat
    some { st with mem := memStoreLE st.mem addr w (st.getReg rt), pc := st.pc + 4 }
  | .ldur w rt rn imm9 =>
    let off64 := Int64.toUInt64 (Int64.ofInt imm9.toInt)
    let addr := (st.getRegOrSp rn + off64).toNat
    some (st.setReg rt (memLoadLE st.mem addr w)).nextPc
  | .stur w rt rn imm9 =>
    let off64 := Int64.toUInt64 (Int64.ofInt imm9.toInt)
    let addr := (st.getRegOrSp rn + off64).toNat
    some { st with mem := memStoreLE st.mem addr w (st.getReg rt), pc := st.pc + 4 }
  | .ldr32RegLsl2 rt rn rm =>
    let addr := (st.getRegOrSp rn + (st.getReg rm <<< 2)).toNat
    some (st.setReg rt (memLoadLE st.mem addr .b4)).nextPc
  | .stp64Pre rt1 rt2 rn imm7 =>
    let off64 := Int64.toUInt64 (Int64.ofInt (imm7.toInt * 8))
    let addr64 := st.getRegOrSp rn + off64
    let m1 := memStoreLE st.mem addr64.toNat .b8 (st.getReg rt1)
    let m2 := memStoreLE m1 (addr64.toNat + 8) .b8 (st.getReg rt2)
    let st' := st.setRegOrSp rn addr64
    some { st' with mem := m2, pc := st.pc + 4 }
  | .stp64Off rt1 rt2 rn imm7 =>
    let off64 := Int64.toUInt64 (Int64.ofInt (imm7.toInt * 8))
    let addr := (st.getRegOrSp rn + off64).toNat
    let m1 := memStoreLE st.mem addr .b8 (st.getReg rt1)
    let m2 := memStoreLE m1 (addr + 8) .b8 (st.getReg rt2)
    some { st with mem := m2, pc := st.pc + 4 }
  | .ldp64Post rt1 rt2 rn imm7 =>
    let base := st.getRegOrSp rn
    let v1 := memLoadLE st.mem base.toNat .b8
    let v2 := memLoadLE st.mem (base.toNat + 8) .b8
    let off64 := Int64.toUInt64 (Int64.ofInt (imm7.toInt * 8))
    let st1 := (st.setReg rt1 v1).setReg rt2 v2
    some (st1.setRegOrSp rn (base + off64)).nextPc
  | .ldp64Off rt1 rt2 rn imm7 =>
    let off64 := Int64.toUInt64 (Int64.ofInt (imm7.toInt * 8))
    let addr := (st.getRegOrSp rn + off64).toNat
    let v1 := memLoadLE st.mem addr .b8
    let v2 := memLoadLE st.mem (addr + 8) .b8
    some ((st.setReg rt1 v1).setReg rt2 v2).nextPc
  -- Control flow & NOP
  | .b imm26 =>
    (branchTarget st.pc imm26.toInt).map st.setPc
  | .bl imm26 =>
    (branchTarget st.pc imm26.toInt).map (fun t => (st.setReg xLr (st.pc + 4).toUInt64).setPc t)
  | .bcond c imm19 =>
    if evalCond c st.flags then (branchTarget st.pc imm19.toInt).map st.setPc
    else some st.nextPc
  | .cbz32 rt imm19 =>
    if (st.getReg rt).toUInt32 == 0 then (branchTarget st.pc imm19.toInt).map st.setPc
    else some st.nextPc
  | .cbnz32 rt imm19 =>
    if (st.getReg rt).toUInt32 != 0 then (branchTarget st.pc imm19.toInt).map st.setPc
    else some st.nextPc
  | .cbz64 rt imm19 =>
    if st.getReg rt == 0 then (branchTarget st.pc imm19.toInt).map st.setPc
    else some st.nextPc
  | .cbnz64 rt imm19 =>
    if st.getReg rt != 0 then (branchTarget st.pc imm19.toInt).map st.setPc
    else some st.nextPc
  | .br rn =>
    some (st.setPc (st.getReg rn).toNat)
  | .blr rn =>
    some ((st.setReg xLr (st.pc + 4).toUInt64).setPc (st.getReg rn).toNat)
  | .ret =>
    some (st.setPc (st.getReg xLr).toNat)
  | .nop =>
    some st.nextPc

/-! ## 6. Straight-Line Slice & Code-Buffer Fetch/Decode Execution -/

/-- Execute a straight-line list of `Arm64Insn` sequentially. -/
def execArm64Slice : List Arm64Insn → Arm64State → Option Arm64State
  | [], st => some st
  | i :: rest, st =>
    match stepArm64 i st with
    | none => none
    | some st' => execArm64Slice rest st'

@[trjitt_arm64_simp] theorem execArm64Slice_nil (st : Arm64State) :
    execArm64Slice [] st = some st := rfl

@[trjitt_arm64_simp] theorem execArm64Slice_cons (i : Arm64Insn) (rest : List Arm64Insn) (st : Arm64State) :
    execArm64Slice (i :: rest) st = (stepArm64 i st).bind (execArm64Slice rest) := by
  cases h : stepArm64 i st <;> simp [execArm64Slice, h]

theorem execArm64Slice_append (xs ys : List Arm64Insn) (st : Arm64State) :
    execArm64Slice (xs ++ ys) st = (execArm64Slice xs st).bind (execArm64Slice ys) := by
  induction xs generalizing st with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, execArm64Slice]
    cases h : stepArm64 i st with
    | none => rfl
    | some st' => exact ih st'

/-- Single fetch-decode-execute step from a machine-code `ByteArray` at `st.pc`. -/
def stepArm64Code (code : ByteArray) (st : Arm64State) : Option Arm64State :=
  match decodeArm64At code st.pc with
  | none => none
  | some insn => stepArm64 insn st

/-- Execute `steps` fetch-decode-execute steps from machine-code `ByteArray` `code`. -/
def runArm64Code (code : ByteArray) : Nat → Arm64State → Option Arm64State
  | 0, st => some st
  | n + 1, st =>
    match stepArm64Code code st with
    | none => none
    | some st' => runArm64Code code n st'

theorem runArm64Code_zero (code : ByteArray) (st : Arm64State) :
    runArm64Code code 0 st = some st := rfl

theorem runArm64Code_succ (code : ByteArray) (n : Nat) (st : Arm64State) :
    runArm64Code code (n + 1) st = (stepArm64Code code st).bind (runArm64Code code n) := by
  cases h : stepArm64Code code st <;> simp [runArm64Code, h]

theorem runArm64Code_add (code : ByteArray) (m n : Nat) (st : Arm64State) :
    runArm64Code code (m + n) st = (runArm64Code code m st).bind (runArm64Code code n) := by
  induction m generalizing st with
  | zero => simp [runArm64Code]
  | succ k ih =>
    rw [Nat.succ_add, runArm64Code_succ, runArm64Code_succ]
    cases h : stepArm64Code code st with
    | none => rfl
    | some st' => exact ih st'

end Trjitt.Isa.Arm64
