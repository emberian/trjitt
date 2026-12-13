/-
  Trjitt.Isa.Arm64
  ================

  Canonical fixed-width 32-bit little-endian AArch64 (ARMv8-A) instruction AST,
  bit-exact encoder (`encodeArm64`, `encodeArm64Bytes`), and fail-closed decoder
  (`decodeArm64`, `decodeArm64Bytes`, `decodeArm64At`).

  Zero external dependencies. Mirrors `crates/lean-svm-jit/src/aarch64_jit.rs` and
  `crates/lean-svm-jit/src/aarch64_validator.rs` bit-for-bit across all emitted
  instructions, plus full coverage of 64/32-bit immediate/register ALU, bitfields,
  variable shifts, multiply/divide/msub, byte-reversals, unsigned-offset & signed
  unscaled loads/stores (`LDR`/`STR`/`LDUR`/`STUR`), `STP`/`LDP`, `CCMP`,
  `B`/`BL`/`B.cond`/`CBZ`/`CBNZ`/`BR`/`BLR`/`RET`, and `NOP`.

  Includes explicit signed 19-bit (`B.cond`/`CBZ`/`CBNZ`) and 26-bit (`B`/`BL`)
  branch-range checkers (`checkImm19`, `checkImm26`) guarding against silent
  branch-offset truncation (PR #14).
-/

namespace Trjitt.Isa.Arm64

/-! ### 1. Architectural Registers, Condition Codes, Shifts, and Widths -/

/-- All 32 AArch64 general-purpose / SP / XZR architectural register encodings (`0..31`). -/
structure Reg where
  val : BitVec 5
  deriving Repr, DecidableEq, Inhabited

@[inline] def Reg.ofNat (n : Nat) : Reg := ⟨BitVec.ofNat 5 n⟩
@[inline] def Reg.code (r : Reg) : UInt32 := UInt32.ofBitVec (r.val.zeroExtend 32)
@[inline] def Reg.toNat (r : Reg) : Nat := r.val.toNat

def x0  : Reg := ⟨0#5⟩
def x1  : Reg := ⟨1#5⟩
def x2  : Reg := ⟨2#5⟩
def x3  : Reg := ⟨3#5⟩
def x4  : Reg := ⟨4#5⟩
def x5  : Reg := ⟨5#5⟩
def x6  : Reg := ⟨6#5⟩
def x7  : Reg := ⟨7#5⟩
def x8  : Reg := ⟨8#5⟩
def x9  : Reg := ⟨9#5⟩
def x10 : Reg := ⟨10#5⟩
def x11 : Reg := ⟨11#5⟩
def x12 : Reg := ⟨12#5⟩
def x13 : Reg := ⟨13#5⟩
def x14 : Reg := ⟨14#5⟩
def x15 : Reg := ⟨15#5⟩
def x16 : Reg := ⟨16#5⟩
def x17 : Reg := ⟨17#5⟩
def x18 : Reg := ⟨18#5⟩
def x19 : Reg := ⟨19#5⟩
def x20 : Reg := ⟨20#5⟩
def x21 : Reg := ⟨21#5⟩
def x22 : Reg := ⟨22#5⟩
def x23 : Reg := ⟨23#5⟩
def x24 : Reg := ⟨24#5⟩
def x25 : Reg := ⟨25#5⟩
def x26 : Reg := ⟨26#5⟩
def x27 : Reg := ⟨27#5⟩
def x28 : Reg := ⟨28#5⟩
def x29 : Reg := ⟨29#5⟩
def x30 : Reg := ⟨30#5⟩
def xzr : Reg := ⟨31#5⟩
def sp  : Reg := ⟨31#5⟩

/-- Fixed JIT register roles matching `crates/lean-svm-jit/src/aarch64_jit.rs`. -/
def xCtx      : Reg := x19
def xCu       : Reg := x20
def xCodeBase : Reg := x26
def xDepth    : Reg := x27
def xPcTable  : Reg := x28
def xFp       : Reg := x29
def xLr       : Reg := x30

/-- Exact sBPF guest register (`r0..r10`) to AArch64 host GPR mapping from `aarch64_jit.rs`. -/
def sbpfRegToArm64 : Nat → Option Reg
  | 0  => some x9
  | 1  => some x10
  | 2  => some x11
  | 3  => some x12
  | 4  => some x13
  | 5  => some x14
  | 6  => some x21
  | 7  => some x22
  | 8  => some x23
  | 9  => some x24
  | 10 => some x25
  | _  => none

/-- All 16 AArch64 4-bit condition codes (`0x0..0xF`). -/
inductive Cond where
  | eq | ne | hs | lo | mi | pl | vs | vc
  | hi | ls | ge | lt | gt | le | al | nv
  deriving Repr, BEq, DecidableEq, Inhabited

def Cond.code : Cond → BitVec 4
  | .eq => 0#4  | .ne => 1#4  | .hs => 2#4  | .lo => 3#4
  | .mi => 4#4  | .pl => 5#4  | .vs => 6#4  | .vc => 7#4
  | .hi => 8#4  | .ls => 9#4  | .ge => 10#4 | .lt => 11#4
  | .gt => 12#4 | .le => 13#4 | .al => 14#4 | .nv => 15#4

def Cond.ofCode (c : BitVec 4) : Cond :=
  match c.toNat with
  | 0  => .eq | 1  => .ne | 2  => .hs | 3  => .lo
  | 4  => .mi | 5  => .pl | 6  => .vs | 7  => .vc
  | 8  => .hi | 9  => .ls | 10 => .ge | 11 => .lt
  | 12 => .gt | 13 => .le | 14 => .al | _  => .nv

/-- Invert a branch condition (`cond ^ 1`, matching `aarch64_jit.rs::emit_jcc_pair`). -/
def Cond.invert : Cond → Cond
  | .eq => .ne | .ne => .eq | .hs => .lo | .lo => .hs
  | .mi => .pl | .pl => .mi | .vs => .vc | .vc => .vs
  | .hi => .ls | .ls => .hi | .ge => .lt | .lt => .ge
  | .gt => .le | .le => .gt | .al => .nv | .nv => .al

/-- 2-bit shift type for AArch64 logical shifted-register instructions. -/
inductive ShiftType where
  | lsl | lsr | asr | ror
  deriving Repr, BEq, DecidableEq, Inhabited

def ShiftType.code : ShiftType → BitVec 2
  | .lsl => 0#2 | .lsr => 1#2 | .asr => 2#2 | .ror => 3#2

def ShiftType.ofCode (c : BitVec 2) : ShiftType :=
  match c.toNat with
  | 0 => .lsl | 1 => .lsr | 2 => .asr | _ => .ror

/-- Memory access width (`1, 2, 4, 8` bytes). -/
inductive MemWidth where
  | b1 | b2 | b4 | b8
  deriving Repr, BEq, DecidableEq, Inhabited

def MemWidth.bytes : MemWidth → Nat
  | .b1 => 1 | .b2 => 2 | .b4 => 4 | .b8 => 8

def MemWidth.shift : MemWidth → Nat
  | .b1 => 0 | .b2 => 1 | .b4 => 2 | .b8 => 3

/-! ### 2. Explicit Signed Range Checks (PR #14 Hardening) -/

/-- Explicit signed 19-bit word-offset range check for `B.cond`, `CBZ`, and `CBNZ`
    (`[-262144, +262143]` words = `±1 MiB`). Rejects out-of-range offsets instead of
    silently wrapping bits `[18:0]`. -/
def checkImm19 (wordOff : Int) : Option (BitVec 19) :=
  if -262144 ≤ wordOff && wordOff ≤ 262143 then
    some (BitVec.ofInt 19 wordOff)
  else
    none

/-- Explicit signed 26-bit word-offset range check for `B` and `BL`
    (`[-33554432, +33554431]` words = `±128 MiB`). -/
def checkImm26 (wordOff : Int) : Option (BitVec 26) :=
  if -33554432 ≤ wordOff && wordOff ≤ 33554431 then
    some (BitVec.ofInt 26 wordOff)
  else
    none

/-- Explicit signed 9-bit unscaled byte-offset range check for `LDUR`/`STUR` (`[-256, +255]`). -/
def checkImm9 (byteOff : Int) : Option (BitVec 9) :=
  if -256 ≤ byteOff && byteOff ≤ 255 then
    some (BitVec.ofInt 9 byteOff)
  else
    none

/-- Explicit 8-byte aligned signed 7-bit scaled offset check for 64-bit `STP`/`LDP` (`[-512, +504]`). -/
def checkStpOff (byteOff : Int) : Option (BitVec 7) :=
  if byteOff % 8 == 0 && -512 ≤ byteOff && byteOff ≤ 504 then
    some (BitVec.ofInt 7 (byteOff / 8))
  else
    none

/-! ### 3. Canonical AArch64 Instruction AST -/

/-- Canonical fixed-width 32-bit AArch64 instruction subset.
    Every constructor has a unique, non-overlapping 32-bit encoding (`arm64_decode_encode_word_roundtrip`). -/
inductive Arm64Insn where
  -- Move wide immediate (`MOVZ`, `MOVN`, `MOVK`)
  | movz64       (rd : Reg) (imm16 : UInt16) (hw : BitVec 2)
  | movn64       (rd : Reg) (imm16 : UInt16) (hw : BitVec 2)
  | movk64       (rd : Reg) (imm16 : UInt16) (hw : BitVec 2)
  | movz32       (rd : Reg) (imm16 : UInt16) (hw : BitVec 1)
  | movn32       (rd : Reg) (imm16 : UInt16) (hw : BitVec 1)
  | movk32       (rd : Reg) (imm16 : UInt16) (hw : BitVec 1)
  -- Add / Subtract immediate (`ADD`/`ADDS`/`CMN`/`SUB`/`SUBS`/`CMP`)
  | addImm64     (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool)
  | addsImm64    (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool)
  | subImm64     (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool)
  | subsImm64    (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool)
  | addImm32     (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool)
  | addsImm32    (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool)
  | subImm32     (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool)
  | subsImm32    (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool)
  -- Add / Subtract shifted register (LSL)
  | addReg64     (rd rn rm : Reg) (lsl : BitVec 6)
  | addsReg64    (rd rn rm : Reg) (lsl : BitVec 6)
  | subReg64     (rd rn rm : Reg) (lsl : BitVec 6)
  | subsReg64    (rd rn rm : Reg) (lsl : BitVec 6)
  | addReg32     (rd rn rm : Reg) (lsl : BitVec 5)
  | addsReg32    (rd rn rm : Reg) (lsl : BitVec 5)
  | subReg32     (rd rn rm : Reg) (lsl : BitVec 5)
  | subsReg32    (rd rn rm : Reg) (lsl : BitVec 5)
  -- Conditional compare register (`CCMP Xn, Xm, #nzcv, cond`)
  | ccmpReg64    (rn rm : Reg) (nzcv : BitVec 4) (cond : Cond)
  -- Logical shifted register (`AND`/`ORR`/`EOR`/`ANDS`/`TST`/`MOV`)
  | andReg64     (rd rn rm : Reg) (sh : ShiftType) (amt : BitVec 6)
  | orrReg64     (rd rn rm : Reg) (sh : ShiftType) (amt : BitVec 6)
  | eorReg64     (rd rn rm : Reg) (sh : ShiftType) (amt : BitVec 6)
  | andsReg64    (rd rn rm : Reg) (sh : ShiftType) (amt : BitVec 6)
  | andReg32     (rd rn rm : Reg) (sh : ShiftType) (amt : BitVec 5)
  | orrReg32     (rd rn rm : Reg) (sh : ShiftType) (amt : BitVec 5)
  | eorReg32     (rd rn rm : Reg) (sh : ShiftType) (amt : BitVec 5)
  | andsReg32    (rd rn rm : Reg) (sh : ShiftType) (amt : BitVec 5)
  -- Logical immediate (`AND`/`ORR`/`EOR`/`ANDS` bitmask immediates)
  | andImm64     (rd rn : Reg) (n : BitVec 1) (immr imms : BitVec 6)
  | orrImm64     (rd rn : Reg) (n : BitVec 1) (immr imms : BitVec 6)
  | eorImm64     (rd rn : Reg) (n : BitVec 1) (immr imms : BitVec 6)
  | andsImm64    (rd rn : Reg) (n : BitVec 1) (immr imms : BitVec 6)
  | andImm32     (rd rn : Reg) (immr imms : BitVec 6)
  | orrImm32     (rd rn : Reg) (immr imms : BitVec 6)
  | eorImm32     (rd rn : Reg) (immr imms : BitVec 6)
  | andsImm32    (rd rn : Reg) (immr imms : BitVec 6)
  -- Bitfield (`UBFM`/`SBFM`, covering `LSL`/`LSR`/`ASR` imm & `SXTW`)
  | ubfm64       (rd rn : Reg) (immr imms : BitVec 6)
  | sbfm64       (rd rn : Reg) (immr imms : BitVec 6)
  | ubfm32       (rd rn : Reg) (immr imms : BitVec 5)
  | sbfm32       (rd rn : Reg) (immr imms : BitVec 5)
  -- Variable shifts & hardware division (2-source)
  | lslv64       (rd rn rm : Reg)
  | lsrv64       (rd rn rm : Reg)
  | asrv64       (rd rn rm : Reg)
  | udiv64       (rd rn rm : Reg)
  | sdiv64       (rd rn rm : Reg)
  | lslv32       (rd rn rm : Reg)
  | lsrv32       (rd rn rm : Reg)
  | asrv32       (rd rn rm : Reg)
  | udiv32       (rd rn rm : Reg)
  | sdiv32       (rd rn rm : Reg)
  -- Multiply / Multiply-Subtract / High-Multiply (3-source)
  | mul64        (rd rn rm : Reg)
  | mul32        (rd rn rm : Reg)
  | msub64       (rd rn rm ra : Reg)
  | msub32       (rd rn rm ra : Reg)
  | umulh        (rd rn rm : Reg)
  | smulh        (rd rn rm : Reg)
  -- Byte reversal (1-source)
  | rev16_32     (rd rn : Reg)
  | rev32        (rd rn : Reg)
  | rev64        (rd rn : Reg)
  -- Loads & Stores: unsigned scaled offset, signed unscaled offset, register-LSL2, pair
  | ldrUoff      (w : MemWidth) (rt rn : Reg) (imm12 : BitVec 12)
  | strUoff      (w : MemWidth) (rt rn : Reg) (imm12 : BitVec 12)
  | ldur         (w : MemWidth) (rt rn : Reg) (imm9 : BitVec 9)
  | stur         (w : MemWidth) (rt rn : Reg) (imm9 : BitVec 9)
  | ldr32RegLsl2 (rt rn rm : Reg)
  | stp64Pre     (rt1 rt2 rn : Reg) (imm7 : BitVec 7)
  | stp64Off     (rt1 rt2 rn : Reg) (imm7 : BitVec 7)
  | ldp64Post    (rt1 rt2 rn : Reg) (imm7 : BitVec 7)
  | ldp64Off     (rt1 rt2 rn : Reg) (imm7 : BitVec 7)
  -- Control flow & NOP
  | b            (imm26 : BitVec 26)
  | bl           (imm26 : BitVec 26)
  | bcond        (cond : Cond) (imm19 : BitVec 19)
  | cbz32        (rt : Reg) (imm19 : BitVec 19)
  | cbnz32       (rt : Reg) (imm19 : BitVec 19)
  | cbz64        (rt : Reg) (imm19 : BitVec 19)
  | cbnz64       (rt : Reg) (imm19 : BitVec 19)
  | br           (rn : Reg)
  | blr          (rn : Reg)
  | ret
  | nop
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ### Architectural Alias Constructors (`CMP`, `CMN`, `TST`, `MOV`, `SXTW`, Range-Checked `B.cond`) -/

@[inline] def Arm64Insn.cmpImm64 (rn : Reg) (imm12 : BitVec 12) (sh : Bool := false) : Arm64Insn :=
  .subsImm64 xzr rn imm12 sh

@[inline] def Arm64Insn.cmnImm64 (rn : Reg) (imm12 : BitVec 12) (sh : Bool := false) : Arm64Insn :=
  .addsImm64 xzr rn imm12 sh

@[inline] def Arm64Insn.cmpImm32 (rn : Reg) (imm12 : BitVec 12) (sh : Bool := false) : Arm64Insn :=
  .subsImm32 xzr rn imm12 sh

@[inline] def Arm64Insn.cmnImm32 (rn : Reg) (imm12 : BitVec 12) (sh : Bool := false) : Arm64Insn :=
  .addsImm32 xzr rn imm12 sh

@[inline] def Arm64Insn.cmpReg64 (rn rm : Reg) (lsl : BitVec 6 := 0#6) : Arm64Insn :=
  .subsReg64 xzr rn rm lsl

@[inline] def Arm64Insn.cmnReg64 (rn rm : Reg) (lsl : BitVec 6 := 0#6) : Arm64Insn :=
  .addsReg64 xzr rn rm lsl

@[inline] def Arm64Insn.cmpReg32 (rn rm : Reg) (lsl : BitVec 5 := 0#5) : Arm64Insn :=
  .subsReg32 xzr rn rm lsl

@[inline] def Arm64Insn.tstReg64 (rn rm : Reg) : Arm64Insn :=
  .andsReg64 xzr rn rm .lsl 0#6

@[inline] def Arm64Insn.tstReg32 (rn rm : Reg) : Arm64Insn :=
  .andsReg32 xzr rn rm .lsl 0#5

@[inline] def Arm64Insn.movReg64 (rd rm : Reg) : Arm64Insn :=
  .orrReg64 rd xzr rm .lsl 0#6

@[inline] def Arm64Insn.movReg32 (rd rm : Reg) : Arm64Insn :=
  .orrReg32 rd xzr rm .lsl 0#5

@[inline] def Arm64Insn.sxtw (rd rn : Reg) : Arm64Insn :=
  .sbfm64 rd rn 0#6 31#6

/-- Range-checked `B.cond` constructor (rejects out-of-19-bit-range word offsets). -/
def Arm64Insn.mkBcondChecked (c : Cond) (wordOff : Int) : Option Arm64Insn :=
  (checkImm19 wordOff).map (Arm64Insn.bcond c)

/-- Range-checked `CBZ` (64-bit) constructor. -/
def Arm64Insn.mkCbz64Checked (rt : Reg) (wordOff : Int) : Option Arm64Insn :=
  (checkImm19 wordOff).map (Arm64Insn.cbz64 rt)

/-- Range-checked `B` (26-bit) constructor. -/
def Arm64Insn.mkBChecked (wordOff : Int) : Option Arm64Insn :=
  (checkImm26 wordOff).map Arm64Insn.b

/-! ### 4. Bitfield Packing & Extraction Format Helpers -/

@[inline] def bvToU32 {n : Nat} (v : BitVec n) : UInt32 :=
  UInt32.ofBitVec (v.zeroExtend 32)

@[inline] def extractBV (w : UInt32) (lo len : Nat) : BitVec len :=
  w.toBitVec.extractLsb' lo len

@[inline] def extractReg (w : UInt32) (lo : Nat) : Reg :=
  ⟨extractBV w lo 5⟩

@[inline] def boolBit (b : Bool) : UInt32 :=
  if b then 1 else 0

@[inline] def packMovWide {k : Nat} (base : UInt32) (rd : Reg) (imm16 : UInt16) (hw : BitVec k) : UInt32 :=
  base ||| (bvToU32 hw <<< 21) ||| (imm16.toUInt32 <<< 5) ||| rd.code

@[inline] def packAddSubImm (base : UInt32) (rd rn : Reg) (imm12 : BitVec 12) (sh : Bool) : UInt32 :=
  base ||| (boolBit sh <<< 22) ||| (bvToU32 imm12 <<< 10) ||| (rn.code <<< 5) ||| rd.code

@[inline] def packAddSubReg {k : Nat} (base : UInt32) (rd rn rm : Reg) (lsl : BitVec k) : UInt32 :=
  base ||| (rm.code <<< 16) ||| (bvToU32 lsl <<< 10) ||| (rn.code <<< 5) ||| rd.code

@[inline] def packLogReg {k : Nat} (base : UInt32) (rd rn rm : Reg) (sh : ShiftType) (amt : BitVec k) : UInt32 :=
  base ||| (bvToU32 sh.code <<< 22) ||| (rm.code <<< 16) ||| (bvToU32 amt <<< 10) ||| (rn.code <<< 5) ||| rd.code

@[inline] def packLogImm64 (base : UInt32) (rd rn : Reg) (n : BitVec 1) (immr imms : BitVec 6) : UInt32 :=
  base ||| (bvToU32 n <<< 22) ||| (bvToU32 immr <<< 16) ||| (bvToU32 imms <<< 10) ||| (rn.code <<< 5) ||| rd.code

@[inline] def packBitfield {k : Nat} (base : UInt32) (rd rn : Reg) (immr imms : BitVec k) : UInt32 :=
  base ||| (bvToU32 immr <<< 16) ||| (bvToU32 imms <<< 10) ||| (rn.code <<< 5) ||| rd.code

@[inline] def packDp2 (base : UInt32) (rd rn rm : Reg) : UInt32 :=
  base ||| (rm.code <<< 16) ||| (rn.code <<< 5) ||| rd.code

@[inline] def packMsub (base : UInt32) (rd rn rm ra : Reg) : UInt32 :=
  base ||| (rm.code <<< 16) ||| (ra.code <<< 10) ||| (rn.code <<< 5) ||| rd.code

@[inline] def packDp1 (base : UInt32) (rd rn : Reg) : UInt32 :=
  base ||| (rn.code <<< 5) ||| rd.code

@[inline] def packCcmp (rn rm : Reg) (nzcv : BitVec 4) (cond : Cond) : UInt32 :=
  (0xFA400000 : UInt32) ||| (rm.code <<< 16) ||| (bvToU32 cond.code <<< 12) ||| (rn.code <<< 5) ||| bvToU32 nzcv

@[inline] def packLsUoff (base : UInt32) (rt rn : Reg) (imm12 : BitVec 12) : UInt32 :=
  base ||| (bvToU32 imm12 <<< 10) ||| (rn.code <<< 5) ||| rt.code

@[inline] def packLdur (base : UInt32) (rt rn : Reg) (imm9 : BitVec 9) : UInt32 :=
  base ||| (bvToU32 imm9 <<< 12) ||| (rn.code <<< 5) ||| rt.code

@[inline] def packPair (base : UInt32) (rt1 rt2 rn : Reg) (imm7 : BitVec 7) : UInt32 :=
  base ||| (bvToU32 imm7 <<< 15) ||| (rt2.code <<< 10) ||| (rn.code <<< 5) ||| rt1.code

@[inline] def packBranch19 (base : UInt32) (imm19 : BitVec 19) (lo : UInt32) : UInt32 :=
  base ||| (bvToU32 imm19 <<< 5) ||| lo

@[inline] def packBranch26 (base : UInt32) (imm26 : BitVec 26) : UInt32 :=
  base ||| bvToU32 imm26

/-! ### 5. Canonical 32-bit AArch64 Encoder (`encodeArm64`) -/

/-- Encode a single `Arm64Insn` into its exact 32-bit little-endian ARMv8-A instruction word. -/
def encodeArm64 : Arm64Insn → UInt32
  -- Move wide
  | .movz64 rd imm16 hw => packMovWide 0xD2800000 rd imm16 hw
  | .movn64 rd imm16 hw => packMovWide 0x92800000 rd imm16 hw
  | .movk64 rd imm16 hw => packMovWide 0xF2800000 rd imm16 hw
  | .movz32 rd imm16 hw => packMovWide 0x52800000 rd imm16 hw
  | .movn32 rd imm16 hw => packMovWide 0x12800000 rd imm16 hw
  | .movk32 rd imm16 hw => packMovWide 0x72800000 rd imm16 hw
  -- Add / Subtract immediate
  | .addImm64  rd rn imm12 sh => packAddSubImm 0x91000000 rd rn imm12 sh
  | .addsImm64 rd rn imm12 sh => packAddSubImm 0xB1000000 rd rn imm12 sh
  | .subImm64  rd rn imm12 sh => packAddSubImm 0xD1000000 rd rn imm12 sh
  | .subsImm64 rd rn imm12 sh => packAddSubImm 0xF1000000 rd rn imm12 sh
  | .addImm32  rd rn imm12 sh => packAddSubImm 0x11000000 rd rn imm12 sh
  | .addsImm32 rd rn imm12 sh => packAddSubImm 0x31000000 rd rn imm12 sh
  | .subImm32  rd rn imm12 sh => packAddSubImm 0x51000000 rd rn imm12 sh
  | .subsImm32 rd rn imm12 sh => packAddSubImm 0x71000000 rd rn imm12 sh
  -- Add / Subtract shifted register (LSL)
  | .addReg64  rd rn rm lsl => packAddSubReg 0x8B000000 rd rn rm lsl
  | .addsReg64 rd rn rm lsl => packAddSubReg 0xAB000000 rd rn rm lsl
  | .subReg64  rd rn rm lsl => packAddSubReg 0xCB000000 rd rn rm lsl
  | .subsReg64 rd rn rm lsl => packAddSubReg 0xEB000000 rd rn rm lsl
  | .addReg32  rd rn rm lsl => packAddSubReg 0x0B000000 rd rn rm lsl
  | .addsReg32 rd rn rm lsl => packAddSubReg 0x2B000000 rd rn rm lsl
  | .subReg32  rd rn rm lsl => packAddSubReg 0x4B000000 rd rn rm lsl
  | .subsReg32 rd rn rm lsl => packAddSubReg 0x6B000000 rd rn rm lsl
  -- Conditional compare register
  | .ccmpReg64 rn rm nzcv cond => packCcmp rn rm nzcv cond
  -- Logical shifted register
  | .andReg64  rd rn rm sh amt => packLogReg 0x8A000000 rd rn rm sh amt
  | .orrReg64  rd rn rm sh amt => packLogReg 0xAA000000 rd rn rm sh amt
  | .eorReg64  rd rn rm sh amt => packLogReg 0xCA000000 rd rn rm sh amt
  | .andsReg64 rd rn rm sh amt => packLogReg 0xEA000000 rd rn rm sh amt
  | .andReg32  rd rn rm sh amt => packLogReg 0x0A000000 rd rn rm sh amt
  | .orrReg32  rd rn rm sh amt => packLogReg 0x2A000000 rd rn rm sh amt
  | .eorReg32  rd rn rm sh amt => packLogReg 0x4A000000 rd rn rm sh amt
  | .andsReg32 rd rn rm sh amt => packLogReg 0x6A000000 rd rn rm sh amt
  -- Logical immediate
  | .andImm64  rd rn n immr imms => packLogImm64 0x92000000 rd rn n immr imms
  | .orrImm64  rd rn n immr imms => packLogImm64 0xB2000000 rd rn n immr imms
  | .eorImm64  rd rn n immr imms => packLogImm64 0xD2000000 rd rn n immr imms
  | .andsImm64 rd rn n immr imms => packLogImm64 0xF2000000 rd rn n immr imms
  | .andImm32  rd rn immr imms   => packBitfield 0x12000000 rd rn immr imms
  | .orrImm32  rd rn immr imms   => packBitfield 0x32000000 rd rn immr imms
  | .eorImm32  rd rn immr imms   => packBitfield 0x52000000 rd rn immr imms
  | .andsImm32 rd rn immr imms   => packBitfield 0x72000000 rd rn immr imms
  -- Bitfield
  | .ubfm64 rd rn immr imms => packBitfield 0xD3400000 rd rn immr imms
  | .sbfm64 rd rn immr imms => packBitfield 0x93400000 rd rn immr imms
  | .ubfm32 rd rn immr imms => packBitfield 0x53000000 rd rn immr imms
  | .sbfm32 rd rn immr imms => packBitfield 0x13000000 rd rn immr imms
  -- Variable shifts & division (2-source)
  | .udiv64 rd rn rm => packDp2 0x9AC00800 rd rn rm
  | .sdiv64 rd rn rm => packDp2 0x9AC00C00 rd rn rm
  | .lslv64 rd rn rm => packDp2 0x9AC02000 rd rn rm
  | .lsrv64 rd rn rm => packDp2 0x9AC02400 rd rn rm
  | .asrv64 rd rn rm => packDp2 0x9AC02800 rd rn rm
  | .udiv32 rd rn rm => packDp2 0x1AC00800 rd rn rm
  | .sdiv32 rd rn rm => packDp2 0x1AC00C00 rd rn rm
  | .lslv32 rd rn rm => packDp2 0x1AC02000 rd rn rm
  | .lsrv32 rd rn rm => packDp2 0x1AC02400 rd rn rm
  | .asrv32 rd rn rm => packDp2 0x1AC02800 rd rn rm
  -- Multiply / Multiply-Subtract / High-Multiply (3-source)
  | .mul64  rd rn rm    => packDp2  0x9B007C00 rd rn rm
  | .mul32  rd rn rm    => packDp2  0x1B007C00 rd rn rm
  | .msub64 rd rn rm ra => packMsub 0x9B008000 rd rn rm ra
  | .msub32 rd rn rm ra => packMsub 0x1B008000 rd rn rm ra
  | .umulh  rd rn rm    => packDp2  0x9BC07C00 rd rn rm
  | .smulh  rd rn rm    => packDp2  0x9B407C00 rd rn rm
  -- Byte reversal
  | .rev16_32 rd rn => packDp1 0x5AC00400 rd rn
  | .rev32    rd rn => packDp1 0x5AC00800 rd rn
  | .rev64    rd rn => packDp1 0xDAC00C00 rd rn
  -- Loads & Stores
  | .ldrUoff w rt rn imm12 =>
    let base : UInt32 := match w with
      | .b1 => 0x39400000 | .b2 => 0x79400000 | .b4 => 0xB9400000 | .b8 => 0xF9400000
    packLsUoff base rt rn imm12
  | .strUoff w rt rn imm12 =>
    let base : UInt32 := match w with
      | .b1 => 0x39000000 | .b2 => 0x79000000 | .b4 => 0xB9000000 | .b8 => 0xF9000000
    packLsUoff base rt rn imm12
  | .ldur w rt rn imm9 =>
    let base : UInt32 := match w with
      | .b1 => 0x38400000 | .b2 => 0x78400000 | .b4 => 0xB8400000 | .b8 => 0xF8400000
    packLdur base rt rn imm9
  | .stur w rt rn imm9 =>
    let base : UInt32 := match w with
      | .b1 => 0x38000000 | .b2 => 0x78000000 | .b4 => 0xB8000000 | .b8 => 0xF8000000
    packLdur base rt rn imm9
  | .ldr32RegLsl2 rt rn rm     => packDp2  0xB8607800 rt rn rm
  | .stp64Pre  rt1 rt2 rn imm7 => packPair 0xA9800000 rt1 rt2 rn imm7
  | .stp64Off  rt1 rt2 rn imm7 => packPair 0xA9000000 rt1 rt2 rn imm7
  | .ldp64Post rt1 rt2 rn imm7 => packPair 0xA8C00000 rt1 rt2 rn imm7
  | .ldp64Off  rt1 rt2 rn imm7 => packPair 0xA9400000 rt1 rt2 rn imm7
  -- Control flow & NOP
  | .b      imm26     => packBranch26 0x14000000 imm26
  | .bl     imm26     => packBranch26 0x94000000 imm26
  | .bcond  c  imm19  => packBranch19 0x54000000 imm19 (bvToU32 c.code)
  | .cbz32  rt imm19  => packBranch19 0x34000000 imm19 rt.code
  | .cbnz32 rt imm19  => packBranch19 0x35000000 imm19 rt.code
  | .cbz64  rt imm19  => packBranch19 0xB4000000 imm19 rt.code
  | .cbnz64 rt imm19  => packBranch19 0xB5000000 imm19 rt.code
  | .br     rn        => (0xD61F0000 : UInt32) ||| (rn.code <<< 5)
  | .blr    rn        => (0xD63F0000 : UInt32) ||| (rn.code <<< 5)
  | .ret              => 0xD65F03C0
  | .nop              => 0xD503201F

/-! ### 6. Fail-Closed 32-bit AArch64 Decoder (`decodeArm64`) -/

/-- Decode a single 32-bit AArch64 word into `Arm64Insn` (exact inverse of `encodeArm64`).
    Fail-closed: returns `none` on `0x0000_0000`, `0xFFFF_FFFF`, `SVC`/`HVC`/`SMC`/`BRK`/`HLT`
    (`0xD4`), privileged `MSR`/`MRS`/system space (`0xD5` except exact `NOP`), atomics, SIMD,
    and every unrecognized bit pattern. -/
def decodeArm64 (w : UInt32) : Option Arm64Insn :=
  let rd := extractReg w 0
  let rn := extractReg w 5
  let rm := extractReg w 16
  match w >>> 24 with
  -- Unconditional branches B / BL (imm26)
  | 0x14 | 0x15 | 0x16 | 0x17 => some (.b (extractBV w 0 26))
  | 0x94 | 0x95 | 0x96 | 0x97 => some (.bl (extractBV w 0 26))
  -- Conditional branch B.cond (bit 4 must be 0)
  | 0x54 =>
    if (w &&& 0x10) == 0 then
      some (.bcond (Cond.ofCode (extractBV w 0 4)) (extractBV w 5 19))
    else none
  -- Compare & Branch on Zero / Non-Zero (CBZ / CBNZ 32 & 64)
  | 0x34 => some (.cbz32 rd (extractBV w 5 19))
  | 0x35 => some (.cbnz32 rd (extractBV w 5 19))
  | 0xB4 => some (.cbz64 rd (extractBV w 5 19))
  | 0xB5 => some (.cbnz64 rd (extractBV w 5 19))
  -- System space: ONLY architectural NOP (`0xD503_201F`); rejects MSR/MRS/SYS/barriers
  | 0xD5 => if w == 0xD503201F then some .nop else none
  -- Unconditional branch (register): BR, BLR, RET (exact X30)
  | 0xD6 =>
    if w == 0xD65F03C0 then some .ret
    else if (w &&& 0xFFFFFC1F) == 0xD61F0000 then some (.br rn)
    else if (w &&& 0xFFFFFC1F) == 0xD63F0000 then some (.blr rn)
    else none
  -- Conditional compare register (CCMP 64-bit)
  | 0xFA =>
    if (w &&& 0xFFE00C10) == 0xFA400000 then
      some (.ccmpReg64 rn rm (extractBV w 0 4) (Cond.ofCode (extractBV w 12 4)))
    else none
  -- Add / Subtract immediate (64 & 32, bit 23 must be 0)
  | 0x91 => if (w &&& 0x00800000) == 0 then some (.addImm64  rd rn (extractBV w 10 12) (((w >>> 22) &&& 1) == 1)) else none
  | 0xB1 => if (w &&& 0x00800000) == 0 then some (.addsImm64 rd rn (extractBV w 10 12) (((w >>> 22) &&& 1) == 1)) else none
  | 0xD1 => if (w &&& 0x00800000) == 0 then some (.subImm64  rd rn (extractBV w 10 12) (((w >>> 22) &&& 1) == 1)) else none
  | 0xF1 => if (w &&& 0x00800000) == 0 then some (.subsImm64 rd rn (extractBV w 10 12) (((w >>> 22) &&& 1) == 1)) else none
  | 0x11 => if (w &&& 0x00800000) == 0 then some (.addImm32  rd rn (extractBV w 10 12) (((w >>> 22) &&& 1) == 1)) else none
  | 0x31 => if (w &&& 0x00800000) == 0 then some (.addsImm32 rd rn (extractBV w 10 12) (((w >>> 22) &&& 1) == 1)) else none
  | 0x51 => if (w &&& 0x00800000) == 0 then some (.subImm32  rd rn (extractBV w 10 12) (((w >>> 22) &&& 1) == 1)) else none
  | 0x71 => if (w &&& 0x00800000) == 0 then some (.subsImm32 rd rn (extractBV w 10 12) (((w >>> 22) &&& 1) == 1)) else none
  -- Add / Subtract shifted register (LSL: bits [23:21] = 000; bit 15 = 0 for 32-bit)
  | 0x8B => if (w &&& 0x00E00000) == 0 then some (.addReg64  rd rn rm (extractBV w 10 6)) else none
  | 0xAB => if (w &&& 0x00E00000) == 0 then some (.addsReg64 rd rn rm (extractBV w 10 6)) else none
  | 0xCB => if (w &&& 0x00E00000) == 0 then some (.subReg64  rd rn rm (extractBV w 10 6)) else none
  | 0xEB => if (w &&& 0x00E00000) == 0 then some (.subsReg64 rd rn rm (extractBV w 10 6)) else none
  | 0x0B => if (w &&& 0x00E08000) == 0 then some (.addReg32  rd rn rm (extractBV w 10 5)) else none
  | 0x2B => if (w &&& 0x00E08000) == 0 then some (.addsReg32 rd rn rm (extractBV w 10 5)) else none
  | 0x4B => if (w &&& 0x00E08000) == 0 then some (.subReg32  rd rn rm (extractBV w 10 5)) else none
  | 0x6B => if (w &&& 0x00E08000) == 0 then some (.subsReg32 rd rn rm (extractBV w 10 5)) else none
  -- Logical shifted register (N bit 21 = 0; bit 15 = 0 for 32-bit)
  | 0x8A => if (w &&& 0x00200000) == 0 then some (.andReg64  rd rn rm (ShiftType.ofCode (extractBV w 22 2)) (extractBV w 10 6)) else none
  | 0xAA => if (w &&& 0x00200000) == 0 then some (.orrReg64  rd rn rm (ShiftType.ofCode (extractBV w 22 2)) (extractBV w 10 6)) else none
  | 0xCA => if (w &&& 0x00200000) == 0 then some (.eorReg64  rd rn rm (ShiftType.ofCode (extractBV w 22 2)) (extractBV w 10 6)) else none
  | 0xEA => if (w &&& 0x00200000) == 0 then some (.andsReg64 rd rn rm (ShiftType.ofCode (extractBV w 22 2)) (extractBV w 10 6)) else none
  | 0x0A => if (w &&& 0x00208000) == 0 then some (.andReg32  rd rn rm (ShiftType.ofCode (extractBV w 22 2)) (extractBV w 10 5)) else none
  | 0x2A => if (w &&& 0x00208000) == 0 then some (.orrReg32  rd rn rm (ShiftType.ofCode (extractBV w 22 2)) (extractBV w 10 5)) else none
  | 0x4A => if (w &&& 0x00208000) == 0 then some (.eorReg32  rd rn rm (ShiftType.ofCode (extractBV w 22 2)) (extractBV w 10 5)) else none
  | 0x6A => if (w &&& 0x00208000) == 0 then some (.andsReg32 rd rn rm (ShiftType.ofCode (extractBV w 22 2)) (extractBV w 10 5)) else none
  -- Logical immediate (bit 23 = 0) vs Move wide (bit 23 = 1)
  | 0x92 =>
    if (w &&& 0x00800000) != 0 then
      some (.movn64 rd (UInt16.ofBitVec (extractBV w 5 16)) (extractBV w 21 2))
    else
      some (.andImm64 rd rn (extractBV w 22 1) (extractBV w 16 6) (extractBV w 10 6))
  | 0xB2 =>
    if (w &&& 0x00800000) == 0 then
      some (.orrImm64 rd rn (extractBV w 22 1) (extractBV w 16 6) (extractBV w 10 6))
    else none
  | 0xD2 =>
    if (w &&& 0x00800000) != 0 then
      some (.movz64 rd (UInt16.ofBitVec (extractBV w 5 16)) (extractBV w 21 2))
    else
      some (.eorImm64 rd rn (extractBV w 22 1) (extractBV w 16 6) (extractBV w 10 6))
  | 0xF2 =>
    if (w &&& 0x00800000) != 0 then
      some (.movk64 rd (UInt16.ofBitVec (extractBV w 5 16)) (extractBV w 21 2))
    else
      some (.andsImm64 rd rn (extractBV w 22 1) (extractBV w 16 6) (extractBV w 10 6))
  | 0x12 =>
    if (w &&& 0x00800000) != 0 then
      if (w &&& 0x00400000) == 0 then
        some (.movn32 rd (UInt16.ofBitVec (extractBV w 5 16)) (extractBV w 21 1))
      else none
    else if (w &&& 0x00400000) == 0 then
      some (.andImm32 rd rn (extractBV w 16 6) (extractBV w 10 6))
    else none
  | 0x32 =>
    if (w &&& 0x00C00000) == 0 then
      some (.orrImm32 rd rn (extractBV w 16 6) (extractBV w 10 6))
    else none
  | 0x52 =>
    if (w &&& 0x00800000) != 0 then
      if (w &&& 0x00400000) == 0 then
        some (.movz32 rd (UInt16.ofBitVec (extractBV w 5 16)) (extractBV w 21 1))
      else none
    else if (w &&& 0x00400000) == 0 then
      some (.eorImm32 rd rn (extractBV w 16 6) (extractBV w 10 6))
    else none
  | 0x72 =>
    if (w &&& 0x00800000) != 0 then
      if (w &&& 0x00400000) == 0 then
        some (.movk32 rd (UInt16.ofBitVec (extractBV w 5 16)) (extractBV w 21 1))
      else none
    else if (w &&& 0x00400000) == 0 then
      some (.andsImm32 rd rn (extractBV w 16 6) (extractBV w 10 6))
    else none
  -- Bitfield (UBFM / SBFM)
  | 0xD3 => if (w &&& 0x00C00000) == 0x00400000 then some (.ubfm64 rd rn (extractBV w 16 6) (extractBV w 10 6)) else none
  | 0x93 => if (w &&& 0x00C00000) == 0x00400000 then some (.sbfm64 rd rn (extractBV w 16 6) (extractBV w 10 6)) else none
  | 0x53 => if (w &&& 0x00E08000) == 0 then some (.ubfm32 rd rn (extractBV w 16 5) (extractBV w 10 5)) else none
  | 0x13 => if (w &&& 0x00E08000) == 0 then some (.sbfm32 rd rn (extractBV w 16 5) (extractBV w 10 5)) else none
  -- Data-processing 2-source (UDIV, SDIV, LSLV, LSRV, ASRV)
  | 0x9A =>
    match w &&& 0xFFE0FC00 with
    | 0x9AC00800 => some (.udiv64 rd rn rm)
    | 0x9AC00C00 => some (.sdiv64 rd rn rm)
    | 0x9AC02000 => some (.lslv64 rd rn rm)
    | 0x9AC02400 => some (.lsrv64 rd rn rm)
    | 0x9AC02800 => some (.asrv64 rd rn rm)
    | _ => none
  | 0x1A =>
    match w &&& 0xFFE0FC00 with
    | 0x1AC00800 => some (.udiv32 rd rn rm)
    | 0x1AC00C00 => some (.sdiv32 rd rn rm)
    | 0x1AC02000 => some (.lslv32 rd rn rm)
    | 0x1AC02400 => some (.lsrv32 rd rn rm)
    | 0x1AC02800 => some (.asrv32 rd rn rm)
    | _ => none
  -- Data-processing 1-source (REV16, REV32, REV64)
  | 0x5A =>
    match w &&& 0xFFFFFC00 with
    | 0x5AC00400 => some (.rev16_32 rd rn)
    | 0x5AC00800 => some (.rev32 rd rn)
    | _ => none
  | 0xDA =>
    if (w &&& 0xFFFFFC00) == 0xDAC00C00 then some (.rev64 rd rn) else none
  -- Data-processing 3-source (MUL, MSUB, UMULH, SMULH)
  | 0x9B =>
    if (w &&& 0xFFE08000) == 0x9B008000 then
      some (.msub64 rd rn rm (extractReg w 10))
    else
      match w &&& 0xFFE0FC00 with
      | 0x9B007C00 => some (.mul64 rd rn rm)
      | 0x9BC07C00 => some (.umulh rd rn rm)
      | 0x9B407C00 => some (.smulh rd rn rm)
      | _ => none
  | 0x1B =>
    if (w &&& 0xFFE08000) == 0x1B008000 then
      some (.msub32 rd rn rm (extractReg w 10))
    else if (w &&& 0xFFE0FC00) == 0x1B007C00 then
      some (.mul32 rd rn rm)
    else none
  -- Unsigned-offset LDR / STR (B1, B2, B4, B8)
  | 0x39 =>
    match w &&& 0xFFC00000 with
    | 0x39400000 => some (.ldrUoff .b1 rd rn (extractBV w 10 12))
    | 0x39000000 => some (.strUoff .b1 rd rn (extractBV w 10 12))
    | _ => none
  | 0x79 =>
    match w &&& 0xFFC00000 with
    | 0x79400000 => some (.ldrUoff .b2 rd rn (extractBV w 10 12))
    | 0x79000000 => some (.strUoff .b2 rd rn (extractBV w 10 12))
    | _ => none
  | 0xB9 =>
    match w &&& 0xFFC00000 with
    | 0xB9400000 => some (.ldrUoff .b4 rd rn (extractBV w 10 12))
    | 0xB9000000 => some (.strUoff .b4 rd rn (extractBV w 10 12))
    | _ => none
  | 0xF9 =>
    match w &&& 0xFFC00000 with
    | 0xF9400000 => some (.ldrUoff .b8 rd rn (extractBV w 10 12))
    | 0xF9000000 => some (.strUoff .b8 rd rn (extractBV w 10 12))
    | _ => none
  -- Signed unscaled LDUR / STUR (B1, B2, B4, B8) + LDR Wt, [Xn, Xm, LSL #2]
  | 0x38 =>
    match w &&& 0xFFE00C00 with
    | 0x38400000 => some (.ldur .b1 rd rn (extractBV w 12 9))
    | 0x38000000 => some (.stur .b1 rd rn (extractBV w 12 9))
    | _ => none
  | 0x78 =>
    match w &&& 0xFFE00C00 with
    | 0x78400000 => some (.ldur .b2 rd rn (extractBV w 12 9))
    | 0x78000000 => some (.stur .b2 rd rn (extractBV w 12 9))
    | _ => none
  | 0xB8 =>
    if (w &&& 0xFFE0FC00) == 0xB8607800 then
      some (.ldr32RegLsl2 rd rn rm)
    else
      match w &&& 0xFFE00C00 with
      | 0xB8400000 => some (.ldur .b4 rd rn (extractBV w 12 9))
      | 0xB8000000 => some (.stur .b4 rd rn (extractBV w 12 9))
      | _ => none
  | 0xF8 =>
    match w &&& 0xFFE00C00 with
    | 0xF8400000 => some (.ldur .b8 rd rn (extractBV w 12 9))
    | 0xF8000000 => some (.stur .b8 rd rn (extractBV w 12 9))
    | _ => none
  -- Load/Store Pair 64-bit (STP / LDP)
  | 0xA8 =>
    if (w &&& 0xFFC00000) == 0xA8C00000 then
      some (.ldp64Post rd (extractReg w 10) rn (extractBV w 15 7))
    else none
  | 0xA9 =>
    match w &&& 0xFFC00000 with
    | 0xA9800000 => some (.stp64Pre rd (extractReg w 10) rn (extractBV w 15 7))
    | 0xA9000000 => some (.stp64Off rd (extractReg w 10) rn (extractBV w 15 7))
    | 0xA9400000 => some (.ldp64Off rd (extractReg w 10) rn (extractBV w 15 7))
    | _ => none
  -- Fail-closed reject everything else (0x00, 0xFF, 0xD4 SVC/BRK/HLT, atomics, SIMD, etc.)
  | _ => none

/-! ### 7. Little-Endian 4-Byte Stream Encoding / Decoding -/

def le32 (v : UInt32) : List UInt8 :=
  [ (v &&& 0xFF).toUInt8
  , ((v >>> 8) &&& 0xFF).toUInt8
  , ((v >>> 16) &&& 0xFF).toUInt8
  , ((v >>> 24) &&& 0xFF).toUInt8 ]

def parseU32LE : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let v : UInt32 :=
      b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    some (v, rest)
  | _ => none

/-- Encode an AArch64 instruction into its exact 4-byte little-endian sequence. -/
def encodeArm64Bytes (i : Arm64Insn) : List UInt8 :=
  le32 (encodeArm64 i)

/-- Encode a list of AArch64 instructions into a little-endian byte stream. -/
def encodeArm64Insns (insns : List Arm64Insn) : List UInt8 :=
  insns.flatMap encodeArm64Bytes

/-- Decode one fixed-width 4-byte little-endian AArch64 instruction from a byte stream. -/
def decodeArm64Bytes (bs : List UInt8) : Option (Arm64Insn × List UInt8) :=
  match parseU32LE bs with
  | none => none
  | some (w, rest) =>
    match decodeArm64 w with
    | none => none
    | some insn => some (insn, rest)

/-- Read a 32-bit little-endian word from a `ByteArray` at `byteOff`. -/
def readU32LEAt (code : ByteArray) (byteOff : Nat) : Option UInt32 :=
  if byteOff + 4 ≤ code.size then
    let b0 := (code.get! byteOff).toUInt32
    let b1 := (code.get! (byteOff + 1)).toUInt32
    let b2 := (code.get! (byteOff + 2)).toUInt32
    let b3 := (code.get! (byteOff + 3)).toUInt32
    some (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))
  else
    none

/-- Decode a single AArch64 instruction at `byteOff` inside a `ByteArray`. -/
def decodeArm64At (code : ByteArray) (byteOff : Nat) : Option Arm64Insn :=
  match readU32LEAt code byteOff with
  | none => none
  | some w => decodeArm64 w

/-- Decode an entire 4-byte-aligned `ByteArray` span `[startByte, endByte)` into `(wordIdx, insn)`. -/
def decodeArm64Range (code : ByteArray) (startByte endByte : Nat) : Option (Array (Nat × Arm64Insn)) := Id.run do
  if startByte > endByte || endByte > code.size || (endByte - startByte) % 4 != 0 then
    return none
  let nWords := (endByte - startByte) / 4
  let mut out := Array.emptyWithCapacity nWords
  let mut off := startByte
  while off < endByte do
    match decodeArm64At code off with
    | none => return none
    | some insn =>
      out := out.push (off / 4, insn)
      off := off + 4
  return some out

end Trjitt.Isa.Arm64
