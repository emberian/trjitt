import ZellicX86.Spec.Step
import Trjitt.Tactics.ZellicX86Sim
import Trjitt.FastBitVec

/-!
# Certified Compact x86-64 Byte Encoder (`Trjitt.Emit.X64Encoder`)

Pure-Lean byte-level x86-64 machine-code encoder covering the complete sBPF JIT instruction
subset (`MOV` 32/64 reg/imm/mem, `MOVSXD`, `MOVZX` 8/16, `ADD/SUB/AND/OR/XOR/CMP` 32/64
reg & imm, `TEST`, `NEG`, `IMUL`/`MUL`/`DIV`/`IDIV`, `CDQ`/`CQO`, `SHL`/`SHR`/`SAR` by `CL`
and immediate, `ROR` 16, `BSWAP` 32/64, `LEA` RIP-relative, `JMP`/`Jcc` rel8/rel32, indirect
`JMP`, `PUSH`/`POP`, `CALL`/`RET`, `NOP`).

Every encoder emits compact Intel SDM encodings (including `Mod=0` `disp0`, `Mod=1` `disp8`,
and `Mod=2` `disp32` addressing with automatic `RSP`/`R12` SIB and `RBP`/`R13` `disp8=0`
handling, plus 1-byte sign-extended `0x83` ALU immediates when `-128 ≤ imm ≤ 127`).

Every instruction family carries a **universally quantified (`∀ feat fetch dst src imm ...`)**
decoder certification theorem proved directly against `ZellicX86.Decode.decode` (prefix-free
streaming decode for ANY trailing bytes, with exact `inst.len = encoded.length`), checked under
the 3-axiom allowlist `[propext, Classical.choice, Quot.sound]`.
-/

namespace Trjitt.Emit.X64Encoder

open ZellicX86 ZellicX86.Decode
open Trjitt.Tactics.ZellicX86Sim

/-! ## 1. Architectural x86-64 Registers, Conditions, and Operation Tags -/

/-- x86-64 general-purpose register (`0..15`, matching `ZellicX86.Reg = Fin 16`). -/
abbrev X64Reg := ZellicX86.Reg

def rax : X64Reg := ⟨0,  by omega⟩
def rcx : X64Reg := ⟨1,  by omega⟩
def rdx : X64Reg := ⟨2,  by omega⟩
def rbx : X64Reg := ⟨3,  by omega⟩
def rsp : X64Reg := ⟨4,  by omega⟩
def rbp : X64Reg := ⟨5,  by omega⟩
def rsi : X64Reg := ⟨6,  by omega⟩
def rdi : X64Reg := ⟨7,  by omega⟩
def r8  : X64Reg := ⟨8,  by omega⟩
def r9  : X64Reg := ⟨9,  by omega⟩
def r10 : X64Reg := ⟨10, by omega⟩
def r11 : X64Reg := ⟨11, by omega⟩
def r12 : X64Reg := ⟨12, by omega⟩
def r13 : X64Reg := ⟨13, by omega⟩
def r14 : X64Reg := ⟨14, by omega⟩
def r15 : X64Reg := ⟨15, by omega⟩

/-- Binary ALU/comparison operations encoded via Intel SDM `01/09/21/29/31/39` and Group 1 `81/83`. -/
inductive X64AluOp where
  | add | or | and | sub | xor | cmp
  deriving Repr, BEq, DecidableEq

def X64AluOp.rmRegOpc : X64AluOp → Byte
  | .add => 0x01#8
  | .or  => 0x09#8
  | .and => 0x21#8
  | .sub => 0x29#8
  | .xor => 0x31#8
  | .cmp => 0x39#8

def X64AluOp.grp1Ext : X64AluOp → Nat
  | .add => 0
  | .or  => 1
  | .and => 4
  | .sub => 5
  | .xor => 6
  | .cmp => 7

def X64AluOp.toMn : X64AluOp → Mn
  | .add => .add
  | .or  => .or
  | .and => .and
  | .sub => .sub
  | .xor => .xor
  | .cmp => .cmp

/-- Shift operations encoded via Intel SDM Group 2 (`D3 /ext` for `CL`, `C1 /ext ib` for imm8). -/
inductive X64ShiftOp where
  | shl | shr | sar
  deriving Repr, BEq, DecidableEq

def X64ShiftOp.grp2Ext : X64ShiftOp → Nat
  | .shl => 4
  | .shr => 5
  | .sar => 7

def X64ShiftOp.toMn : X64ShiftOp → Mn
  | .shl => .shl
  | .shr => .shr
  | .sar => .sar

/-- x86-64 condition codes (`0..15`, Intel SDM Vol. 1 Table B-1). -/
inductive X64Cond where
  | o  | no | b  | ae | e  | ne | be | a
  | s  | ns | p  | np | l  | ge | le | g
  deriving Repr, BEq, DecidableEq

def X64Cond.code : X64Cond → Nat
  | .o  => 0  | .no => 1  | .b  => 2  | .ae => 3
  | .e  => 4  | .ne => 5  | .be => 6  | .a  => 7
  | .s  => 8  | .ns => 9  | .p  => 10 | .np => 11
  | .l  => 12 | .ge => 13 | .le => 14 | .g  => 15

theorem X64Cond.code_lt (cc : X64Cond) : cc.code < 16 := by
  cases cc <;> decide

/-! ## 2. Core REX, ModRM, SIB, and Little-Endian Primitives -/

/-- Build a REX prefix byte (`0x40..0x4F`). -/
@[inline] def rexByte (w r x b : Bool) : Byte :=
  BitVec.ofNat 8 (0x40 + (if w then 8 else 0) + (if r then 4 else 0) + (if x then 2 else 0) + (if b then 1 else 0))

/-- Optional REX prefix for 32-bit operations: omitted when `r = x = b = false` for compact code. -/
@[inline] def rexOpt (r x b : Bool) : List Byte :=
  if r || x || b then [rexByte false r x b] else []

/-- Build a ModRM byte (`mod ∈ 0..3`, `reg ∈ 0..7`, `rm ∈ 0..7`). -/
@[inline] def modrmByte (md reg rm : Nat) : Byte :=
  BitVec.ofNat 8 (md * 64 + (reg % 8) * 8 + rm % 8)

/-- Little-endian 32-bit word as 4 bytes. -/
@[inline] def le32 (v : UInt32) : List Byte :=
  [ BitVec.ofNat 8 v.toNat,
    BitVec.ofNat 8 (v.toNat >>> 8),
    BitVec.ofNat 8 (v.toNat >>> 16),
    BitVec.ofNat 8 (v.toNat >>> 24) ]

/-- Little-endian signed 32-bit word as 4 bytes. -/
@[inline] def le32i (v : Int32) : List Byte := le32 v.toUInt32

/-- Little-endian 64-bit word as 8 bytes. -/
@[inline] def le64 (v : UInt64) : List Byte :=
  [ BitVec.ofNat 8 v.toNat,
    BitVec.ofNat 8 (v.toNat >>> 8),
    BitVec.ofNat 8 (v.toNat >>> 16),
    BitVec.ofNat 8 (v.toNat >>> 24),
    BitVec.ofNat 8 (v.toNat >>> 32),
    BitVec.ofNat 8 (v.toNat >>> 40),
    BitVec.ofNat 8 (v.toNat >>> 48),
    BitVec.ofNat 8 (v.toNat >>> 56) ]

/-- Check whether an `Int32` fits in a signed 8-bit immediate (`-128..127`). -/
@[inline] def fitsInt8 (v : Int32) : Bool :=
  decide (-128 ≤ v.toInt ∧ v.toInt ≤ 127)

/-- Compact memory operand ModRM + optional SIB (`rsp`/`r12`) + `disp0`/`disp8`/`disp32`. -/
def encodeMemRM (regField : Nat) (base : X64Reg) (disp : Int32) : List Byte :=
  let sib : List Byte := if base.val % 8 == 4 then [0x24#8] else []
  if disp == 0 && base.val % 8 != 5 then
    modrmByte 0 regField base.val :: sib
  else if fitsInt8 disp then
    modrmByte 1 regField base.val :: sib ++ [BitVec.ofNat 8 disp.toUInt32.toNat]
  else
    modrmByte 2 regField base.val :: sib ++ le32i disp

/-- Build a SIB byte (`scaleLog2 ∈ 0..3`, `idx ∈ 0..7`, `base ∈ 0..7`). -/
@[inline] def sibByte (scaleLog2 : Fin 4) (idx base : X64Reg) : Byte :=
  BitVec.ofNat 8 (scaleLog2.val * 64 + (idx.val % 8) * 8 + base.val % 8)

/-- Compact SIB memory operand `[base + idx * (1 << scaleLog2) + disp]` (`idx ≠ rsp`).
    Emits `mod=0` (`disp0`) unless `disp ≠ 0` or `base ∈ {rbp, r13}` (`base % 8 == 5`). -/
def encodeSibRM (regField : Nat) (base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32) : List Byte :=
  let sib := sibByte scaleLog2 idx base
  if disp == 0 && base.val % 8 != 5 then
    [modrmByte 0 regField 4, sib]
  else if fitsInt8 disp then
    [modrmByte 1 regField 4, sib, BitVec.ofNat 8 disp.toUInt32.toNat]
  else
    [modrmByte 2 regField 4, sib] ++ le32i disp

/-- Convert a list of `Byte` (`BitVec 8`) to a `ByteArray`. -/
def bytesToByteArray (bs : List Byte) : ByteArray :=
  bs.foldl (fun acc b => acc.push b.toNat.toUInt8) (ByteArray.emptyWithCapacity bs.length)

/-! ## 3. Complete sBPF-JIT x86-64 Instruction Encoders -/

/-- `MOV r64, r64` (`REX.W 89 /r`). -/
def mov64rr (dst src : X64Reg) : List Byte :=
  [rexByte true (src.val ≥ 8) false (dst.val ≥ 8), 0x89#8, modrmByte 3 src.val dst.val]

/-- `MOV r32, r32` (`[REX] 89 /r`, zero-extending to 64 bits). -/
def mov32rr (dst src : X64Reg) : List Byte :=
  rexOpt (src.val ≥ 8) false (dst.val ≥ 8) ++ [0x89#8, modrmByte 3 src.val dst.val]

/-- `MOVABS r64, imm64` (`REX.W B8+rd io`). -/
def mov64ri (dst : X64Reg) (imm : UInt64) : List Byte :=
  [rexByte true false false (dst.val ≥ 8), BitVec.ofNat 8 (0xB8 + dst.val % 8)] ++ le64 imm

/-- `MOV r64, sign-ext imm32` (`REX.W C7 /0 id`). -/
def mov64ri32 (dst : X64Reg) (imm : Int32) : List Byte :=
  [rexByte true false false (dst.val ≥ 8), 0xC7#8, modrmByte 3 0 dst.val] ++ le32i imm

/-- `MOV r32, imm32` (`[REX] B8+rd id`, zero-extending to 64 bits). -/
def mov32ri (dst : X64Reg) (imm : UInt32) : List Byte :=
  rexOpt false false (dst.val ≥ 8) ++ [BitVec.ofNat 8 (0xB8 + dst.val % 8)] ++ le32 imm

/-- `MOVSXD r64, r32` (`REX.W 63 /r`, sign-extending low 32 bits to 64 bits). -/
def movsxd (dst src : X64Reg) : List Byte :=
  [rexByte true (dst.val ≥ 8) false (src.val ≥ 8), 0x63#8, modrmByte 3 dst.val src.val]

/-- `MOVZX r64, r8` (`REX.W 0F B6 /r`, zero-extending low 8 bits of `src` to 64 bits). -/
def movzx8_64Rex (dst src : X64Reg) : List Byte :=
  [rexByte true (dst.val ≥ 8) false (src.val ≥ 8), 0x0F#8, 0xB6#8, modrmByte 3 dst.val src.val]

/-- Only AL through BL keep their meaning without REX. -/
@[inline] def legacyByteOperands (dst src : X64Reg) : Bool := dst.val < 8 && src.val < 4

/-- A 32-bit destination already clears the upper 32 bits. -/
def movzx8_64 (dst src : X64Reg) : List Byte :=
  if legacyByteOperands dst src then [0x0F#8, 0xB6#8, modrmByte 3 dst.val src.val]
  else movzx8_64Rex dst src

/-- `MOVZX r64, r16` (`REX.W 0F B7 /r`, zero-extending low 16 bits of `src` to 64 bits). -/
def movzx16_64Rex (dst src : X64Reg) : List Byte :=
  [rexByte true (dst.val ≥ 8) false (src.val ≥ 8), 0x0F#8, 0xB7#8, modrmByte 3 dst.val src.val]

/-- Word operands allow all eight legacy registers. -/
@[inline] def legacyWordOperands (dst src : X64Reg) : Bool := dst.val < 8 && src.val < 8

/-- A 32-bit destination already clears the upper 32 bits. -/
def movzx16_64 (dst src : X64Reg) : List Byte :=
  if legacyWordOperands dst src then [0x0F#8, 0xB7#8, modrmByte 3 dst.val src.val]
  else movzx16_64Rex dst src

/-- `MOVSX r64, r8` (`REX.W 0F BE /r`, sign-extending low 8 bits of `src` to 64 bits). -/
def movsx8_64 (dst src : X64Reg) : List Byte :=
  [rexByte true (dst.val ≥ 8) false (src.val ≥ 8), 0x0F#8, 0xBE#8, modrmByte 3 dst.val src.val]

/-- `MOVSX r64, r16` (`REX.W 0F BF /r`, sign-extending low 16 bits of `src` to 64 bits). -/
def movsx16_64 (dst src : X64Reg) : List Byte :=
  [rexByte true (dst.val ≥ 8) false (src.val ≥ 8), 0x0F#8, 0xBF#8, modrmByte 3 dst.val src.val]

/-- `SETcc r8` (`[REX] 0F 90+cc /0`, always emitting REX for regs `≥ 4` so `spl/bpl/sil/dil` never alias `ah..bh`). -/
def setcc8r (cc : X64Cond) (dst : X64Reg) : List Byte :=
  if dst.val ≥ 4 then
    [rexByte false false false (dst.val ≥ 8), 0x0F#8, BitVec.ofNat 8 (0x90 + cc.code), modrmByte 3 0 dst.val]
  else
    [0x0F#8, BitVec.ofNat 8 (0x90 + cc.code), modrmByte 3 0 dst.val]

/-- `MOV r64, [base + idx * (1 << scaleLog2) + disp]` (`REX.W 8B /r` with SIB, `idx ≠ rsp`). -/
def mov64rmSib (dst base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32 := 0) : List Byte :=
  [rexByte true (dst.val ≥ 8) (idx.val ≥ 8) (base.val ≥ 8), 0x8B#8] ++
    encodeSibRM dst.val base idx scaleLog2 disp

/-- `XOR r64, [base + disp]` (`REX.W 33 /r`, compact `disp0`/`disp8`/`disp32`). -/
def xor64rm (dst base : X64Reg) (disp : Int32) : List Byte :=
  [rexByte true (dst.val ≥ 8) false (base.val ≥ 8), 0x33#8] ++ encodeMemRM dst.val base disp

/-- `MOV r64, [base + disp]` (`REX.W 8B /r`, compact `disp0`/`disp8`/`disp32`). -/
def mov64rm (dst base : X64Reg) (disp : Int32) : List Byte :=
  [rexByte true (dst.val ≥ 8) false (base.val ≥ 8), 0x8B#8] ++ encodeMemRM dst.val base disp

/-- `MOV r32, [base + disp]` (`[REX] 8B /r`, zero-extending to 64 bits). -/
def mov32rm (dst base : X64Reg) (disp : Int32) : List Byte :=
  rexOpt (dst.val ≥ 8) false (base.val ≥ 8) ++ [0x8B#8] ++ encodeMemRM dst.val base disp

/-- `MOVZX r32, byte [base + disp]` (`[REX] 0F B6 /r`, zero-extending to 64 bits). -/
def movzx8rm (dst base : X64Reg) (disp : Int32) : List Byte :=
  rexOpt (dst.val ≥ 8) false (base.val ≥ 8) ++ [0x0F#8, 0xB6#8] ++ encodeMemRM dst.val base disp

/-- `MOVZX r32, word [base + disp]` (`[REX] 0F B7 /r`, zero-extending to 64 bits). -/
def movzx16rm (dst base : X64Reg) (disp : Int32) : List Byte :=
  rexOpt (dst.val ≥ 8) false (base.val ≥ 8) ++ [0x0F#8, 0xB7#8] ++ encodeMemRM dst.val base disp

/-- `MOV [base + disp], r64` (`REX.W 89 /r`). -/
def mov64mr (base : X64Reg) (disp : Int32) (src : X64Reg) : List Byte :=
  [rexByte true (src.val ≥ 8) false (base.val ≥ 8), 0x89#8] ++ encodeMemRM src.val base disp

/-- `MOV [base + disp], r32` (`[REX] 89 /r`). -/
def mov32mr (base : X64Reg) (disp : Int32) (src : X64Reg) : List Byte :=
  rexOpt (src.val ≥ 8) false (base.val ≥ 8) ++ [0x89#8] ++ encodeMemRM src.val base disp

/-- `MOV word [base + disp], r16` (`66 [REX] 89 /r`). -/
def mov16mr (base : X64Reg) (disp : Int32) (src : X64Reg) : List Byte :=
  [0x66#8] ++ rexOpt (src.val ≥ 8) false (base.val ≥ 8) ++ [0x89#8] ++ encodeMemRM src.val base disp

/-- `MOV byte [base + disp], r8` (`REX 88 /r` — REX always emitted so regs 4..7 are `spl/bpl/sil/dil`). -/
def mov8mr (base : X64Reg) (disp : Int32) (src : X64Reg) : List Byte :=
  [rexByte false (src.val ≥ 8) false (base.val ≥ 8), 0x88#8] ++ encodeMemRM src.val base disp

/-- A guest byte store needs REX for an extended base or a source other than AL through BL. -/
def mov8mrCompact (base : X64Reg) (disp : Int32) (src : X64Reg) : List Byte :=
  if legacyByteOperands base src then 0x88#8 :: encodeMemRM src.val base disp
  else mov8mr base disp src

/-- Store a sign-extended immediate as a qword (REX.W C7 /0 id). -/
def mov64mi (base : X64Reg) (disp : Int32) (imm : Int32) : List Byte :=
  [rexByte true false false (base.val ≥ 8), 0xC7#8] ++ encodeMemRM 0 base disp ++ le32 imm.toUInt32

/-- `MOV dword [base + disp], imm32` (`[REX] C7 /0 id`). -/
def mov32mi (base : X64Reg) (disp : Int32) (imm : UInt32) : List Byte :=
  rexOpt false false (base.val ≥ 8) ++ [0xC7#8] ++ encodeMemRM 0 base disp ++ le32 imm

/-- `ALU64 r64, r64` (`REX.W <opc> /r`: `ADD`/`OR`/`AND`/`SUB`/`XOR`/`CMP`). -/
def alu64rr (op : X64AluOp) (dst src : X64Reg) : List Byte :=
  [rexByte true (src.val ≥ 8) false (dst.val ≥ 8), op.rmRegOpc, modrmByte 3 src.val dst.val]

/-- `ALU32 r32, r32` (`[REX] <opc> /r`). -/
def alu32rr (op : X64AluOp) (dst src : X64Reg) : List Byte :=
  rexOpt (src.val ≥ 8) false (dst.val ≥ 8) ++ [op.rmRegOpc, modrmByte 3 src.val dst.val]

/-- `ALU64 r64, imm32` (compact `REX.W 83 /ext ib` when `-128 ≤ imm ≤ 127`, else `REX.W 81 /ext id`). -/
def alu64ri32 (op : X64AluOp) (dst : X64Reg) (imm : Int32) : List Byte :=
  if fitsInt8 imm then
    [rexByte true false false (dst.val ≥ 8), 0x83#8, modrmByte 3 op.grp1Ext dst.val,
     BitVec.ofNat 8 imm.toUInt32.toNat]
  else
    [rexByte true false false (dst.val ≥ 8), 0x81#8, modrmByte 3 op.grp1Ext dst.val] ++ le32i imm

/-- `ALU32 r32, imm32` (compact `[REX] 83 /ext ib` when `-128 ≤ imm ≤ 127`, else `[REX] 81 /ext id`). -/
def alu32ri32 (op : X64AluOp) (dst : X64Reg) (imm : Int32) : List Byte :=
  if fitsInt8 imm then
    rexOpt false false (dst.val ≥ 8) ++
      [0x83#8, modrmByte 3 op.grp1Ext dst.val, BitVec.ofNat 8 imm.toUInt32.toNat]
  else
    rexOpt false false (dst.val ≥ 8) ++ [0x81#8, modrmByte 3 op.grp1Ext dst.val] ++ le32i imm

/-- `TEST r64, r64` (`REX.W 85 /r`). -/
def test64rr (a b : X64Reg) : List Byte :=
  [rexByte true (b.val ≥ 8) false (a.val ≥ 8), 0x85#8, modrmByte 3 b.val a.val]

/-- `TEST r32, r32` (`[REX] 85 /r`). -/
def test32rr (a b : X64Reg) : List Byte :=
  rexOpt (b.val ≥ 8) false (a.val ≥ 8) ++ [0x85#8, modrmByte 3 b.val a.val]

/-- `TEST r64, sign-ext imm32` (`REX.W F7 /0 id`). -/
def test64ri32 (a : X64Reg) (imm : Int32) : List Byte :=
  [rexByte true false false (a.val ≥ 8), 0xF7#8, modrmByte 3 0 a.val] ++ le32i imm

/-- `TEST r32, imm32` (`[REX] F7 /0 id`). -/
def test32ri32 (a : X64Reg) (imm : UInt32) : List Byte :=
  rexOpt false false (a.val ≥ 8) ++ [0xF7#8, modrmByte 3 0 a.val] ++ le32 imm

/-- `NEG r64` (`REX.W F7 /3`). -/
def neg64 (dst : X64Reg) : List Byte :=
  [rexByte true false false (dst.val ≥ 8), 0xF7#8, modrmByte 3 3 dst.val]

/-- `NEG r32` (`[REX] F7 /3`, zero-extending to 64 bits). -/
def neg32 (dst : X64Reg) : List Byte :=
  rexOpt false false (dst.val ≥ 8) ++ [0xF7#8, modrmByte 3 3 dst.val]

/-- `IMUL r64, r64` (`REX.W 0F AF /r`). -/
def imul64rr (dst src : X64Reg) : List Byte :=
  [rexByte true (dst.val ≥ 8) false (src.val ≥ 8), 0x0F#8, 0xAF#8, modrmByte 3 dst.val src.val]

/-- `IMUL r32, r32` (`[REX] 0F AF /r`). -/
def imul32rr (dst src : X64Reg) : List Byte :=
  rexOpt (dst.val ≥ 8) false (src.val ≥ 8) ++ [0x0F#8, 0xAF#8, modrmByte 3 dst.val src.val]

/-- `ADC r64, sign-ext imm8` (`REX.W 83 /2 ib`: `dst := dst + sext(imm8) + CF`). -/
def adc64ri8 (dst : X64Reg) (imm : Int8) : List Byte :=
  [rexByte true false false (dst.val ≥ 8), 0x83#8, modrmByte 3 2 dst.val,
   BitVec.ofNat 8 imm.toUInt8.toNat]

/-- `SBB r64, sign-ext imm8` (`REX.W 83 /3 ib`: `dst := dst - sext(imm8) - CF`). -/
def sbb64ri8 (dst : X64Reg) (imm : Int8) : List Byte :=
  [rexByte true false false (dst.val ≥ 8), 0x83#8, modrmByte 3 3 dst.val,
   BitVec.ofNat 8 imm.toUInt8.toNat]

/-- `IMUL r64, r64, imm32` (compact `REX.W 6B /r ib` when `-128 ≤ imm ≤ 127`, else `REX.W 69 /r id`). -/
def imul64rri32 (dst src : X64Reg) (imm : Int32) : List Byte :=
  if fitsInt8 imm then
    [rexByte true (dst.val ≥ 8) false (src.val ≥ 8), 0x6B#8, modrmByte 3 dst.val src.val,
     BitVec.ofNat 8 imm.toUInt32.toNat]
  else
    [rexByte true (dst.val ≥ 8) false (src.val ≥ 8), 0x69#8, modrmByte 3 dst.val src.val] ++ le32i imm

/-- `IMUL r32, r32, imm32` (compact `[REX] 6B /r ib` when `-128 ≤ imm ≤ 127`, else `[REX] 69 /r id`). -/
def imul32rri32 (dst src : X64Reg) (imm : Int32) : List Byte :=
  if fitsInt8 imm then
    rexOpt (dst.val ≥ 8) false (src.val ≥ 8) ++
      [0x6B#8, modrmByte 3 dst.val src.val, BitVec.ofNat 8 imm.toUInt32.toNat]
  else
    rexOpt (dst.val ≥ 8) false (src.val ≥ 8) ++
      [0x69#8, modrmByte 3 dst.val src.val] ++ le32i imm

/-- `MUL r64` (`REX.W F7 /4`: unsigned `rdx:rax := rax * src`). -/
def mul64 (src : X64Reg) : List Byte :=
  [rexByte true false false (src.val ≥ 8), 0xF7#8, modrmByte 3 4 src.val]

/-- `IMUL r64` (`REX.W F7 /5`: signed `rdx:rax := rax * src`). -/
def imul64Wide (src : X64Reg) : List Byte :=
  [rexByte true false false (src.val ≥ 8), 0xF7#8, modrmByte 3 5 src.val]

/-- `DIV r64` (`REX.W F7 /6`: unsigned `rax := rdx:rax / src`, `rdx := rem`). -/
def div64 (src : X64Reg) : List Byte :=
  [rexByte true false false (src.val ≥ 8), 0xF7#8, modrmByte 3 6 src.val]

/-- `IDIV r64` (`REX.W F7 /7`: signed `rax := rdx:rax / src`, `rdx := rem`). -/
def idiv64 (src : X64Reg) : List Byte :=
  [rexByte true false false (src.val ≥ 8), 0xF7#8, modrmByte 3 7 src.val]

/-- `DIV r32` (`[REX] F7 /6`). -/
def div32 (src : X64Reg) : List Byte :=
  rexOpt false false (src.val ≥ 8) ++ [0xF7#8, modrmByte 3 6 src.val]

/-- `IDIV r32` (`[REX] F7 /7`). -/
def idiv32 (src : X64Reg) : List Byte :=
  rexOpt false false (src.val ≥ 8) ++ [0xF7#8, modrmByte 3 7 src.val]

/-- `CQO` (`48 99`: sign-extend `rax` into `rdx:rax`). -/
def cqo : List Byte := [0x48#8, 0x99#8]

/-- `CDQ` (`99`: sign-extend `eax` into `edx:eax`). -/
def cdq : List Byte := [0x99#8]

/-- `SHIFT64 r64, cl` (`REX.W D3 /ext`). -/
def shift64cl (op : X64ShiftOp) (dst : X64Reg) : List Byte :=
  [rexByte true false false (dst.val ≥ 8), 0xD3#8, modrmByte 3 op.grp2Ext dst.val]

/-- `SHIFT32 r32, cl` (`[REX] D3 /ext`). -/
def shift32cl (op : X64ShiftOp) (dst : X64Reg) : List Byte :=
  rexOpt false false (dst.val ≥ 8) ++ [0xD3#8, modrmByte 3 op.grp2Ext dst.val]

/-- `SHIFT64 r64, imm8` (`REX.W C1 /ext ib`). -/
def shift64imm (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8) : List Byte :=
  [rexByte true false false (dst.val ≥ 8), 0xC1#8, modrmByte 3 op.grp2Ext dst.val, BitVec.ofNat 8 imm.toNat]

/-- `SHIFT32 r32, imm8` (`[REX] C1 /ext ib`). -/
def shift32imm (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8) : List Byte :=
  rexOpt false false (dst.val ≥ 8) ++ [0xC1#8, modrmByte 3 op.grp2Ext dst.val, BitVec.ofNat 8 imm.toNat]

/-- `ROR r64, imm8` (`REX.W C1 /1 ib`). -/
def ror64ri8 (dst : X64Reg) (imm : UInt8) : List Byte :=
  [rexByte true false false (dst.val ≥ 8), 0xC1#8, modrmByte 3 1 dst.val, BitVec.ofNat 8 imm.toNat]

/-- `ROR r32, imm8` (`[REX] C1 /1 ib`). -/
def ror32ri8 (dst : X64Reg) (imm : UInt8) : List Byte :=
  rexOpt false false (dst.val ≥ 8) ++ [0xC1#8, modrmByte 3 1 dst.val, BitVec.ofNat 8 imm.toNat]

/-- `ROR r16, imm8` (`66 REX C1 /1 ib` — byte-swaps low 16 bits when `imm = 8`). -/
def ror16imm (dst : X64Reg) (imm : UInt8) : List Byte :=
  [0x66#8, rexByte false false false (dst.val ≥ 8), 0xC1#8, modrmByte 3 1 dst.val, BitVec.ofNat 8 imm.toNat]

/-- `BSWAP r64` (`REX.W 0F C8+rd`). -/
def bswap64 (dst : X64Reg) : List Byte :=
  [rexByte true false false (dst.val ≥ 8), 0x0F#8, BitVec.ofNat 8 (0xC8 + dst.val % 8)]

/-- `BSWAP r32` (`[REX] 0F C8+rd`). -/
def bswap32 (dst : X64Reg) : List Byte :=
  rexOpt false false (dst.val ≥ 8) ++ [0x0F#8, BitVec.ofNat 8 (0xC8 + dst.val % 8)]

/-- `LEA r64, [rip + disp32]` (`REX.W 8D /r` with `mod=0, rm=5`). -/
def leaRipRel (dst : X64Reg) (disp : Int32) : List Byte :=
  [rexByte true (dst.val ≥ 8) false false, 0x8D#8, modrmByte 0 dst.val 5] ++ le32i disp

/-- 3-operand `LEA r64, [base + disp]` (`REX.W 8D /r`, compact `disp0`/`disp8`/`disp32`). -/
def lea64Disp (dst base : X64Reg) (disp : Int32) : List Byte :=
  [rexByte true (dst.val ≥ 8) false (base.val ≥ 8), 0x8D#8] ++ encodeMemRM dst.val base disp

/-- 3-operand `LEA r64, [base + idx * (1 << scaleLog2) + disp]` (`REX.W 8D /r` with SIB, `idx ≠ rsp`). -/
def lea64Sib (dst base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32 := 0) : List Byte :=
  [rexByte true (dst.val ≥ 8) (idx.val ≥ 8) (base.val ≥ 8), 0x8D#8] ++
    encodeSibRM dst.val base idx scaleLog2 disp

/-- `JMP rel8` (`EB cb`). -/
def jmpRel8 (off : Int8) : List Byte :=
  [0xEB#8, BitVec.ofNat 8 off.toUInt8.toNat]

/-- `JMP rel32` (`E9 cd`). -/
def jmpRel32 (off : Int32) : List Byte :=
  [0xE9#8] ++ le32i off

/-- `JMP r64` (`[REX] FF /4`). -/
def jmpReg (tgt : X64Reg) : List Byte :=
  rexOpt false false (tgt.val ≥ 8) ++ [0xFF#8, modrmByte 3 4 tgt.val]

/-- `Jcc rel8` (`70+cc cb`). -/
def jccRel8 (cc : X64Cond) (off : Int8) : List Byte :=
  [BitVec.ofNat 8 (0x70 + cc.code), BitVec.ofNat 8 off.toUInt8.toNat]

/-- `Jcc rel32` (`0F 80+cc cd`). -/
def jccRel32 (cc : X64Cond) (off : Int32) : List Byte :=
  [0x0F#8, BitVec.ofNat 8 (0x80 + cc.code)] ++ le32i off

/-- `PUSH r64` (`[REX.B] 50+rd`). -/
def push64 (r : X64Reg) : List Byte :=
  rexOpt false false (r.val ≥ 8) ++ [BitVec.ofNat 8 (0x50 + r.val % 8)]

/-- `POP r64` (`[REX.B] 58+rd`). -/
def pop64 (r : X64Reg) : List Byte :=
  rexOpt false false (r.val ≥ 8) ++ [BitVec.ofNat 8 (0x58 + r.val % 8)]

/-- `CALL rel32` (`E8 cd`). -/
def callRel32 (off : Int32) : List Byte :=
  [0xE8#8] ++ le32i off

/-- `CALL r64` (`[REX] FF /2`). -/
def callReg (tgt : X64Reg) : List Byte :=
  rexOpt false false (tgt.val ≥ 8) ++ [0xFF#8, modrmByte 3 2 tgt.val]

/-- `RET` (`C3`). -/
def ret : List Byte := [0xC3#8]

/-- `NOP` (`90`). -/
def nop : List Byte := [0x90#8]

/-! ## 4. Universal `ZellicX86.Decode.decode` Certification Theorems (`∀ feat fetch dst src imm ...`) -/

section DecoderLemmas

theorem rexByte_toNat (w r x b : Bool) :
    (rexByte w r x b).toNat =
      0x40 + (if w then 8 else 0) + (if r then 4 else 0) + (if x then 2 else 0) + (if b then 1 else 0) := by
  simp only [rexByte, BitVec.toNat_ofNat]
  cases w <;> cases r <;> cases x <;> cases b <;> decide

theorem rexByte_bounds (w r x b : Bool) :
    0x40 ≤ (rexByte w r x b).toNat ∧ (rexByte w r x b).toNat < 0x50 := by
  rw [rexByte_toNat]
  cases w <;> cases r <;> cases x <;> cases b <;> decide

@[trjitt_x86_decode_simp]
theorem rexByte_bne_zero (w r x b : Bool) :
    ((rexByte w r x b).toNat != 0) = true := by
  rw [rexByte_toNat]
  cases w <;> cases r <;> cases x <;> cases b <;> decide

@[trjitt_x86_decode_simp]
theorem pfx_w_rexByte (w r x b : Bool) (osz : Bool) :
    Pfx.w { osz := osz, rex := (rexByte w r x b).toNat } = w := by
  simp only [Pfx.w, rexByte_toNat]
  cases w <;> cases r <;> cases x <;> cases b <;> decide

@[trjitt_x86_decode_simp]
theorem pfx_r_rexByte (w r x b : Bool) (osz : Bool) :
    Pfx.r { osz := osz, rex := (rexByte w r x b).toNat } = if r then 8 else 0 := by
  simp only [Pfx.r, rexByte_toNat]
  cases w <;> cases r <;> cases x <;> cases b <;> decide

@[trjitt_x86_decode_simp]
theorem pfx_x_rexByte (w r x b : Bool) (osz : Bool) :
    Pfx.x { osz := osz, rex := (rexByte w r x b).toNat } = if x then 8 else 0 := by
  simp only [Pfx.x, rexByte_toNat]
  cases w <;> cases r <;> cases x <;> cases b <;> decide

@[trjitt_x86_decode_simp]
theorem pfx_b_rexByte (w r x b : Bool) (osz : Bool) :
    Pfx.b { osz := osz, rex := (rexByte w r x b).toNat } = if b then 8 else 0 := by
  simp only [Pfx.b, rexByte_toNat]
  cases w <;> cases r <;> cases x <;> cases b <;> decide

theorem modrm_toNat (md reg rm : Nat) (hmd : md < 4) :
    (modrmByte md reg rm).toNat = md * 64 + (reg % 8) * 8 + rm % 8 := by
  simp only [modrmByte, BitVec.toNat_ofNat]
  have h1 : reg % 8 < 8 := Nat.mod_lt _ (by omega)
  have h2 : rm % 8 < 8 := Nat.mod_lt _ (by omega)
  exact Nat.mod_eq_of_lt (by omega)

theorem modrm_div64 (md reg rm : Nat) (hmd : md < 4) :
    (modrmByte md reg rm).toNat / 64 = md := by
  rw [modrm_toNat md reg rm hmd]
  have h1 : reg % 8 < 8 := Nat.mod_lt _ (by omega)
  have h2 : rm % 8 < 8 := Nat.mod_lt _ (by omega)
  omega

theorem modrm_reg (md reg rm : Nat) (hmd : md < 4) :
    ((modrmByte md reg rm).toNat / 8) % 8 = reg % 8 := by
  rw [modrm_toNat md reg rm hmd]
  have h1 : reg % 8 < 8 := Nat.mod_lt _ (by omega)
  have h2 : rm % 8 < 8 := Nat.mod_lt _ (by omega)
  omega

theorem modrm_rm (md reg rm : Nat) (hmd : md < 4) :
    (modrmByte md reg rm).toNat % 8 = rm % 8 := by
  rw [modrm_toNat md reg rm hmd]
  have h1 : reg % 8 < 8 := Nat.mod_lt _ (by omega)
  have h2 : rm % 8 < 8 := Nat.mod_lt _ (by omega)
  omega

@[trjitt_x86_decode_simp] theorem modrm_3_div64 (reg rm : Nat) : (modrmByte 3 reg rm).toNat / 64 = 3 := modrm_div64 3 reg rm (by omega)
@[trjitt_x86_decode_simp] theorem modrm_3_reg (reg rm : Nat) : ((modrmByte 3 reg rm).toNat / 8) % 8 = reg % 8 := modrm_reg 3 reg rm (by omega)
@[trjitt_x86_decode_simp] theorem modrm_3_rm (reg rm : Nat) : (modrmByte 3 reg rm).toNat % 8 = rm % 8 := modrm_rm 3 reg rm (by omega)

@[trjitt_x86_decode_simp]
theorem reg_recombine (r : X64Reg) :
    r.val % 8 + (if decide (r.val ≥ 8) then 8 else 0) = r.val := by
  have hr : r.val < 16 := r.isLt
  by_cases h : r.val ≥ 8 <;> simp [h] <;> omega

@[trjitt_x86_decode_simp]
theorem reg_recombine_prop (r : X64Reg) :
    r.val % 8 + (if 8 ≤ r.val then 8 else 0) = r.val := by
  have hr : r.val < 16 := r.isLt
  by_cases h : 8 ≤ r.val <;> simp [h] <;> omega

theorem reg_mod8_of_lt8 {r : X64Reg} (hr : ¬ (r.val ≥ 8)) :
    r.val % 8 = r.val := Nat.mod_eq_of_lt (by omega)

theorem fitsInt8_sext_eq (v : Int32) (hf : fitsInt8 v = true) :
    Decode.sext 8 64 (BitVec.ofNat 8 v.toUInt32.toNat).toNat = Decode.sext 32 64 v.toUInt32.toNat := by
  have hbounds : -128 ≤ v.toInt ∧ v.toInt ≤ 127 := by
    simpa [fitsInt8] using hf
  have hv_toInt : v.toInt = v.toBitVec.toInt := rfl
  have hv_nat : v.toUInt32.toNat = v.toBitVec.toNat := rfl
  have hlt : v.toBitVec.toNat < 2 ^ 32 := v.toBitVec.isLt
  rw [hv_nat]
  simp only [Decode.sext, BitVec.toNat_ofNat]
  rw [BitVec.toInt] at hv_toInt
  by_cases hpos : 2 * v.toBitVec.toNat < 2 ^ 32
  · simp only [hpos, ↓reduceIte] at hv_toInt
    have hvn : v.toBitVec.toNat ≤ 127 := by omega
    have hm : v.toBitVec.toNat % 2 ^ 8 = v.toBitVec.toNat := Nat.mod_eq_of_lt (by omega)
    have h1 : v.toBitVec.toNat < 2 ^ (8 - 1) := by omega
    have h2 : v.toBitVec.toNat < 2 ^ (32 - 1) := by omega
    simp only [hm, h1, h2, ↓reduceIte]
  · simp only [hpos, ↓reduceIte] at hv_toInt
    have hvn : 2 ^ 32 - 128 ≤ v.toBitVec.toNat := by omega
    have hm : v.toBitVec.toNat % 2 ^ 8 = v.toBitVec.toNat - (2 ^ 32 - 2 ^ 8) := by omega
    rw [hm]
    have h1 : ¬ (v.toBitVec.toNat - (2 ^ 32 - 2 ^ 8) < 2 ^ (8 - 1)) := by omega
    have h2 : ¬ (v.toBitVec.toNat < 2 ^ (32 - 1)) := by omega
    simp only [h1, h2, ↓reduceIte]
    omega

theorem fitsInt8_sext32_eq (v : Int32) (hf : fitsInt8 v = true) :
    Decode.sext 8 32 (BitVec.ofNat 8 v.toUInt32.toNat).toNat = v.toUInt32.toNat := by
  have hbounds : -128 ≤ v.toInt ∧ v.toInt ≤ 127 := by
    simpa [fitsInt8] using hf
  have hv_toInt : v.toInt = v.toBitVec.toInt := rfl
  have hv_nat : v.toUInt32.toNat = v.toBitVec.toNat := rfl
  have hlt : v.toBitVec.toNat < 2 ^ 32 := v.toBitVec.isLt
  rw [hv_nat]
  simp only [Decode.sext, BitVec.toNat_ofNat]
  rw [BitVec.toInt] at hv_toInt
  by_cases hpos : 2 * v.toBitVec.toNat < 2 ^ 32
  · simp only [hpos, ↓reduceIte] at hv_toInt
    have hvn : v.toBitVec.toNat ≤ 127 := by omega
    have hm : v.toBitVec.toNat % 2 ^ 8 = v.toBitVec.toNat := Nat.mod_eq_of_lt (by omega)
    have h1 : v.toBitVec.toNat < 2 ^ (8 - 1) := by omega
    simp only [hm, h1, ↓reduceIte]
  · simp only [hpos, ↓reduceIte] at hv_toInt
    have hvn : 2 ^ 32 - 128 ≤ v.toBitVec.toNat := by omega
    have hm : v.toBitVec.toNat % 2 ^ 8 = v.toBitVec.toNat - (2 ^ 32 - 2 ^ 8) := by omega
    rw [hm]
    have h1 : ¬ (v.toBitVec.toNat - (2 ^ 32 - 2 ^ 8) < 2 ^ (8 - 1)) := by omega
    simp only [h1, ↓reduceIte]
    omega

/-! ### Universal Certification Theorems Against `ZellicX86.Decode.decode` -/

/-- Universal decode certification for `MOV r64, r64`. -/
theorem decode_mov64rr (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (mov64rr dst src)) :
    Decode.decode feat fetch = .ok ⟨.mov, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨64, src.val, false⟩], 3, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [mov64rr])
  have hb1 := hf 1 (by simp [mov64rr])
  have hb2 := hf 2 (by simp [mov64rr])
  simp only [mov64rr, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

/-- Universal decode certification for `MOV r32, r32`. -/
theorem decode_mov32rr (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (mov32rr dst src)) :
    Decode.decode feat fetch = .ok ⟨.mov, 32, [.reg ⟨32, dst.val, false⟩, .reg ⟨32, src.val, false⟩], (mov32rr dst src).length, none, false, none, false, 0⟩ := by
  unfold mov32rr rexOpt at hf ⊢
  by_cases hr : (decide (src.val ≥ 8) || false || decide (dst.val ≥ 8)) = true
  · simp only [hr, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp)
    have hb1 := hf 1 (by simp)
    have hb2 := hf 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    trjitt_x86_decode
  · simp only [Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, not_or] at hr
    have hfalse : (decide (src.val ≥ 8) || false || decide (dst.val ≥ 8)) = false := by
      simp [hr.1, hr.2]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp)
    have hb1 := hf 1 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    trjitt_x86_decode
    simp [reg_mod8_of_lt8 hr.1, reg_mod8_of_lt8 hr.2]

/-- Universal decode certification for `MOVABS r64, imm64`. -/
theorem decode_mov64ri (feat : Features) (fetch : Nat → Option Byte) (dst : X64Reg) (imm : UInt64)
    (hf : FetchMatches fetch (mov64ri dst imm)) :
    Decode.decode feat fetch = .ok ⟨.mov, 64, [.reg ⟨64, dst.val, false⟩, .imm 64 imm.toNat], 10, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [mov64ri, le64]); have hb1 := hf 1 (by simp [mov64ri, le64])
  have hb2 := hf 2 (by simp [mov64ri, le64]); have hb3 := hf 3 (by simp [mov64ri, le64])
  have hb4 := hf 4 (by simp [mov64ri, le64]); have hb5 := hf 5 (by simp [mov64ri, le64])
  have hb6 := hf 6 (by simp [mov64ri, le64]); have hb7 := hf 7 (by simp [mov64ri, le64])
  have hb8 := hf 8 (by simp [mov64ri, le64]); have hb9 := hf 9 (by simp [mov64ri, le64])
  simp only [mov64ri, le64, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9
  have hopcNat : (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat = 0xB8 + dst.val % 8 := by
    simp [BitVec.toNat_ofNat]; have := Nat.mod_lt dst.val (by omega : 0 < 8); omega
  have hopcNe : (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0x66 ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0x67 ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0xF0 ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0xF2 ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0xF3 ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0x26 ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0x2E ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0x36 ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0x3E ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0x64 ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0x65 ∧
                ¬ (0x40 ≤ (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ∧ (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat < 0x50) := by
    rw [hopcNat]; have := Nat.mod_lt dst.val (by omega : 0 < 8); omega
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) hopcNe
  rw [hopcNat] at hp
  have hle := readLE8_u64 fetch 2 (by omega) imm hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9
  have h1b : oneByte (0xB8 + dst.val % 8) = op .mov [.Z .v, .I .v] := by
    have hlt : dst.val % 8 < 8 := Nat.mod_lt dst.val (by omega)
    match h : dst.val % 8 with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | n + 8 => omega
  have hmod : (0xB8 + dst.val % 8) % 8 = dst.val % 8 := by
    have := Nat.mod_lt dst.val (by omega : 0 < 8); omega
  have hne : 0xB8 + dst.val % 8 ≠ 0x0F ∧ 0xB8 + dst.val % 8 ≠ 0xC4 ∧
             0xB8 + dst.val % 8 ≠ 0xC5 ∧ 0xB8 + dst.val % 8 ≠ 0x62 ∧
             0xB8 + dst.val % 8 ≠ 0xD5 ∧ ¬ (0xD8 ≤ 0xB8 + dst.val % 8 ∧ 0xB8 + dst.val % 8 ≤ 0xDF) := by
    have := Nat.mod_lt dst.val (by omega : 0 < 8); omega
  rw [decode_oneByte feat fetch _ _ _ hp ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1⟩]
  trjitt_x86_decode
  simp [hmod, hne.2.2.2.2.2, reg_recombine_prop]

/-- Universal decode certification for `MOV r64, sign-ext imm32`. -/
theorem decode_mov64ri32 (feat : Features) (fetch : Nat → Option Byte) (dst : X64Reg) (imm : Int32)
    (hf : FetchMatches fetch (mov64ri32 dst imm)) :
    Decode.decode feat fetch = .ok ⟨.mov, 64, [.reg ⟨64, dst.val, false⟩, .imm 64 (Decode.sext 32 64 imm.toUInt32.toNat)], 7, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [mov64ri32, le32i, le32])
  have hb1 := hf 1 (by simp [mov64ri32, le32i, le32])
  have hb2 := hf 2 (by simp [mov64ri32, le32i, le32])
  have hb3 := hf 3 (by simp [mov64ri32, le32i, le32])
  have hb4 := hf 4 (by simp [mov64ri32, le32i, le32])
  have hb5 := hf 5 (by simp [mov64ri32, le32i, le32])
  have hb6 := hf 6 (by simp [mov64ri32, le32i, le32])
  simp only [mov64ri32, le32i, le32, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4 hb5 hb6
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have hle := readLE4_u32 fetch 3 (by omega) imm.toUInt32 hb3 hb4 hb5 hb6
  trjitt_x86_decode

/-- Universal decode certification for `MOV r32, imm32`. -/
theorem decode_mov32ri (feat : Features) (fetch : Nat → Option Byte) (dst : X64Reg) (imm : UInt32)
    (hf : FetchMatches fetch (mov32ri dst imm)) :
    Decode.decode feat fetch = .ok ⟨.mov, 32, [.reg ⟨32, dst.val, false⟩, .imm 32 imm.toNat], (mov32ri dst imm).length, none, false, none, false, 0⟩ := by
  have hopcNat : (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat = 0xB8 + dst.val % 8 := by
    simp [BitVec.toNat_ofNat]; have := Nat.mod_lt dst.val (by omega : 0 < 8); omega
  have hopcNe : (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0x66 ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0x67 ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0xF0 ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0xF2 ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0xF3 ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0x26 ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0x2E ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0x36 ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0x3E ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0x64 ∧
                (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ≠ 0x65 ∧
                ¬ (0x40 ≤ (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat ∧ (BitVec.ofNat 8 (0xB8 + dst.val % 8)).toNat < 0x50) := by
    rw [hopcNat]; have := Nat.mod_lt dst.val (by omega : 0 < 8); omega
  have h1b : oneByte (0xB8 + dst.val % 8) = op .mov [.Z .v, .I .v] := by
    have hlt : dst.val % 8 < 8 := Nat.mod_lt dst.val (by omega)
    match h : dst.val % 8 with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | n + 8 => omega
  have hmod : (0xB8 + dst.val % 8) % 8 = dst.val % 8 := by
    have := Nat.mod_lt dst.val (by omega : 0 < 8); omega
  have hne : 0xB8 + dst.val % 8 ≠ 0x0F ∧ 0xB8 + dst.val % 8 ≠ 0xC4 ∧
             0xB8 + dst.val % 8 ≠ 0xC5 ∧ 0xB8 + dst.val % 8 ≠ 0x62 ∧
             0xB8 + dst.val % 8 ≠ 0xD5 ∧ ¬ (0xD8 ≤ 0xB8 + dst.val % 8 ∧ 0xB8 + dst.val % 8 ≤ 0xDF) := by
    have := Nat.mod_lt dst.val (by omega : 0 < 8); omega
  unfold mov32ri rexOpt at hf ⊢
  by_cases hr : dst.val ≥ 8
  · simp only [hr, decide_true, Bool.false_or, ↓reduceIte, le32, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
    have hb3 := hf 3 (by simp); have hb4 := hf 4 (by simp); have hb5 := hf 5 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4 hb5
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) hopcNe
    rw [hopcNat] at hp
    have hle := readLE4_u32 fetch 2 (by omega) imm hb2 hb3 hb4 hb5
    rw [decode_oneByte feat fetch _ _ _ hp ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1⟩]
    trjitt_x86_decode
    simp [hmod, hne.2.2.2.2.2, show dst.val % 8 + 8 = dst.val by have := dst.isLt; omega]
  · simp only [hr, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, le32, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
    have hb3 := hf 3 (by simp); have hb4 := hf 4 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4
    have hp := prefixes_no_rex_opc fetch _ hb0 hopcNe
    rw [hopcNat] at hp
    have hle := readLE4_u32 fetch 1 (by omega) imm hb1 hb2 hb3 hb4
    rw [decode_oneByte feat fetch _ _ _ hp ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1⟩]
    trjitt_x86_decode
    simp only [hmod, hne.2.2.2.2.2, ↓reduceIte]
    simp [reg_mod8_of_lt8 hr]

/-- Universal decode certification for `MOVSXD r64, r32`. -/
theorem decode_movsxd (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (movsxd dst src)) :
    Decode.decode feat fetch = .ok ⟨.movsxd, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨32, src.val, false⟩], 3, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [movsxd])
  have hb1 := hf 1 (by simp [movsxd])
  have hb2 := hf 2 (by simp [movsxd])
  simp only [movsxd, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

/-- Universal decode certification for `ALU64 r64, r64` (`ADD/OR/AND/SUB/XOR/CMP`). -/
theorem decode_alu64rr (feat : Features) (fetch : Nat → Option Byte) (op : X64AluOp) (dst src : X64Reg)
    (hf : FetchMatches fetch (alu64rr op dst src)) :
    Decode.decode feat fetch = .ok ⟨op.toMn, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨64, src.val, false⟩], 3, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [alu64rr])
  have hb1 := hf 1 (by simp [alu64rr])
  have hb2 := hf 2 (by simp [alu64rr])
  simp only [alu64rr, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
  cases op <;> (
    simp only [X64AluOp.rmRegOpc, X64AluOp.toMn] at hb1 ⊢
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    trjitt_x86_decode)

/-- Universal decode certification for `ALU32 r32, r32` (`ADD/OR/AND/SUB/XOR/CMP`). -/
theorem decode_alu32rr (feat : Features) (fetch : Nat → Option Byte) (op : X64AluOp) (dst src : X64Reg)
    (hf : FetchMatches fetch (alu32rr op dst src)) :
    Decode.decode feat fetch = .ok ⟨op.toMn, 32, [.reg ⟨32, dst.val, false⟩, .reg ⟨32, src.val, false⟩], (alu32rr op dst src).length, none, false, none, false, 0⟩ := by
  unfold alu32rr rexOpt at hf ⊢
  by_cases hr : (decide (src.val ≥ 8) || false || decide (dst.val ≥ 8)) = true
  · simp only [hr, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp)
    have hb1 := hf 1 (by simp)
    have hb2 := hf 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
    cases op <;> (
      simp only [X64AluOp.rmRegOpc, X64AluOp.toMn] at hb1 ⊢
      have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
      trjitt_x86_decode)
  · simp only [Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, not_or] at hr
    have hfalse : (decide (src.val ≥ 8) || false || decide (dst.val ≥ 8)) = false := by
      simp [hr.1, hr.2]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp)
    have hb1 := hf 1 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
    cases op <;> (
      simp only [X64AluOp.rmRegOpc, X64AluOp.toMn] at hb0 ⊢
      have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
      trjitt_x86_decode
      simp [reg_mod8_of_lt8 hr.1, reg_mod8_of_lt8 hr.2])

/-- Universal decode certification for compact `ALU64 r64, imm32` (`0x83` imm8 or `0x81` imm32). -/
theorem decode_alu64ri32 (feat : Features) (fetch : Nat → Option Byte) (op : X64AluOp)
    (dst : X64Reg) (imm : Int32)
    (hf : FetchMatches fetch (alu64ri32 op dst imm)) :
    Decode.decode feat fetch =
      .ok ⟨op.toMn, 64, [.reg ⟨64, dst.val, false⟩, .imm 64 (Decode.sext 32 64 imm.toUInt32.toNat)],
           (alu64ri32 op dst imm).length, none, false, none, false, 0⟩ := by
  unfold alu64ri32 at hf ⊢
  cases h8 : fitsInt8 imm with
  | true =>
    simp only [h8, ↓reduceIte] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp)
    have hb2 := hf 2 (by simp); have hb3 := hf 3 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
    have hsext := fitsInt8_sext_eq imm h8
    simp only [BitVec.toNat_ofNat] at hsext
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    cases op <;> (
      simp only [X64AluOp.grp1Ext, X64AluOp.toMn] at hb2 ⊢
      trjitt_x86_decode
      simp [hsext])
  | false =>
    simp only [h8, Bool.false_eq_true, ↓reduceIte, le32i, le32, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
    have hb3 := hf 3 (by simp); have hb4 := hf 4 (by simp); have hb5 := hf 5 (by simp); have hb6 := hf 6 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4 hb5 hb6
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    have hle := readLE4_u32 fetch 3 (by omega) imm.toUInt32 hb3 hb4 hb5 hb6
    cases op <;> (
      simp only [X64AluOp.grp1Ext, X64AluOp.toMn] at hb2 ⊢
      trjitt_x86_decode)

/-- Universal decode certification for compact `ALU32 r32, imm32` (`0x83` imm8 or `0x81` imm32). -/
theorem decode_alu32ri32 (feat : Features) (fetch : Nat → Option Byte) (op : X64AluOp)
    (dst : X64Reg) (imm : Int32)
    (hf : FetchMatches fetch (alu32ri32 op dst imm)) :
    Decode.decode feat fetch =
      .ok ⟨op.toMn, 32, [.reg ⟨32, dst.val, false⟩, .imm 32 imm.toUInt32.toNat],
           (alu32ri32 op dst imm).length, none, false, none, false, 0⟩ := by
  unfold alu32ri32 rexOpt at hf ⊢
  cases h8 : fitsInt8 imm with
  | true =>
    have hsext := fitsInt8_sext32_eq imm h8
    simp only [BitVec.toNat_ofNat] at hsext
    by_cases hr : dst.val ≥ 8
    · simp only [h8, hr, decide_true, Bool.false_or, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
      have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp)
      have hb2 := hf 2 (by simp); have hb3 := hf 3 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
      have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
      cases op <;> (
        simp only [X64AluOp.grp1Ext, X64AluOp.toMn] at hb2 ⊢
        trjitt_x86_decode
        simp [show dst.val % 8 + 8 = dst.val by have := dst.isLt; omega, hsext])
    · simp only [h8, hr, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hf ⊢
      have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
      have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
      cases op <;> (
        simp only [X64AluOp.grp1Ext, X64AluOp.toMn] at hb1 ⊢
        trjitt_x86_decode
        simp [reg_mod8_of_lt8 hr, hsext])
  | false =>
    by_cases hr : dst.val ≥ 8
    · simp only [h8, hr, decide_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, le32i, le32, List.cons_append, List.nil_append] at hf ⊢
      have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
      have hb3 := hf 3 (by simp); have hb4 := hf 4 (by simp); have hb5 := hf 5 (by simp); have hb6 := hf 6 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4 hb5 hb6
      have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
      have hle := readLE4_u32 fetch 3 (by omega) imm.toUInt32 hb3 hb4 hb5 hb6
      cases op <;> (
        simp only [X64AluOp.grp1Ext, X64AluOp.toMn] at hb2 ⊢
        trjitt_x86_decode
        simp [show dst.val % 8 + 8 = dst.val by have := dst.isLt; omega])
    · simp only [h8, hr, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, le32i, le32, List.cons_append, List.nil_append] at hf ⊢
      have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp)
      have hb2 := hf 2 (by simp); have hb3 := hf 3 (by simp); have hb4 := hf 4 (by simp); have hb5 := hf 5 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4 hb5
      have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
      have hle := readLE4_u32 fetch 2 (by omega) imm.toUInt32 hb2 hb3 hb4 hb5
      cases op <;> (
        simp only [X64AluOp.grp1Ext, X64AluOp.toMn] at hb1 ⊢
        trjitt_x86_decode
        simp [reg_mod8_of_lt8 hr])

/-- Universal decode certification for `TEST r64, r64`. -/
theorem decode_test64rr (feat : Features) (fetch : Nat → Option Byte) (a b : X64Reg)
    (hf : FetchMatches fetch (test64rr a b)) :
    Decode.decode feat fetch = .ok ⟨.test, 64, [.reg ⟨64, a.val, false⟩, .reg ⟨64, b.val, false⟩], 3, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [test64rr]); have hb1 := hf 1 (by simp [test64rr]); have hb2 := hf 2 (by simp [test64rr])
  simp only [test64rr, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

/-- Universal decode certification for `TEST r32, r32`. -/
theorem decode_test32rr (feat : Features) (fetch : Nat → Option Byte) (a b : X64Reg)
    (hf : FetchMatches fetch (test32rr a b)) :
    Decode.decode feat fetch = .ok ⟨.test, 32, [.reg ⟨32, a.val, false⟩, .reg ⟨32, b.val, false⟩], (test32rr a b).length, none, false, none, false, 0⟩ := by
  unfold test32rr rexOpt at hf ⊢
  by_cases hr : (decide (b.val ≥ 8) || false || decide (a.val ≥ 8)) = true
  · simp only [hr, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    trjitt_x86_decode
  · simp only [Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, not_or] at hr
    have hfalse : (decide (b.val ≥ 8) || false || decide (a.val ≥ 8)) = false := by simp [hr.1, hr.2]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    trjitt_x86_decode
    simp [reg_mod8_of_lt8 hr.1, reg_mod8_of_lt8 hr.2]

/-- Universal decode certification for `TEST r64, sign-ext imm32`. -/
theorem decode_test64ri32 (feat : Features) (fetch : Nat → Option Byte) (a : X64Reg) (imm : Int32)
    (hf : FetchMatches fetch (test64ri32 a imm)) :
    Decode.decode feat fetch = .ok ⟨.test, 64, [.reg ⟨64, a.val, false⟩, .imm 64 (Decode.sext 32 64 imm.toUInt32.toNat)], 7, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [test64ri32, le32i, le32]); have hb1 := hf 1 (by simp [test64ri32, le32i, le32])
  have hb2 := hf 2 (by simp [test64ri32, le32i, le32]); have hb3 := hf 3 (by simp [test64ri32, le32i, le32])
  have hb4 := hf 4 (by simp [test64ri32, le32i, le32]); have hb5 := hf 5 (by simp [test64ri32, le32i, le32])
  have hb6 := hf 6 (by simp [test64ri32, le32i, le32])
  simp only [test64ri32, le32i, le32, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4 hb5 hb6
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have hle := readLE4_u32 fetch 3 (by omega) imm.toUInt32 hb3 hb4 hb5 hb6
  trjitt_x86_decode

/-- Universal decode certification for `TEST r32, imm32`. -/
theorem decode_test32ri32 (feat : Features) (fetch : Nat → Option Byte) (a : X64Reg) (imm : UInt32)
    (hf : FetchMatches fetch (test32ri32 a imm)) :
    Decode.decode feat fetch = .ok ⟨.test, 32, [.reg ⟨32, a.val, false⟩, .imm 32 imm.toNat], (test32ri32 a imm).length, none, false, none, false, 0⟩ := by
  unfold test32ri32 rexOpt at hf ⊢
  by_cases hr : a.val ≥ 8
  · simp only [hr, decide_true, Bool.false_or, ↓reduceIte, le32, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
    have hb3 := hf 3 (by simp); have hb4 := hf 4 (by simp); have hb5 := hf 5 (by simp); have hb6 := hf 6 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4 hb5 hb6
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    have hle := readLE4_u32 fetch 3 (by omega) imm hb3 hb4 hb5 hb6
    trjitt_x86_decode
    simp [show a.val % 8 + 8 = a.val by have := a.isLt; omega]
  · simp only [hr, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, le32, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp)
    have hb2 := hf 2 (by simp); have hb3 := hf 3 (by simp); have hb4 := hf 4 (by simp); have hb5 := hf 5 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4 hb5
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    have hle := readLE4_u32 fetch 2 (by omega) imm hb2 hb3 hb4 hb5
    trjitt_x86_decode
    simp [reg_mod8_of_lt8 hr]

/-- Universal decode certification for `NEG r64`. -/
theorem decode_neg64 (feat : Features) (fetch : Nat → Option Byte) (dst : X64Reg)
    (hf : FetchMatches fetch (neg64 dst)) :
    Decode.decode feat fetch = .ok ⟨.neg, 64, [.reg ⟨64, dst.val, false⟩], 3, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [neg64]); have hb1 := hf 1 (by simp [neg64]); have hb2 := hf 2 (by simp [neg64])
  simp only [neg64, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

/-- Universal decode certification for `NEG r32`. -/
theorem decode_neg32 (feat : Features) (fetch : Nat → Option Byte) (dst : X64Reg)
    (hf : FetchMatches fetch (neg32 dst)) :
    Decode.decode feat fetch = .ok ⟨.neg, 32, [.reg ⟨32, dst.val, false⟩], (neg32 dst).length, none, false, none, false, 0⟩ := by
  unfold neg32 rexOpt at hf ⊢
  by_cases hr : dst.val ≥ 8
  · simp only [hr, decide_true, Bool.false_or, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    trjitt_x86_decode
    simp [show dst.val % 8 + 8 = dst.val by have := dst.isLt; omega]
  · simp only [hr, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    trjitt_x86_decode
    simp [reg_mod8_of_lt8 hr]

/-- Universal decode certification for `IMUL r64, r64`. -/
theorem decode_imul64rr (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (imul64rr dst src)) :
    Decode.decode feat fetch = .ok ⟨.imul, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨64, src.val, false⟩], 4, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [imul64rr]); have hb1 := hf 1 (by simp [imul64rr])
  have hb2 := hf 2 (by simp [imul64rr]); have hb3 := hf 3 (by simp [imul64rr])
  simp only [imul64rr, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

/-- Universal decode certification for `IMUL r32, r32`. -/
theorem decode_imul32rr (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (imul32rr dst src)) :
    Decode.decode feat fetch = .ok ⟨.imul, 32, [.reg ⟨32, dst.val, false⟩, .reg ⟨32, src.val, false⟩], (imul32rr dst src).length, none, false, none, false, 0⟩ := by
  unfold imul32rr rexOpt at hf ⊢
  by_cases hr : (decide (dst.val ≥ 8) || false || decide (src.val ≥ 8)) = true
  · simp only [hr, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp)
    have hb2 := hf 2 (by simp); have hb3 := hf 3 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    trjitt_x86_decode
  · simp only [Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, not_or] at hr
    have hfalse : (decide (dst.val ≥ 8) || false || decide (src.val ≥ 8)) = false := by simp [hr.1, hr.2]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    trjitt_x86_decode
    simp [reg_mod8_of_lt8 hr.1, reg_mod8_of_lt8 hr.2]

/-- Universal decode certification for `MUL r64`. -/
theorem decode_mul64 (feat : Features) (fetch : Nat → Option Byte) (src : X64Reg)
    (hf : FetchMatches fetch (mul64 src)) :
    Decode.decode feat fetch = .ok ⟨.mul, 64, [.reg ⟨64, src.val, false⟩], 3, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [mul64]); have hb1 := hf 1 (by simp [mul64]); have hb2 := hf 2 (by simp [mul64])
  simp only [mul64, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

/-- Universal decode certification for 1-operand signed `IMUL r64`. -/
theorem decode_imul64Wide (feat : Features) (fetch : Nat → Option Byte) (src : X64Reg)
    (hf : FetchMatches fetch (imul64Wide src)) :
    Decode.decode feat fetch = .ok ⟨.imul, 64, [.reg ⟨64, src.val, false⟩], 3, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [imul64Wide]); have hb1 := hf 1 (by simp [imul64Wide]); have hb2 := hf 2 (by simp [imul64Wide])
  simp only [imul64Wide, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

/-- Universal decode certification for `DIV r64`. -/
theorem decode_div64 (feat : Features) (fetch : Nat → Option Byte) (src : X64Reg)
    (hf : FetchMatches fetch (div64 src)) :
    Decode.decode feat fetch = .ok ⟨.div, 64, [.reg ⟨64, src.val, false⟩], 3, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [div64]); have hb1 := hf 1 (by simp [div64]); have hb2 := hf 2 (by simp [div64])
  simp only [div64, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

/-- Universal decode certification for `IDIV r64`. -/
theorem decode_idiv64 (feat : Features) (fetch : Nat → Option Byte) (src : X64Reg)
    (hf : FetchMatches fetch (idiv64 src)) :
    Decode.decode feat fetch = .ok ⟨.idiv, 64, [.reg ⟨64, src.val, false⟩], 3, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [idiv64]); have hb1 := hf 1 (by simp [idiv64]); have hb2 := hf 2 (by simp [idiv64])
  simp only [idiv64, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

/-- Universal decode certification for `DIV r32`. -/
theorem decode_div32 (feat : Features) (fetch : Nat → Option Byte) (src : X64Reg)
    (hf : FetchMatches fetch (div32 src)) :
    Decode.decode feat fetch = .ok ⟨.div, 32, [.reg ⟨32, src.val, false⟩], (div32 src).length, none, false, none, false, 0⟩ := by
  unfold div32 rexOpt at hf ⊢
  by_cases hr : src.val ≥ 8
  · simp only [hr, decide_true, Bool.false_or, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    trjitt_x86_decode
    simp [show src.val % 8 + 8 = src.val by have := src.isLt; omega]
  · simp only [hr, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    trjitt_x86_decode
    simp [reg_mod8_of_lt8 hr]

/-- Universal decode certification for `IDIV r32`. -/
theorem decode_idiv32 (feat : Features) (fetch : Nat → Option Byte) (src : X64Reg)
    (hf : FetchMatches fetch (idiv32 src)) :
    Decode.decode feat fetch = .ok ⟨.idiv, 32, [.reg ⟨32, src.val, false⟩], (idiv32 src).length, none, false, none, false, 0⟩ := by
  unfold idiv32 rexOpt at hf ⊢
  by_cases hr : src.val ≥ 8
  · simp only [hr, decide_true, Bool.false_or, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    trjitt_x86_decode
    simp [show src.val % 8 + 8 = src.val by have := src.isLt; omega]
  · simp only [hr, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    trjitt_x86_decode
    simp [reg_mod8_of_lt8 hr]

/-- Universal decode certification for `CQO` (`48 99`). -/
theorem decode_cqo (feat : Features) (fetch : Nat → Option Byte) (hf : FetchMatches fetch cqo) :
    Decode.decode feat fetch = .ok ⟨.cwd, 64, [], 2, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [cqo]); have hb1 := hf 1 (by simp [cqo])
  simp only [cqo, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (by decide) (by decide)
  trjitt_x86_decode

/-- Universal decode certification for `CDQ` (`99`). -/
theorem decode_cdq (feat : Features) (fetch : Nat → Option Byte) (hf : FetchMatches fetch cdq) :
    Decode.decode feat fetch = .ok ⟨.cwd, 32, [], 1, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [cdq])
  simp only [cdq, List.getElem_cons_zero] at hb0
  have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
  trjitt_x86_decode

/-- Universal decode certification for `SHIFT64 r64, cl`. -/
theorem decode_shift64cl (feat : Features) (fetch : Nat → Option Byte) (op : X64ShiftOp) (dst : X64Reg)
    (hf : FetchMatches fetch (shift64cl op dst)) :
    Decode.decode feat fetch = .ok ⟨op.toMn, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨8, 1, false⟩], 3, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [shift64cl]); have hb1 := hf 1 (by simp [shift64cl]); have hb2 := hf 2 (by simp [shift64cl])
  simp only [shift64cl, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  cases op <;> (
    simp only [X64ShiftOp.grp2Ext, X64ShiftOp.toMn] at hb2 ⊢
    trjitt_x86_decode)

/-- Universal decode certification for `SHIFT32 r32, cl`. -/
theorem decode_shift32cl (feat : Features) (fetch : Nat → Option Byte) (op : X64ShiftOp) (dst : X64Reg)
    (hf : FetchMatches fetch (shift32cl op dst)) :
    Decode.decode feat fetch = .ok ⟨op.toMn, 32, [.reg ⟨32, dst.val, false⟩, .reg ⟨8, 1, false⟩], (shift32cl op dst).length, none, false, none, false, 0⟩ := by
  unfold shift32cl rexOpt at hf ⊢
  by_cases hr : dst.val ≥ 8
  · simp only [hr, decide_true, Bool.false_or, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    cases op <;> (
      simp only [X64ShiftOp.grp2Ext, X64ShiftOp.toMn] at hb2 ⊢
      trjitt_x86_decode
      simp [show dst.val % 8 + 8 = dst.val by have := dst.isLt; omega])
  · simp only [hr, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    cases op <;> (
      simp only [X64ShiftOp.grp2Ext, X64ShiftOp.toMn] at hb1 ⊢
      trjitt_x86_decode
      simp [reg_mod8_of_lt8 hr])

/-- Universal decode certification for `SHIFT64 r64, imm8`. -/
theorem decode_shift64imm (feat : Features) (fetch : Nat → Option Byte) (op : X64ShiftOp)
    (dst : X64Reg) (imm : UInt8)
    (hf : FetchMatches fetch (shift64imm op dst imm)) :
    Decode.decode feat fetch = .ok ⟨op.toMn, 64, [.reg ⟨64, dst.val, false⟩, .imm 8 imm.toNat], 4, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [shift64imm]); have hb1 := hf 1 (by simp [shift64imm])
  have hb2 := hf 2 (by simp [shift64imm]); have hb3 := hf 3 (by simp [shift64imm])
  simp only [shift64imm, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have himm : (BitVec.ofNat 8 imm.toNat).toNat = imm.toNat := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  cases op <;> (
    simp only [X64ShiftOp.grp2Ext, X64ShiftOp.toMn] at hb2 ⊢
    trjitt_x86_decode
    simp [himm])

/-- Universal decode certification for `SHIFT32 r32, imm8`. -/
theorem decode_shift32imm (feat : Features) (fetch : Nat → Option Byte) (op : X64ShiftOp)
    (dst : X64Reg) (imm : UInt8)
    (hf : FetchMatches fetch (shift32imm op dst imm)) :
    Decode.decode feat fetch = .ok ⟨op.toMn, 32, [.reg ⟨32, dst.val, false⟩, .imm 8 imm.toNat], (shift32imm op dst imm).length, none, false, none, false, 0⟩ := by
  have himm : (BitVec.ofNat 8 imm.toNat).toNat = imm.toNat := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  unfold shift32imm rexOpt at hf ⊢
  by_cases hr : dst.val ≥ 8
  · simp only [hr, decide_true, Bool.false_or, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp); have hb3 := hf 3 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    cases op <;> (
      simp only [X64ShiftOp.grp2Ext, X64ShiftOp.toMn] at hb2 ⊢
      trjitt_x86_decode
      simp [show dst.val % 8 + 8 = dst.val by have := dst.isLt; omega, himm])
  · simp only [hr, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    cases op <;> (
      simp only [X64ShiftOp.grp2Ext, X64ShiftOp.toMn] at hb1 ⊢
      trjitt_x86_decode
      simp [reg_mod8_of_lt8 hr, himm])

/-- Universal decode certification for `ROR r16, imm8` (`66 REX C1 /1 ib`). -/
theorem decode_ror16imm (feat : Features) (fetch : Nat → Option Byte) (dst : X64Reg) (imm : UInt8)
    (hf : FetchMatches fetch (ror16imm dst imm)) :
    Decode.decode feat fetch = .ok ⟨.ror, 16, [.reg ⟨16, dst.val, false⟩, .imm 8 imm.toNat], 5, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [ror16imm]); have hb1 := hf 1 (by simp [ror16imm])
  have hb2 := hf 2 (by simp [ror16imm]); have hb3 := hf 3 (by simp [ror16imm]); have hb4 := hf 4 (by simp [ror16imm])
  simp only [ror16imm, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4
  have hp := prefixes_66_rex_opc fetch _ _ hb0 hb1 hb2 (rexByte_bounds _ _ _ _) (by decide)
  have himm : (BitVec.ofNat 8 imm.toNat).toNat = imm.toNat := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  trjitt_x86_decode
  simp [himm]

/-- Universal decode certification for `BSWAP r64` (`REX.W 0F C8+rd`). -/
theorem decode_bswap64 (feat : Features) (fetch : Nat → Option Byte) (dst : X64Reg)
    (hf : FetchMatches fetch (bswap64 dst)) :
    Decode.decode feat fetch = .ok ⟨.bswap, 64, [.reg ⟨64, dst.val, false⟩], 3, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [bswap64]); have hb1 := hf 1 (by simp [bswap64]); have hb2 := hf 2 (by simp [bswap64])
  simp only [bswap64, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have hopc : (BitVec.ofNat 8 (0xC8 + dst.val % 8)).toNat = 0xC8 + dst.val % 8 := by
    simp [BitVec.toNat_ofNat]; have := Nat.mod_lt dst.val (by omega : 0 < 8); omega
  have h2b : twoByte (0xC8 + dst.val % 8) = op .bswap [.Z .v] := by
    have hlt : dst.val % 8 < 8 := Nat.mod_lt dst.val (by omega)
    match h : dst.val % 8 with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | n + 8 => omega
  have hne : 0xC8 + dst.val % 8 ≠ 0x38 ∧ 0xC8 + dst.val % 8 ≠ 0x3A := by
    have := Nat.mod_lt dst.val (by omega : 0 < 8); omega
  have hmod : (0xC8 + dst.val % 8) % 8 = dst.val % 8 := by
    have := Nat.mod_lt dst.val (by omega : 0 < 8); omega
  rw [show (0x0F#8 : Byte).toNat = 0x0F by decide] at hp
  rw [decode_twoByte feat fetch _ 2 _ hp (by omega) hb2 (by rw [hopc]; exact hne)]
  rw [hopc]
  trjitt_x86_decode
  simp [hmod, reg_recombine_prop]

/-- Universal decode certification for `BSWAP r32` (`[REX] 0F C8+rd`). -/
theorem decode_bswap32 (feat : Features) (fetch : Nat → Option Byte) (dst : X64Reg)
    (hf : FetchMatches fetch (bswap32 dst)) :
    Decode.decode feat fetch = .ok ⟨.bswap, 32, [.reg ⟨32, dst.val, false⟩], (bswap32 dst).length, none, false, none, false, 0⟩ := by
  have hopc : (BitVec.ofNat 8 (0xC8 + dst.val % 8)).toNat = 0xC8 + dst.val % 8 := by
    simp [BitVec.toNat_ofNat]; have := Nat.mod_lt dst.val (by omega : 0 < 8); omega
  have h2b : twoByte (0xC8 + dst.val % 8) = op .bswap [.Z .v] := by
    have hlt : dst.val % 8 < 8 := Nat.mod_lt dst.val (by omega)
    match h : dst.val % 8 with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | n + 8 => omega
  have hne : 0xC8 + dst.val % 8 ≠ 0x38 ∧ 0xC8 + dst.val % 8 ≠ 0x3A := by
    have := Nat.mod_lt dst.val (by omega : 0 < 8); omega
  have hmod : (0xC8 + dst.val % 8) % 8 = dst.val % 8 := by
    have := Nat.mod_lt dst.val (by omega : 0 < 8); omega
  unfold bswap32 rexOpt at hf ⊢
  by_cases hr : dst.val ≥ 8
  · simp only [hr, decide_true, Bool.false_or, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    rw [show (0x0F#8 : Byte).toNat = 0x0F by decide] at hp
    rw [decode_twoByte feat fetch _ 2 _ hp (by omega) hb2 (by rw [hopc]; exact hne)]
    rw [hopc]
    trjitt_x86_decode
    simp [hmod, show dst.val % 8 + 8 = dst.val by have := dst.isLt; omega]
  · simp only [hr, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    rw [show (0x0F#8 : Byte).toNat = 0x0F by decide] at hp
    rw [decode_twoByte feat fetch _ 1 _ hp (by omega) hb1 (by rw [hopc]; exact hne)]
    rw [hopc]
    trjitt_x86_decode
    rw [hmod, reg_mod8_of_lt8 hr]
    rfl

/-- Universal decode certification for `JMP rel8` (`EB cb`). -/
theorem decode_jmpRel8 (feat : Features) (fetch : Nat → Option Byte) (off : Int8)
    (hf : FetchMatches fetch (jmpRel8 off)) :
    Decode.decode feat fetch = .ok ⟨.jmp, 64, [.rel (Decode.sext 8 64 off.toUInt8.toNat)], 2, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [jmpRel8]); have hb1 := hf 1 (by simp [jmpRel8])
  simp only [jmpRel8, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
  have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
  have hoff : (BitVec.ofNat 8 off.toUInt8.toNat).toNat = off.toUInt8.toNat := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt off.toUInt8.toBitVec.isLt]; rfl
  trjitt_x86_decode
  simp [hoff]

/-- Universal decode certification for `JMP rel32` (`E9 cd`). -/
theorem decode_jmpRel32 (feat : Features) (fetch : Nat → Option Byte) (off : Int32)
    (hf : FetchMatches fetch (jmpRel32 off)) :
    Decode.decode feat fetch = .ok ⟨.jmp, 64, [.rel (Decode.sext 32 64 off.toUInt32.toNat)], 5, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [jmpRel32, le32i, le32]); have hb1 := hf 1 (by simp [jmpRel32, le32i, le32])
  have hb2 := hf 2 (by simp [jmpRel32, le32i, le32]); have hb3 := hf 3 (by simp [jmpRel32, le32i, le32])
  have hb4 := hf 4 (by simp [jmpRel32, le32i, le32])
  simp only [jmpRel32, le32i, le32, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4
  have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
  have hle := readLE4_u32 fetch 1 (by omega) off.toUInt32 hb1 hb2 hb3 hb4
  trjitt_x86_decode

/-- Universal decode certification for `Jcc rel8` (`70+cc cb`). -/
theorem decode_jccRel8 (feat : Features) (fetch : Nat → Option Byte) (cc : X64Cond) (off : Int8)
    (hf : FetchMatches fetch (jccRel8 cc off)) :
    Decode.decode feat fetch = .ok ⟨.jcc cc.code, 64, [.rel (Decode.sext 8 64 off.toUInt8.toNat)], 2, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [jccRel8]); have hb1 := hf 1 (by simp [jccRel8])
  simp only [jccRel8, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
  have hoff : (BitVec.ofNat 8 off.toUInt8.toNat).toNat = off.toUInt8.toNat := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt off.toUInt8.toBitVec.isLt]; rfl
  cases cc <;> (
    simp only [X64Cond.code] at hb0 ⊢
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    trjitt_x86_decode
    simp [hoff])

/-- Universal decode certification for `Jcc rel32` (`0F 80+cc cd`). -/
theorem decode_jccRel32 (feat : Features) (fetch : Nat → Option Byte) (cc : X64Cond) (off : Int32)
    (hf : FetchMatches fetch (jccRel32 cc off)) :
    Decode.decode feat fetch = .ok ⟨.jcc cc.code, 64, [.rel (Decode.sext 32 64 off.toUInt32.toNat)], 6, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [jccRel32, le32i, le32]); have hb1 := hf 1 (by simp [jccRel32, le32i, le32])
  have hb2 := hf 2 (by simp [jccRel32, le32i, le32]); have hb3 := hf 3 (by simp [jccRel32, le32i, le32])
  have hb4 := hf 4 (by simp [jccRel32, le32i, le32]); have hb5 := hf 5 (by simp [jccRel32, le32i, le32])
  simp only [jccRel32, le32i, le32, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4 hb5
  have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
  have hle := readLE4_u32 fetch 2 (by omega) off.toUInt32 hb2 hb3 hb4 hb5
  cases cc <;> (
    simp only [X64Cond.code] at hb1 ⊢
    trjitt_x86_decode)

/-- Universal decode certification for `CALL rel32` (`E8 cd`). -/
theorem decode_callRel32 (feat : Features) (fetch : Nat → Option Byte) (off : Int32)
    (hf : FetchMatches fetch (callRel32 off)) :
    Decode.decode feat fetch = .ok ⟨.call, 64, [.rel (Decode.sext 32 64 off.toUInt32.toNat)], 5, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [callRel32, le32i, le32]); have hb1 := hf 1 (by simp [callRel32, le32i, le32])
  have hb2 := hf 2 (by simp [callRel32, le32i, le32]); have hb3 := hf 3 (by simp [callRel32, le32i, le32])
  have hb4 := hf 4 (by simp [callRel32, le32i, le32])
  simp only [callRel32, le32i, le32, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4
  have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
  have hle := readLE4_u32 fetch 1 (by omega) off.toUInt32 hb1 hb2 hb3 hb4
  trjitt_x86_decode

/-- Universal decode certification for `RET` (`C3`). -/
theorem decode_ret (feat : Features) (fetch : Nat → Option Byte) (hf : FetchMatches fetch ret) :
    Decode.decode feat fetch = .ok ⟨.ret, 64, [], 1, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [ret])
  simp only [ret, List.getElem_cons_zero] at hb0
  have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
  trjitt_x86_decode

/-- Universal decode certification for `NOP` (`90`). -/
theorem decode_nop (feat : Features) (fetch : Nat → Option Byte) (hf : FetchMatches fetch nop) :
    Decode.decode feat fetch = .ok ⟨.nop, 32, [], 1, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [nop])
  simp only [nop, List.getElem_cons_zero] at hb0
  have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
  trjitt_x86_decode

theorem encodeMemRM_len_le (regField : Nat) (base : X64Reg) (disp : Int32) :
    1 ≤ (encodeMemRM regField base disp).length ∧ (encodeMemRM regField base disp).length ≤ 6 := by
  unfold encodeMemRM le32i le32
  split <;> (try split) <;> (try split) <;> simp

/-- Universal certification of `encodeMemRM` (`disp0` / `disp8` / `disp32` + SIB for `rsp`/`r12` +
    `disp8=0` for `rbp`/`r13`) against `ZellicX86.Decode.decodeRM`! -/
theorem decodeRM_encodeMemRM (fetch : Nat → Option Byte) (p : Pfx) (pos regField : Nat)
    (base : X64Reg) (disp : Int32)
    (hp_seg : p.seg = none) (hp_asz : p.asz = false) (hp_x : p.x = 0)
    (hp_b : p.b = if base.val ≥ 8 then 8 else 0)
    (hpos : pos + (encodeMemRM regField base disp).length ≤ 15)
    (hf : ∀ i (hi : i < (encodeMemRM regField base disp).length),
      fetch (pos + i) = some (encodeMemRM regField base disp)[i]) :
    let m := ((encodeMemRM regField base disp)[0]'(by
      have := (encodeMemRM_len_le regField base disp).1; omega)).toNat
    Decode.decodeRM p 1 m false fetch (pos + 1) =
      .ok (.mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 0⟩,
           pos + (encodeMemRM regField base disp).length) ∧
    (m / 8) % 8 = regField % 8 := by
  have hbase_rec : base.val % 8 + p.b = base.val := by
    rw [hp_b]; have := base.isLt; by_cases h : base.val ≥ 8 <;> simp [h] <;> omega
  unfold encodeMemRM at hpos hf ⊢
  by_cases h0 : (disp == 0 && base.val % 8 != 5) = true
  · have hdisp0 : disp = 0 := by simp [Bool.and_eq_true, beq_iff_eq] at h0; exact h0.1
    have hne5 : base.val % 8 ≠ 5 := by simp [Bool.and_eq_true, bne_iff_ne] at h0; exact h0.2
    have hsext0 : Decode.sext 32 64 disp.toUInt32.toNat = 0 := by subst hdisp0; decide
    by_cases h4 : base.val % 8 == 4
    · have h4' : base.val % 8 = 4 := beq_iff_eq.mp h4
      simp only [h0, h4, ↓reduceIte] at hpos hf ⊢
      have hb1 := hf 1 (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hb1
      have hm_div : (modrmByte 0 regField base.val).toNat / 64 = 0 := modrm_div64 0 regField base.val (by omega)
      have hm_rm  : (modrmByte 0 regField base.val).toNat % 8 = 4 := by rw [modrm_rm 0 regField base.val (by omega), h4']
      have hm_reg : ((modrmByte 0 regField base.val).toNat / 8) % 8 = regField % 8 := modrm_reg 0 regField base.val (by omega)
      have hm_lt  : (modrmByte 0 regField base.val).toNat < 64 := by omega
      refine ⟨?_, hm_reg⟩
      dsimp only [Decode.decodeRM]
      simp +decide only [List.getElem_cons_zero, hm_div, hm_rm, hm_lt, ↓reduceIte, D_bind_eval, D_pure, D_bind_pure,
                 Decode.next, show pos + 1 < 15 by simp at hpos; omega, hb1,
                 show (0x24#8 : Byte).toNat = 36 by decide, hp_x, hp_seg, hp_asz, hsext0,
                 show 4 + p.b = base.val by rw [← h4']; exact hbase_rec,
                 List.length_cons, List.length_nil]
    · have hne4 : base.val % 8 ≠ 4 := by simpa using h4
      simp only [h0, h4, Bool.false_eq_true, ↓reduceIte] at hpos hf ⊢
      have hm_div : (modrmByte 0 regField base.val).toNat / 64 = 0 := modrm_div64 0 regField base.val (by omega)
      have hm_rm  : (modrmByte 0 regField base.val).toNat % 8 = base.val % 8 := modrm_rm 0 regField base.val (by omega)
      have hm_reg : ((modrmByte 0 regField base.val).toNat / 8) % 8 = regField % 8 := modrm_reg 0 regField base.val (by omega)
      refine ⟨?_, hm_reg⟩
      dsimp only [Decode.decodeRM]
      simp +decide only [List.getElem_cons_zero, hm_div, hm_rm, hne4, hne5, false_and, ↓reduceIte,
                 D_bind_eval, D_pure, D_bind_pure, hp_seg, hp_asz, hsext0, hbase_rec,
                 List.length_cons, List.length_nil]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hpos hf ⊢
    by_cases h8 : fitsInt8 disp = true
    · have hsext8 := fitsInt8_sext_eq disp h8
      have hmod64 : Decode.sext 8 64 (BitVec.ofNat 8 disp.toUInt32.toNat).toNat * 1 % 2 ^ 64 =
          Decode.sext 32 64 disp.toUInt32.toNat := by
        rw [Nat.mul_one, hsext8]
        have hlt32 : disp.toUInt32.toNat < 2 ^ 32 := disp.toUInt32.toBitVec.isLt
        unfold Decode.sext; split <;> exact Nat.mod_eq_of_lt (by omega)
      by_cases h4 : base.val % 8 == 4
      · have h4' : base.val % 8 = 4 := beq_iff_eq.mp h4
        simp only [h8, h4, ↓reduceIte, List.cons_append, List.nil_append] at hpos hf ⊢
        have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hb1 hb2
        have hm_div : (modrmByte 1 regField base.val).toNat / 64 = 1 := modrm_div64 1 regField base.val (by omega)
        have hm_rm  : (modrmByte 1 regField base.val).toNat % 8 = 4 := by rw [modrm_rm 1 regField base.val (by omega), h4']
        have hm_reg : ((modrmByte 1 regField base.val).toNat / 8) % 8 = regField % 8 := modrm_reg 1 regField base.val (by omega)
        have hm_nlt : ¬ ((modrmByte 1 regField base.val).toNat < 64) := by omega
        refine ⟨?_, hm_reg⟩
        dsimp only [Decode.decodeRM]
        simp +decide only [List.getElem_cons_zero, hm_div, hm_rm, hm_nlt, and_false, ↓reduceIte, D_bind_eval, D_pure, D_bind_pure,
                   Decode.next, show pos + 1 < 15 by simp at hpos; omega,
                   show pos + 1 + 1 < 15 by simp at hpos; omega,
                   hb1, show pos + 1 + 1 = pos + 2 by omega, hb2,
                   show (0x24#8 : Byte).toNat = 36 by decide, hp_x, hp_seg, hp_asz, hmod64,
                   show 4 + p.b = base.val by rw [← h4']; exact hbase_rec,
                   List.length_cons, List.length_nil]
      · have hne4 : base.val % 8 ≠ 4 := by simpa using h4
        simp only [h8, h4, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at hpos hf ⊢
        have hb1 := hf 1 (by simp)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hb1
        have hm_div : (modrmByte 1 regField base.val).toNat / 64 = 1 := modrm_div64 1 regField base.val (by omega)
        have hm_rm  : (modrmByte 1 regField base.val).toNat % 8 = base.val % 8 := modrm_rm 1 regField base.val (by omega)
        have hm_reg : ((modrmByte 1 regField base.val).toNat / 8) % 8 = regField % 8 := modrm_reg 1 regField base.val (by omega)
        have hm_nlt : ¬ ((modrmByte 1 regField base.val).toNat < 64) := by omega
        refine ⟨?_, hm_reg⟩
        dsimp only [Decode.decodeRM]
        simp +decide only [List.getElem_cons_zero, hm_div, hm_rm, hm_nlt, hne4, and_false, ↓reduceIte, D_bind_eval, D_pure, D_bind_pure,
                   Decode.next, show pos + 1 < 15 by simp at hpos; omega, hb1, hp_seg, hp_asz, hmod64, hbase_rec,
                   show pos + 1 + 1 = pos + 2 by omega, List.length_cons, List.length_nil]
    · simp only [h8, Bool.false_eq_true, ↓reduceIte] at hpos hf ⊢
      by_cases h4 : base.val % 8 == 4
      · have h4' : base.val % 8 = 4 := beq_iff_eq.mp h4
        simp only [h4, ↓reduceIte, le32i, le32, List.cons_append, List.nil_append] at hpos hf ⊢
        have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp); have hb3 := hf 3 (by simp)
        have hb4 := hf 4 (by simp); have hb5 := hf 5 (by simp)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hb1 hb2 hb3 hb4 hb5
        have hle := readLE4_u32 fetch (pos + 2) (by simp at hpos; omega) disp.toUInt32 hb2
          (by simpa [Nat.add_assoc] using hb3) (by simpa [Nat.add_assoc] using hb4) (by simpa [Nat.add_assoc] using hb5)
        have hm_div : (modrmByte 2 regField base.val).toNat / 64 = 2 := modrm_div64 2 regField base.val (by omega)
        have hm_rm  : (modrmByte 2 regField base.val).toNat % 8 = 4 := by rw [modrm_rm 2 regField base.val (by omega), h4']
        have hm_reg : ((modrmByte 2 regField base.val).toNat / 8) % 8 = regField % 8 := modrm_reg 2 regField base.val (by omega)
        have hm_nlt : ¬ ((modrmByte 2 regField base.val).toNat < 64) := by omega
        refine ⟨?_, hm_reg⟩
        dsimp only [Decode.decodeRM]
        simp +decide only [List.getElem_cons_zero, hm_div, hm_rm, hm_nlt, and_false, true_or, ↓reduceIte, D_bind_eval, D_pure, D_bind_pure,
                   Decode.next, show pos + 1 < 15 by simp at hpos; omega, hb1,
                   show (0x24#8 : Byte).toNat = 36 by decide, hp_x, hp_seg, hp_asz,
                   show pos + 1 + 1 = pos + 2 by omega, hle,
                   show 4 + p.b = base.val by rw [← h4']; exact hbase_rec,
                   List.length_cons, List.length_nil]
      · have hne4 : base.val % 8 ≠ 4 := by simpa using h4
        simp only [h4, Bool.false_eq_true, ↓reduceIte, le32i, le32, List.cons_append, List.nil_append] at hpos hf ⊢
        have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
        have hb3 := hf 3 (by simp); have hb4 := hf 4 (by simp)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hb1 hb2 hb3 hb4
        have hle := readLE4_u32 fetch (pos + 1) (by simp at hpos; omega) disp.toUInt32 hb1
          (by simpa [Nat.add_assoc] using hb2) (by simpa [Nat.add_assoc] using hb3) (by simpa [Nat.add_assoc] using hb4)
        have hm_div : (modrmByte 2 regField base.val).toNat / 64 = 2 := modrm_div64 2 regField base.val (by omega)
        have hm_rm  : (modrmByte 2 regField base.val).toNat % 8 = base.val % 8 := modrm_rm 2 regField base.val (by omega)
        have hm_reg : ((modrmByte 2 regField base.val).toNat / 8) % 8 = regField % 8 := modrm_reg 2 regField base.val (by omega)
        have hm_nlt : ¬ ((modrmByte 2 regField base.val).toNat < 64) := by omega
        refine ⟨?_, hm_reg⟩
        dsimp only [Decode.decodeRM]
        simp +decide only [List.getElem_cons_zero, hm_div, hm_rm, hm_nlt, hne4, and_false, ↓reduceIte, D_bind_eval, D_pure, D_bind_pure,
                   hp_seg, hp_asz, hle, hbase_rec, List.length_cons, List.length_nil]

/-- Universal decode certification for compact `MOV r64, [base + disp]` (`disp0`/`disp8`/`disp32`). -/
theorem decode_mov64rm (feat : Features) (fetch : Nat → Option Byte) (dst base : X64Reg) (disp : Int32)
    (hf : FetchMatches fetch (mov64rm dst base disp)) :
    Decode.decode feat fetch =
      .ok ⟨.mov, 64,
           [.reg ⟨64, dst.val, false⟩,
            .mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 64⟩],
           (mov64rm dst base disp).length, none, false, none, false, 0⟩ := by
  have hlen := encodeMemRM_len_le dst.val base disp
  have hmlen : (mov64rm dst base disp).length = 2 + (encodeMemRM dst.val base disp).length := by
    simp [mov64rm]; omega
  have hb0 := hf 0 (by omega)
  have hb1 := hf 1 (by omega)
  simp only [mov64rm, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
  have hrm_f : ∀ i (hi : i < (encodeMemRM dst.val base disp).length),
      fetch (2 + i) = some (encodeMemRM dst.val base disp)[i] := by
    intro i hi
    have h2 := hf (i + 2) (by omega)
    simpa [mov64rm, Nat.add_comm] using h2
  have hb2 := hrm_f 0 (by omega)
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch { rex := (rexByte true (dst.val ≥ 8) false (base.val ≥ 8)).toNat }
    2 dst.val base disp rfl rfl (by simp [pfx_x_rexByte]) (by simp [pfx_b_rexByte]) (by omega) hrm_f
  trjitt_x86_decode
  simp [hreg, hmlen, reg_recombine_prop, D_pure]

/-- Universal decode certification for compact `MOV [base + disp], r64` (`disp0`/`disp8`/`disp32`). -/
theorem decode_mov64mr (feat : Features) (fetch : Nat → Option Byte) (base : X64Reg) (disp : Int32) (src : X64Reg)
    (hf : FetchMatches fetch (mov64mr base disp src)) :
    Decode.decode feat fetch =
      .ok ⟨.mov, 64,
           [.mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 64⟩,
            .reg ⟨64, src.val, false⟩],
           (mov64mr base disp src).length, none, false, none, false, 0⟩ := by
  have hlen := encodeMemRM_len_le src.val base disp
  have hmlen : (mov64mr base disp src).length = 2 + (encodeMemRM src.val base disp).length := by
    simp [mov64mr]; omega
  have hb0 := hf 0 (by omega)
  have hb1 := hf 1 (by omega)
  simp only [mov64mr, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
  have hrm_f : ∀ i (hi : i < (encodeMemRM src.val base disp).length),
      fetch (2 + i) = some (encodeMemRM src.val base disp)[i] := by
    intro i hi
    have h2 := hf (i + 2) (by omega)
    simpa [mov64mr, Nat.add_comm] using h2
  have hb2 := hrm_f 0 (by omega)
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch { rex := (rexByte true (src.val ≥ 8) false (base.val ≥ 8)).toNat }
    2 src.val base disp rfl rfl (by simp [pfx_x_rexByte]) (by simp [pfx_b_rexByte]) (by omega) hrm_f
  trjitt_x86_decode
  simp [hreg, hmlen, reg_recombine_prop, D_pure]

/-- Universal decode certification for `MOV r32, [base + disp]` (`disp0`/`disp8`/`disp32`). -/
theorem decode_mov32rm (feat : Features) (fetch : Nat → Option Byte) (dst base : X64Reg) (disp : Int32)
    (hf : FetchMatches fetch (mov32rm dst base disp)) :
    Decode.decode feat fetch =
      .ok ⟨.mov, 32,
           [.reg ⟨32, dst.val, false⟩,
            .mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 32⟩],
           (mov32rm dst base disp).length, none, false, none, false, 0⟩ := by
  have hlen := encodeMemRM_len_le dst.val base disp
  unfold mov32rm rexOpt at hf ⊢
  by_cases hr : (decide (dst.val ≥ 8) || false || decide (base.val ≥ 8)) = true
  · simp only [hr, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hmlen : (rexByte false (dst.val ≥ 8) false (base.val ≥ 8) :: 0x8B#8 :: encodeMemRM dst.val base disp).length =
        2 + (encodeMemRM dst.val base disp).length := by simp; omega
    have hb0 := hf 0 (by omega); have hb1 := hf 1 (by omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
    have hrm_f : ∀ i (hi : i < (encodeMemRM dst.val base disp).length),
        fetch (2 + i) = some (encodeMemRM dst.val base disp)[i] := by
      intro i hi; have h2 := hf (i + 2) (by omega); simpa [Nat.add_comm] using h2
    have hb2 := hrm_f 0 (by omega)
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch { rex := (rexByte false (dst.val ≥ 8) false (base.val ≥ 8)).toNat }
      2 dst.val base disp rfl rfl (by simp [pfx_x_rexByte]) (by simp [pfx_b_rexByte]) (by omega) hrm_f
    trjitt_x86_decode
    simp [hreg, reg_recombine_prop]; omega
  · simp only [Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, not_or] at hr
    have hfalse : (decide (dst.val ≥ 8) || false || decide (base.val ≥ 8)) = false := by simp [hr.1, hr.2]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append] at hf ⊢
    have hmlen : (0x8B#8 :: encodeMemRM dst.val base disp).length =
        1 + (encodeMemRM dst.val base disp).length := by simp; omega
    have hb0 := hf 0 (by omega)
    simp only [List.getElem_cons_zero] at hb0
    have hrm_f : ∀ i (hi : i < (encodeMemRM dst.val base disp).length),
        fetch (1 + i) = some (encodeMemRM dst.val base disp)[i] := by
      intro i hi; have h2 := hf (i + 1) (by omega); simpa [Nat.add_comm] using h2
    have hb1 := hrm_f 0 (by omega)
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch {} 1 dst.val base disp rfl rfl (by simp [Pfx.x])
      (by simp [Pfx.b, hr.2]) (by omega) hrm_f
    trjitt_x86_decode
    simp [hreg, reg_mod8_of_lt8 hr.1]; omega

/-- Universal decode certification for `MOVZX r32, byte [base + disp]`. -/
theorem decode_movzx8rm (feat : Features) (fetch : Nat → Option Byte) (dst base : X64Reg) (disp : Int32)
    (hf : FetchMatches fetch (movzx8rm dst base disp)) :
    Decode.decode feat fetch =
      .ok ⟨.movzx, 32,
           [.reg ⟨32, dst.val, false⟩,
            .mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 8⟩],
           (movzx8rm dst base disp).length, none, false, none, false, 0⟩ := by
  have hlen := encodeMemRM_len_le dst.val base disp
  unfold movzx8rm rexOpt at hf ⊢
  by_cases hr : (decide (dst.val ≥ 8) || false || decide (base.val ≥ 8)) = true
  · simp only [hr, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hmlen : (rexByte false (dst.val ≥ 8) false (base.val ≥ 8) :: 0x0F#8 :: 0xB6#8 :: encodeMemRM dst.val base disp).length =
        3 + (encodeMemRM dst.val base disp).length := by simp; omega
    have hb0 := hf 0 (by omega); have hb1 := hf 1 (by omega); have hb2 := hf 2 (by omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
    have hrm_f : ∀ i (hi : i < (encodeMemRM dst.val base disp).length),
        fetch (3 + i) = some (encodeMemRM dst.val base disp)[i] := by
      intro i hi; have h2 := hf (i + 3) (by omega); simpa [Nat.add_comm] using h2
    have hb3 := hrm_f 0 (by omega)
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch { rex := (rexByte false (dst.val ≥ 8) false (base.val ≥ 8)).toNat }
      3 dst.val base disp rfl rfl (by simp [pfx_x_rexByte]) (by simp [pfx_b_rexByte]) (by omega) hrm_f
    trjitt_x86_decode
    simp [hreg, reg_recombine_prop]; omega
  · simp only [Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, not_or] at hr
    have hfalse : (decide (dst.val ≥ 8) || false || decide (base.val ≥ 8)) = false := by simp [hr.1, hr.2]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append] at hf ⊢
    have hmlen : (0x0F#8 :: 0xB6#8 :: encodeMemRM dst.val base disp).length =
        2 + (encodeMemRM dst.val base disp).length := by simp; omega
    have hb0 := hf 0 (by omega); have hb1 := hf 1 (by omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
    have hrm_f : ∀ i (hi : i < (encodeMemRM dst.val base disp).length),
        fetch (2 + i) = some (encodeMemRM dst.val base disp)[i] := by
      intro i hi; have h2 := hf (i + 2) (by omega); simpa [Nat.add_comm] using h2
    have hb2 := hrm_f 0 (by omega)
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch {} 2 dst.val base disp rfl rfl (by simp [Pfx.x])
      (by simp [Pfx.b, hr.2]) (by omega) hrm_f
    trjitt_x86_decode
    simp [hreg, reg_mod8_of_lt8 hr.1]; omega

/-- Universal decode certification for `MOVZX r32, word [base + disp]`. -/
theorem decode_movzx16rm (feat : Features) (fetch : Nat → Option Byte) (dst base : X64Reg) (disp : Int32)
    (hf : FetchMatches fetch (movzx16rm dst base disp)) :
    Decode.decode feat fetch =
      .ok ⟨.movzx, 32,
           [.reg ⟨32, dst.val, false⟩,
            .mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 16⟩],
           (movzx16rm dst base disp).length, none, false, none, false, 0⟩ := by
  have hlen := encodeMemRM_len_le dst.val base disp
  unfold movzx16rm rexOpt at hf ⊢
  by_cases hr : (decide (dst.val ≥ 8) || false || decide (base.val ≥ 8)) = true
  · simp only [hr, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hmlen : (rexByte false (dst.val ≥ 8) false (base.val ≥ 8) :: 0x0F#8 :: 0xB7#8 :: encodeMemRM dst.val base disp).length =
        3 + (encodeMemRM dst.val base disp).length := by simp; omega
    have hb0 := hf 0 (by omega); have hb1 := hf 1 (by omega); have hb2 := hf 2 (by omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
    have hrm_f : ∀ i (hi : i < (encodeMemRM dst.val base disp).length),
        fetch (3 + i) = some (encodeMemRM dst.val base disp)[i] := by
      intro i hi; have h2 := hf (i + 3) (by omega); simpa [Nat.add_comm] using h2
    have hb3 := hrm_f 0 (by omega)
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch { rex := (rexByte false (dst.val ≥ 8) false (base.val ≥ 8)).toNat }
      3 dst.val base disp rfl rfl (by simp [pfx_x_rexByte]) (by simp [pfx_b_rexByte]) (by omega) hrm_f
    trjitt_x86_decode
    simp [hreg, reg_recombine_prop]; omega
  · simp only [Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, not_or] at hr
    have hfalse : (decide (dst.val ≥ 8) || false || decide (base.val ≥ 8)) = false := by simp [hr.1, hr.2]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append] at hf ⊢
    have hmlen : (0x0F#8 :: 0xB7#8 :: encodeMemRM dst.val base disp).length =
        2 + (encodeMemRM dst.val base disp).length := by simp; omega
    have hb0 := hf 0 (by omega); have hb1 := hf 1 (by omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
    have hrm_f : ∀ i (hi : i < (encodeMemRM dst.val base disp).length),
        fetch (2 + i) = some (encodeMemRM dst.val base disp)[i] := by
      intro i hi; have h2 := hf (i + 2) (by omega); simpa [Nat.add_comm] using h2
    have hb2 := hrm_f 0 (by omega)
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch {} 2 dst.val base disp rfl rfl (by simp [Pfx.x])
      (by simp [Pfx.b, hr.2]) (by omega) hrm_f
    trjitt_x86_decode
    simp [hreg, reg_mod8_of_lt8 hr.1]; omega

/-- Universal decode certification for `MOV [base + disp], r32`. -/
theorem decode_mov32mr (feat : Features) (fetch : Nat → Option Byte) (base : X64Reg) (disp : Int32) (src : X64Reg)
    (hf : FetchMatches fetch (mov32mr base disp src)) :
    Decode.decode feat fetch =
      .ok ⟨.mov, 32,
           [.mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 32⟩,
            .reg ⟨32, src.val, false⟩],
           (mov32mr base disp src).length, none, false, none, false, 0⟩ := by
  have hlen := encodeMemRM_len_le src.val base disp
  unfold mov32mr rexOpt at hf ⊢
  by_cases hr : (decide (src.val ≥ 8) || false || decide (base.val ≥ 8)) = true
  · simp only [hr, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hmlen : (rexByte false (src.val ≥ 8) false (base.val ≥ 8) :: 0x89#8 :: encodeMemRM src.val base disp).length =
        2 + (encodeMemRM src.val base disp).length := by simp; omega
    have hb0 := hf 0 (by omega); have hb1 := hf 1 (by omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
    have hrm_f : ∀ i (hi : i < (encodeMemRM src.val base disp).length),
        fetch (2 + i) = some (encodeMemRM src.val base disp)[i] := by
      intro i hi; have h2 := hf (i + 2) (by omega); simpa [Nat.add_comm] using h2
    have hb2 := hrm_f 0 (by omega)
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch { rex := (rexByte false (src.val ≥ 8) false (base.val ≥ 8)).toNat }
      2 src.val base disp rfl rfl (by simp [pfx_x_rexByte]) (by simp [pfx_b_rexByte]) (by omega) hrm_f
    trjitt_x86_decode
    simp [D_pure, hreg, hmlen, reg_recombine_prop]; omega
  · simp only [Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, not_or] at hr
    have hfalse : (decide (src.val ≥ 8) || false || decide (base.val ≥ 8)) = false := by simp [hr.1, hr.2]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append] at hf ⊢
    have hmlen : (0x89#8 :: encodeMemRM src.val base disp).length =
        1 + (encodeMemRM src.val base disp).length := by simp; omega
    have hb0 := hf 0 (by omega)
    simp only [List.getElem_cons_zero] at hb0
    have hrm_f : ∀ i (hi : i < (encodeMemRM src.val base disp).length),
        fetch (1 + i) = some (encodeMemRM src.val base disp)[i] := by
      intro i hi; have h2 := hf (i + 1) (by omega); simpa [Nat.add_comm] using h2
    have hb1 := hrm_f 0 (by omega)
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch {} 1 src.val base disp rfl rfl (by simp [Pfx.x])
      (by simp [Pfx.b, hr.2]) (by omega) hrm_f
    trjitt_x86_decode
    simp [D_pure, hreg, hmlen, reg_mod8_of_lt8 hr.1]; omega

/-- Universal decode certification for `MOV byte [base + disp], r8` (`REX 88 /r`). -/
theorem decode_mov8mr (feat : Features) (fetch : Nat → Option Byte) (base : X64Reg) (disp : Int32) (src : X64Reg)
    (hf : FetchMatches fetch (mov8mr base disp src)) :
    Decode.decode feat fetch =
      .ok ⟨.mov, 8,
           [.mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 8⟩,
            .reg ⟨8, src.val, false⟩],
           (mov8mr base disp src).length, none, false, none, false, 0⟩ := by
  have hlen := encodeMemRM_len_le src.val base disp
  have hmlen : (mov8mr base disp src).length = 2 + (encodeMemRM src.val base disp).length := by
    simp [mov8mr]; omega
  have hb0 := hf 0 (by omega); have hb1 := hf 1 (by omega)
  simp only [mov8mr, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
  have hrm_f : ∀ i (hi : i < (encodeMemRM src.val base disp).length),
      fetch (2 + i) = some (encodeMemRM src.val base disp)[i] := by
    intro i hi; have h2 := hf (i + 2) (by omega); simpa [mov8mr, Nat.add_comm] using h2
  have hb2 := hrm_f 0 (by omega)
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch { rex := (rexByte false (src.val ≥ 8) false (base.val ≥ 8)).toNat }
    2 src.val base disp rfl rfl (by simp [pfx_x_rexByte]) (by simp [pfx_b_rexByte]) (by omega) hrm_f
  have hrex_ne : (rexByte false (src.val ≥ 8) false (base.val ≥ 8)).toNat ≠ 0 := by
    have := (rexByte_bounds false (src.val ≥ 8) false (base.val ≥ 8)).1; omega
  trjitt_x86_decode
  simp [hreg, hmlen, hrex_ne, reg_recombine_prop]
  rfl

theorem decode_mov8mrCompact (feat : Features) (fetch : Nat → Option Byte) (base : X64Reg) (disp : Int32) (src : X64Reg)
    (hf : FetchMatches fetch (mov8mrCompact base disp src)) :
    Decode.decode feat fetch =
      .ok ⟨.mov, 8,
           [.mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 8⟩,
            .reg ⟨8, src.val, false⟩],
           (mov8mrCompact base disp src).length, none, false, none, false, 0⟩ := by
  by_cases h : legacyByteOperands base src = true
  · simp only [mov8mrCompact, h, ↓reduceIte] at hf ⊢
    simp only [legacyByteOperands, Bool.and_eq_true, decide_eq_true_eq] at h
    have hlen := encodeMemRM_len_le src.val base disp
    have hmlen : (0x88#8 :: encodeMemRM src.val base disp).length =
        1 + (encodeMemRM src.val base disp).length := by simp; omega
    have hb0 := hf 0 (by omega)
    simp only [List.getElem_cons_zero] at hb0
    have hrm_f : ∀ i (hi : i < (encodeMemRM src.val base disp).length),
        fetch (1 + i) = some (encodeMemRM src.val base disp)[i] := by
      intro i hi; have h2 := hf (i + 1) (by omega); simpa [Nat.add_comm] using h2
    have hb1 := hrm_f 0 (by omega)
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch {} 1 src.val base disp rfl rfl
      (by simp [Pfx.x]) (by simp [Pfx.b, show ¬ base.val ≥ 8 by omega]) (by omega) hrm_f
    trjitt_x86_decode
    simp [D_pure, hreg, hmlen, show src.val % 8 = src.val by omega, show ¬ 4 ≤ src.val by omega] <;>
      first | rfl | omega
  · simp only [mov8mrCompact, h, ↓reduceIte] at hf ⊢
    exact decode_mov8mr feat fetch base disp src hf

/-- Universal decode certification for `XOR r64, [base + disp]` (`REX.W 33 /r`). -/
theorem decode_xor64rm (feat : Features) (fetch : Nat → Option Byte) (dst base : X64Reg) (disp : Int32)
    (hf : FetchMatches fetch (xor64rm dst base disp)) :
    Decode.decode feat fetch =
      .ok ⟨.xor, 64,
           [.reg ⟨64, dst.val, false⟩,
            .mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 64⟩],
           (xor64rm dst base disp).length, none, false, none, false, 0⟩ := by
  have hlen := encodeMemRM_len_le dst.val base disp
  have hmlen : (xor64rm dst base disp).length = 2 + (encodeMemRM dst.val base disp).length := by
    simp [xor64rm]; omega
  have hb0 := hf 0 (by omega); have hb1 := hf 1 (by omega)
  simp only [xor64rm, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
  have hrm_f : ∀ i (hi : i < (encodeMemRM dst.val base disp).length),
      fetch (2 + i) = some (encodeMemRM dst.val base disp)[i] := by
    intro i hi; have h2 := hf (i + 2) (by omega); simpa [xor64rm, Nat.add_comm] using h2
  have hb2 := hrm_f 0 (by omega)
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch { rex := (rexByte true (dst.val ≥ 8) false (base.val ≥ 8)).toNat }
    2 dst.val base disp rfl rfl (by simp [pfx_x_rexByte]) (by simp [pfx_b_rexByte]) (by omega) hrm_f
  trjitt_x86_decode
  simp [hreg, hmlen, reg_recombine_prop]

/-- Universal decode certification for `MOVZX r64, r8` (`REX.W 0F B6 /r`). -/
theorem decode_movzx8_64Rex (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (movzx8_64Rex dst src)) :
    Decode.decode feat fetch =
      .ok ⟨.movzx, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨8, src.val, false⟩], 4, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [movzx8_64Rex]); have hb1 := hf 1 (by simp [movzx8_64Rex])
  have hb2 := hf 2 (by simp [movzx8_64Rex]); have hb3 := hf 3 (by simp [movzx8_64Rex])
  simp only [movzx8_64Rex, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have hrex_ne : (rexByte true (dst.val ≥ 8) false (src.val ≥ 8)).toNat ≠ 0 := by
    have := (rexByte_bounds true (dst.val ≥ 8) false (src.val ≥ 8)).1; omega
  trjitt_x86_decode
  simp [hrex_ne]

theorem decode_movzx8_64 (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (movzx8_64 dst src)) :
    let width := if legacyByteOperands dst src then 32 else 64
    Decode.decode feat fetch = .ok ⟨.movzx, width,
      [.reg ⟨width, dst.val, false⟩, .reg ⟨8, src.val, false⟩],
      (movzx8_64 dst src).length, none, false, none, false, 0⟩ := by
  by_cases h : legacyByteOperands dst src = true
  · simp only [movzx8_64, h, ↓reduceIte, List.length_cons, List.length_nil] at hf ⊢
    have hb0 := hf 0 (by simp)
    have hb1 := hf 1 (by simp)
    have hb2 := hf 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    simp only [legacyByteOperands, Bool.and_eq_true, decide_eq_true_eq] at h
    have hsrc : src.val % 8 = src.val := Nat.mod_eq_of_lt (by omega)
    trjitt_x86_decode
    simp [Nat.mod_eq_of_lt h.1, hsrc, show ¬ (4 ≤ src.val) by omega]
  · simp only [movzx8_64, h, ↓reduceIte] at hf ⊢
    exact decode_movzx8_64Rex feat fetch dst src hf

/-- Universal decode certification for `MOVZX r64, r16` (`REX.W 0F B7 /r`). -/
theorem decode_movzx16_64Rex (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (movzx16_64Rex dst src)) :
    Decode.decode feat fetch =
      .ok ⟨.movzx, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨16, src.val, false⟩], 4, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [movzx16_64Rex]); have hb1 := hf 1 (by simp [movzx16_64Rex])
  have hb2 := hf 2 (by simp [movzx16_64Rex]); have hb3 := hf 3 (by simp [movzx16_64Rex])
  simp only [movzx16_64Rex, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

theorem decode_movzx16_64 (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (movzx16_64 dst src)) :
    let width := if legacyWordOperands dst src then 32 else 64
    Decode.decode feat fetch = .ok ⟨.movzx, width,
      [.reg ⟨width, dst.val, false⟩, .reg ⟨16, src.val, false⟩],
      (movzx16_64 dst src).length, none, false, none, false, 0⟩ := by
  by_cases h : legacyWordOperands dst src = true
  · simp only [movzx16_64, h, ↓reduceIte, List.length_cons, List.length_nil] at hf ⊢
    have hb0 := hf 0 (by simp)
    have hb1 := hf 1 (by simp)
    have hb2 := hf 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    simp only [legacyWordOperands, Bool.and_eq_true, decide_eq_true_eq] at h
    have hsrc : src.val % 8 = src.val := Nat.mod_eq_of_lt (by omega)
    trjitt_x86_decode
    simp [Nat.mod_eq_of_lt h.1, hsrc, show ¬ (8 ≤ src.val) by omega]
  · simp only [movzx16_64, h, ↓reduceIte] at hf ⊢
    exact decode_movzx16_64Rex feat fetch dst src hf

/-- Universal decode certification for `MOVSX r64, r8` (`REX.W 0F BE /r`). -/
theorem decode_movsx8_64 (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (movsx8_64 dst src)) :
    Decode.decode feat fetch =
      .ok ⟨.movsx, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨8, src.val, false⟩], 4, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [movsx8_64]); have hb1 := hf 1 (by simp [movsx8_64])
  have hb2 := hf 2 (by simp [movsx8_64]); have hb3 := hf 3 (by simp [movsx8_64])
  simp only [movsx8_64, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have hrex_ne : (rexByte true (dst.val ≥ 8) false (src.val ≥ 8)).toNat ≠ 0 := by
    have := (rexByte_bounds true (dst.val ≥ 8) false (src.val ≥ 8)).1; omega
  trjitt_x86_decode
  simp [hrex_ne]

/-- Universal decode certification for `MOVSX r64, r16` (`REX.W 0F BF /r`). -/
theorem decode_movsx16_64 (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg)
    (hf : FetchMatches fetch (movsx16_64 dst src)) :
    Decode.decode feat fetch =
      .ok ⟨.movsx, 64, [.reg ⟨64, dst.val, false⟩, .reg ⟨16, src.val, false⟩], 4, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [movsx16_64]); have hb1 := hf 1 (by simp [movsx16_64])
  have hb2 := hf 2 (by simp [movsx16_64]); have hb3 := hf 3 (by simp [movsx16_64])
  simp only [movsx16_64, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  trjitt_x86_decode

/-- Universal decode certification for `SETcc r8` (`[REX] 0F 90+cc /0`). -/
theorem decode_setcc8r (feat : Features) (fetch : Nat → Option Byte) (cc : X64Cond) (dst : X64Reg)
    (hf : FetchMatches fetch (setcc8r cc dst)) :
    Decode.decode feat fetch =
      .ok ⟨.setcc cc.code, 8, [.reg ⟨8, dst.val, false⟩], (setcc8r cc dst).length, none, false, none, false, 0⟩ := by
  unfold setcc8r at hf ⊢
  by_cases h4 : dst.val ≥ 4
  · simp only [h4, ↓reduceIte] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp)
    have hb2 := hf 2 (by simp); have hb3 := hf 3 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    have hrex_ne : (rexByte false false false (dst.val ≥ 8)).toNat ≠ 0 := by
      have := (rexByte_bounds false false false (dst.val ≥ 8)).1; omega
    cases cc <;> (
      simp only [X64Cond.code] at hb2 ⊢
      trjitt_x86_decode
      simp [hrex_ne]
      rfl)
  · simp only [h4, ↓reduceIte] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    have hmod : dst.val % 8 = dst.val := Nat.mod_eq_of_lt (by omega)
    cases cc <;> (
      simp only [X64Cond.code] at hb1 ⊢
      trjitt_x86_decode
      simp [hmod, h4]
      rfl)

/-- Universal decode certification for `ADC r64, sign-ext imm8` (`REX.W 83 /2 ib`). -/
theorem decode_adc64ri8 (feat : Features) (fetch : Nat → Option Byte) (dst : X64Reg) (imm : Int8)
    (hf : FetchMatches fetch (adc64ri8 dst imm)) :
    Decode.decode feat fetch =
      .ok ⟨.adc, 64, [.reg ⟨64, dst.val, false⟩, .imm 64 (Decode.sext 8 64 imm.toUInt8.toNat)],
           4, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [adc64ri8]); have hb1 := hf 1 (by simp [adc64ri8])
  have hb2 := hf 2 (by simp [adc64ri8]); have hb3 := hf 3 (by simp [adc64ri8])
  simp only [adc64ri8, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have himm : (BitVec.ofNat 8 imm.toUInt8.toNat).toNat = imm.toUInt8.toNat := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt imm.toUInt8.toBitVec.isLt]; rfl
  trjitt_x86_decode
  simp [himm]

/-- Universal decode certification for `SBB r64, sign-ext imm8` (`REX.W 83 /3 ib`). -/
theorem decode_sbb64ri8 (feat : Features) (fetch : Nat → Option Byte) (dst : X64Reg) (imm : Int8)
    (hf : FetchMatches fetch (sbb64ri8 dst imm)) :
    Decode.decode feat fetch =
      .ok ⟨.sbb, 64, [.reg ⟨64, dst.val, false⟩, .imm 64 (Decode.sext 8 64 imm.toUInt8.toNat)],
           4, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [sbb64ri8]); have hb1 := hf 1 (by simp [sbb64ri8])
  have hb2 := hf 2 (by simp [sbb64ri8]); have hb3 := hf 3 (by simp [sbb64ri8])
  simp only [sbb64ri8, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have himm : (BitVec.ofNat 8 imm.toUInt8.toNat).toNat = imm.toUInt8.toNat := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt imm.toUInt8.toBitVec.isLt]; rfl
  trjitt_x86_decode
  simp [himm]

/-- Universal decode certification for compact `IMUL r64, r64, imm32` (`0x6B` imm8 or `0x69` imm32). -/
theorem decode_imul64rri32 (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg) (imm : Int32)
    (hf : FetchMatches fetch (imul64rri32 dst src imm)) :
    Decode.decode feat fetch =
      .ok ⟨.imul, 64,
           [.reg ⟨64, dst.val, false⟩, .reg ⟨64, src.val, false⟩,
            .imm 64 (Decode.sext 32 64 imm.toUInt32.toNat)],
           (imul64rri32 dst src imm).length, none, false, none, false, 0⟩ := by
  unfold imul64rri32 at hf ⊢
  cases h8 : fitsInt8 imm with
  | true =>
    simp only [h8, ↓reduceIte] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp)
    have hb2 := hf 2 (by simp); have hb3 := hf 3 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
    have hsext := fitsInt8_sext_eq imm h8
    simp only [BitVec.toNat_ofNat] at hsext
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    trjitt_x86_decode
    simp [hsext]
  | false =>
    simp only [h8, Bool.false_eq_true, ↓reduceIte, le32i, le32, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
    have hb3 := hf 3 (by simp); have hb4 := hf 4 (by simp); have hb5 := hf 5 (by simp); have hb6 := hf 6 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4 hb5 hb6
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    have hle := readLE4_u32 fetch 3 (by omega) imm.toUInt32 hb3 hb4 hb5 hb6
    trjitt_x86_decode

/-- Universal decode certification for compact `IMUL r32, r32, imm32` (`0x6B` imm8 or `0x69` imm32). -/
theorem decode_imul32rri32 (feat : Features) (fetch : Nat → Option Byte) (dst src : X64Reg) (imm : Int32)
    (hf : FetchMatches fetch (imul32rri32 dst src imm)) :
    Decode.decode feat fetch =
      .ok ⟨.imul, 32,
           [.reg ⟨32, dst.val, false⟩, .reg ⟨32, src.val, false⟩,
            .imm 32 imm.toUInt32.toNat],
           (imul32rri32 dst src imm).length, none, false, none, false, 0⟩ := by
  unfold imul32rri32 rexOpt at hf ⊢
  cases h8 : fitsInt8 imm with
  | true =>
    have hsext := fitsInt8_sext32_eq imm h8
    simp only [BitVec.toNat_ofNat] at hsext
    by_cases hr : (decide (dst.val ≥ 8) || false || decide (src.val ≥ 8)) = true
    · simp only [h8, hr, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
      have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp)
      have hb2 := hf 2 (by simp); have hb3 := hf 3 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
      have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
      trjitt_x86_decode
      simp [hsext]
    · simp only [Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, not_or] at hr
      have hfalse : (decide (dst.val ≥ 8) || false || decide (src.val ≥ 8)) = false := by simp [hr.1, hr.2]
      simp only [h8, hfalse, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hf ⊢
      have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
      have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
      trjitt_x86_decode
      simp [reg_mod8_of_lt8 hr.1, reg_mod8_of_lt8 hr.2, hsext]
  | false =>
    by_cases hr : (decide (dst.val ≥ 8) || false || decide (src.val ≥ 8)) = true
    · simp only [h8, hr, Bool.false_eq_true, ↓reduceIte, le32i, le32, List.cons_append, List.nil_append] at hf ⊢
      have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
      have hb3 := hf 3 (by simp); have hb4 := hf 4 (by simp); have hb5 := hf 5 (by simp); have hb6 := hf 6 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4 hb5 hb6
      have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
      have hle := readLE4_u32 fetch 3 (by omega) imm.toUInt32 hb3 hb4 hb5 hb6
      trjitt_x86_decode
    · simp only [Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, not_or] at hr
      have hfalse : (decide (dst.val ≥ 8) || false || decide (src.val ≥ 8)) = false := by simp [hr.1, hr.2]
      simp only [h8, hfalse, Bool.false_eq_true, ↓reduceIte, le32i, le32, List.cons_append, List.nil_append] at hf ⊢
      have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp)
      have hb2 := hf 2 (by simp); have hb3 := hf 3 (by simp); have hb4 := hf 4 (by simp); have hb5 := hf 5 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4 hb5
      have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
      have hle := readLE4_u32 fetch 2 (by omega) imm.toUInt32 hb2 hb3 hb4 hb5
      trjitt_x86_decode
      simp [reg_mod8_of_lt8 hr.1, reg_mod8_of_lt8 hr.2]

/-- Universal decode certification for `ROR r64, imm8` (`REX.W C1 /1 ib`). -/
theorem decode_ror64ri8 (feat : Features) (fetch : Nat → Option Byte) (dst : X64Reg) (imm : UInt8)
    (hf : FetchMatches fetch (ror64ri8 dst imm)) :
    Decode.decode feat fetch =
      .ok ⟨.ror, 64, [.reg ⟨64, dst.val, false⟩, .imm 8 imm.toNat], 4, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [ror64ri8]); have hb1 := hf 1 (by simp [ror64ri8])
  have hb2 := hf 2 (by simp [ror64ri8]); have hb3 := hf 3 (by simp [ror64ri8])
  simp only [ror64ri8, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have himm : (BitVec.ofNat 8 imm.toNat).toNat = imm.toNat := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  trjitt_x86_decode
  simp [himm]

/-- Universal decode certification for `ROR r32, imm8` (`[REX] C1 /1 ib`). -/
theorem decode_ror32ri8 (feat : Features) (fetch : Nat → Option Byte) (dst : X64Reg) (imm : UInt8)
    (hf : FetchMatches fetch (ror32ri8 dst imm)) :
    Decode.decode feat fetch =
      .ok ⟨.ror, 32, [.reg ⟨32, dst.val, false⟩, .imm 8 imm.toNat],
           (ror32ri8 dst imm).length, none, false, none, false, 0⟩ := by
  have himm : (BitVec.ofNat 8 imm.toNat).toNat = imm.toNat := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  unfold ror32ri8 rexOpt at hf ⊢
  by_cases hr : dst.val ≥ 8
  · simp only [hr, decide_true, Bool.false_or, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp); have hb3 := hf 3 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    trjitt_x86_decode
    simp [show dst.val % 8 + 8 = dst.val by have := dst.isLt; omega, himm]
  · simp only [hr, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    trjitt_x86_decode
    simp [reg_mod8_of_lt8 hr, himm]

theorem sibByte_toNat (scaleLog2 : Fin 4) (idx base : X64Reg) :
    (sibByte scaleLog2 idx base).toNat = scaleLog2.val * 64 + (idx.val % 8) * 8 + base.val % 8 := by
  simp only [sibByte, BitVec.toNat_ofNat]
  have hs := scaleLog2.isLt
  have h1 : idx.val % 8 < 8 := Nat.mod_lt _ (by omega)
  have h2 : base.val % 8 < 8 := Nat.mod_lt _ (by omega)
  exact Nat.mod_eq_of_lt (by omega)

theorem encodeSibRM_len_le (regField : Nat) (base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32) :
    2 ≤ (encodeSibRM regField base idx scaleLog2 disp).length ∧
    (encodeSibRM regField base idx scaleLog2 disp).length ≤ 6 := by
  unfold encodeSibRM le32i le32
  split <;> (try split) <;> simp

/-- Universal certification of `encodeSibRM` (`[base + idx*(1<<scaleLog2) + disp]`, `idx ≠ rsp`)
    against `ZellicX86.Decode.decodeRM`. -/
theorem decodeRM_encodeSibRM (fetch : Nat → Option Byte) (p : Pfx) (pos regField : Nat)
    (base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32)
    (hidx_ne : idx ≠ rsp)
    (hp_seg : p.seg = none) (hp_asz : p.asz = false)
    (hp_x : p.x = if idx.val ≥ 8 then 8 else 0)
    (hp_b : p.b = if base.val ≥ 8 then 8 else 0)
    (hpos : pos + (encodeSibRM regField base idx scaleLog2 disp).length ≤ 15)
    (hf : ∀ i (hi : i < (encodeSibRM regField base idx scaleLog2 disp).length),
      fetch (pos + i) = some (encodeSibRM regField base idx scaleLog2 disp)[i]) :
    let m := ((encodeSibRM regField base idx scaleLog2 disp)[0]'(by
      have := (encodeSibRM_len_le regField base idx scaleLog2 disp).1; omega)).toNat
    Decode.decodeRM p 1 m false fetch (pos + 1) =
      .ok (.mem ⟨none, some base.val, some idx.val, 2 ^ scaleLog2.val,
                 Decode.sext 32 64 disp.toUInt32.toNat, false, false, 0⟩,
           pos + (encodeSibRM regField base idx scaleLog2 disp).length) ∧
    (m / 8) % 8 = regField % 8 := by
  have hbase_rec : base.val % 8 + p.b = base.val := by
    rw [hp_b]; have := base.isLt; by_cases h : base.val ≥ 8 <;> simp [h] <;> omega
  have hidx_rec : idx.val % 8 + p.x = idx.val := by
    rw [hp_x]; have := idx.isLt; by_cases h : idx.val ≥ 8 <;> simp [h] <;> omega
  have hidx_ne4 : idx.val ≠ 4 := fun h => hidx_ne (Fin.ext h)
  have hsib_div : (sibByte scaleLog2 idx base).toNat / 64 = scaleLog2.val := by
    rw [sibByte_toNat]; have := Nat.mod_lt idx.val (by omega : 0 < 8)
    have := Nat.mod_lt base.val (by omega : 0 < 8); omega
  have hsib_idx : ((sibByte scaleLog2 idx base).toNat / 8) % 8 = idx.val % 8 := by
    rw [sibByte_toNat]; have := Nat.mod_lt idx.val (by omega : 0 < 8)
    have := Nat.mod_lt base.val (by omega : 0 < 8); omega
  have hsib_base : (sibByte scaleLog2 idx base).toNat % 8 = base.val % 8 := by
    rw [sibByte_toNat]; have := Nat.mod_lt idx.val (by omega : 0 < 8)
    have := Nat.mod_lt base.val (by omega : 0 < 8); omega
  unfold encodeSibRM at hpos hf ⊢
  by_cases h0 : (disp == 0 && base.val % 8 != 5) = true
  · have hdisp0 : disp = 0 := by simp [Bool.and_eq_true, beq_iff_eq] at h0; exact h0.1
    have hne5 : base.val % 8 ≠ 5 := by simp [Bool.and_eq_true, bne_iff_ne] at h0; exact h0.2
    have hsext0 : Decode.sext 32 64 disp.toUInt32.toNat = 0 := by subst hdisp0; decide
    simp only [h0, ↓reduceIte] at hpos hf ⊢
    have hb1 := hf 1 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hb1
    have hm_div : (modrmByte 0 regField 4).toNat / 64 = 0 := modrm_div64 0 regField 4 (by omega)
    have hm_rm  : (modrmByte 0 regField 4).toNat % 8 = 4 := by rw [modrm_rm 0 regField 4 (by omega)]
    have hm_reg : ((modrmByte 0 regField 4).toNat / 8) % 8 = regField % 8 := modrm_reg 0 regField 4 (by omega)
    refine ⟨?_, hm_reg⟩
    dsimp only [Decode.decodeRM]
    simp +decide only [List.getElem_cons_zero, hm_div, hm_rm, ↓reduceIte, D_bind_eval, D_pure, D_bind_pure,
               Decode.next, show pos + 1 < 15 by simp at hpos; omega, hb1,
               hsib_div, hsib_idx, hsib_base, hidx_rec, hidx_ne4, hne5, hbase_rec,
               hp_seg, hp_asz, hsext0, false_and, List.length_cons, List.length_nil]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hpos hf ⊢
    by_cases h8 : fitsInt8 disp = true
    · have hsext8 := fitsInt8_sext_eq disp h8
      have hmod64 : Decode.sext 8 64 (BitVec.ofNat 8 disp.toUInt32.toNat).toNat * 1 % 2 ^ 64 =
          Decode.sext 32 64 disp.toUInt32.toNat := by
        rw [Nat.mul_one, hsext8]
        have hlt32 : disp.toUInt32.toNat < 2 ^ 32 := disp.toUInt32.toBitVec.isLt
        unfold Decode.sext; split <;> exact Nat.mod_eq_of_lt (by omega)
      simp only [h8, ↓reduceIte] at hpos hf ⊢
      have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hb1 hb2
      have hm_div : (modrmByte 1 regField 4).toNat / 64 = 1 := modrm_div64 1 regField 4 (by omega)
      have hm_rm  : (modrmByte 1 regField 4).toNat % 8 = 4 := by rw [modrm_rm 1 regField 4 (by omega)]
      have hm_reg : ((modrmByte 1 regField 4).toNat / 8) % 8 = regField % 8 := modrm_reg 1 regField 4 (by omega)
      refine ⟨?_, hm_reg⟩
      dsimp only [Decode.decodeRM]
      simp +decide only [List.getElem_cons_zero, hm_div, hm_rm, ↓reduceIte, D_bind_eval, D_pure, D_bind_pure,
                 Decode.next, show pos + 1 < 15 by simp at hpos; omega,
                 show pos + 1 + 1 < 15 by simp at hpos; omega,
                 hb1, show pos + 1 + 1 = pos + 2 by omega, hb2,
                 hsib_div, hsib_idx, hsib_base, hidx_rec, hidx_ne4, hbase_rec,
                 hp_seg, hp_asz, hmod64, and_false, List.length_cons, List.length_nil]
    · simp only [h8, Bool.false_eq_true, ↓reduceIte, le32i, le32, List.cons_append, List.nil_append] at hpos hf ⊢
      have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp); have hb3 := hf 3 (by simp)
      have hb4 := hf 4 (by simp); have hb5 := hf 5 (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hb1 hb2 hb3 hb4 hb5
      have hle := readLE4_u32 fetch (pos + 2) (by simp at hpos; omega) disp.toUInt32 hb2
        (by simpa [Nat.add_assoc] using hb3) (by simpa [Nat.add_assoc] using hb4) (by simpa [Nat.add_assoc] using hb5)
      have hm_div : (modrmByte 2 regField 4).toNat / 64 = 2 := modrm_div64 2 regField 4 (by omega)
      have hm_rm  : (modrmByte 2 regField 4).toNat % 8 = 4 := by rw [modrm_rm 2 regField 4 (by omega)]
      have hm_reg : ((modrmByte 2 regField 4).toNat / 8) % 8 = regField % 8 := modrm_reg 2 regField 4 (by omega)
      refine ⟨?_, hm_reg⟩
      dsimp only [Decode.decodeRM]
      simp +decide only [List.getElem_cons_zero, hm_div, hm_rm, ↓reduceIte, D_bind_eval, D_pure, D_bind_pure,
                 Decode.next, show pos + 1 < 15 by simp at hpos; omega, hb1,
                 show pos + 1 + 1 = pos + 2 by omega, hle,
                 hsib_div, hsib_idx, hsib_base, hidx_rec, hidx_ne4, hbase_rec,
                 hp_seg, hp_asz, and_false, true_or, List.length_cons, List.length_nil]

/-- Universal decode certification for 3-operand `LEA r64, [base + disp]`. -/
theorem decode_lea64Disp (feat : Features) (fetch : Nat → Option Byte) (dst base : X64Reg) (disp : Int32)
    (hf : FetchMatches fetch (lea64Disp dst base disp)) :
    Decode.decode feat fetch =
      .ok ⟨.lea, 64,
           [.reg ⟨64, dst.val, false⟩,
            .mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 0⟩],
           (lea64Disp dst base disp).length, none, false, none, false, 0⟩ := by
  have hlen := encodeMemRM_len_le dst.val base disp
  have hmlen : (lea64Disp dst base disp).length = 2 + (encodeMemRM dst.val base disp).length := by
    simp [lea64Disp]; omega
  have hb0 := hf 0 (by omega); have hb1 := hf 1 (by omega)
  simp only [lea64Disp, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
  have hrm_f : ∀ i (hi : i < (encodeMemRM dst.val base disp).length),
      fetch (2 + i) = some (encodeMemRM dst.val base disp)[i] := by
    intro i hi; have h2 := hf (i + 2) (by omega); simpa [lea64Disp, Nat.add_comm] using h2
  have hb2 := hrm_f 0 (by omega)
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch { rex := (rexByte true (dst.val ≥ 8) false (base.val ≥ 8)).toNat }
    2 dst.val base disp rfl rfl (by simp [pfx_x_rexByte]) (by simp [pfx_b_rexByte]) (by omega) hrm_f
  trjitt_x86_decode
  simp [hreg, hmlen, reg_recombine_prop, D_pure]

/-- Universal decode certification for 3-operand `LEA r64, [base + idx * (1 << scaleLog2) + disp]`. -/
theorem decode_lea64Sib (feat : Features) (fetch : Nat → Option Byte)
    (dst base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32) (hidx_ne : idx ≠ rsp)
    (hf : FetchMatches fetch (lea64Sib dst base idx scaleLog2 disp)) :
    Decode.decode feat fetch =
      .ok ⟨.lea, 64,
           [.reg ⟨64, dst.val, false⟩,
            .mem ⟨none, some base.val, some idx.val, 2 ^ scaleLog2.val,
                  Decode.sext 32 64 disp.toUInt32.toNat, false, false, 0⟩],
           (lea64Sib dst base idx scaleLog2 disp).length, none, false, none, false, 0⟩ := by
  have hlen := encodeSibRM_len_le dst.val base idx scaleLog2 disp
  have hmlen : (lea64Sib dst base idx scaleLog2 disp).length =
      2 + (encodeSibRM dst.val base idx scaleLog2 disp).length := by
    simp [lea64Sib]; omega
  have hb0 := hf 0 (by omega); have hb1 := hf 1 (by omega)
  simp only [lea64Sib, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
  have hrm_f : ∀ i (hi : i < (encodeSibRM dst.val base idx scaleLog2 disp).length),
      fetch (2 + i) = some (encodeSibRM dst.val base idx scaleLog2 disp)[i] := by
    intro i hi; have h2 := hf (i + 2) (by omega); simpa [lea64Sib, Nat.add_comm] using h2
  have hb2 := hrm_f 0 (by omega)
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have ⟨hrm, hreg⟩ := decodeRM_encodeSibRM fetch
    { rex := (rexByte true (dst.val ≥ 8) (idx.val ≥ 8) (base.val ≥ 8)).toNat }
    2 dst.val base idx scaleLog2 disp hidx_ne rfl rfl (by simp [pfx_x_rexByte])
    (by simp [pfx_b_rexByte]) (by omega) hrm_f
  trjitt_x86_decode
  simp [hreg, hmlen, reg_recombine_prop, D_pure]

/-- Universal decode certification for indexed `MOV r64, [base + idx * (1 << scaleLog2) + disp]`. -/
theorem decode_mov64rmSib (feat : Features) (fetch : Nat → Option Byte)
    (dst base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32) (hidx_ne : idx ≠ rsp)
    (hf : FetchMatches fetch (mov64rmSib dst base idx scaleLog2 disp)) :
    Decode.decode feat fetch =
      .ok ⟨.mov, 64,
           [.reg ⟨64, dst.val, false⟩,
            .mem ⟨none, some base.val, some idx.val, 2 ^ scaleLog2.val,
                  Decode.sext 32 64 disp.toUInt32.toNat, false, false, 64⟩],
           (mov64rmSib dst base idx scaleLog2 disp).length, none, false, none, false, 0⟩ := by
  have hlen := encodeSibRM_len_le dst.val base idx scaleLog2 disp
  have hmlen : (mov64rmSib dst base idx scaleLog2 disp).length =
      2 + (encodeSibRM dst.val base idx scaleLog2 disp).length := by
    simp [mov64rmSib]; omega
  have hb0 := hf 0 (by omega); have hb1 := hf 1 (by omega)
  simp only [mov64rmSib, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
  have hrm_f : ∀ i (hi : i < (encodeSibRM dst.val base idx scaleLog2 disp).length),
      fetch (2 + i) = some (encodeSibRM dst.val base idx scaleLog2 disp)[i] := by
    intro i hi; have h2 := hf (i + 2) (by omega); simpa [mov64rmSib, Nat.add_comm] using h2
  have hb2 := hrm_f 0 (by omega)
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have ⟨hrm, hreg⟩ := decodeRM_encodeSibRM fetch
    { rex := (rexByte true (dst.val ≥ 8) (idx.val ≥ 8) (base.val ≥ 8)).toNat }
    2 dst.val base idx scaleLog2 disp hidx_ne rfl rfl (by simp [pfx_x_rexByte])
    (by simp [pfx_b_rexByte]) (by omega) hrm_f
  trjitt_x86_decode
  simp [hreg, hmlen, reg_recombine_prop, D_pure]

/-- Universal decode certification for `CALL r64` (`[REX] FF /2`). -/
theorem decode_callReg (feat : Features) (fetch : Nat → Option Byte) (tgt : X64Reg)
    (hf : FetchMatches fetch (callReg tgt)) :
    Decode.decode feat fetch =
      .ok ⟨.call, 64, [.reg ⟨64, tgt.val, false⟩], (callReg tgt).length, none, false, none, false, 0⟩ := by
  unfold callReg rexOpt at hf ⊢
  by_cases hr : tgt.val ≥ 8
  · simp only [hr, decide_true, Bool.false_or, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    trjitt_x86_decode
    simp [show tgt.val % 8 + 8 = tgt.val by have := tgt.isLt; omega]
  · simp only [hr, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    trjitt_x86_decode
    simp [reg_mod8_of_lt8 hr]

/-- Universal decode certification for `JMP r64` (`[REX] FF /4`). -/
theorem decode_jmpReg (feat : Features) (fetch : Nat → Option Byte) (tgt : X64Reg)
    (hf : FetchMatches fetch (jmpReg tgt)) :
    Decode.decode feat fetch =
      .ok ⟨.jmp, 64, [.reg ⟨64, tgt.val, false⟩], (jmpReg tgt).length, none, false, none, false, 0⟩ := by
  unfold jmpReg rexOpt at hf ⊢
  by_cases hr : tgt.val ≥ 8
  · simp only [hr, decide_true, Bool.false_or, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp); have hb2 := hf 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
    trjitt_x86_decode
    simp [show tgt.val % 8 + 8 = tgt.val by have := tgt.isLt; omega]
  · simp only [hr, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
    have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
    trjitt_x86_decode
    simp [reg_mod8_of_lt8 hr]

/-- Universal decode certification for `PUSH r64` (`[REX.B] 50+rd`). -/
theorem decode_push64 (feat : Features) (fetch : Nat → Option Byte) (r : X64Reg)
    (hf : FetchMatches fetch (push64 r)) :
    Decode.decode feat fetch =
      .ok ⟨.push, 64, [.reg ⟨64, r.val, false⟩], (push64 r).length, none, false, none, false, 0⟩ := by
  have hopcNat : (BitVec.ofNat 8 (0x50 + r.val % 8)).toNat = 0x50 + r.val % 8 := by
    simp [BitVec.toNat_ofNat]; have := Nat.mod_lt r.val (by omega : 0 < 8); omega
  have hopcNe : (BitVec.ofNat 8 (0x50 + r.val % 8)).toNat ≠ 0x66 ∧
                (BitVec.ofNat 8 (0x50 + r.val % 8)).toNat ≠ 0x67 ∧
                (BitVec.ofNat 8 (0x50 + r.val % 8)).toNat ≠ 0xF0 ∧
                (BitVec.ofNat 8 (0x50 + r.val % 8)).toNat ≠ 0xF2 ∧
                (BitVec.ofNat 8 (0x50 + r.val % 8)).toNat ≠ 0xF3 ∧
                (BitVec.ofNat 8 (0x50 + r.val % 8)).toNat ≠ 0x26 ∧
                (BitVec.ofNat 8 (0x50 + r.val % 8)).toNat ≠ 0x2E ∧
                (BitVec.ofNat 8 (0x50 + r.val % 8)).toNat ≠ 0x36 ∧
                (BitVec.ofNat 8 (0x50 + r.val % 8)).toNat ≠ 0x3E ∧
                (BitVec.ofNat 8 (0x50 + r.val % 8)).toNat ≠ 0x64 ∧
                (BitVec.ofNat 8 (0x50 + r.val % 8)).toNat ≠ 0x65 ∧
                ¬ (0x40 ≤ (BitVec.ofNat 8 (0x50 + r.val % 8)).toNat ∧ (BitVec.ofNat 8 (0x50 + r.val % 8)).toNat < 0x50) := by
    rw [hopcNat]; have := Nat.mod_lt r.val (by omega : 0 < 8); omega
  have h1b : oneByte (0x50 + r.val % 8) = op .push [.Z .v] { d64 := true } := by
    have hlt : r.val % 8 < 8 := Nat.mod_lt r.val (by omega)
    match h : r.val % 8 with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | n + 8 => omega
  have hmod : (0x50 + r.val % 8) % 8 = r.val % 8 := by
    have := Nat.mod_lt r.val (by omega : 0 < 8); omega
  have hne : 0x50 + r.val % 8 ≠ 0x0F ∧ 0x50 + r.val % 8 ≠ 0xC4 ∧
             0x50 + r.val % 8 ≠ 0xC5 ∧ 0x50 + r.val % 8 ≠ 0x62 ∧
             0x50 + r.val % 8 ≠ 0xD5 ∧ ¬ (0xD8 ≤ 0x50 + r.val % 8 ∧ 0x50 + r.val % 8 ≤ 0xDF) := by
    have := Nat.mod_lt r.val (by omega : 0 < 8); omega
  unfold push64 rexOpt at hf ⊢
  by_cases hr : r.val ≥ 8
  · simp only [hr, decide_true, Bool.false_or, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) hopcNe
    rw [hopcNat] at hp
    rw [decode_oneByte feat fetch _ _ _ hp ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1⟩]
    trjitt_x86_decode
    simp [hmod, hne.2.2.2.2.2, show r.val % 8 + 8 = r.val by have := r.isLt; omega]
  · simp only [hr, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp)
    simp only [List.getElem_cons_zero] at hb0
    have hp := prefixes_no_rex_opc fetch _ hb0 hopcNe
    rw [hopcNat] at hp
    rw [decode_oneByte feat fetch _ _ _ hp ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1⟩]
    trjitt_x86_decode
    simp only [hmod, hne.2.2.2.2.2, ↓reduceIte]
    simp [reg_mod8_of_lt8 hr]

/-- Universal decode certification for `POP r64` (`[REX.B] 58+rd`). -/
theorem decode_pop64 (feat : Features) (fetch : Nat → Option Byte) (r : X64Reg)
    (hf : FetchMatches fetch (pop64 r)) :
    Decode.decode feat fetch =
      .ok ⟨.pop, 64, [.reg ⟨64, r.val, false⟩], (pop64 r).length, none, false, none, false, 0⟩ := by
  have hopcNat : (BitVec.ofNat 8 (0x58 + r.val % 8)).toNat = 0x58 + r.val % 8 := by
    simp [BitVec.toNat_ofNat]; have := Nat.mod_lt r.val (by omega : 0 < 8); omega
  have hopcNe : (BitVec.ofNat 8 (0x58 + r.val % 8)).toNat ≠ 0x66 ∧
                (BitVec.ofNat 8 (0x58 + r.val % 8)).toNat ≠ 0x67 ∧
                (BitVec.ofNat 8 (0x58 + r.val % 8)).toNat ≠ 0xF0 ∧
                (BitVec.ofNat 8 (0x58 + r.val % 8)).toNat ≠ 0xF2 ∧
                (BitVec.ofNat 8 (0x58 + r.val % 8)).toNat ≠ 0xF3 ∧
                (BitVec.ofNat 8 (0x58 + r.val % 8)).toNat ≠ 0x26 ∧
                (BitVec.ofNat 8 (0x58 + r.val % 8)).toNat ≠ 0x2E ∧
                (BitVec.ofNat 8 (0x58 + r.val % 8)).toNat ≠ 0x36 ∧
                (BitVec.ofNat 8 (0x58 + r.val % 8)).toNat ≠ 0x3E ∧
                (BitVec.ofNat 8 (0x58 + r.val % 8)).toNat ≠ 0x64 ∧
                (BitVec.ofNat 8 (0x58 + r.val % 8)).toNat ≠ 0x65 ∧
                ¬ (0x40 ≤ (BitVec.ofNat 8 (0x58 + r.val % 8)).toNat ∧ (BitVec.ofNat 8 (0x58 + r.val % 8)).toNat < 0x50) := by
    rw [hopcNat]; have := Nat.mod_lt r.val (by omega : 0 < 8); omega
  have h1b : oneByte (0x58 + r.val % 8) = op .pop [.Z .v] { d64 := true } := by
    have hlt : r.val % 8 < 8 := Nat.mod_lt r.val (by omega)
    match h : r.val % 8 with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | n + 8 => omega
  have hmod : (0x58 + r.val % 8) % 8 = r.val % 8 := by
    have := Nat.mod_lt r.val (by omega : 0 < 8); omega
  have hne : 0x58 + r.val % 8 ≠ 0x0F ∧ 0x58 + r.val % 8 ≠ 0xC4 ∧
             0x58 + r.val % 8 ≠ 0xC5 ∧ 0x58 + r.val % 8 ≠ 0x62 ∧
             0x58 + r.val % 8 ≠ 0xD5 ∧ ¬ (0xD8 ≤ 0x58 + r.val % 8 ∧ 0x58 + r.val % 8 ≤ 0xDF) := by
    have := Nat.mod_lt r.val (by omega : 0 < 8); omega
  unfold pop64 rexOpt at hf ⊢
  by_cases hr : r.val ≥ 8
  · simp only [hr, decide_true, Bool.false_or, ↓reduceIte, List.cons_append, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp); have hb1 := hf 1 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
    have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) hopcNe
    rw [hopcNat] at hp
    rw [decode_oneByte feat fetch _ _ _ hp ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1⟩]
    trjitt_x86_decode
    simp [hmod, hne.2.2.2.2.2, show r.val % 8 + 8 = r.val by have := r.isLt; omega]
  · simp only [hr, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hf ⊢
    have hb0 := hf 0 (by simp)
    simp only [List.getElem_cons_zero] at hb0
    have hp := prefixes_no_rex_opc fetch _ hb0 hopcNe
    rw [hopcNat] at hp
    rw [decode_oneByte feat fetch _ _ _ hp ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1⟩]
    trjitt_x86_decode
    simp only [hmod, hne.2.2.2.2.2, ↓reduceIte]
    simp [reg_mod8_of_lt8 hr]

end DecoderLemmas

/-! ## 5. Zero-Allocation Direct `ByteArray` Push Primitives (Bit-Identical to `List Byte` Specs) -/

section DirectByteArrayPush

@[inline] def byteToU8 (b : Byte) : UInt8 := UInt8.ofBitVec b

@[simp] theorem byteToU8_toBitVec (b : Byte) : (byteToU8 b).toBitVec = b := rfl

@[inline] def pushByteList (buf : ByteArray) : List Byte → ByteArray
  | [] => buf
  | b :: bs => pushByteList (buf.push (byteToU8 b)) bs

theorem pushByteList_append (buf : ByteArray) (xs ys : List Byte) :
    pushByteList buf (xs ++ ys) = pushByteList (pushByteList buf xs) ys := by
  induction xs generalizing buf with
  | nil => rfl
  | cons x xs ih => exact ih (buf.push (byteToU8 x))

@[inline] def pushRexU8 (w r x b : Bool) : UInt8 :=
  (0x40 + (if w then 8 else 0) + (if r then 4 else 0) + (if x then 2 else 0) + (if b then 1 else 0)).toUInt8

/-- SSE2 MOVQ. Both directions put the XMM index in ModRM.reg and the GPR
    in r/m. The mandatory prefix precedes REX.W. -/
@[inline] def pushMovq (buf : ByteArray) (opcode xmm : UInt8) (gpr : X64Reg) : ByteArray :=
  let r := gpr.val.toUInt8
  let rex := (0x48 : UInt8) ||| ((xmm &&& 8) >>> 1) ||| (r >>> 3)
  let rm := (0xc0 : UInt8) ||| ((xmm &&& 7) <<< 3) ||| (r &&& 7)
  ((((buf.push 0x66).push rex).push 0x0f).push opcode).push rm

@[inline] def pushRexOpt (buf : ByteArray) (r x b : Bool) : ByteArray :=
  if r || x || b then buf.push (byteToU8 (rexByte false r x b)) else buf

@[inline] def pushLe32 (buf : ByteArray) (v : UInt32) : ByteArray :=
  buf.push (byteToU8 (BitVec.ofNat 8 v.toNat))
    |>.push (byteToU8 (BitVec.ofNat 8 (v.toNat >>> 8)))
    |>.push (byteToU8 (BitVec.ofNat 8 (v.toNat >>> 16)))
    |>.push (byteToU8 (BitVec.ofNat 8 (v.toNat >>> 24)))

@[inline] def pushLe32i (buf : ByteArray) (v : Int32) : ByteArray :=
  pushLe32 buf v.toUInt32

@[inline] def pushLe64 (buf : ByteArray) (v : UInt64) : ByteArray :=
  buf.push (byteToU8 (BitVec.ofNat 8 v.toNat))
    |>.push (byteToU8 (BitVec.ofNat 8 (v.toNat >>> 8)))
    |>.push (byteToU8 (BitVec.ofNat 8 (v.toNat >>> 16)))
    |>.push (byteToU8 (BitVec.ofNat 8 (v.toNat >>> 24)))
    |>.push (byteToU8 (BitVec.ofNat 8 (v.toNat >>> 32)))
    |>.push (byteToU8 (BitVec.ofNat 8 (v.toNat >>> 40)))
    |>.push (byteToU8 (BitVec.ofNat 8 (v.toNat >>> 48)))
    |>.push (byteToU8 (BitVec.ofNat 8 (v.toNat >>> 56)))

@[inline] def pushMemRM (buf : ByteArray) (regField : Nat) (base : X64Reg) (disp : Int32) : ByteArray :=
  let needSib := base.val % 8 == 4
  if disp == 0 && base.val % 8 != 5 then
    let b1 := buf.push (byteToU8 (modrmByte 0 regField base.val))
    if needSib then b1.push 0x24 else b1
  else if fitsInt8 disp then
    let b1 := buf.push (byteToU8 (modrmByte 1 regField base.val))
    let b2 := if needSib then b1.push 0x24 else b1
    b2.push (byteToU8 (BitVec.ofNat 8 disp.toUInt32.toNat))
  else
    let b1 := buf.push (byteToU8 (modrmByte 2 regField base.val))
    let b2 := if needSib then b1.push 0x24 else b1
    pushLe32i b2 disp

@[inline] def pushSibRM (buf : ByteArray) (regField : Nat) (base idx : X64Reg)
    (scaleLog2 : Fin 4) (disp : Int32) : ByteArray :=
  let sib := byteToU8 (sibByte scaleLog2 idx base)
  if disp == 0 && base.val % 8 != 5 then
    (buf.push (byteToU8 (modrmByte 0 regField 4))).push sib
  else if fitsInt8 disp then
    ((buf.push (byteToU8 (modrmByte 1 regField 4))).push sib).push (byteToU8 (BitVec.ofNat 8 disp.toUInt32.toNat))
  else
    pushLe32i ((buf.push (byteToU8 (modrmByte 2 regField 4))).push sib) disp

theorem pushRexOpt_eq (buf : ByteArray) (r x b : Bool) :
    pushRexOpt buf r x b = pushByteList buf (rexOpt r x b) := by
  unfold pushRexOpt rexOpt; split <;> rfl

theorem pushLe32_eq (buf : ByteArray) (v : UInt32) :
    pushLe32 buf v = pushByteList buf (le32 v) := rfl

theorem pushLe32i_eq (buf : ByteArray) (v : Int32) :
    pushLe32i buf v = pushByteList buf (le32i v) := rfl

theorem pushLe64_eq (buf : ByteArray) (v : UInt64) :
    pushLe64 buf v = pushByteList buf (le64 v) := rfl

theorem pushMemRM_eq (buf : ByteArray) (regField : Nat) (base : X64Reg) (disp : Int32) :
    pushMemRM buf regField base disp = pushByteList buf (encodeMemRM regField base disp) := by
  unfold pushMemRM encodeMemRM
  by_cases h0 : (disp == 0 && base.val % 8 != 5) = true
  · by_cases hs : (base.val % 8 == 4) = true <;> simp [h0, hs, pushByteList, byteToU8]
  · by_cases h8 : fitsInt8 disp = true
    · by_cases hs : (base.val % 8 == 4) = true <;> simp [h0, h8, hs, pushByteList, byteToU8]
    · by_cases hs : (base.val % 8 == 4) = true <;>
        simp [h0, h8, hs, pushLe32i_eq, pushByteList_append, pushByteList, byteToU8]

theorem pushSibRM_eq (buf : ByteArray) (regField : Nat) (base idx : X64Reg)
    (scaleLog2 : Fin 4) (disp : Int32) :
    pushSibRM buf regField base idx scaleLog2 disp =
      pushByteList buf (encodeSibRM regField base idx scaleLog2 disp) := by
  unfold pushSibRM encodeSibRM
  by_cases h0 : (disp == 0 && base.val % 8 != 5) = true
  · simp [h0, pushByteList]
  · by_cases h8 : fitsInt8 disp = true
    · simp [h0, h8, pushByteList]
    · simp [h0, h8, pushLe32i_eq, pushByteList_append, pushByteList]

end DirectByteArrayPush

end Trjitt.Emit.X64Encoder
