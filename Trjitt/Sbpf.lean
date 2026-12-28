import Trjitt.FastByteSlab
import Trjitt.ElfReloc

/-
  Trjitt.Sbpf
  Complete Solana sBPF v0..v3 Instruction Set Architecture, strict ELF64 `.so` loader,
  static bytecode verifier, and basic-block partitioner (zero external dependencies).

  Matches Agave 4.x / `solana-sbpf` 0.26.0 version flags exactly:
  - V0: Legacy sBPF (stack frame gaps, classic LDX/ST/STX, MUL/DIV/MOD, LDDW, LE, NEG, CALLX imm)
  - V1: SIMD-0166 (dynamic stack frames `add64 r10, imm`)
  - V2: SIMD-0174 + SIMD-0173 (PQR opcodes, moved memory classes, explicit sign-ext, reversed sub imm,
        no LDDW/LE/NEG, CALLX src)
  - V3: SIMD-0178 + SIMD-0189 + SIMD-0377 (static syscalls, stricter ELF, lower rodata vaddr,
        JMP32, CALLX dst, fixed stack frames without gaps)
-/

namespace Trjitt.Sbpf

/-- Solana sBPF ISA version (`e_flags` in ELF64 header). -/
inductive Version where
  | v0 | v1 | v2 | v3
  deriving Repr, BEq, DecidableEq, Inhabited

def Version.ofFlags (f : UInt32) : Option Version :=
  match f with
  | 0 => some .v0
  | 1 => some .v1
  | 2 => some .v2
  | 3 => some .v3
  | _ => none

def Version.manualStackFrameBump : Version → Bool
  | .v1 | .v2 => true
  | _         => false

def Version.stackFrameGaps : Version → Bool
  | .v0 => true
  | _   => false

def Version.enablePqr : Version → Bool
  | .v2 => true
  | _   => false

def Version.explicitSignExt : Version → Bool
  | .v2 => true
  | _   => false

def Version.swapSubImm : Version → Bool
  | .v2 => true
  | _   => false

def Version.disableNeg : Version → Bool
  | .v2 => true
  | _   => false

def Version.disableLddw : Version → Bool
  | .v2 => true
  | _   => false

def Version.disableLe : Version → Bool
  | .v2 => true
  | _   => false

def Version.moveMemClasses : Version → Bool
  | .v2 => true
  | _   => false

def Version.staticSyscalls : Version → Bool
  | .v3 => true
  | _   => false

def Version.enableJmp32 : Version → Bool
  | .v3 => true
  | _   => false

def Version.callxUsesSrc : Version → Bool
  | .v2 => true
  | _   => false

def Version.callxUsesDst : Version → Bool
  | .v3 => true
  | _   => false

def Version.lowerRodataVaddr : Version → Bool
  | .v3 => true
  | _   => false

/-- Register index `0..10` (`r10` = frame pointer). -/
abbrev Reg := UInt8

/-- Memory access width in bytes. -/
inductive MemWidth where
  | b1 | b2 | b4 | b8
  deriving Repr, BEq, DecidableEq, Inhabited

def MemWidth.bytes : MemWidth → UInt64
  | .b1 => 1
  | .b2 => 2
  | .b4 => 4
  | .b8 => 8

/-- ALU binary/unary operations (64-bit & 32-bit, including V2 PQR ops). -/
inductive AluOp where
  | add | sub | mul | div | or | and | lsh | rsh | neg | mod | xor | mov | arsh
  | sdiv | smod | uhmul | shmul | hor64
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Endianness conversion width (`LE` = `0xd4`, `BE` = `0xdc`). -/
inductive EndianKind where
  | le16 | le32 | le64 | be16 | be32 | be64
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Conditional branch predicates (`BPF_JMP64` and `BPF_JMP32`). -/
inductive JmpCond where
  | eq | gt | ge | set | ne | sgt | sge | lt | le | slt | sle
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Decoded sBPF instruction (canonical normalized IR across sBPF v0..v3). -/
inductive Insn where
  | alu64Imm    (op : AluOp) (dst : Reg) (imm : Int32)
  | alu64Reg    (op : AluOp) (dst src : Reg)
  | alu32Imm    (op : AluOp) (dst : Reg) (imm : Int32)
  | alu32Reg    (op : AluOp) (dst src : Reg)
  | endian      (kind : EndianKind) (dst : Reg)
  | lddw        (dst : Reg) (imm : UInt64)
  | ldx         (w : MemWidth) (dst src : Reg) (off : Int16)
  | stx         (w : MemWidth) (dst src : Reg) (off : Int16)
  | stImm       (w : MemWidth) (dst : Reg) (off : Int16) (imm : Int32)
  | ja          (off : Int16)
  | jcc64Imm    (cond : JmpCond) (dst : Reg) (off : Int16) (imm : Int32)
  | jcc64Reg    (cond : JmpCond) (dst src : Reg) (off : Int16)
  | jcc32Imm    (cond : JmpCond) (dst : Reg) (off : Int16) (imm : Int32)
  | jcc32Reg    (cond : JmpCond) (dst src : Reg) (off : Int16)
  | callImm     (targetPc : Nat)
  | callSyscall (hash : UInt32)
  | callReg     (reg : Reg)
  | exit
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Number of 8-byte sBPF slots consumed by an instruction. -/
def Insn.slots : Insn → Nat
  | .lddw _ _ => 2
  | _         => 1

/-- Whether an instruction terminates a basic block. -/
def Insn.isBlockTerminator : Insn → Bool
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _
  | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .callImm _ | .callSyscall _ | .callReg _ | .exit => true
  | _ => false

/-- Raw 8-byte little-endian sBPF instruction word. -/
structure RawWord where
  opc : UInt8
  dst : UInt8
  src : UInt8
  off : Int16
  imm : UInt32
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ### Little-Endian ByteArray Readers -/

def readU16LE (b : ByteArray) (i : Nat) : UInt16 :=
  (b.get! i).toUInt16 ||| ((b.get! (i + 1)).toUInt16 <<< 8)

def readU32LE (b : ByteArray) (i : Nat) : UInt32 :=
  (b.get! i).toUInt32 |||
  ((b.get! (i + 1)).toUInt32 <<< 8) |||
  ((b.get! (i + 2)).toUInt32 <<< 16) |||
  ((b.get! (i + 3)).toUInt32 <<< 24)

def readU64LE (b : ByteArray) (i : Nat) : UInt64 :=
  (readU32LE b i).toUInt64 ||| ((readU32LE b (i + 4)).toUInt64 <<< 32)

def readRawWord (text : ByteArray) (pc : Nat) : Option RawWord :=
  let off := pc * 8
  if off + 8 ≤ text.size then
    let opc  := text.get! off
    let regs := text.get! (off + 1)
    let dst  := regs &&& 0x0F
    let src  := (regs >>> 4) &&& 0x0F
    let o16  := Int16.ofUInt16 (readU16LE text (off + 2))
    let imm  := readU32LE text (off + 4)
    some { opc, dst, src, off := o16, imm }
  else
    none

private theorem halves (lo hi : UInt32) :
    let w := lo.toUInt64 ||| (hi.toUInt64 <<< 32)
    w.toUInt32 = lo ∧ (w >>> 32).toUInt32 = hi := by
  dsimp only
  constructor <;> apply UInt32.eq_of_toBitVec_eq <;> apply BitVec.eq_of_getLsbD_eq <;> intro i h <;>
    simp (disch := omega) [BitVec.getLsbD_of_ge]

private theorem fields (a b c d : UInt8) :
    let lo := a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)
    let w := lo
    w.toUInt8 = a ∧ (w >>> 8).toUInt8 = b ∧ (w >>> 16).toUInt16 = (c.toUInt16 ||| (d.toUInt16 <<< 8)) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  all_goals
    first | apply UInt8.eq_of_toBitVec_eq | apply UInt16.eq_of_toBitVec_eq | apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i h
    simp (disch := omega) [BitVec.getLsbD_of_ge]
  · simp [show ¬ 8 + i < 8 by omega, show 8 + i < 16 by omega, show 8 + i < 24 by omega]
  · by_cases h8 : i < 8 <;>
      simp [show ¬ 16 + i < 16 by omega, show (16 + i < 24) = (i < 8) by apply propext; omega,
        show 16 + i - 24 = i - 8 by omega, h8]

/-- A complete instruction slot needs one unaligned read. The bounds test
    distinguishes truncated input from a genuine zero word. -/
@[inline] def readRawWordFast (text : ByteArray) (pc : Nat) : Option RawWord :=
  let off := pc * 8
  if off + 8 ≤ text.size then
    let w := FastByteSlab.baReadU64LE text off
    let lo := w.toUInt32
    let regs := (lo >>> 8).toUInt8
    some ⟨lo.toUInt8, regs &&& 15, (regs >>> 4) &&& 15,
          Int16.ofUInt16 (lo >>> 16).toUInt16, (w >>> 32).toUInt32⟩
  else none

theorem readRawWord_eq_fast : readRawWord = readRawWordFast := by
  funext text pc
  unfold readRawWord readRawWordFast
  dsimp only
  split
  · rename_i h
    have hw : FastByteSlab.baReadU64LE text (pc * 8) = readU64LE text (pc * 8) := by
      simp only [FastByteSlab.baReadU64LE, FastByteSlab.baReadU32LE, h,
        show pc * 8 + 4 ≤ text.size by omega, ↓reduceIte]
      rfl
    rw [hw]
    have h1 := halves (readU32LE text (pc * 8)) (readU32LE text (pc * 8 + 4))
    have h2 := fields (text.get! (pc * 8)) (text.get! (pc * 8 + 1))
      (text.get! (pc * 8 + 2)) (text.get! (pc * 8 + 3))
    unfold readU64LE
    rw [h1.1, h1.2]
    unfold readU32LE
    rw [h2.1, h2.2.1, h2.2.2]
    rfl
  · rfl

#trjitt_verify_axioms readRawWord_eq_fast

/-- Static verification error codes. -/
inductive VerifyError where
  | emptyProgram
  | unalignedText
  | invalidOpcode (pc : Nat) (opc : UInt8)
  | invalidRegister (pc : Nat) (reg : UInt8)
  | writeToR10 (pc : Nat)
  | unalignedStackBump (pc : Nat) (imm : Int32)
  | truncatedLddw (pc : Nat)
  | invalidLddwSecondSlot (pc : Nat)
  | divByZeroImm (pc : Nat)
  | shiftOverflowImm (pc : Nat) (imm : Int32)
  | jumpOutOfBounds (pc : Nat) (target : Int)
  | jumpIntoLddwMiddle (pc : Nat) (target : Nat)
  | callOutOfBounds (pc : Nat) (target : Int)
  | invalidEndianImm (pc : Nat) (imm : UInt32)
  | invalidElf (msg : String)
  deriving Repr, BEq, DecidableEq

-- Keep the opcode table transparent to proofs that unfold the decoder.
-- The command elaborator needs the pure reader, while native verification
-- can use the slab reader. Both instantiate exactly the same term.
local macro "decodeSlots " read:ident ver:ident text:ident pc:ident permissiveV3Call:ident : term =>
  `((do
  let some w := $read $text $pc | throw (.invalidOpcode $pc 0)
  let opc  := w.opc
  let immS : Int32 := Int32.ofUInt32 w.imm
  let numInsns := ($text).size / 8
  match opc with
  -- 16-byte LDDW (0x18), disabled in V2
  | 0x18 =>
    if ($ver).disableLddw then throw (.invalidOpcode $pc opc)
    let some w2 := $read $text ($pc + 1) | throw (.truncatedLddw $pc)
    -- Agave `check_load_dw`: the 2nd slot only needs opcode `0x00` (its dst/src/off are ignored).
    if w2.opc != 0x00 then
      throw (.invalidLddwSecondSlot $pc)
    let full : UInt64 := w.imm.toUInt64 ||| (w2.imm.toUInt64 <<< 32)
    return .lddw w.dst full
  -- Classic memory loads (LDX: V0, V1, V3)
  | 0x71 => if ($ver).moveMemClasses then throw (.invalidOpcode $pc opc) else return .ldx .b1 w.dst w.src w.off
  | 0x69 => if ($ver).moveMemClasses then throw (.invalidOpcode $pc opc) else return .ldx .b2 w.dst w.src w.off
  | 0x61 => if ($ver).moveMemClasses then throw (.invalidOpcode $pc opc) else return .ldx .b4 w.dst w.src w.off
  | 0x79 => if ($ver).moveMemClasses then throw (.invalidOpcode $pc opc) else return .ldx .b8 w.dst w.src w.off
  -- Classic memory stores (STX: V0, V1, V3)
  | 0x73 => if ($ver).moveMemClasses then throw (.invalidOpcode $pc opc) else return .stx .b1 w.dst w.src w.off
  | 0x6b => if ($ver).moveMemClasses then throw (.invalidOpcode $pc opc) else return .stx .b2 w.dst w.src w.off
  | 0x63 => if ($ver).moveMemClasses then throw (.invalidOpcode $pc opc) else return .stx .b4 w.dst w.src w.off
  | 0x7b => if ($ver).moveMemClasses then throw (.invalidOpcode $pc opc) else return .stx .b8 w.dst w.src w.off
  -- Classic immediate memory stores (ST: V0, V1, V3)
  | 0x72 => if ($ver).moveMemClasses then throw (.invalidOpcode $pc opc) else return .stImm .b1 w.dst w.off immS
  | 0x6a => if ($ver).moveMemClasses then throw (.invalidOpcode $pc opc) else return .stImm .b2 w.dst w.off immS
  | 0x62 => if ($ver).moveMemClasses then throw (.invalidOpcode $pc opc) else return .stImm .b4 w.dst w.off immS
  | 0x7a => if ($ver).moveMemClasses then throw (.invalidOpcode $pc opc) else return .stImm .b8 w.dst w.off immS
  -- ALU32 immediate (always enabled)
  | 0x04 => return .alu32Imm .add  w.dst immS
  | 0x14 => return .alu32Imm .sub  w.dst immS
  | 0x24 => if ($ver).enablePqr then throw (.invalidOpcode $pc opc) else return .alu32Imm .mul w.dst immS
  | 0x34 => if ($ver).enablePqr then throw (.invalidOpcode $pc opc) else return .alu32Imm .div w.dst immS
  | 0x44 => return .alu32Imm .or   w.dst immS
  | 0x54 => return .alu32Imm .and  w.dst immS
  | 0x64 => return .alu32Imm .lsh  w.dst immS
  | 0x74 => return .alu32Imm .rsh  w.dst immS
  | 0x84 => if ($ver).disableNeg then throw (.invalidOpcode $pc opc) else return .alu32Imm .neg w.dst 0
  | 0x94 => if ($ver).enablePqr then throw (.invalidOpcode $pc opc) else return .alu32Imm .mod w.dst immS
  | 0xa4 => return .alu32Imm .xor  w.dst immS
  | 0xb4 => return .alu32Imm .mov  w.dst immS
  | 0xc4 => return .alu32Imm .arsh w.dst immS
  -- ALU32 register / V2 moved LDX
  | 0x0c => return .alu32Reg .add  w.dst w.src
  | 0x1c => return .alu32Reg .sub  w.dst w.src
  | 0x2c => if ($ver).moveMemClasses then return .ldx .b1 w.dst w.src w.off else return .alu32Reg .mul w.dst w.src
  | 0x3c => if ($ver).moveMemClasses then return .ldx .b2 w.dst w.src w.off else return .alu32Reg .div w.dst w.src
  | 0x4c => return .alu32Reg .or   w.dst w.src
  | 0x5c => return .alu32Reg .and  w.dst w.src
  | 0x6c => return .alu32Reg .lsh  w.dst w.src
  | 0x7c => return .alu32Reg .rsh  w.dst w.src
  | 0x8c => if ($ver).moveMemClasses then return .ldx .b4 w.dst w.src w.off else throw (.invalidOpcode $pc opc)
  | 0x9c => if ($ver).moveMemClasses then return .ldx .b8 w.dst w.src w.off else return .alu32Reg .mod w.dst w.src
  | 0xac => return .alu32Reg .xor  w.dst w.src
  | 0xbc => return .alu32Reg .mov  w.dst w.src
  | 0xcc => return .alu32Reg .arsh w.dst w.src
  -- ALU64 immediate / V2 moved ST_IMM
  | 0x07 => return .alu64Imm .add  w.dst immS
  | 0x17 => return .alu64Imm .sub  w.dst immS
  | 0x27 => if ($ver).moveMemClasses then return .stImm .b1 w.dst w.off immS else return .alu64Imm .mul w.dst immS
  | 0x37 => if ($ver).moveMemClasses then return .stImm .b2 w.dst w.off immS else return .alu64Imm .div w.dst immS
  | 0x47 => return .alu64Imm .or   w.dst immS
  | 0x57 => return .alu64Imm .and  w.dst immS
  | 0x67 => return .alu64Imm .lsh  w.dst immS
  | 0x77 => return .alu64Imm .rsh  w.dst immS
  | 0x87 => if ($ver).moveMemClasses then return .stImm .b4 w.dst w.off immS else return .alu64Imm .neg w.dst 0
  | 0x97 => if ($ver).moveMemClasses then return .stImm .b8 w.dst w.off immS else return .alu64Imm .mod w.dst immS
  | 0xa7 => return .alu64Imm .xor  w.dst immS
  | 0xb7 => return .alu64Imm .mov  w.dst immS
  | 0xc7 => return .alu64Imm .arsh w.dst immS
  | 0xf7 => if ($ver).disableLddw then return .alu64Imm .hor64 w.dst immS else throw (.invalidOpcode $pc opc)
  -- ALU64 register / V2 moved ST_REG
  | 0x0f => return .alu64Reg .add  w.dst w.src
  | 0x1f => return .alu64Reg .sub  w.dst w.src
  | 0x2f => if ($ver).moveMemClasses then return .stx .b1 w.dst w.src w.off else return .alu64Reg .mul w.dst w.src
  | 0x3f => if ($ver).moveMemClasses then return .stx .b2 w.dst w.src w.off else return .alu64Reg .div w.dst w.src
  | 0x4f => return .alu64Reg .or   w.dst w.src
  | 0x5f => return .alu64Reg .and  w.dst w.src
  | 0x6f => return .alu64Reg .lsh  w.dst w.src
  | 0x7f => return .alu64Reg .rsh  w.dst w.src
  | 0x8f => if ($ver).moveMemClasses then return .stx .b4 w.dst w.src w.off else throw (.invalidOpcode $pc opc)
  | 0x9f => if ($ver).moveMemClasses then return .stx .b8 w.dst w.src w.off else return .alu64Reg .mod w.dst w.src
  | 0xaf => return .alu64Reg .xor  w.dst w.src
  | 0xbf => return .alu64Reg .mov  w.dst w.src
  | 0xcf => return .alu64Reg .arsh w.dst w.src
  -- Class 0x06: PQR in V2 vs JMP32 in V3 (mutually exclusive!)
  | 0x16 => if ($ver).enableJmp32 then return .jcc32Imm .eq  w.dst w.off immS else throw (.invalidOpcode $pc opc)
  | 0x1e => if ($ver).enableJmp32 then return .jcc32Reg .eq  w.dst w.src w.off else throw (.invalidOpcode $pc opc)
  | 0x26 => if ($ver).enableJmp32 then return .jcc32Imm .gt  w.dst w.off immS else throw (.invalidOpcode $pc opc)
  | 0x2e => if ($ver).enableJmp32 then return .jcc32Reg .gt  w.dst w.src w.off else throw (.invalidOpcode $pc opc)
  | 0x36 =>
    if ($ver).enablePqr then return .alu64Imm .uhmul w.dst immS
    else if ($ver).enableJmp32 then return .jcc32Imm .ge w.dst w.off immS
    else throw (.invalidOpcode $pc opc)
  | 0x3e =>
    if ($ver).enablePqr then return .alu64Reg .uhmul w.dst w.src
    else if ($ver).enableJmp32 then return .jcc32Reg .ge w.dst w.src w.off
    else throw (.invalidOpcode $pc opc)
  | 0x46 =>
    if ($ver).enablePqr then return .alu32Imm .div w.dst immS
    else if ($ver).enableJmp32 then return .jcc32Imm .set w.dst w.off immS
    else throw (.invalidOpcode $pc opc)
  | 0x4e =>
    if ($ver).enablePqr then return .alu32Reg .div w.dst w.src
    else if ($ver).enableJmp32 then return .jcc32Reg .set w.dst w.src w.off
    else throw (.invalidOpcode $pc opc)
  | 0x56 =>
    if ($ver).enablePqr then return .alu64Imm .div w.dst immS
    else if ($ver).enableJmp32 then return .jcc32Imm .ne w.dst w.off immS
    else throw (.invalidOpcode $pc opc)
  | 0x5e =>
    if ($ver).enablePqr then return .alu64Reg .div w.dst w.src
    else if ($ver).enableJmp32 then return .jcc32Reg .ne w.dst w.src w.off
    else throw (.invalidOpcode $pc opc)
  | 0x66 =>
    if ($ver).enablePqr then return .alu32Imm .mod w.dst immS
    else if ($ver).enableJmp32 then return .jcc32Imm .sgt w.dst w.off immS
    else throw (.invalidOpcode $pc opc)
  | 0x6e =>
    if ($ver).enablePqr then return .alu32Reg .mod w.dst w.src
    else if ($ver).enableJmp32 then return .jcc32Reg .sgt w.dst w.src w.off
    else throw (.invalidOpcode $pc opc)
  | 0x76 =>
    if ($ver).enablePqr then return .alu64Imm .mod w.dst immS
    else if ($ver).enableJmp32 then return .jcc32Imm .sge w.dst w.off immS
    else throw (.invalidOpcode $pc opc)
  | 0x7e =>
    if ($ver).enablePqr then return .alu64Reg .mod w.dst w.src
    else if ($ver).enableJmp32 then return .jcc32Reg .sge w.dst w.src w.off
    else throw (.invalidOpcode $pc opc)
  | 0x86 => if ($ver).enablePqr then return .alu32Imm .mul w.dst immS else throw (.invalidOpcode $pc opc)
  | 0x8e => if ($ver).enablePqr then return .alu32Reg .mul w.dst w.src else throw (.invalidOpcode $pc opc)
  | 0x96 => if ($ver).enablePqr then return .alu64Imm .mul w.dst immS else throw (.invalidOpcode $pc opc)
  | 0x9e => if ($ver).enablePqr then return .alu64Reg .mul w.dst w.src else throw (.invalidOpcode $pc opc)
  | 0xa6 => if ($ver).enableJmp32 then return .jcc32Imm .lt w.dst w.off immS else throw (.invalidOpcode $pc opc)
  | 0xae => if ($ver).enableJmp32 then return .jcc32Reg .lt w.dst w.src w.off else throw (.invalidOpcode $pc opc)
  | 0xb6 =>
    if ($ver).enablePqr then return .alu64Imm .shmul w.dst immS
    else if ($ver).enableJmp32 then return .jcc32Imm .le w.dst w.off immS
    else throw (.invalidOpcode $pc opc)
  | 0xbe =>
    if ($ver).enablePqr then return .alu64Reg .shmul w.dst w.src
    else if ($ver).enableJmp32 then return .jcc32Reg .le w.dst w.src w.off
    else throw (.invalidOpcode $pc opc)
  | 0xc6 =>
    if ($ver).enablePqr then return .alu32Imm .sdiv w.dst immS
    else if ($ver).enableJmp32 then return .jcc32Imm .slt w.dst w.off immS
    else throw (.invalidOpcode $pc opc)
  | 0xce =>
    if ($ver).enablePqr then return .alu32Reg .sdiv w.dst w.src
    else if ($ver).enableJmp32 then return .jcc32Reg .slt w.dst w.src w.off
    else throw (.invalidOpcode $pc opc)
  | 0xd6 =>
    if ($ver).enablePqr then return .alu64Imm .sdiv w.dst immS
    else if ($ver).enableJmp32 then return .jcc32Imm .sle w.dst w.off immS
    else throw (.invalidOpcode $pc opc)
  | 0xde =>
    if ($ver).enablePqr then return .alu64Reg .sdiv w.dst w.src
    else if ($ver).enableJmp32 then return .jcc32Reg .sle w.dst w.src w.off
    else throw (.invalidOpcode $pc opc)
  | 0xe6 => if ($ver).enablePqr then return .alu32Imm .smod w.dst immS else throw (.invalidOpcode $pc opc)
  | 0xee => if ($ver).enablePqr then return .alu32Reg .smod w.dst w.src else throw (.invalidOpcode $pc opc)
  | 0xf6 => if ($ver).enablePqr then return .alu64Imm .smod w.dst immS else throw (.invalidOpcode $pc opc)
  | 0xfe => if ($ver).enablePqr then return .alu64Reg .smod w.dst w.src else throw (.invalidOpcode $pc opc)
  -- Endianness (`LE` = 0xd4 disabled in V2, `BE` = 0xdc always enabled)
  | 0xd4 =>
    if ($ver).disableLe then throw (.invalidOpcode $pc opc)
    match w.imm with
    | 16 => return .endian .le16 w.dst
    | 32 => return .endian .le32 w.dst
    | 64 => return .endian .le64 w.dst
    | _  => throw (.invalidEndianImm $pc w.imm)
  | 0xdc =>
    match w.imm with
    | 16 => return .endian .be16 w.dst
    | 32 => return .endian .be32 w.dst
    | 64 => return .endian .be64 w.dst
    | _  => throw (.invalidEndianImm $pc w.imm)
  -- 64-bit branches (`BPF_JMP64`)
  | 0x05 => return .ja w.off
  | 0x15 => return .jcc64Imm .eq  w.dst w.off immS
  | 0x25 => return .jcc64Imm .gt  w.dst w.off immS
  | 0x35 => return .jcc64Imm .ge  w.dst w.off immS
  | 0x45 => return .jcc64Imm .set w.dst w.off immS
  | 0x55 => return .jcc64Imm .ne  w.dst w.off immS
  | 0x65 => return .jcc64Imm .sgt w.dst w.off immS
  | 0x75 => return .jcc64Imm .sge w.dst w.off immS
  | 0xa5 => return .jcc64Imm .lt  w.dst w.off immS
  | 0xb5 => return .jcc64Imm .le  w.dst w.off immS
  | 0xc5 => return .jcc64Imm .slt w.dst w.off immS
  | 0xd5 => return .jcc64Imm .sle w.dst w.off immS
  | 0x1d => return .jcc64Reg .eq  w.dst w.src w.off
  | 0x2d => return .jcc64Reg .gt  w.dst w.src w.off
  | 0x3d => return .jcc64Reg .ge  w.dst w.src w.off
  | 0x4d => return .jcc64Reg .set w.dst w.src w.off
  | 0x5d => return .jcc64Reg .ne  w.dst w.src w.off
  | 0x6d => return .jcc64Reg .sgt w.dst w.src w.off
  | 0x7d => return .jcc64Reg .sge w.dst w.src w.off
  | 0xad => return .jcc64Reg .lt  w.dst w.src w.off
  | 0xbd => return .jcc64Reg .le  w.dst w.src w.off
  | 0xcd => return .jcc64Reg .slt w.dst w.src w.off
  | 0xdd => return .jcc64Reg .sle w.dst w.src w.off
  -- Calls & exit
  | 0x85 =>
    if ($ver).staticSyscalls then
      if w.src == 1 then
        let tgt : Int := ($pc : Int) + 1 + immS.toInt
        if tgt < 0 || tgt ≥ numInsns then
          if $permissiveV3Call then return .callImm numInsns
          else throw (.callOutOfBounds $pc tgt)
        return .callImm tgt.toNat
      else if w.src == 0 then
        return .callSyscall w.imm
      else if $permissiveV3Call then
        return .callImm numInsns
      else
        throw (.invalidOpcode $pc opc)
    else
      -- V0..V2: `src = 0` is syscall hash (or relocated internal call handled at ELF load).
      if w.src == 1 then
        let tgt : Int := ($pc : Int) + 1 + immS.toInt
        if tgt < 0 || tgt ≥ numInsns then throw (.callOutOfBounds $pc tgt)
        return .callImm tgt.toNat
      else
        return .callSyscall w.imm
  | 0x8d =>
    -- Agave `check_callx_register`: the FULL register index (`imm` for v0/v1) must lie in `0..9`;
    -- out-of-range `imm` maps to `0xFF` so `checkInsnStatic` rejects it (never truncated).
    let r : Reg :=
      if ($ver).callxUsesDst then w.dst
      else if ($ver).callxUsesSrc then w.src
      else if w.imm < 16 then w.imm.toUInt8 else 0xFF
    return .callReg r
  | 0x95 => return .exit
  | _ => throw (.invalidOpcode $pc opc) : Except VerifyError Insn))

/-- Decode a single sBPF instruction at `pc` (consuming 1 or 2 raw 8-byte slots),
    enforcing all Agave 4.x / `solana-sbpf` 0.26.0 version gating rules.
    When `permissiveV3Call = true` (used by `verifyProgramWithConfig`), sBPF v3 `CALL_IMM`
    (`0x85`) with `src > 1` (checked `≤ 10` by `checkRegistersRaw`) or out-of-bounds `src = 1`
    target is decoded as `.callImm numInsns` so runtime `stepInsn` halts with
    `UnsupportedInstruction` (matching `solana-sbpf` verifier vs runtime semantics). -/
def decodeAtWithMode (ver : Version) (text : ByteArray) (pc : Nat)
    (permissiveV3Call : Bool := false) : Except VerifyError Insn :=
  decodeSlots readRawWord ver text pc permissiveV3Call

@[inline] def decodeSlotsFast (ver : Version) (text : ByteArray) (pc : Nat)
    (perm : Bool) : Except VerifyError Insn :=
  decodeSlots readRawWordFast ver text pc perm

theorem decodeSlotsFast_eq : @decodeAtWithMode = decodeSlotsFast := by
  funext ver text pc perm
  unfold decodeAtWithMode decodeSlotsFast
  rw [readRawWord_eq_fast]

#trjitt_verify_axioms decodeSlotsFast_eq

/-- Strict instruction decoder (`permissiveV3Call = false`). -/
def decodeAt (ver : Version) (text : ByteArray) (pc : Nat) : Except VerifyError Insn :=
  decodeAtWithMode ver text pc false

/-- Like `solana-sbpf`, all versions reject `0x9d`. The sole EXIT opcode is `0x95`. -/
theorem decodeAt_0x9d_rejected (ver : Version) (text : ByteArray) (pc : Nat) (w : RawWord)
    (hread : readRawWord text pc = some w) (hop : w.opc = 0x9d) :
    decodeAt ver text pc = .error (.invalidOpcode pc 0x9d) := by
  rw [decodeAt, decodeAtWithMode, hread]
  cases w with
  | mk opc dst src off imm =>
    change opc = 0x9d at hop
    subst opc
    rfl

/-! ### Static Verifier & Basic Block Partitioner -/

/-- Check register validity and `r10` immutability for a decoded instruction. -/
def checkInsnStaticWithMode (ver : Version) (pc numInsns : Nat) (insn : Insn)
    (permissiveV3Call : Bool := false) : Except VerifyError Unit := do
  let checkSrc (r : Reg) : Except VerifyError Unit :=
    if r > 10 then throw (.invalidRegister pc r) else pure ()
  let checkDstWrite (r : Reg) : Except VerifyError Unit :=
    if r > 10 then throw (.invalidRegister pc r)
    else if r == 10 then throw (.writeToR10 pc)
    else pure ()
  let checkShift (imm : Int32) (bits : Int) : Except VerifyError Unit :=
    if imm.toInt < 0 || imm.toInt ≥ bits then throw (.shiftOverflowImm pc imm) else pure ()
  let checkDivImm (imm : Int32) : Except VerifyError Unit :=
    if imm == 0 then throw (.divByZeroImm pc) else pure ()
  let checkJmpOff (off : Int16) : Except VerifyError Unit :=
    let tgt : Int := (pc : Int) + 1 + off.toInt
    if tgt < 0 || tgt ≥ numInsns then throw (.jumpOutOfBounds pc tgt) else pure ()
  match insn with
  | .alu64Imm op dst imm =>
    if dst == 10 && op == .add && ver.manualStackFrameBump then
      if imm.toInt % 64 != 0 then throw (.unalignedStackBump pc imm)
    else
      checkDstWrite dst
    match op with
    | .div | .mod | .sdiv | .smod => checkDivImm imm
    | .lsh | .rsh | .arsh => checkShift imm 64
    | _ => pure ()
  | .alu64Reg _ dst src =>
    checkDstWrite dst; checkSrc src
  | .alu32Imm op dst imm =>
    checkDstWrite dst
    match op with
    | .div | .mod | .sdiv | .smod => checkDivImm imm
    | .lsh | .rsh | .arsh => checkShift imm 32
    | _ => pure ()
  | .alu32Reg _ dst src =>
    checkDstWrite dst; checkSrc src
  | .endian _ dst =>
    checkDstWrite dst
  | .lddw dst _ =>
    checkDstWrite dst
  | .ldx _ dst src _ =>
    checkDstWrite dst; checkSrc src
  | .stx _ dst src _ =>
    checkSrc dst; checkSrc src
  | .stImm _ dst _ _ =>
    checkSrc dst
  | .ja off =>
    checkJmpOff off
  | .jcc64Imm _ dst off _ =>
    checkSrc dst; checkJmpOff off
  | .jcc64Reg _ dst src off =>
    checkSrc dst; checkSrc src; checkJmpOff off
  | .jcc32Imm _ dst off _ =>
    checkSrc dst; checkJmpOff off
  | .jcc32Reg _ dst src off =>
    checkSrc dst; checkSrc src; checkJmpOff off
  | .callImm tgt =>
    if !permissiveV3Call && tgt ≥ numInsns then throw (.callOutOfBounds pc tgt)
  | .callSyscall _ => pure ()
  | .callReg r =>
    if r ≥ 10 then throw (.invalidRegister pc r)
  | .exit => pure ()

def checkInsnStatic (ver : Version) (pc numInsns : Nat) (insn : Insn) : Except VerifyError Unit :=
  checkInsnStaticWithMode ver pc numInsns insn false

/-- Agave `solana-sbpf` `check_registers`, applied to the raw first slot of EVERY instruction
(including jumps, calls and `exit`): `src ≤ 10`; `dst ≤ 9`, or `dst = 10` only as the base of a
`ST`/`STX` store or as the `add64 r10, imm` dynamic stack-frame bump (`v1`/`v2`). -/
@[inline] def checkRegistersRaw (ver : Version) (pc : Nat) (w : RawWord) (insn : Insn) :
    Except VerifyError Unit := do
  if w.src > 10 then throw (.invalidRegister pc w.src)
  let isStore : Bool := match insn with
    | .stx _ _ _ _ | .stImm _ _ _ _ => true
    | _ => false
  if w.dst ≤ 9 || (w.dst == 10 && isStore) then pure ()
  else if w.dst == 10 then
    if ver.manualStackFrameBump && w.opc == 0x07 then pure () else throw (.writeToR10 pc)
  else throw (.invalidRegister pc w.dst)

/-- A decoded basic block starting at sBPF PC `startPc` with `insnCount` instructions (CU cost). -/
structure BasicBlock where
  startPc   : Nat
  endPc     : Nat   -- exclusive sBPF PC
  insnCount : Nat   -- exact number of sBPF instructions (1 CU each, including LDDW = 1)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Identifier for the 4 canonical Solana VM memory regions in priority order. -/
inductive MemRegionId where
  | stack | input | heap | rodata
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Configurable Agave / `solana-sbpf` VM parameters (`Config`). -/
structure AgaveConfig where
  textVaddr            : UInt64 := 0x100000000
  maxCallDepth         : Nat    := 64
  stackFrameSize       : Nat    := 4096
  enableStackFrameGaps : Bool   := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Standard default `AgaveConfig`, the same for every sBPF version: the text at `0x1_0000_0000`
    (in v3 the read-only data moved down to 0 and the text stayed, `MM_BYTECODE_START`),
    64 call depth, 4096-byte contiguous frames. -/
def AgaveConfig.forVersion (_ver : Version) : AgaveConfig := { textVaddr := 0x100000000 }

/-- Fully verified sBPF program ready for Eager or On-the-Fly JIT compilation. -/
structure VerifiedProgram where
  version    : Version
  entryPc    : Nat
  numSlots   : Nat
  /-- Slot array indexed by sBPF PC: `some insn` for instruction start, `none` for LDDW slot 2. -/
  insns      : Array (Option Insn)
  /-- `isLeader[pc] = true` iff `pc` begins a basic block. -/
  isLeader   : Array Bool
  /-- Ordered list of basic blocks covering all valid instruction PCs. -/
  blocks     : Array BasicBlock
  /-- Map from `pc` to `blockIndex` (`none` if `pc` is not a block leader). -/
  pcToBlock  : Array (Option Nat)
  /-- Configurable Agave / `solana-sbpf` VM parameters (defaults to `{}` for full compatibility). -/
  cfg        : AgaveConfig := {}
  deriving Repr, Inhabited

/-- Compute jump target PC (when verified in bounds). -/
def jumpTargetPc (pc : Nat) (off : Int16) : Nat :=
  ((pc : Int) + 1 + off.toInt).toNat

/-- `jumpTargetPc` without a signed number: every pass asks it for every branch. -/
@[inline] def jumpTargetPcFast (pc : Nat) (off : Int16) : Nat :=
  if off.toUInt16 < 0x8000 then pc + 1 + off.toUInt16.toNat else pc + 1 - (0 - off.toUInt16).toNat

@[csimp] theorem jumpTargetPc_eq_fast : @jumpTargetPc = @jumpTargetPcFast := by
  funext pc off
  have h : off.toInt = if 2 * off.toUInt16.toNat < 2 ^ 16 then (off.toUInt16.toNat : Int) else (off.toUInt16.toNat : Int) - (2 ^ 16 : Nat) :=
    BitVec.toInt_eq_toNat_cond off.toBitVec
  have hb := off.toUInt16.toNat_lt
  have hs : (0 - off.toUInt16).toNat = (2 ^ 16 - off.toUInt16.toNat) % 2 ^ 16 := by
    rw [UInt16.toNat_sub]; rfl
  unfold jumpTargetPc jumpTargetPcFast
  rw [h, hs]
  split <;> rename_i hu
  · have hu : off.toUInt16.toNat < 0x8000 := by omega
    rw [ite_eq_left (UInt16.lt_iff_toNat_lt.mpr hu)]; omega
  · rw [ite_eq_right (fun h => by have h : off.toUInt16.toNat < 0x8000 := UInt16.lt_iff_toNat_lt.mp h; omega)]; omega

theorem Insn.slots_pos (i : Insn) : 1 ≤ i.slots := by
  cases i <;> simp [Insn.slots]

/-- Pass 1 of `verifyProgramWithConfig`: total tail-recursive decode & static-check loop. -/
def verifyDecodeLoopWithMode (ver : Version) (text : ByteArray) (numSlots : Nat)
    (pc : Nat) (insns : Array (Option Insn)) (permissiveV3Call : Bool := false) :
    Except VerifyError (Array (Option Insn)) :=
  if h : pc < numSlots then
    match decodeAtWithMode ver text pc permissiveV3Call with
    | .error e => .error e
    | .ok insn =>
      match readRawWord text pc with
      | none => .error (.invalidOpcode pc 0)
      | some w =>
        match checkRegistersRaw ver pc w insn with
        | .error e => .error e
        | .ok () =>
          match checkInsnStaticWithMode ver pc numSlots insn permissiveV3Call with
          | .error e => .error e
          | .ok () =>
            have : numSlots - (pc + insn.slots) < numSlots - pc := by
              have := insn.slots_pos; omega
            verifyDecodeLoopWithMode ver text numSlots (pc + insn.slots)
              (insns.set! pc (some insn)) permissiveV3Call
  else
    .ok insns
termination_by numSlots - pc

/-- Pass 1 of `verifyProgram`: total tail-recursive instruction decode and static-check loop. -/
def verifyDecodeLoop (ver : Version) (text : ByteArray) (numSlots : Nat)
    (pc : Nat) (insns : Array (Option Insn)) : Except VerifyError (Array (Option Insn)) :=
  verifyDecodeLoopWithMode ver text numSlots pc insns false

/-- Single-slot step of Pass 2 (`verifyMarkLeadersLoopWithMode`): validate target & mark leaders. -/
def verifyMarkLeadersStepWithMode (numSlots : Nat) (insns : Array (Option Insn)) (i : Nat)
    (isLeader : Array Bool) (permissiveV3Call : Bool := false) :
    Except VerifyError (Array Bool) :=
  match insns[i]! with
  | none => .ok isLeader
  | some insn =>
    let checkTgt (tgt : Nat) : Except VerifyError Unit :=
      if tgt ≥ numSlots then .error (.jumpOutOfBounds i tgt)
      else if insns[tgt]!.isNone then .error (.jumpIntoLddwMiddle i tgt)
      else .ok ()
    match insn with
    | .ja off
    | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
    | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
      let tgt := jumpTargetPc i off
      match checkTgt tgt with
      | .error e => .error e
      | .ok () =>
        let l1 := isLeader.set! tgt true
        .ok (if i + 1 < numSlots then l1.set! (i + 1) true else l1)
    | .callImm tgt =>
      if permissiveV3Call && decide (tgt ≥ numSlots) then
        -- An unresolved v3 call, or one out of the text, halts with `UnsupportedInstruction` at the
        -- call. One into the second slot of an `lddw` is refused, as before v3: solana-sbpf enters
        -- the frame and halts one instruction later, or at the depth limit.
        .ok (if i + 1 < numSlots then isLeader.set! (i + 1) true else isLeader)
      else
        match checkTgt tgt with
        | .error e => .error e
        | .ok () =>
          let l1 := isLeader.set! tgt true
          .ok (if i + 1 < numSlots then l1.set! (i + 1) true else l1)
    | .callSyscall _ | .callReg _ | .exit =>
      .ok (if i + 1 < numSlots then isLeader.set! (i + 1) true else isLeader)
    | _ => .ok isLeader

def verifyMarkLeadersStep (numSlots : Nat) (insns : Array (Option Insn)) (i : Nat)
    (isLeader : Array Bool) : Except VerifyError (Array Bool) :=
  verifyMarkLeadersStepWithMode numSlots insns i isLeader false

/-- Pass 2 of `verifyProgramWithConfig`: structurally-recursive target validation & leader marking. -/
def verifyMarkLeadersLoopWithMode (numSlots : Nat) (insns : Array (Option Insn))
    (permissiveV3Call : Bool := false) :
    Nat → Nat → Array Bool → Except VerifyError (Array Bool)
  | 0, _, isLeader => .ok isLeader
  | rem + 1, i, isLeader =>
    match verifyMarkLeadersStepWithMode numSlots insns i isLeader permissiveV3Call with
    | .error e => .error e
    | .ok l' => verifyMarkLeadersLoopWithMode numSlots insns permissiveV3Call rem (i + 1) l'

/-- Pass 2 of `verifyProgram`: total structurally-recursive target validation and leader marking. -/
def verifyMarkLeadersLoop (numSlots : Nat) (insns : Array (Option Insn)) :
    Nat → Nat → Array Bool → Except VerifyError (Array Bool) :=
  verifyMarkLeadersLoopWithMode numSlots insns false

/-- Inner scan of Pass 3: advance `cur` through one contiguous basic block. -/
def verifyScanBlockLoop (numSlots : Nat) (insns : Array (Option Insn)) (isLeader : Array Bool)
    (cur count : Nat) : Nat × Nat :=
  if h : cur < numSlots then
    match insns[cur]! with
    | none =>
      verifyScanBlockLoop numSlots insns isLeader (cur + 1) count
    | some insn =>
      let count' := count + 1
      let nextPc := cur + insn.slots
      if insn.isBlockTerminator then
        (nextPc, count')
      else if nextPc < numSlots && isLeader[nextPc]! then
        (nextPc, count')
      else
        have : numSlots - nextPc < numSlots - cur := by have := insn.slots_pos; omega
        verifyScanBlockLoop numSlots insns isLeader nextPc count'
  else
    (cur, count)
termination_by numSlots - cur

/-- Outer loop of Pass 3: build contiguous `BasicBlock` array and `pcToBlock` map. -/
def verifyBuildBlocksLoop (numSlots : Nat) (insns : Array (Option Insn)) (isLeader : Array Bool)
    (cur : Nat) (blocks : Array BasicBlock) (pcToBlock : Array (Option Nat)) :
    Array BasicBlock × Array (Option Nat) :=
  if _h : cur < numSlots then
    match insns[cur]! with
    | none =>
      verifyBuildBlocksLoop numSlots insns isLeader (cur + 1) blocks pcToBlock
    | some _ =>
      let startPc := cur
      let (endPc, count) := verifyScanBlockLoop numSlots insns isLeader cur 0
      let blkIdx := blocks.size
      let pcToBlock' := pcToBlock.set! startPc (some blkIdx)
      let blocks' := blocks.push { startPc, endPc, insnCount := count }
      if _hgt : cur < endPc then
        verifyBuildBlocksLoop numSlots insns isLeader endPc blocks' pcToBlock'
      else
        (blocks', pcToBlock')
  else
    (blocks, pcToBlock)
termination_by numSlots - cur

/-- Verify raw `.text` bytes with explicit `AgaveConfig` matching `solana-sbpf`'s verifier vs
    runtime boundary:
    - Accepts `entryPc` pointing into an `lddw` 2nd slot (halting `UnsupportedInstruction` at
      runtime, matching `test_entrypoint_in_lddw`).
    - In sBPF v3 (`ver.staticSyscalls = true`), accepts `CALL_IMM` (`0x85`) with `src ∈ 2..10`
      or out-of-bounds `src = 1` target (halting `UnsupportedInstruction` at runtime before the
      call-depth check, matching `test_err_call_imm_unknown_src` & `test_err_call_imm_outside_text`). -/
def verifyProgramWithConfig (ver : Version) (text : ByteArray) (entryPc : Nat := 0)
    (cfg : AgaveConfig := AgaveConfig.forVersion ver) :
    Except VerifyError VerifiedProgram := do
  if text.size == 0 then throw .emptyProgram
  if text.size % 8 != 0 then throw .unalignedText
  let numSlots := text.size / 8
  if entryPc ≥ numSlots then throw (.callOutOfBounds 0 entryPc)
  let permissive := ver.staticSyscalls
  let insns ← verifyDecodeLoopWithMode ver text numSlots 0 (Array.replicate numSlots none) permissive
  let isLeader0 := ((Array.replicate numSlots false).set! 0 true).set! entryPc true
  let isLeader ← verifyMarkLeadersLoopWithMode numSlots insns permissive numSlots 0 isLeader0
  let (blocks, pcToBlock) :=
    verifyBuildBlocksLoop numSlots insns isLeader 0 #[] (Array.replicate numSlots none)
  return { version := ver, entryPc, numSlots, insns, isLeader, blocks, pcToBlock, cfg }

/-- Verify raw `.text` bytes (strict mode) and partition into basic blocks. -/
def verifyProgram (ver : Version) (text : ByteArray) (entryPc : Nat := 0) :
    Except VerifyError VerifiedProgram := do
  if text.size == 0 then throw .emptyProgram
  if text.size % 8 != 0 then throw .unalignedText
  let numSlots := text.size / 8
  if entryPc ≥ numSlots then throw (.callOutOfBounds 0 entryPc)
  let insns ← verifyDecodeLoop ver text numSlots 0 (Array.replicate numSlots none)
  if insns[entryPc]!.isNone then throw (.jumpIntoLddwMiddle 0 entryPc)
  let isLeader0 := ((Array.replicate numSlots false).set! 0 true).set! entryPc true
  let isLeader ← verifyMarkLeadersLoop numSlots insns numSlots 0 isLeader0
  let (blocks, pcToBlock) :=
    verifyBuildBlocksLoop numSlots insns isLeader 0 #[] (Array.replicate numSlots none)
  return {
    version := ver, entryPc, numSlots, insns, isLeader, blocks, pcToBlock,
    cfg := AgaveConfig.forVersion ver
  }

/-! ### Minimal Strict ELF64 `.so` Loader (sBPF v0..v3) -/

structure LoadedElf where
  version        : Version
  rodata         : ByteArray
  rodataVaddr    : UInt64
  text           : ByteArray
  textVaddr      : UInt64
  entryPc        : Nat
  textFileOff    : Nat := 0
  rodataFileOff  : Nat := 0
  rodataFileOff? : Option Nat := none
  relocCount     : Nat := 0
  deriving Inhabited

/-- The configuration the Solana runtime runs a loaded ELF with, as Agave's
    program-runtime environment and Firedancer's `fd_vm_init` set it up while
    `virtual_address_space_adjustments` is inactive (it is pending on mainnet):
    `callx` targets are counted from the text section's own address (the
    `.text` address in region 1; the start of region 1 for sBPF v3, whose
    bytecode region holds only the text), and sBPF v0 stacks have a gap after
    every 4096-byte frame (`enable_stack_frame_gaps`, frame pointer bump
    8192) unless feature `virtual_address_space_adjustments` (`vasAdjust`) is
    on, which it is on current mainnet: then frames are contiguous (bump 4096,
    Svm `Program.stackGaps`). `AgaveConfig.forVersion` has neither: it is the
    configuration of a bare text without an ELF. -/
def AgaveConfig.forElf (img : LoadedElf) (vasAdjust : Bool := false) : AgaveConfig :=
  { textVaddr := if img.version.lowerRodataVaddr then 0x100000000 else img.textVaddr
    enableStackFrameGaps := !vasAdjust && img.version.stackFrameGaps }

/-- Parse an sBPF ELF64 little-endian shared object (`.so`) supporting V0..V3,
    including full `.rel.dyn` / `.dynsym` / `.dynstr` / `PT_DYNAMIC` relocation support via
    `Trjitt.ElfReloc.loadRelocatedElf`. -/
def parseElf (elf : ByteArray) : Except VerifyError LoadedElf := do
  match Trjitt.ElfReloc.loadRelocatedElf elf with
  | .error msg => throw (.invalidElf msg)
  | .ok rel =>
    let some ver := Version.ofFlags rel.eFlags
      | throw (.invalidElf s!"unsupported sBPF e_flags {rel.eFlags}")
    return {
      version := ver
      rodata := rel.rodata
      rodataVaddr := rel.rodataVaddr
      text := rel.text
      textVaddr := rel.textVaddr
      entryPc := rel.entryPc
      textFileOff := rel.textFileOff
      rodataFileOff := rel.rodataFileOff
      rodataFileOff? := rel.rodataFileOff?
      relocCount := rel.relocCount
    }


/-! ### Unboxed Zero-Filled `ByteArray` Primitive (`zeroByteArray`) -/

abbrev zeroByteArray := Trjitt.ElfReloc.zeroByteArray
@[simp] theorem zeroByteArray_size (n : Nat) : (zeroByteArray n).size = n := Trjitt.ElfReloc.zeroByteArray_size n

end Trjitt.Sbpf
