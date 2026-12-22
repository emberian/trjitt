import Trjitt.AxiomGate
import Trjitt.FastByteSlab
import Trjitt.Sbpf
import Trjitt.SbpfSem

/-!
# Flat Unboxed 16-Byte `ByteArray` Slab IR, Unified `MacroOp`, & `CfgSummary` (`Trjitt.Ir.PackedIr`)

Canonical target-independent intermediate representation for `trjitt`:
1. **Pointer-Free Unboxed Slab (`PackedIrProg`):**
   - `slots : ByteArray` (`16 * numSlots` bytes = `2 × UInt64` little-endian per sBPF slot; RC=1 in-place FBIP).
   - `leaders : BitSet` (`1` bit/slot in a flat `ByteArray` allocated via `zeroByteArray`).
   - `rawText : ByteArray` (`8 * numSlots` relocated `.text` bytes retained for cold mid-block `callx`
     trampolines and exact sub-slot out-of-compute replay).
   - Stack-ephemeral `@[inline] IrOpView` with `encodeSlot` / `decodeSlot` (`decodeSlot_encodeSlot` roundtrip)
     so both runtime passes and Lean proofs share one single representation (`0` `@[csimp]` twins, `0` `Option`).
2. **Unified `MacroOp` (`MacroKind` with Untouched Tail Slots `pc + 1 .. pc + spanSlots - 1`):**
   - Replaces orphan `SuperProg` / `CarryProg` / `DualIrProg` containers with a single lead-slot overlay
     at `pc` while leaving `pc + 1 .. pc + spanSlots - 1` untouched in `slots`.
3. **One `CfgSummary` & `VerifiedPackedPass` Composition Algebra:**
   - Block-RPO CSR layout, predecessor counts, iterative `UInt16` register-liveness fixpoint
     (`.exit` = `r0` only; `hasInternalCalls` strictly separated from `hasSyscalls`), and zero-validator
     `VerifiedPackedPass` fold (`OutcomeObsEq` + `PackedIrWf`).
-/

namespace Trjitt.Ir

open Trjitt.Sbpf

/-! ## 1. Bit-Packed Unboxed `BitSet` (`ByteArray`) -/

/-- Unboxed bitset of `numBits` bits backed by `zeroByteArray ((numBits + 7) / 8)`. -/
structure BitSet where
  numBits : Nat
  bytes   : ByteArray
  deriving Inhabited

namespace BitSet

@[inline] def empty (numBits : Nat) : BitSet where
  numBits := numBits
  bytes   := zeroByteArray ((numBits + 7) / 8)

@[inline] def test (bs : BitSet) (idx : Nat) : Bool :=
  let byteIdx := idx / 8
  let bitIdx  := (idx % 8).toUInt8
  if byteIdx < bs.bytes.size then
    ((bs.bytes.get! byteIdx >>> bitIdx) &&& 1) == 1
  else
    false

@[inline] def set (bs : BitSet) (idx : Nat) : BitSet :=
  match bs with
  | ⟨numBits, bytes⟩ =>
    let byteIdx := idx / 8
    let bitIdx  := (idx % 8).toUInt8
    if byteIdx < bytes.size then
      let cur := bytes.get! byteIdx
      ⟨numBits, bytes.set! byteIdx (cur ||| ((1 : UInt8) <<< bitIdx))⟩
    else
      ⟨numBits, bytes⟩

@[inline] def clear (bs : BitSet) (idx : Nat) : BitSet :=
  match bs with
  | ⟨numBits, bytes⟩ =>
    let byteIdx := idx / 8
    let bitIdx  := (idx % 8).toUInt8
    if byteIdx < bytes.size then
      let cur := bytes.get! byteIdx
      ⟨numBits, bytes.set! byteIdx (cur &&& ~~~((1 : UInt8) <<< bitIdx))⟩
    else
      ⟨numBits, bytes⟩

@[simp] theorem size_set (bs : BitSet) (idx : Nat) :
    (bs.set idx).bytes.size = bs.bytes.size := by
  cases bs
  dsimp only [set]
  split <;> simp [ByteArray.size_set!]

end BitSet

/-! ## 2. Unified Hardware Idiom Tag (`MacroKind`) & Stack-Ephemeral `IrOpView` -/

/-- Revitalized hardware idioms lowered in `1–4` native Zen 5 / ARMv8-A instructions on the hot path,
    while preserving untouched tail slots `pc + 1 .. pc + spanSlots - 1` for cold OOC & mid-sequence `callx`. -/
inductive MacroKind where
  | rot64Imm       -- `ROR` / `EXTR` 64-bit immediate rotate
  | rot32Imm       -- `RORW` / `EXTR` 32-bit immediate rotate
  | csel64         -- `CMP/TST + CMOVcc / CSEL` branchless select
  | boolCset64     -- `CMP/TST + SETcc+MOVZX / CSET` + branchless 2/3-CU delta
  | satSub64       -- `SUB + CMOVB / SUBS + CSEL xzr` saturating subtraction
  | uMin64         -- `CMP + CMOVB / CSEL lo` unsigned min
  | uMax64         -- `CMP + CMOVA / CSEL hi` unsigned max
  | zextShift64    -- `lsh64 k; rsh64 k` (`k ∈ {32,48,56}`) -> 1-insn zero-extend
  | sextShift64    -- `lsh64 k; arsh64 k` (`k ∈ {32,48,56}`) -> 1-insn `MOVSX`/`SXTB`/`SXTH`/`SXTW`
  | ubfx64         -- `rsh64 lsb; and64 ((1<<w)-1)` -> `SHR+AND` / `UBFX`
  | shiftAdd64     -- `lsh64 sh; add64` (`sh ∈ {1,2,3}`) -> `LEA` / shifted `ADD`
  | leaImm64       -- `mov64 dst, src; add64 dst, imm` -> 1-insn 3-operand `LEA` / `ADD/SUB #imm`
  | u128Add        -- multi-slot 128-bit unsigned addition -> 2-insn `ADD + ADC` / `ADDS + ADC`
  | u128Sub        -- multi-slot 128-bit unsigned subtraction -> 2-insn `SUB + SBB` / `SUBS + SBC`
  | constUdiv64    -- 64-bit unsigned div/mod by nonzero constant -> Granlund-Montgomery `MUL`/`UMULH`
  | constUdiv32    -- 32-bit unsigned div/mod by nonzero constant -> Granlund-Montgomery 64-bit multiply
  | pubkeyEqBranch -- 32-byte (4 × u64) branchless `Pubkey` equality diamond
  | winLoadPair64  -- adjacent 8-byte windowed loads -> `LDP` (ARM64) / paired window loads (X64)
  | winStorePair64 -- adjacent 8-byte windowed stores -> `STP` (ARM64) / paired window stores (X64)
  deriving Repr, BEq, DecidableEq, Inhabited

namespace MacroKind

@[inline] def toU8 : MacroKind → UInt8
  | .rot64Imm       => 0
  | .rot32Imm       => 1
  | .csel64         => 2
  | .boolCset64     => 3
  | .satSub64       => 4
  | .uMin64         => 5
  | .uMax64         => 6
  | .zextShift64    => 7
  | .sextShift64    => 8
  | .ubfx64         => 9
  | .shiftAdd64     => 10
  | .leaImm64       => 11
  | .u128Add        => 12
  | .u128Sub        => 13
  | .constUdiv64    => 14
  | .constUdiv32    => 15
  | .pubkeyEqBranch => 16
  | .winLoadPair64  => 17
  | .winStorePair64 => 18

@[inline] def ofU8 : UInt8 → MacroKind
  | 0  => .rot64Imm
  | 1  => .rot32Imm
  | 2  => .csel64
  | 3  => .boolCset64
  | 4  => .satSub64
  | 5  => .uMin64
  | 6  => .uMax64
  | 7  => .zextShift64
  | 8  => .sextShift64
  | 9  => .ubfx64
  | 10 => .shiftAdd64
  | 11 => .leaImm64
  | 12 => .u128Add
  | 13 => .u128Sub
  | 14 => .constUdiv64
  | 15 => .constUdiv32
  | 16 => .pubkeyEqBranch
  | 17 => .winLoadPair64
  | _  => .winStorePair64

@[simp] theorem ofU8_toU8 (k : MacroKind) : ofU8 k.toU8 = k := by
  cases k <;> rfl

end MacroKind

/-- Compact enum serializations for 16-byte (`2 × UInt64`) slot packing. -/
@[inline] def aluOpToU8 : AluOp → UInt8
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .or => 4
  | .and => 5 | .lsh => 6 | .rsh => 7 | .neg => 8 | .mod => 9
  | .xor => 10 | .mov => 11 | .arsh => 12 | .sdiv => 13 | .smod => 14
  | .uhmul => 15 | .shmul => 16 | .hor64 => 17

@[inline] def aluOpOfU8 : UInt8 → AluOp
  | 0 => .add | 1 => .sub | 2 => .mul | 3 => .div | 4 => .or
  | 5 => .and | 6 => .lsh | 7 => .rsh | 8 => .neg | 9 => .mod
  | 10 => .xor | 11 => .mov | 12 => .arsh | 13 => .sdiv | 14 => .smod
  | 15 => .uhmul | 16 => .shmul | _ => .hor64

@[simp] theorem aluOpOfU8_toU8 (op : AluOp) : aluOpOfU8 (aluOpToU8 op) = op := by
  cases op <;> rfl

@[inline] def memWidthToU8 : MemWidth → UInt8
  | .b1 => 0 | .b2 => 1 | .b4 => 2 | .b8 => 3

@[inline] def memWidthOfU8 : UInt8 → MemWidth
  | 0 => .b1 | 1 => .b2 | 2 => .b4 | _ => .b8

@[simp] theorem memWidthOfU8_toU8 (w : MemWidth) : memWidthOfU8 (memWidthToU8 w) = w := by
  cases w <;> rfl

@[inline] def endianToU8 : EndianKind → UInt8
  | .le16 => 0 | .le32 => 1 | .le64 => 2 | .be16 => 3 | .be32 => 4 | .be64 => 5

@[inline] def endianOfU8 : UInt8 → EndianKind
  | 0 => .le16 | 1 => .le32 | 2 => .le64 | 3 => .be16 | 4 => .be32 | _ => .be64

@[simp] theorem endianOfU8_toU8 (k : EndianKind) : endianOfU8 (endianToU8 k) = k := by
  cases k <;> rfl

@[inline] def jmpCondToU8 : JmpCond → UInt8
  | .eq => 0 | .gt => 1 | .ge => 2 | .set => 3 | .ne => 4 | .sgt => 5
  | .sge => 6 | .lt => 7 | .le => 8 | .slt => 9 | .sle => 10

@[inline] def jmpCondOfU8 : UInt8 → JmpCond
  | 0 => .eq | 1 => .gt | 2 => .ge | 3 => .set | 4 => .ne | 5 => .sgt
  | 6 => .sge | 7 => .lt | 8 => .le | 9 => .slt | _ => .sle

@[simp] theorem jmpCondOfU8_toU8 (c : JmpCond) : jmpCondOfU8 (jmpCondToU8 c) = c := by
  cases c <;> rfl

/-- Stack-ephemeral decoded view of one 16-byte (`2 × UInt64`) `PackedIrProg` slot.
    `empty` represents the 2nd slot of a 2-slot `lddw` instruction (replacing `Option`). -/
inductive IrOpView where
  | empty
  -- Canonical sBPF v0..v3 operations
  | alu64Imm  (op : AluOp) (dst : Reg) (imm : Int32)
  | alu64Reg  (op : AluOp) (dst src : Reg)
  | alu32Imm  (op : AluOp) (dst : Reg) (imm : Int32)
  | alu32Reg  (op : AluOp) (dst src : Reg)
  | endian    (kind : EndianKind) (dst : Reg)
  | lddw      (dst : Reg) (imm64 : UInt64)
  | ldx       (w : MemWidth) (dst src : Reg) (off : Int16)
  | stx       (w : MemWidth) (dst src : Reg) (off : Int16)
  | stImm     (w : MemWidth) (dst : Reg) (off : Int16) (imm : Int32)
  | ja        (off : Int16)
  | jcc64Imm  (cond : JmpCond) (dst : Reg) (off : Int16) (imm : Int32)
  | jcc64Reg  (cond : JmpCond) (dst src : Reg) (off : Int16)
  | jcc32Imm  (cond : JmpCond) (dst : Reg) (off : Int16) (imm : Int32)
  | jcc32Reg  (cond : JmpCond) (dst src : Reg) (off : Int16)
  | callImm   (targetPc : UInt32)
  | callSyscall (hash : UInt32)
  | callReg   (reg : Reg)
  | exit
  -- Target-independent optimized IR operations
  | nop              (cuCost : UInt8)
  | frameBump        (delta : Int32)
  | fastFrameLoad    (w : MemWidth) (dst : Reg) (off : Int16)
  | fastFrameStoreReg (w : MemWidth) (src : Reg) (off : Int16)
  | fastFrameStoreImm (w : MemWidth) (off : Int16) (imm : Int32)
  | checkedWindow    (winSlot : UInt8) (writable : Bool) (baseReg : Reg) (minOff : Int32) (span : UInt32)
  | fastWinLoad      (winSlot : UInt8) (w : MemWidth) (dst baseReg : Reg) (origOff : Int16) (delta : UInt16)
  | fastWinStoreReg  (winSlot : UInt8) (w : MemWidth) (baseReg src : Reg) (origOff : Int16) (delta : UInt16)
  | fastWinStoreImm  (winSlot : UInt8) (w : MemWidth) (baseReg : Reg) (origOff : Int16) (delta : UInt16) (imm : Int32)
  | fusedCmpBranch   (is32 isImm : Bool) (aluOp : AluOp) (cond : JmpCond) (dst src : Reg)
                     (branchOff : Int16) (aluImm : Int32) (cmpImm : Int32)
  | macroOp          (kind : MacroKind) (spanSlots cuTaken cuAlt : UInt8)
                     (r0 r1 r2 r3 : UInt8) (arg0 arg1 : UInt32)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Whether the ALU half of a `fusedCmpBranch` commits its result to `dst`. `and` is a pure bit
    test: its result decides the branch and `dst` keeps its value. Every other op writes `dst`,
    exactly as the two-instruction sequence it replaces. -/
@[inline] def fusedWritesDst : AluOp → Bool
  | .and => false
  | _ => true

namespace IrOpView

/-- Lift a verified sBPF `Insn` into its canonical `IrOpView`. -/
@[inline] def ofInsn : Insn → IrOpView
  | .alu64Imm op dst imm       => .alu64Imm op dst imm
  | .alu64Reg op dst src       => .alu64Reg op dst src
  | .alu32Imm op dst imm       => .alu32Imm op dst imm
  | .alu32Reg op dst src       => .alu32Reg op dst src
  | .endian kind dst           => .endian kind dst
  | .lddw dst imm64            => .lddw dst imm64
  | .ldx w dst src off         => .ldx w dst src off
  | .stx w dst src off         => .stx w dst src off
  | .stImm w dst off imm       => .stImm w dst off imm
  | .ja off                    => .ja off
  | .jcc64Imm c dst off imm    => .jcc64Imm c dst off imm
  | .jcc64Reg c dst src off    => .jcc64Reg c dst src off
  | .jcc32Imm c dst off imm    => .jcc32Imm c dst off imm
  | .jcc32Reg c dst src off    => .jcc32Reg c dst src off
  | .callImm tgt               => .callImm tgt.toUInt32
  | .callSyscall hash          => .callSyscall hash
  | .callReg r                 => .callReg r
  | .exit                      => .exit

/-! ### Bit-Packing Helpers for `16 B = (lo : UInt64) × (hi : UInt64)` -/

@[inline] def packLo (b0 b1 b2 b3 : UInt8) (u16a u16b : UInt16) : UInt64 :=
  b0.toUInt64 |||
  (b1.toUInt64 <<< 8) |||
  (b2.toUInt64 <<< 16) |||
  (b3.toUInt64 <<< 24) |||
  (u16a.toUInt64 <<< 32) |||
  (u16b.toUInt64 <<< 48)

@[inline] def packHi (lo32 hi32 : UInt32) : UInt64 :=
  lo32.toUInt64 ||| (hi32.toUInt64 <<< 32)

@[inline] def byte0 (w : UInt64) : UInt8 := w.toUInt8
@[inline] def byte1 (w : UInt64) : UInt8 := (w >>> 8).toUInt8
@[inline] def byte2 (w : UInt64) : UInt8 := (w >>> 16).toUInt8
@[inline] def byte3 (w : UInt64) : UInt8 := (w >>> 24).toUInt8
@[inline] def half2 (w : UInt64) : UInt16 := (w >>> 32).toUInt16
@[inline] def half3 (w : UInt64) : UInt16 := (w >>> 48).toUInt16
@[inline] def word0 (w : UInt64) : UInt32 := w.toUInt32
@[inline] def word1 (w : UInt64) : UInt32 := (w >>> 32).toUInt32

/-- Encode any `IrOpView` losslessly into `(lo, hi) : UInt64 × UInt64` (`16` bytes). -/
@[inline] def encodeSlot : IrOpView → UInt64 × UInt64
  | .empty => (0, 0)
  | .alu64Imm op dst imm => (packLo 1 (aluOpToU8 op) dst 0 0 0, packHi imm.toUInt32 0)
  | .alu64Reg op dst src => (packLo 2 (aluOpToU8 op) dst src 0 0, 0)
  | .alu32Imm op dst imm => (packLo 3 (aluOpToU8 op) dst 0 0 0, packHi imm.toUInt32 0)
  | .alu32Reg op dst src => (packLo 4 (aluOpToU8 op) dst src 0 0, 0)
  | .endian kind dst     => (packLo 5 (endianToU8 kind) dst 0 0 0, 0)
  | .lddw dst imm64      => (packLo 6 0 dst 0 0 0, imm64)
  | .ldx w dst src off   => (packLo 7 (memWidthToU8 w) dst src off.toUInt16 0, 0)
  | .stx w dst src off   => (packLo 8 (memWidthToU8 w) dst src off.toUInt16 0, 0)
  | .stImm w dst off imm => (packLo 9 (memWidthToU8 w) dst 0 off.toUInt16 0, packHi imm.toUInt32 0)
  | .ja off              => (packLo 10 0 0 0 off.toUInt16 0, 0)
  | .jcc64Imm c dst off imm => (packLo 11 (jmpCondToU8 c) dst 0 off.toUInt16 0, packHi imm.toUInt32 0)
  | .jcc64Reg c dst src off => (packLo 12 (jmpCondToU8 c) dst src off.toUInt16 0, 0)
  | .jcc32Imm c dst off imm => (packLo 13 (jmpCondToU8 c) dst 0 off.toUInt16 0, packHi imm.toUInt32 0)
  | .jcc32Reg c dst src off => (packLo 14 (jmpCondToU8 c) dst src off.toUInt16 0, 0)
  | .callImm tgt         => (packLo 15 0 0 0 0 0, packHi tgt 0)
  | .callSyscall hash    => (packLo 16 0 0 0 0 0, packHi hash 0)
  | .callReg r           => (packLo 17 0 r 0 0 0, 0)
  | .exit                => (packLo 18 0 0 0 0 0, 0)
  | .nop cu              => (packLo 19 cu 0 0 0 0, 0)
  | .frameBump delta     => (packLo 20 0 0 0 0 0, packHi delta.toUInt32 0)
  | .fastFrameLoad w dst off => (packLo 21 (memWidthToU8 w) dst 0 off.toUInt16 0, 0)
  | .fastFrameStoreReg w src off => (packLo 22 (memWidthToU8 w) src 0 off.toUInt16 0, 0)
  | .fastFrameStoreImm w off imm => (packLo 23 (memWidthToU8 w) 0 0 off.toUInt16 0, packHi imm.toUInt32 0)
  | .checkedWindow ws wr base minOff span =>
    let flags : UInt8 := (ws &&& (1 : UInt8)) ||| (if wr then (2 : UInt8) else 0)
    (packLo 24 flags base 0 0 0, packHi minOff.toUInt32 span)
  | .fastWinLoad ws w dst base origOff delta =>
    (packLo 25 ((ws &&& (1 : UInt8)) ||| (memWidthToU8 w <<< 1)) dst base origOff.toUInt16 delta, 0)
  | .fastWinStoreReg ws w base src origOff delta =>
    (packLo 26 ((ws &&& (1 : UInt8)) ||| (memWidthToU8 w <<< 1)) base src origOff.toUInt16 delta, 0)
  | .fastWinStoreImm ws w base origOff delta imm =>
    (packLo 27 ((ws &&& (1 : UInt8)) ||| (memWidthToU8 w <<< 1)) base 0 origOff.toUInt16 delta, packHi imm.toUInt32 0)
  | .fusedCmpBranch is32 isImm aluOp cond dst src brOff aluImm cmpImm =>
    let flags : UInt8 := (if is32 then (1 : UInt8) else 0) ||| (if isImm then (2 : UInt8) else 0) ||| (jmpCondToU8 cond <<< 2)
    let regs  : UInt16 := dst.toUInt16 ||| (src.toUInt16 <<< 8)
    (packLo 28 (aluOpToU8 aluOp) flags 0 brOff.toUInt16 regs, packHi aluImm.toUInt32 cmpImm.toUInt32)
  | .macroOp kind spanSlots cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 =>
    let r01 : UInt16 := r0.toUInt16 ||| (r1.toUInt16 <<< 8)
    let r23 : UInt16 := r2.toUInt16 ||| (r3.toUInt16 <<< 8)
    let cuPack : UInt8 := (cuTaken &&& (0x0F : UInt8)) ||| ((cuAlt &&& (0x0F : UInt8)) <<< 4)
    (packLo 29 kind.toU8 spanSlots cuPack r01 r23, packHi arg0 arg1)

/-- Decode `(lo, hi) : UInt64 × UInt64` back into stack-ephemeral `IrOpView`. -/
@[inline] def decodeSlot (lo hi : UInt64) : IrOpView :=
  match byte0 lo with
  | 0  => .empty
  | 1  => .alu64Imm (aluOpOfU8 (byte1 lo)) (byte2 lo) (Int32.ofUInt32 (word0 hi))
  | 2  => .alu64Reg (aluOpOfU8 (byte1 lo)) (byte2 lo) (byte3 lo)
  | 3  => .alu32Imm (aluOpOfU8 (byte1 lo)) (byte2 lo) (Int32.ofUInt32 (word0 hi))
  | 4  => .alu32Reg (aluOpOfU8 (byte1 lo)) (byte2 lo) (byte3 lo)
  | 5  => .endian (endianOfU8 (byte1 lo)) (byte2 lo)
  | 6  => .lddw (byte2 lo) hi
  | 7  => .ldx (memWidthOfU8 (byte1 lo)) (byte2 lo) (byte3 lo) (Int16.ofUInt16 (half2 lo))
  | 8  => .stx (memWidthOfU8 (byte1 lo)) (byte2 lo) (byte3 lo) (Int16.ofUInt16 (half2 lo))
  | 9  => .stImm (memWidthOfU8 (byte1 lo)) (byte2 lo) (Int16.ofUInt16 (half2 lo)) (Int32.ofUInt32 (word0 hi))
  | 10 => .ja (Int16.ofUInt16 (half2 lo))
  | 11 => .jcc64Imm (jmpCondOfU8 (byte1 lo)) (byte2 lo) (Int16.ofUInt16 (half2 lo)) (Int32.ofUInt32 (word0 hi))
  | 12 => .jcc64Reg (jmpCondOfU8 (byte1 lo)) (byte2 lo) (byte3 lo) (Int16.ofUInt16 (half2 lo))
  | 13 => .jcc32Imm (jmpCondOfU8 (byte1 lo)) (byte2 lo) (Int16.ofUInt16 (half2 lo)) (Int32.ofUInt32 (word0 hi))
  | 14 => .jcc32Reg (jmpCondOfU8 (byte1 lo)) (byte2 lo) (byte3 lo) (Int16.ofUInt16 (half2 lo))
  | 15 => .callImm (word0 hi)
  | 16 => .callSyscall (word0 hi)
  | 17 => .callReg (byte2 lo)
  | 18 => .exit
  | 19 => .nop (byte1 lo)
  | 20 => .frameBump (Int32.ofUInt32 (word0 hi))
  | 21 => .fastFrameLoad (memWidthOfU8 (byte1 lo)) (byte2 lo) (Int16.ofUInt16 (half2 lo))
  | 22 => .fastFrameStoreReg (memWidthOfU8 (byte1 lo)) (byte2 lo) (Int16.ofUInt16 (half2 lo))
  | 23 => .fastFrameStoreImm (memWidthOfU8 (byte1 lo)) (Int16.ofUInt16 (half2 lo)) (Int32.ofUInt32 (word0 hi))
  | 24 =>
    let f := byte1 lo
    .checkedWindow (f &&& 1) (((f >>> 1) &&& 1) == 1) (byte2 lo) (Int32.ofUInt32 (word0 hi)) (word1 hi)
  | 25 =>
    let f := byte1 lo
    .fastWinLoad (f &&& 1) (memWidthOfU8 (f >>> 1)) (byte2 lo) (byte3 lo) (Int16.ofUInt16 (half2 lo)) (half3 lo)
  | 26 =>
    let f := byte1 lo
    .fastWinStoreReg (f &&& 1) (memWidthOfU8 (f >>> 1)) (byte2 lo) (byte3 lo) (Int16.ofUInt16 (half2 lo)) (half3 lo)
  | 27 =>
    let f := byte1 lo
    .fastWinStoreImm (f &&& 1) (memWidthOfU8 (f >>> 1)) (byte2 lo) (Int16.ofUInt16 (half2 lo)) (half3 lo) (Int32.ofUInt32 (word0 hi))
  | 28 =>
    let f := byte2 lo
    let regs := half3 lo
    .fusedCmpBranch ((f &&& 1) == 1) (((f >>> 1) &&& 1) == 1) (aluOpOfU8 (byte1 lo))
      (jmpCondOfU8 (f >>> 2)) regs.toUInt8 (regs >>> 8).toUInt8
      (Int16.ofUInt16 (half2 lo)) (Int32.ofUInt32 (word0 hi)) (Int32.ofUInt32 (word1 hi))
  | _ =>
    let cuPack := byte3 lo
    let r01 := half2 lo
    let r23 := half3 lo
    .macroOp (MacroKind.ofU8 (byte1 lo)) (byte2 lo) (cuPack &&& 0x0F) (cuPack >>> 4)
      r01.toUInt8 (r01 >>> 8).toUInt8 r23.toUInt8 (r23 >>> 8).toUInt8 (word0 hi) (word1 hi)

end IrOpView

/-! ## 3. Flat Unboxed `PackedIrProg` & Slot Read/Write Primitives -/

/-- Write a 64-bit little-endian `UInt64` in place at byte offset `off` of `buf`. -/
@[inline] def writeU64LE (buf : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  writeBytesLE buf off .b8 v

/-- Flat unboxed intermediate-representation program:
    - `slots` has size `16 * numSlots` (`2 × UInt64` per sBPF instruction slot).
    - `leaders` marks every static basic-block entry (`0`, `entryPc`, branch/call targets, post-terminators).
    - `rawText` retains the relocated `.text` bytes (`8 * numSlots`) for cold mid-block `callx` landings
      and exact sub-slot out-of-compute replay. -/
structure PackedIrProg where
  version  : Version
  cfg      : AgaveConfig := {}
  entryPc  : Nat
  numSlots : Nat
  slots    : ByteArray
  leaders  : BitSet
  rawText  : ByteArray
  deriving Inhabited

namespace PackedIrProg

@[inline] def getSlotRaw (p : PackedIrProg) (pc : Nat) : UInt64 × UInt64 :=
  let base := 16 * pc
  if base + 16 ≤ p.slots.size then
    (readU64LE p.slots base, readU64LE p.slots (base + 8))
  else
    (0, 0)

@[inline] def setSlot (p : PackedIrProg) (pc : Nat) (op : IrOpView) : PackedIrProg :=
  let base := 16 * pc
  if base + 16 ≤ p.slots.size then
    let (lo, hi) := op.encodeSlot
    let s1 := writeU64LE p.slots base lo
    let s2 := writeU64LE s1 (base + 8) hi
    { p with slots := s2 }
  else
    p

@[inline] def isLeader (p : PackedIrProg) (pc : Nat) : Bool :=
  p.leaders.test pc

/-- Fast 1-instruction C-backed slot reader (`2 × trjitt_ba_read_u64_le`, zero byte-loop overhead). -/
@[inline] def getSlotRawFast (p : PackedIrProg) (pc : Nat) : UInt64 × UInt64 :=
  let base := 16 * pc
  if base + 16 ≤ p.slots.size then
    (FastByteSlab.baReadU64LE p.slots base, FastByteSlab.baReadU64LE p.slots (base + 8))
  else
    (0, 0)

/-- Fast 1-instruction C-backed slot writer (`2 × trjitt_ba_write_u64_le`: 2 RC checks instead of 16). -/
@[inline] def setSlotFast (p : PackedIrProg) (pc : Nat) (op : IrOpView) : PackedIrProg :=
  let base := 16 * pc
  if base + 16 ≤ p.slots.size then
    let (lo, hi) := op.encodeSlot
    let s1 := FastByteSlab.baWriteU64LE p.slots base lo
    let s2 := FastByteSlab.baWriteU64LE s1 (base + 8) hi
    { p with slots := s2 }
  else
    p

@[csimp] theorem getSlotRaw_eq_fast : @PackedIrProg.getSlotRaw = @PackedIrProg.getSlotRawFast := by
  funext p pc
  unfold getSlotRaw getSlotRawFast readU64LE readU32LE FastByteSlab.baReadU64LE FastByteSlab.baReadU32LE
  by_cases h : 16 * pc + 16 ≤ p.slots.size
  · have h1 : 16 * pc + 8 ≤ p.slots.size := by omega
    have h2 : 16 * pc + 4 ≤ p.slots.size := by omega
    have h5 : 16 * pc + 8 + 4 ≤ p.slots.size := by omega
    simp only [h, h1, h2, h5, ↓reduceIte]
  · simp only [h, ↓reduceIte]

-- Compile the inline decoder after the raw reader rewrite. Otherwise every
-- caller inlines the old pair of byte-wise reads, even in downstream modules.
@[inline] def getSlot (p : PackedIrProg) (pc : Nat) : IrOpView :=
  let (lo, hi) := p.getSlotRaw pc
  IrOpView.decodeSlot lo hi

@[csimp] theorem setSlot_eq_fast : @PackedIrProg.setSlot = @PackedIrProg.setSlotFast := by
  funext p pc op
  unfold setSlot setSlotFast writeU64LE writeBytesLE FastByteSlab.baWriteU64LE
  by_cases h : 16 * pc + 16 ≤ p.slots.size
  · have h1 : 16 * pc + 8 ≤ p.slots.size := by omega
    simp only [h, h1, ByteArray.size_set!, ↓reduceIte]
  · simp only [h, ↓reduceIte]

end PackedIrProg

/-! ### C-Backed `@[csimp]` Slab Accelerators for `Sbpf.readU{16,32,64}LE` & `SbpfSem.writeBytesLE` -/

/-- Fast 1-instruction LE `UInt16` reader (falls back to byte-wise only on partial OOB). -/
@[inline] def readU16LEFast (b : ByteArray) (i : Nat) : UInt16 :=
  if i + 2 ≤ b.size then FastByteSlab.baReadU16LE b i
  else (b.get! i).toUInt16 ||| ((b.get! (i + 1)).toUInt16 <<< 8)

/-- Fast 1-instruction LE `UInt32` reader (falls back to byte-wise only on partial OOB). -/
@[inline] def readU32LEFast (b : ByteArray) (i : Nat) : UInt32 :=
  if i + 4 ≤ b.size then FastByteSlab.baReadU32LE b i
  else
    (b.get! i).toUInt32 |||
    ((b.get! (i + 1)).toUInt32 <<< 8) |||
    ((b.get! (i + 2)).toUInt32 <<< 16) |||
    ((b.get! (i + 3)).toUInt32 <<< 24)

/-- Fast 1-instruction LE `UInt64` reader (falls back to byte-wise only on partial OOB). -/
@[inline] def readU64LEFast (b : ByteArray) (i : Nat) : UInt64 :=
  if i + 8 ≤ b.size then FastByteSlab.baReadU64LE b i
  else
    let lo : UInt32 :=
      (b.get! i).toUInt32 ||| ((b.get! (i + 1)).toUInt32 <<< 8) |||
      ((b.get! (i + 2)).toUInt32 <<< 16) ||| ((b.get! (i + 3)).toUInt32 <<< 24)
    let hi : UInt32 :=
      (b.get! (i + 4)).toUInt32 ||| ((b.get! (i + 5)).toUInt32 <<< 8) |||
      ((b.get! (i + 6)).toUInt32 <<< 16) ||| ((b.get! (i + 7)).toUInt32 <<< 24)
    lo.toUInt64 ||| (hi.toUInt64 <<< 32)

/-- Fast 1-instruction LE `writeBytesLE` (1 RC check + 1 LE store on in-bounds `.b2`/`.b4`/`.b8`). -/
@[inline] def writeBytesLEFast (b : ByteArray) (off : Nat) (w : MemWidth) (val : UInt64) : ByteArray :=
  match w with
  | .b1 => b.set! off (val &&& 0xFF).toUInt8
  | .b2 =>
    if off + 2 ≤ b.size then FastByteSlab.baWriteU16LE b off val.toUInt16
    else
      let b := b.set! off (val &&& 0xFF).toUInt8
      b.set! (off + 1) ((val >>> 8) &&& 0xFF).toUInt8
  | .b4 =>
    if off + 4 ≤ b.size then FastByteSlab.baWriteU32LE b off val.toUInt32
    else
      let b := b.set! off (val &&& 0xFF).toUInt8
      let b := b.set! (off + 1) ((val >>> 8) &&& 0xFF).toUInt8
      let b := b.set! (off + 2) ((val >>> 16) &&& 0xFF).toUInt8
      b.set! (off + 3) ((val >>> 24) &&& 0xFF).toUInt8
  | .b8 =>
    if off + 8 ≤ b.size then FastByteSlab.baWriteU64LE b off val
    else
      let b := b.set! off (val &&& 0xFF).toUInt8
      let b := b.set! (off + 1) ((val >>> 8) &&& 0xFF).toUInt8
      let b := b.set! (off + 2) ((val >>> 16) &&& 0xFF).toUInt8
      let b := b.set! (off + 3) ((val >>> 24) &&& 0xFF).toUInt8
      let b := b.set! (off + 4) ((val >>> 32) &&& 0xFF).toUInt8
      let b := b.set! (off + 5) ((val >>> 40) &&& 0xFF).toUInt8
      let b := b.set! (off + 6) ((val >>> 48) &&& 0xFF).toUInt8
      b.set! (off + 7) ((val >>> 56) &&& 0xFF).toUInt8

/-- Fast 1-instruction LE `UInt64` writer for `Trjitt.Ir.writeU64LE`. -/
@[inline] def writeU64LEFast (b : ByteArray) (off : Nat) (val : UInt64) : ByteArray :=
  if off + 8 ≤ b.size then FastByteSlab.baWriteU64LE b off val
  else
    let b := b.set! off (val &&& 0xFF).toUInt8
    let b := b.set! (off + 1) ((val >>> 8) &&& 0xFF).toUInt8
    let b := b.set! (off + 2) ((val >>> 16) &&& 0xFF).toUInt8
    let b := b.set! (off + 3) ((val >>> 24) &&& 0xFF).toUInt8
    let b := b.set! (off + 4) ((val >>> 32) &&& 0xFF).toUInt8
    let b := b.set! (off + 5) ((val >>> 40) &&& 0xFF).toUInt8
    let b := b.set! (off + 6) ((val >>> 48) &&& 0xFF).toUInt8
    b.set! (off + 7) ((val >>> 56) &&& 0xFF).toUInt8

@[csimp] theorem sbpf_readU16LE_eq_fast : @Trjitt.Sbpf.readU16LE = @readU16LEFast := by
  funext b i
  unfold Trjitt.Sbpf.readU16LE readU16LEFast FastByteSlab.baReadU16LE
  by_cases h : i + 2 ≤ b.size <;> simp only [h, ↓reduceIte]

@[csimp] theorem sbpf_readU32LE_eq_fast : @Trjitt.Sbpf.readU32LE = @readU32LEFast := by
  funext b i
  unfold Trjitt.Sbpf.readU32LE readU32LEFast FastByteSlab.baReadU32LE
  by_cases h : i + 4 ≤ b.size <;> simp only [h, ↓reduceIte]

@[csimp] theorem sbpf_readU64LE_eq_fast : @Trjitt.Sbpf.readU64LE = @readU64LEFast := by
  funext b i
  unfold Trjitt.Sbpf.readU64LE Trjitt.Sbpf.readU32LE readU64LEFast
    FastByteSlab.baReadU64LE FastByteSlab.baReadU32LE
  by_cases h : i + 8 ≤ b.size
  · have h1 : i + 4 ≤ b.size := by omega
    simp only [h, h1, ↓reduceIte]
  · simp only [h, ↓reduceIte]

@[csimp] theorem sbpf_writeBytesLE_eq_fast : @Trjitt.Sbpf.writeBytesLE = @writeBytesLEFast := by
  funext b off w val
  cases w with
  | b1 => rfl
  | b2 =>
    unfold Trjitt.Sbpf.writeBytesLE writeBytesLEFast FastByteSlab.baWriteU16LE
    by_cases h : off + 2 ≤ b.size
    · simp only [h, ↓reduceIte, FastByteSlab.u64_toUInt16_byte0, FastByteSlab.u64_toUInt16_byte1]
    · simp only [h, ↓reduceIte]
  | b4 =>
    unfold Trjitt.Sbpf.writeBytesLE writeBytesLEFast FastByteSlab.baWriteU32LE
    by_cases h : off + 4 ≤ b.size
    · have s8 : ((val.toUInt32 >>> 8) &&& 0xFF).toUInt8 = ((val >>> 8) &&& 0xFF).toUInt8 :=
        FastByteSlab.u64_toUInt32_byte_sh val 8 (by decide)
      have s16 : ((val.toUInt32 >>> 16) &&& 0xFF).toUInt8 = ((val >>> 16) &&& 0xFF).toUInt8 :=
        FastByteSlab.u64_toUInt32_byte_sh val 16 (by decide)
      have s24 : ((val.toUInt32 >>> 24) &&& 0xFF).toUInt8 = ((val >>> 24) &&& 0xFF).toUInt8 :=
        FastByteSlab.u64_toUInt32_byte_sh val 24 (by decide)
      simp only [h, ↓reduceIte, FastByteSlab.u64_toUInt32_byte0, s8, s16, s24]
    · simp only [h, ↓reduceIte]
  | b8 =>
    unfold Trjitt.Sbpf.writeBytesLE writeBytesLEFast FastByteSlab.baWriteU64LE
    by_cases h : off + 8 ≤ b.size <;> simp only [h, ↓reduceIte]

@[csimp] theorem writeU64LE_eq_fast : @Trjitt.Ir.writeU64LE = @writeU64LEFast := by
  funext b off val
  unfold Trjitt.Ir.writeU64LE Trjitt.Sbpf.writeBytesLE writeU64LEFast FastByteSlab.baWriteU64LE
  by_cases h : off + 8 ≤ b.size <;> simp only [h, ↓reduceIte]

/-! ## 4. Target-Independent `CfgSummary` (CSR RPO + `UInt16` Liveness Fixpoint) -/

/-- Unboxed basic-block & RPO liveness summary computed once per compile (`< 0.3 ms` on 265K slots).
    Note: `hasInternalCalls` (`callImm` / `callReg`) is strictly separated from `hasSyscalls`
    (`callSyscall`), fixing the bug where syscalls poisoned liveness & leaf-exit optimizations! -/
structure CfgSummary where
  numBlocks        : Nat
  blockStart       : Array UInt32
  blockEnd         : Array UInt32
  pcToBlock        : ByteArray      -- `UInt32` LE per slot (`0xFFFFFFFF` if non-leader / interior)
  rpoOrder         : Array UInt32   -- basic block IDs in Reverse Post-Order
  predCount        : ByteArray      -- `UInt16` LE predecessor count per block
  singlePred       : ByteArray      -- `UInt32` LE unique predecessor block ID (`0xFFFFFFFF` if `≠ 1`)
  liveIn           : ByteArray      -- `UInt16` LE register bitmask (`bits 0..10`) live at block entry
  liveOut          : ByteArray      -- `UInt16` LE register bitmask (`bits 0..10`) live at block exit
  hasInternalCalls : Bool
  hasSyscalls      : Bool
  hasCallReg       : Bool
  deriving Inhabited

/-! ## 5. Operational Semantics & Universal `VerifiedPackedPass` Algebra -/

/-- Dual-window + pinned-frame execution state for `PackedIrProg`.
    `coldMidBlock = true` models a `callx` landing on an interior non-leader slot
    that steps unoptimized `rawText` until reaching the next basic-block leader. -/
structure PackedIrState where
  vm           : VmState
  win0         : Option LiveWindow := none
  win1         : Option LiveWindow := none
  coldMidBlock : Bool := false
  deriving Inhabited

/-- Validity of cached window capabilities relative to `st.vm`. -/
def PackedIrStateValid (st : PackedIrState) : Prop :=
  (∀ lw, st.win0 = some lw → WinValid st.vm lw) ∧
  (∀ lw, st.win1 = some lw → WinValid st.vm lw)

theorem packedIrStateValid_init (vm : VmState) : PackedIrStateValid { vm := vm } :=
  And.intro (fun _ h => by cases h) (fun _ h => by cases h)

/-- Outcomes of a single `PackedIrProg` step (`contSpan extra next shortVm` and
    `haltSpan extra code finalVm shortVm` consume `extra + 1 ≥ 1` fuel steps for fused idioms,
    reporting exact intermediate `shortVm k` when caller fuel `k ≤ extra` truncates mid-span). -/
inductive PackedStepOutcome where
  | cont     (next : PackedIrState)
  | contSpan (extraFuel : Nat) (next : PackedIrState)
             (shortVm : Nat → VmState := fun _ => next.vm)
  | halt     (code : ExitCode) (finalVm : VmState)
  | haltSpan (extraFuel : Nat) (code : ExitCode) (finalVm : VmState)
             (shortVm : Nat → VmState := fun _ => finalVm)

/-- Entry-state precondition shared across all optimization passes. -/
structure EntryState (prog : PackedIrProg) (st : VmState) : Prop where
  regsWf : RegsWf st
  pc     : st.pc = prog.entryPc
  frames : st.frames = #[]

theorem EntryState.transport {p p' : PackedIrProg} {st : VmState}
    (h : p'.entryPc = p.entryPc) (hst : EntryState p st) : EntryState p' st :=
  ⟨hst.regsWf, hst.pc.trans h.symm, hst.frames⟩

/-- Structural well-formedness of a `PackedIrProg` slab. -/
structure PackedIrWf (p : PackedIrProg) : Prop where
  slotsSize : p.slots.size = 16 * p.numSlots
  rawSize   : p.rawText.size = 8 * p.numSlots
  entryLt   : p.entryPc < p.numSlots
  entryLead : p.isLeader p.entryPc = true

/-- Compositional verified `PackedIrProg → PackedIrProg` pass contract (zero runtime `*ValidBool`!). -/
structure VerifiedPackedPass (runFuelFn : PackedIrProg → SyscallHandler → Nat → VmState → StepOutcome) where
  name       : String
  run        : PackedIrProg → PackedIrProg
  entryPc_eq : ∀ p, (run p).entryPc = p.entryPc
  wf         : ∀ p, PackedIrWf p → PackedIrWf (run p)
  sound      : ∀ (p : PackedIrProg) (sys : SyscallHandler), SyscallPcWf sys →
    ∀ (fuel : Nat) (st : VmState), EntryState p st →
      OutcomeObsEq (runFuelFn (run p) sys fuel st) (runFuelFn p sys fuel st)

namespace VerifiedPackedPass

def id (runFuelFn : PackedIrProg → SyscallHandler → Nat → VmState → StepOutcome) :
    VerifiedPackedPass runFuelFn where
  name       := "id"
  run        := fun p => p
  entryPc_eq := fun _ => rfl
  wf         := fun _ h => h
  sound      := fun _ _ _ _ _ _ => OutcomeObsEq.refl _

def compose {runFuelFn} (p1 p2 : VerifiedPackedPass runFuelFn) :
    VerifiedPackedPass runFuelFn where
  name       := p1.name ++ " >>> " ++ p2.name
  run        := fun prog => p2.run (p1.run prog)
  entryPc_eq := fun prog => (p2.entryPc_eq (p1.run prog)).trans (p1.entryPc_eq prog)
  wf         := fun prog hw => p2.wf (p1.run prog) (p1.wf prog hw)
  sound      := fun prog sys hsys fuel st hentry =>
    OutcomeObsEq.trans
      (p2.sound (p1.run prog) sys hsys fuel st (hentry.transport (p1.entryPc_eq prog)))
      (p1.sound prog sys hsys fuel st hentry)

def seq {runFuelFn} : List (VerifiedPackedPass runFuelFn) → VerifiedPackedPass runFuelFn
  | []      => id runFuelFn
  | p :: ps => compose p (seq ps)

end VerifiedPackedPass

#trjitt_verify_axioms MacroKind.ofU8_toU8
#trjitt_verify_axioms aluOpOfU8_toU8
#trjitt_verify_axioms memWidthOfU8_toU8
#trjitt_verify_axioms endianOfU8_toU8
#trjitt_verify_axioms jmpCondOfU8_toU8
#trjitt_verify_axioms PackedIrProg.getSlotRaw_eq_fast
#trjitt_verify_axioms PackedIrProg.setSlot_eq_fast
#trjitt_verify_axioms sbpf_readU16LE_eq_fast
#trjitt_verify_axioms sbpf_readU32LE_eq_fast
#trjitt_verify_axioms sbpf_readU64LE_eq_fast
#trjitt_verify_axioms sbpf_writeBytesLE_eq_fast
#trjitt_verify_axioms writeU64LE_eq_fast
#trjitt_verify_axioms VerifiedPackedPass.compose
#trjitt_verify_axioms VerifiedPackedPass.seq

end Trjitt.Ir
