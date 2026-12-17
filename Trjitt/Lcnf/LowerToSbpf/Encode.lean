import Trjitt.Lcnf.LowerToSbpf.Compile

/-!
# Byte encoding of a compiled program

`encodeProgramText` writes each slot of a `VerifiedProgram` as one 8-byte sBPF word.
`encodeProgramText_size`, `readRawWord_encodeProgramText` and `decodeAt_encodeProgramText_v3`
state its length and that the v3 decoder reads back every instruction satisfying
`V3EncodableInsn`.
-/

namespace Trjitt.Lcnf

open Trjitt.Sbpf
open Trjitt.Lcnf.ParallelMoves

/-! ### 10.5. Verified Raw-Bytecode Serializer (`encodeProgramText`) -/

/-- Append one canonical 8-byte little-endian sBPF instruction word to `buf` in-place. -/
@[inline] def pushRawWord (buf : ByteArray) (w : RawWord) : ByteArray :=
  let regs : UInt8 := (w.dst &&& (0x0F : UInt8)) ||| ((w.src &&& (0x0F : UInt8)) <<< 4)
  let o16  : UInt16 := w.off.toUInt16
  let b0 := buf.push w.opc
  let b1 := b0.push regs
  let b2 := b1.push o16.toUInt8
  let b3 := b2.push (o16 >>> 8).toUInt8
  let b4 := b3.push w.imm.toUInt8
  let b5 := b4.push (w.imm >>> 8).toUInt8
  let b6 := b5.push (w.imm >>> 16).toUInt8
  b6.push (w.imm >>> 24).toUInt8

/-- Encode one decoded `Sbpf.Insn` into its canonical 8-byte `RawWord` (plus optional 2nd
    slot for 16-byte `lddw`), matching `Sbpf.decodeAt` across sBPF `v0..v3`. -/
def encodeInsnRaw (ver : Version) (pc : Nat) (insn : Insn) : RawWord × Option RawWord :=
  match insn with
  | .lddw dst imm64 =>
    ({ opc := 0x18, dst, src := 0, off := 0, imm := imm64.toUInt32 },
     some { opc := 0x00, dst := 0, src := 0, off := 0, imm := (imm64 >>> 32).toUInt32 })
  | .ldx w dst src off =>
    let opc : UInt8 := if ver.moveMemClasses then
      match w with | .b1 => 0x2c | .b2 => 0x3c | .b4 => 0x8c | .b8 => 0x9c
    else
      match w with | .b1 => 0x71 | .b2 => 0x69 | .b4 => 0x61 | .b8 => 0x79
    ({ opc, dst, src, off, imm := 0 }, none)
  | .stx w dst src off =>
    let opc : UInt8 := if ver.moveMemClasses then
      match w with | .b1 => 0x2f | .b2 => 0x3f | .b4 => 0x8f | .b8 => 0x9f
    else
      match w with | .b1 => 0x73 | .b2 => 0x6b | .b4 => 0x63 | .b8 => 0x7b
    ({ opc, dst, src, off, imm := 0 }, none)
  | .stImm w dst off imm =>
    let opc : UInt8 := if ver.moveMemClasses then
      match w with | .b1 => 0x27 | .b2 => 0x37 | .b4 => 0x87 | .b8 => 0x97
    else
      match w with | .b1 => 0x72 | .b2 => 0x6a | .b4 => 0x62 | .b8 => 0x7a
    ({ opc, dst, src := 0, off, imm := imm.toUInt32 }, none)
  | .alu64Imm op dst imm =>
    let opc : UInt8 := match op with
      | .add => 0x07 | .sub => 0x17 | .or => 0x47 | .and => 0x57 | .lsh => 0x67 | .rsh => 0x77
      | .neg => 0x87 | .xor => 0xa7 | .mov => 0xb7 | .arsh => 0xc7 | .hor64 => 0xf7
      | .mul => if ver.enablePqr then 0x96 else 0x27
      | .div => if ver.enablePqr then 0x56 else 0x37
      | .mod => if ver.enablePqr then 0x76 else 0x97
      | .uhmul => 0x36 | .shmul => 0xb6 | .sdiv => 0xd6 | .smod => 0xf6
    ({ opc, dst, src := 0, off := 0, imm := imm.toUInt32 }, none)
  | .alu64Reg op dst src =>
    let opc : UInt8 := match op with
      | .add => 0x0f | .sub => 0x1f | .or => 0x4f | .and => 0x5f | .lsh => 0x6f | .rsh => 0x7f
      | .neg => 0x8f | .xor => 0xaf | .mov => 0xbf | .arsh => 0xcf | .hor64 => 0xff
      | .mul => if ver.enablePqr then 0x9e else 0x2f
      | .div => if ver.enablePqr then 0x5e else 0x3f
      | .mod => if ver.enablePqr then 0x7e else 0x9f
      | .uhmul => 0x3e | .shmul => 0xbe | .sdiv => 0xde | .smod => 0xfe
    ({ opc, dst, src, off := 0, imm := 0 }, none)
  | .alu32Imm op dst imm =>
    let opc : UInt8 := match op with
      | .add => 0x04 | .sub => 0x14 | .or => 0x44 | .and => 0x54 | .lsh => 0x64 | .rsh => 0x74
      | .neg => 0x84 | .xor => 0xa4 | .mov => 0xb4 | .arsh => 0xc4
      | .mul => if ver.enablePqr then 0x86 else 0x24
      | .div => if ver.enablePqr then 0x46 else 0x34
      | .mod => if ver.enablePqr then 0x66 else 0x94
      | .sdiv => 0xc6 | .smod => 0xe6 | _ => 0x04
    ({ opc, dst, src := 0, off := 0, imm := imm.toUInt32 }, none)
  | .alu32Reg op dst src =>
    let opc : UInt8 := match op with
      | .add => 0x0c | .sub => 0x1c | .or => 0x4c | .and => 0x5c | .lsh => 0x6c | .rsh => 0x7c
      | .neg => 0x8c | .xor => 0xac | .mov => 0xbc | .arsh => 0xcc
      | .mul => if ver.enablePqr then 0x8e else 0x2c
      | .div => if ver.enablePqr then 0x4e else 0x3c
      | .mod => if ver.enablePqr then 0x6e else 0x9c
      | .sdiv => 0xce | .smod => 0xee | _ => 0x0c
    ({ opc, dst, src, off := 0, imm := 0 }, none)
  | .endian kind dst =>
    let (opc, imm) : UInt8 × UInt32 := match kind with
      | .le16 => (0xd4, 16) | .le32 => (0xd4, 32) | .le64 => (0xd4, 64)
      | .be16 => (0xdc, 16) | .be32 => (0xdc, 32) | .be64 => (0xdc, 64)
    ({ opc, dst, src := 0, off := 0, imm }, none)
  | .ja off => ({ opc := 0x05, dst := 0, src := 0, off, imm := 0 }, none)
  | .jcc64Imm c dst off imm =>
    let opc : UInt8 := match c with
      | .eq => 0x15 | .gt => 0x25 | .ge => 0x35 | .set => 0x45 | .ne => 0x55
      | .sgt => 0x65 | .sge => 0x75 | .lt => 0xa5 | .le => 0xb5 | .slt => 0xc5 | .sle => 0xd5
    ({ opc, dst, src := 0, off, imm := imm.toUInt32 }, none)
  | .jcc64Reg c dst src off =>
    let opc : UInt8 := match c with
      | .eq => 0x1d | .gt => 0x2d | .ge => 0x3d | .set => 0x4d | .ne => 0x5d
      | .sgt => 0x6d | .sge => 0x7d | .lt => 0xad | .le => 0xbd | .slt => 0xcd | .sle => 0xdd
    ({ opc, dst, src, off, imm := 0 }, none)
  | .jcc32Imm c dst off imm =>
    let opc : UInt8 := match c with
      | .eq => 0x16 | .gt => 0x26 | .ge => 0x36 | .set => 0x46 | .ne => 0x56
      | .sgt => 0x66 | .sge => 0x76 | .lt => 0xa6 | .le => 0xb6 | .slt => 0xc6 | .sle => 0xd6
    ({ opc, dst, src := 0, off, imm := imm.toUInt32 }, none)
  | .jcc32Reg c dst src off =>
    let opc : UInt8 := match c with
      | .eq => 0x1e | .gt => 0x2e | .ge => 0x3e | .set => 0x4e | .ne => 0x5e
      | .sgt => 0x6e | .sge => 0x7e | .lt => 0xae | .le => 0xbe | .slt => 0xce | .sle => 0xde
    ({ opc, dst, src, off, imm := 0 }, none)
  | .callImm tgt =>
    let rel : Int32 := Int32.ofInt ((tgt : Int) - (pc : Int) - 1)
    ({ opc := 0x85, dst := 0, src := 1, off := 0, imm := rel.toUInt32 }, none)
  | .callSyscall hash =>
    ({ opc := 0x85, dst := 0, src := 0, off := 0, imm := hash }, none)
  | .callReg r =>
    if ver.callxUsesDst then ({ opc := 0x8d, dst := r, src := 0, off := 0, imm := 0 }, none)
    else if ver.callxUsesSrc then ({ opc := 0x8d, dst := 0, src := r, off := 0, imm := 0 }, none)
    else ({ opc := 0x8d, dst := 0, src := 0, off := 0, imm := r.toUInt32 }, none)
  | .exit => ({ opc := 0x95, dst := 0, src := 0, off := 0, imm := 0 }, none)

/-- Canonical 8-byte raw word residing at slot `pc` of `prog` (automatically emitting the
    high-32-bit `0x00` second slot immediately following any `lddw` at `pc - 1`). -/
def slotRawWord (prog : VerifiedProgram) (pc : Nat) : RawWord :=
  match prog.insns[pc]? with
  | some (some insn) => (encodeInsnRaw prog.version pc insn).1
  | _ =>
    if pc > 0 then
      match prog.insns[pc - 1]? with
      | some (some (.lddw _ imm64)) =>
        { opc := 0x00, dst := 0, src := 0, off := 0, imm := (imm64 >>> 32).toUInt32 }
      | _ => { opc := 0, dst := 0, src := 0, off := 0, imm := 0 }
    else { opc := 0, dst := 0, src := 0, off := 0, imm := 0 }

/-- Tail-recursive single-buffer serializer loop (`O(N)` time, RC=1 in-place `.push`). -/
def encodeProgramTextLoop (prog : VerifiedProgram) : Nat → Nat → ByteArray → ByteArray
  | 0, _, buf => buf
  | rem + 1, pc, buf =>
    encodeProgramTextLoop prog rem (pc + 1) (pushRawWord buf (slotRawWord prog pc))

/-- **Verified Raw-Bytecode Serializer (`encodeProgramText`):**
    Serializes any `VerifiedProgram` directly to a canonical 8-byte-per-slot little-endian
    sBPF `.text` `ByteArray` in a single pre-sized `O(N)` pass. -/
def encodeProgramText (prog : VerifiedProgram) : ByteArray :=
  encodeProgramTextLoop prog prog.insns.size 0 (ByteArray.emptyWithCapacity (prog.insns.size * 8))

private theorem pushRawWord_size (buf : ByteArray) (w : RawWord) :
    (pushRawWord buf w).size = buf.size + 8 := by
  simp [pushRawWord, ByteArray.size_push]

private theorem encodeProgramTextLoop_size (prog : VerifiedProgram) :
    ∀ rem pc buf, (encodeProgramTextLoop prog rem pc buf).size = buf.size + rem * 8
  | 0, _, buf => by simp [encodeProgramTextLoop]
  | rem + 1, pc, buf => by
    unfold encodeProgramTextLoop
    rw [encodeProgramTextLoop_size, pushRawWord_size]
    omega

theorem encodeProgramText_size (prog : VerifiedProgram) :
    (encodeProgramText prog).size = prog.insns.size * 8 := by
  unfold encodeProgramText
  rw [encodeProgramTextLoop_size]
  exact Nat.zero_add _

private theorem byteArray_get!_push_lt (b : ByteArray) (x : UInt8) {i : Nat} (hi : i < b.size) :
    (b.push x).get! i = b.get! i := by
  have hi' : i < b.data.size := hi
  simp only [ByteArray.get!, ByteArray.push]
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ i hi', Array.getElem_push_lt hi']

private theorem byteArray_get!_push_eq (b : ByteArray) (x : UInt8) :
    (b.push x).get! b.size = x := by
  simp only [ByteArray.get!, ByteArray.push, ByteArray.size]
  rw [getElem!_pos _ b.data.size (by simp), Array.getElem_push_eq]

private theorem pushRawWord_get!_lt (buf : ByteArray) (w : RawWord) {i : Nat} (hi : i < buf.size) :
    (pushRawWord buf w).get! i = buf.get! i := by
  unfold pushRawWord
  dsimp only
  repeat (rw [byteArray_get!_push_lt _ _ (by simp [ByteArray.size_push]; omega)])
  exact byteArray_get!_push_lt buf w.opc hi

private theorem encodeProgramTextLoop_get!_lt (prog : VerifiedProgram) :
    ∀ rem pc buf {i : Nat}, i < buf.size →
      (encodeProgramTextLoop prog rem pc buf).get! i = buf.get! i
  | 0, _, _, _, _ => rfl
  | rem + 1, pc, buf, i, hi => by
    unfold encodeProgramTextLoop
    rw [encodeProgramTextLoop_get!_lt prog rem (pc + 1) _ (by rw [pushRawWord_size]; omega),
        pushRawWord_get!_lt _ _ hi]

private theorem int16_ofUInt16_toUInt16 (x : Int16) : Int16.ofUInt16 x.toUInt16 = x := rfl
private theorem int32_ofUInt32_toUInt32 (x : Int32) : Int32.ofUInt32 x.toUInt32 = x := rfl

private theorem regs_pack_unpack_dst {dst src : UInt8} (hd : dst < 16) :
    (((dst &&& (0x0F : UInt8)) ||| ((src &&& (0x0F : UInt8)) <<< 4)) &&& (0x0F : UInt8)) = dst := by
  apply UInt8.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, UInt8.toBitVec_shiftLeft,
    BitVec.getElem_and, BitVec.getElem_or, BitVec.shiftLeft_eq', BitVec.getElem_shiftLeft]
  have h4 : (UInt8.toBitVec 4 % 8).toNat = 4 := rfl
  simp only [h4]
  have hlt : dst.toNat < 16 := hd
  by_cases hi4 : i < 4
  · match i, hi4 with | 0, _ | 1, _ | 2, _ | 3, _ => simp
  · have hpow : 16 ≤ 2 ^ i := by
      have : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hfalse : dst.toBitVec[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit dst.toNat i = false
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : dst.toNat < 2 ^ i)]
    have h15 : (UInt8.toBitVec 15)[i] = false := by
      match i, hi, hi4 with
      | 4, _, _ => simp | 5, _, _ => simp | 6, _, _ => simp | 7, _, _ => simp
    rw [h15, hfalse]; simp

private theorem regs_pack_unpack_src {dst src : UInt8} (hs : src < 16) :
    ((((dst &&& (0x0F : UInt8)) ||| ((src &&& (0x0F : UInt8)) <<< 4)) >>> 4) &&& (0x0F : UInt8)) = src := by
  apply UInt8.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, UInt8.toBitVec_shiftLeft,
    UInt8.toBitVec_shiftRight, BitVec.getElem_and,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getElem_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
  have h4 : (UInt8.toBitVec 4 % 8).toNat = 4 := rfl
  simp only [h4]
  have hlt : src.toNat < 16 := hs
  by_cases hi4 : i < 4
  · match i, hi4 with | 0, _ | 1, _ | 2, _ | 3, _ => simp [BitVec.getLsbD_eq_getElem]
  · have hpow : 16 ≤ 2 ^ i := by
      have : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hfalse : src.toBitVec[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit src.toNat i = false
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : src.toNat < 2 ^ i)]
    have h15 : (UInt8.toBitVec 15)[i] = false := by
      match i, hi, hi4 with
      | 4, _, _ => simp | 5, _, _ => simp | 6, _, _ => simp | 7, _, _ => simp
    rw [h15, hfalse]; simp

private theorem u16_le_roundtrip (x : UInt16) :
    (x.toUInt8.toUInt16 ||| ((x >>> 8).toUInt8.toUInt16 <<< 8)) = x := by
  apply UInt16.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt16.toBitVec_toUInt8,
    UInt8.toBitVec_toUInt16, UInt16.toBitVec_shiftRight,
    BitVec.getElem_or, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
    BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  have h8 : (UInt16.toBitVec 8 % 16).toNat = 8 := rfl
  rw [h8]
  by_cases h1 : i < 8
  · simp [h1, BitVec.getLsbD_eq_getElem hi]
  · simp [h1, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem hi]

private theorem u32_le_roundtrip (x : UInt32) :
    (x.toUInt8.toUInt32 |||
      ((x >>> 8).toUInt8.toUInt32 <<< 8) |||
      ((x >>> 16).toUInt8.toUInt32 <<< 16) |||
      ((x >>> 24).toUInt8.toUInt32 <<< 24)) = x := by
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_toUInt8,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_shiftRight,
    BitVec.getElem_or, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
    BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  have h8  : (UInt32.toBitVec 8 % 32).toNat  = 8  := rfl
  have h16 : (UInt32.toBitVec 16 % 32).toNat = 16 := rfl
  have h24 : (UInt32.toBitVec 24 % 32).toNat = 24 := rfl
  rw [h8, h16, h24]
  by_cases h1 : i < 8
  · simp [h1, show i < 16 by omega, show i < 24 by omega, BitVec.getLsbD_eq_getElem hi]
  · by_cases h2 : i < 16
    · simp [h1, h2, show i < 24 by omega, show i - 8 < 8 by omega,
        show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem hi]
    · by_cases h3 : i < 24
      · simp [h1, h2, h3, show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega,
          show 16 + (i - 16) = i by omega, BitVec.getLsbD_eq_getElem hi]
      · simp [h1, h2, h3, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
          show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega, BitVec.getLsbD_eq_getElem hi]

private theorem u64_lo_hi_roundtrip (x : UInt64) :
    (x.toUInt32.toUInt64 ||| ((x >>> 32).toUInt32.toUInt64 <<< 32)) = x := by
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_toUInt32,
    UInt32.toBitVec_toUInt64, UInt64.toBitVec_shiftRight,
    BitVec.getElem_or, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
    BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  have h32 : (UInt64.toBitVec 32 % 64).toNat = 32 := rfl
  rw [h32]
  by_cases h1 : i < 32
  · simp [h1, BitVec.getLsbD_eq_getElem hi]
  · simp [h1, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega, BitVec.getLsbD_eq_getElem hi]

private theorem readRawWord_pushRawWord_at (buf : ByteArray) (w : RawWord) {pc : Nat}
    (hsz : buf.size = pc * 8) (hd : w.dst < 16) (hs : w.src < 16) :
    readRawWord (pushRawWord buf w) pc = some w := by
  have hbytes :
      (pushRawWord buf w).get! (pc * 8) = w.opc ∧
      (pushRawWord buf w).get! (pc * 8 + 1) = ((w.dst &&& (0x0F : UInt8)) ||| ((w.src &&& (0x0F : UInt8)) <<< 4)) ∧
      (pushRawWord buf w).get! (pc * 8 + 2) = w.off.toUInt16.toUInt8 ∧
      (pushRawWord buf w).get! (pc * 8 + 3) = (w.off.toUInt16 >>> 8).toUInt8 ∧
      (pushRawWord buf w).get! (pc * 8 + 4) = w.imm.toUInt8 ∧
      (pushRawWord buf w).get! (pc * 8 + 5) = (w.imm >>> 8).toUInt8 ∧
      (pushRawWord buf w).get! (pc * 8 + 6) = (w.imm >>> 16).toUInt8 ∧
      (pushRawWord buf w).get! (pc * 8 + 7) = (w.imm >>> 24).toUInt8 := by
    unfold pushRawWord
    dsimp only
    let regs : UInt8 := (w.dst &&& (0x0F : UInt8)) ||| ((w.src &&& (0x0F : UInt8)) <<< 4)
    let o16  : UInt16 := w.off.toUInt16
    let b0 := buf.push w.opc
    let b1 := b0.push regs
    let b2 := b1.push o16.toUInt8
    let b3 := b2.push (o16 >>> 8).toUInt8
    let b4 := b3.push w.imm.toUInt8
    let b5 := b4.push (w.imm >>> 8).toUInt8
    let b6 := b5.push (w.imm >>> 16).toUInt8
    have hb0s : b0.size = pc * 8 + 1 := by simp [b0, ByteArray.size_push, hsz]
    have hb1s : b1.size = pc * 8 + 2 := by simp [b1, ByteArray.size_push, hb0s]
    have hb2s : b2.size = pc * 8 + 3 := by simp [b2, ByteArray.size_push, hb1s]
    have hb3s : b3.size = pc * 8 + 4 := by simp [b3, ByteArray.size_push, hb2s]
    have hb4s : b4.size = pc * 8 + 5 := by simp [b4, ByteArray.size_push, hb3s]
    have hb5s : b5.size = pc * 8 + 6 := by simp [b5, ByteArray.size_push, hb4s]
    have hb6s : b6.size = pc * 8 + 7 := by simp [b6, ByteArray.size_push, hb5s]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (b6.push (w.imm >>> 24).toUInt8).get! (pc * 8) = w.opc
      rw [byteArray_get!_push_lt _ _ (by omega), byteArray_get!_push_lt _ _ (by omega),
          byteArray_get!_push_lt _ _ (by omega), byteArray_get!_push_lt _ _ (by omega),
          byteArray_get!_push_lt _ _ (by omega), byteArray_get!_push_lt _ _ (by omega),
          byteArray_get!_push_lt _ _ (by omega), ← hsz, byteArray_get!_push_eq]
    · change (b6.push (w.imm >>> 24).toUInt8).get! (pc * 8 + 1) = regs
      rw [byteArray_get!_push_lt _ _ (by omega), byteArray_get!_push_lt _ _ (by omega),
          byteArray_get!_push_lt _ _ (by omega), byteArray_get!_push_lt _ _ (by omega),
          byteArray_get!_push_lt _ _ (by omega), byteArray_get!_push_lt _ _ (by omega),
          ← hb0s, byteArray_get!_push_eq]
    · change (b6.push (w.imm >>> 24).toUInt8).get! (pc * 8 + 2) = o16.toUInt8
      rw [byteArray_get!_push_lt _ _ (by omega), byteArray_get!_push_lt _ _ (by omega),
          byteArray_get!_push_lt _ _ (by omega), byteArray_get!_push_lt _ _ (by omega),
          byteArray_get!_push_lt _ _ (by omega), ← hb1s, byteArray_get!_push_eq]
    · change (b6.push (w.imm >>> 24).toUInt8).get! (pc * 8 + 3) = (o16 >>> 8).toUInt8
      rw [byteArray_get!_push_lt _ _ (by omega), byteArray_get!_push_lt _ _ (by omega),
          byteArray_get!_push_lt _ _ (by omega), byteArray_get!_push_lt _ _ (by omega),
          ← hb2s, byteArray_get!_push_eq]
    · change (b6.push (w.imm >>> 24).toUInt8).get! (pc * 8 + 4) = w.imm.toUInt8
      rw [byteArray_get!_push_lt _ _ (by omega), byteArray_get!_push_lt _ _ (by omega),
          byteArray_get!_push_lt _ _ (by omega), ← hb3s, byteArray_get!_push_eq]
    · change (b6.push (w.imm >>> 24).toUInt8).get! (pc * 8 + 5) = (w.imm >>> 8).toUInt8
      rw [byteArray_get!_push_lt _ _ (by omega), byteArray_get!_push_lt _ _ (by omega),
          ← hb4s, byteArray_get!_push_eq]
    · change (b6.push (w.imm >>> 24).toUInt8).get! (pc * 8 + 6) = (w.imm >>> 16).toUInt8
      rw [byteArray_get!_push_lt _ _ (by omega), ← hb5s, byteArray_get!_push_eq]
    · change (b6.push (w.imm >>> 24).toUInt8).get! (pc * 8 + 7) = (w.imm >>> 24).toUInt8
      rw [← hb6s, byteArray_get!_push_eq]
  rcases hbytes with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩
  unfold readRawWord
  have hle : pc * 8 + 8 ≤ (pushRawWord buf w).size := by rw [pushRawWord_size, hsz]; exact Nat.le_refl _
  simp only [hle, ↓reduceIte, readU16LE, readU32LE,
    show pc * 8 + 2 + 1 = pc * 8 + 3 by omega,
    show pc * 8 + 4 + 1 = pc * 8 + 5 by omega,
    show pc * 8 + 4 + 2 = pc * 8 + 6 by omega,
    show pc * 8 + 4 + 3 = pc * 8 + 7 by omega,
    hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
    regs_pack_unpack_dst hd, regs_pack_unpack_src hs,
    u16_le_roundtrip, int16_ofUInt16_toUInt16, u32_le_roundtrip]

private theorem readRawWord_encodeProgramTextLoop (prog : VerifiedProgram) :
    ∀ rem startPc buf {pc : Nat},
      buf.size = startPc * 8 →
      startPc ≤ pc → pc < startPc + rem →
      (slotRawWord prog pc).dst < 16 →
      (slotRawWord prog pc).src < 16 →
      readRawWord (encodeProgramTextLoop prog rem startPc buf) pc = some (slotRawWord prog pc)
  | 0, _, _, _, _, _, hlt, _, _ => by omega
  | rem + 1, startPc, buf, pc, hsz, hge, hlt, hd, hs => by
    unfold encodeProgramTextLoop
    by_cases heq : pc = startPc
    · subst heq
      have hsz1 : (pushRawWord buf (slotRawWord prog pc)).size = pc * 8 + 8 := by
        rw [pushRawWord_size, hsz]
      have hpres : ∀ j, j < 8 →
          (encodeProgramTextLoop prog rem (pc + 1) (pushRawWord buf (slotRawWord prog pc))).get! (pc * 8 + j) =
          (pushRawWord buf (slotRawWord prog pc)).get! (pc * 8 + j) :=
        fun j hj => encodeProgramTextLoop_get!_lt prog rem (pc + 1) _ (by omega)
      have hp0 :
          (encodeProgramTextLoop prog rem (pc + 1) (pushRawWord buf (slotRawWord prog pc))).get! (pc * 8) =
          (pushRawWord buf (slotRawWord prog pc)).get! (pc * 8) :=
        encodeProgramTextLoop_get!_lt prog rem (pc + 1) _ (by omega)
      have hle_final : pc * 8 + 8 ≤ (encodeProgramTextLoop prog rem (pc + 1) (pushRawWord buf (slotRawWord prog pc))).size := by
        rw [encodeProgramTextLoop_size, hsz1]; omega
      have hle1 : pc * 8 + 8 ≤ (pushRawWord buf (slotRawWord prog pc)).size := by omega
      have hbase := readRawWord_pushRawWord_at buf (slotRawWord prog pc) hsz hd hs
      unfold readRawWord at hbase ⊢
      simp only [hle_final, hle1, ↓reduceIte, readU16LE, readU32LE] at hbase ⊢
      simpa only [
        show pc * 8 + 2 + 1 = pc * 8 + 3 by omega,
        show pc * 8 + 4 + 1 = pc * 8 + 5 by omega,
        show pc * 8 + 4 + 2 = pc * 8 + 6 by omega,
        show pc * 8 + 4 + 3 = pc * 8 + 7 by omega,
        hp0, hpres 1 (by omega), hpres 2 (by omega), hpres 3 (by omega),
        hpres 4 (by omega), hpres 5 (by omega), hpres 6 (by omega), hpres 7 (by omega)] using hbase
    · exact readRawWord_encodeProgramTextLoop prog rem (startPc + 1)
        (pushRawWord buf (slotRawWord prog startPc))
        (by rw [pushRawWord_size, hsz]; omega) (by omega) (by omega) hd hs

/-- **Universal Slot-Level Raw-Word Round-Trip (`readRawWord_encodeProgramText`):**
    Every slot `pc < prog.insns.size` serialized by `encodeProgramText prog` reads back via
    `Sbpf.readRawWord` to the exact `slotRawWord prog pc` (whenever register nibbles are `< 16`). -/
theorem readRawWord_encodeProgramText (prog : VerifiedProgram) {pc : Nat}
    (hpc : pc < prog.insns.size)
    (hd : (slotRawWord prog pc).dst < 16)
    (hs : (slotRawWord prog pc).src < 16) :
    readRawWord (encodeProgramText prog) pc = some (slotRawWord prog pc) :=
  readRawWord_encodeProgramTextLoop prog prog.insns.size 0
    (ByteArray.emptyWithCapacity (prog.insns.size * 8))
    rfl (Nat.zero_le _) (by omega) hd hs

/-- Predicates characterizing standard sBPF v3 instructions decodable 1:1 by `Sbpf.decodeAt .v3`. -/
def V3EncodableInsn : Insn → Prop
  | .lddw dst _             => dst < 16
  | .ldx _ dst src _        => dst < 16 ∧ src < 16
  | .stx _ dst src _        => dst < 16 ∧ src < 16
  | .stImm _ dst _ _        => dst < 16
  | .alu64Imm op dst imm    =>
      dst < 16 ∧
      (op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .or ∨ op = .and ∨
       op = .lsh ∨ op = .rsh ∨ (op = .neg ∧ imm = 0) ∨ op = .mod ∨ op = .xor ∨ op = .mov ∨ op = .arsh)
  | .alu64Reg op dst src    =>
      dst < 16 ∧ src < 16 ∧
      (op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .or ∨ op = .and ∨
       op = .lsh ∨ op = .rsh ∨ op = .mod ∨ op = .xor ∨ op = .mov ∨ op = .arsh)
  | .alu32Imm op dst imm    =>
      dst < 16 ∧
      (op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .or ∨ op = .and ∨
       op = .lsh ∨ op = .rsh ∨ (op = .neg ∧ imm = 0) ∨ op = .mod ∨ op = .xor ∨ op = .mov ∨ op = .arsh)
  | .alu32Reg op dst src    =>
      dst < 16 ∧ src < 16 ∧
      (op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .or ∨ op = .and ∨
       op = .lsh ∨ op = .rsh ∨ op = .mod ∨ op = .xor ∨ op = .mov ∨ op = .arsh)
  | .endian _ dst           => dst < 16
  | .ja _                   => True
  | .jcc64Imm _ dst _ _     => dst < 16
  | .jcc64Reg _ dst src _   => dst < 16 ∧ src < 16
  | .jcc32Imm _ dst _ _     => dst < 16
  | .jcc32Reg _ dst src _   => dst < 16 ∧ src < 16
  | .callSyscall _          => True
  | .callReg r              => r < 16
  | .exit                   => True
  | .callImm _              => False

/-- **Universal sBPF v3 Decode Round-Trip (`decodeAt_encodeProgramText_v3`):**
    For every sBPF v3 program `prog` and every `V3EncodableInsn` at `pc < prog.insns.size`
    (with `prog.insns[pc + 1]? = some none` for 2-slot `lddw`), `Sbpf.decodeAt .v3` on
    `encodeProgramText prog` recovers `insn` verbatim! -/
theorem decodeAt_encodeProgramText_v3 (prog : VerifiedProgram) {pc : Nat} {insn : Insn}
    (hver : prog.version = .v3)
    (hpc : pc < prog.insns.size)
    (hat : prog.insns[pc]? = some (some insn))
    (henc : V3EncodableInsn insn)
    (hlddw : ∀ dst imm64, insn = .lddw dst imm64 →
      pc + 1 < prog.insns.size ∧ prog.insns[pc + 1]? = some none) :
    decodeAt .v3 (encodeProgramText prog) pc = .ok insn := by
  have hslot : slotRawWord prog pc = (encodeInsnRaw .v3 pc insn).1 := by
    simp [slotRawWord, hat, hver]
  have h0lt16 : (0 : UInt8) < 16 := by decide
  cases insn with
  | lddw dst imm64 =>
    obtain ⟨hpc1, hnext⟩ := hlddw dst imm64 rfl
    have hslot1 : slotRawWord prog (pc + 1) =
        { opc := 0x00, dst := 0, src := 0, off := 0, imm := (imm64 >>> 32).toUInt32 } := by
      simp [slotRawWord, hnext, hat]
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc) (by rw [hslot]; exact h0lt16)
    have hr1 := readRawWord_encodeProgramText prog hpc1
      (by rw [hslot1]; exact h0lt16) (by rw [hslot1]; exact h0lt16)
    rw [hslot] at hr0; rw [hslot1] at hr1
    have hstep : decodeAt .v3 (encodeProgramText prog) pc =
        .ok (.lddw dst (imm64.toUInt32.toUInt64 ||| ((imm64 >>> 32).toUInt32.toUInt64 <<< 32))) := by
      unfold decodeAt decodeAtWithMode
      rw [hr0, hr1]; rfl
    rw [hstep, u64_lo_hi_roundtrip]
  | ldx w dst src off =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc.1) (by rw [hslot]; exact henc.2)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    cases w <;> rfl
  | stx w dst src off =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc.1) (by rw [hslot]; exact henc.2)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    cases w <;> rfl
  | stImm w dst off imm =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    cases w <;> rfl
  | alu64Imm op dst imm =>
    obtain ⟨hd, hop⟩ := henc
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact hd) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩ | rfl | rfl | rfl | rfl <;> rfl
  | alu64Reg op dst src =>
    obtain ⟨hd, hs, hop⟩ := henc
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact hd) (by rw [hslot]; exact hs)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | alu32Imm op dst imm =>
    obtain ⟨hd, hop⟩ := henc
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact hd) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩ | rfl | rfl | rfl | rfl <;> rfl
  | alu32Reg op dst src =>
    obtain ⟨hd, hs, hop⟩ := henc
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact hd) (by rw [hslot]; exact hs)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | endian kind dst =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    cases kind <;> rfl
  | ja off =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact h0lt16) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    rfl
  | jcc64Imm c dst off imm =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    cases c <;> rfl
  | jcc64Reg c dst src off =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc.1) (by rw [hslot]; exact henc.2)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    cases c <;> rfl
  | jcc32Imm c dst off imm =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    cases c <;> rfl
  | jcc32Reg c dst src off =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc.1) (by rw [hslot]; exact henc.2)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    cases c <;> rfl
  | callSyscall hash =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact h0lt16) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    rfl
  | callReg r =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact henc) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    rfl
  | exit =>
    have hr0 := readRawWord_encodeProgramText prog hpc
      (by rw [hslot]; exact h0lt16) (by rw [hslot]; exact h0lt16)
    rw [hslot] at hr0
    unfold decodeAt decodeAtWithMode; rw [hr0]
    rfl
  | callImm _ => exact False.elim henc

#trjitt_verify_axioms Trjitt.Lcnf.encodeProgramText_size
#trjitt_verify_axioms Trjitt.Lcnf.readRawWord_encodeProgramText
#trjitt_verify_axioms Trjitt.Lcnf.decodeAt_encodeProgramText_v3


end Trjitt.Lcnf
