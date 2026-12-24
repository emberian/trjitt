-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Sbpf
import Trjitt.AxiomGate

/-!
# Instructions as bytes

`pushInsn` writes an instruction as the decoder reads it. `decode_words`: what was written as `encodeInsnRaw` says is read as the instruction, in every
version that has it (`writable`).
-/

namespace Trjitt.Sbpf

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

theorem pushRawWord_size (buf : ByteArray) (w : RawWord) :
    (pushRawWord buf w).size = buf.size + 8 := by
  simp [pushRawWord, ByteArray.size_push]

theorem byteArray_get!_push_lt (b : ByteArray) (x : UInt8) {i : Nat} (hi : i < b.size) :
    (b.push x).get! i = b.get! i := by
  have hi' : i < b.data.size := hi
  simp only [ByteArray.get!, ByteArray.push]
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ i hi', Array.getElem_push_lt hi']

theorem byteArray_get!_push_eq (b : ByteArray) (x : UInt8) :
    (b.push x).get! b.size = x := by
  simp only [ByteArray.get!, ByteArray.push, ByteArray.size]
  rw [getElem!_pos _ b.data.size (by simp), Array.getElem_push_eq]

theorem pushRawWord_get!_lt (buf : ByteArray) (w : RawWord) {i : Nat} (hi : i < buf.size) :
    (pushRawWord buf w).get! i = buf.get! i := by
  unfold pushRawWord
  dsimp only
  repeat (rw [byteArray_get!_push_lt _ _ (by simp [ByteArray.size_push]; omega)])
  exact byteArray_get!_push_lt buf w.opc hi

theorem int16_ofUInt16_toUInt16 (x : Int16) : Int16.ofUInt16 x.toUInt16 = x := rfl
theorem int32_ofUInt32_toUInt32 (x : Int32) : Int32.ofUInt32 x.toUInt32 = x := rfl

theorem regs_pack_unpack_dst {dst src : UInt8} (hd : dst < 16) :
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

theorem regs_pack_unpack_src {dst src : UInt8} (hs : src < 16) :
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

theorem u16_le_roundtrip (x : UInt16) :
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

theorem u32_le_roundtrip (x : UInt32) :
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

theorem u64_lo_hi_roundtrip (x : UInt64) :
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

theorem readRawWord_pushRawWord_at (buf : ByteArray) (w : RawWord) {pc : Nat}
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


end Trjitt.Sbpf

namespace Trjitt.Sbpf.Encode

/-! ## What a version has -/

/-- Operations of version 2 only. -/
def pqr : AluOp → Bool | .sdiv | .smod | .uhmul | .shmul => true | _ => false

/-- The version has the instruction, and the instruction says no more than its bytes do. -/
def writable (ver : Version) : Insn → Bool
  | .lddw d _ => d < 16 && !ver.disableLddw
  | .ldx _ d s _ | .stx _ d s _ | .jcc64Reg _ d s _ => d < 16 && s < 16
  | .stImm _ d _ _ | .jcc64Imm _ d _ _ => d < 16
  | .jcc32Imm _ d _ _ => d < 16 && ver.enableJmp32
  | .jcc32Reg _ d s _ => (d < 16 && s < 16) && ver.enableJmp32
  | .alu64Imm op d imm => d < 16 && match op with | .neg => imm == 0 && !ver.disableNeg | .hor64 => ver.disableLddw | _ => !pqr op || ver.enablePqr
  | .alu32Imm op d imm => d < 16 && match op with | .neg => imm == 0 && !ver.disableNeg | .hor64 | .uhmul | .shmul => false | _ => !pqr op || ver.enablePqr
  | .alu64Reg op d s => (d < 16 && s < 16) && match op with | .neg | .hor64 => false | _ => !pqr op || ver.enablePqr
  | .alu32Reg op d s => (d < 16 && s < 16) && match op with | .neg | .hor64 | .uhmul | .shmul => false | _ => !pqr op || ver.enablePqr
  | .endian k d => d < 16 && match k with | .le16 | .le32 | .le64 => !ver.disableLe | _ => true
  | .ja _ | .callSyscall _ | .exit => true
  | .callImm _ | .callReg _ => false

theorem words_regs {ver : Version} {i : Insn} {pc : Nat} (h : writable ver i = true) : (encodeInsnRaw ver pc i).1.dst < 16 ∧ (encodeInsnRaw ver pc i).1.src < 16 := by
  have h0 : (0 : UInt8) < 16 := by decide
  cases i <;> simp only [writable, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h <;> first
    | exact ⟨h0, h0⟩
    | exact ⟨h, h0⟩
    | exact h
    | exact ⟨h.1, h0⟩
    | exact h.1

/-- **What was written is read again.** -/
theorem decode_words {ver : Version} {text : ByteArray} {p pc : Nat} {perm : Bool} {i : Insn} (h : writable ver i = true)
    (h0 : readRawWord text p = some (encodeInsnRaw ver pc i).1) (h1 : ∀ w, (encodeInsnRaw ver pc i).2 = some w → readRawWord text (p + 1) = some w) :
    decodeAtWithMode ver text p perm = .ok i := by
  unfold decodeAtWithMode
  rw [h0]
  cases i with
  | lddw d v =>
    rw [h1 _ rfl]
    cases ver <;> first
      | (simp [writable, Version.disableLddw] at h; done)
      | (show Except.ok (Insn.lddw d (v.toUInt32.toUInt64 ||| ((v >>> 32).toUInt32.toUInt64 <<< 32))) = _; rw [u64_lo_hi_roundtrip])
  | alu64Imm op d imm =>
    cases ver <;> cases op <;> first
      | rfl
      | (simp [writable, pqr, Version.disableLddw, Version.disableNeg, Version.enablePqr] at h; done)
      | (simp only [writable, Bool.and_eq_true, beq_iff_eq] at h; rw [h.2.1]; rfl)
  | alu32Imm op d imm =>
    cases ver <;> cases op <;> first
      | rfl
      | (simp [writable, pqr, Version.disableNeg, Version.enablePqr] at h; done)
      | (simp only [writable, Bool.and_eq_true, beq_iff_eq] at h; rw [h.2.1]; rfl)
  | alu64Reg op d s => cases ver <;> cases op <;> first | rfl | (simp [writable, pqr, Version.enablePqr] at h; done)
  | alu32Reg op d s => cases ver <;> cases op <;> first | rfl | (simp [writable, pqr, Version.enablePqr] at h; done)
  | endian k d => cases ver <;> cases k <;> first | rfl | (simp [writable, Version.disableLe] at h; done)
  | ldx w d s o => cases ver <;> cases w <;> rfl
  | stx w d s o => cases ver <;> cases w <;> rfl
  | stImm w d o v => cases ver <;> cases w <;> rfl
  | jcc64Imm c d o v => cases c <;> rfl
  | jcc64Reg c d s o => cases c <;> rfl
  | jcc32Imm c d o v => cases ver <;> cases c <;> first | rfl | (simp [writable, Version.enableJmp32] at h; done)
  | jcc32Reg c d s o => cases ver <;> cases c <;> first | rfl | (simp [writable, Version.enableJmp32] at h; done)
  | callSyscall v => cases ver <;> rfl
  | ja o => rfl
  | exit => rfl
  | callImm _ => cases h
  | callReg _ => cases h

/-! ## One behind the other -/

/-- An instruction behind what there is. -/
def pushInsn (ver : Version) (b : ByteArray) (i : Insn) : ByteArray :=
  match encodeInsnRaw ver 0 i with
  | (w, none) => pushRawWord b w
  | (w, some w') => pushRawWord (pushRawWord b w) w'

/-- `t` starts with `b`. -/
def Begins (b t : ByteArray) : Prop := b.size ≤ t.size ∧ ∀ k, k < b.size → t.get! k = b.get! k

theorem Begins.rfl {b : ByteArray} : Begins b b := ⟨Nat.le_refl _, fun _ _ => Eq.refl _⟩
theorem Begins.trans {a b c : ByteArray} (h : Begins a b) (g : Begins b c) : Begins a c :=
  ⟨Nat.le_trans h.1 g.1, fun k hk => (g.2 k (Nat.lt_of_lt_of_le hk h.1)).trans (h.2 k hk)⟩

theorem word_begins (b : ByteArray) (w : RawWord) : Begins b (pushRawWord b w) := ⟨by rw [pushRawWord_size]; omega, fun _ hk => pushRawWord_get!_lt b w hk⟩

theorem words_two {ver : Version} {pc : Nat} (i : Insn) : i.slots = match (encodeInsnRaw ver pc i).2 with | none => 1 | some _ => 2 := by
  cases i <;> first | rfl | (cases ver <;> rfl)

theorem pushInsn_size (ver : Version) (b : ByteArray) (i : Insn) : (pushInsn ver b i).size = b.size + 8 * i.slots := by
  have h := words_two (ver := ver) (pc := 0) i
  unfold pushInsn
  split <;> rename_i e <;> rw [e] at h <;> simp only [h, pushRawWord_size]

theorem insn_begins (ver : Version) (b : ByteArray) (i : Insn) : Begins b (pushInsn ver b i) := by
  unfold pushInsn
  split
  · exact word_begins ..
  · exact (word_begins ..).trans (word_begins ..)

/-- A word that is there stays when more is written. -/
theorem Begins.word {b t : ByteArray} (h : Begins b t) {p : Nat} (hp : p * 8 + 8 ≤ b.size) : readRawWord t p = readRawWord b p := by
  have e := fun k (hk : k < 8) => h.2 (p * 8 + k) (by omega)
  have e0 := e 0 (by omega)
  rw [Nat.add_zero] at e0
  have := h.1
  unfold readRawWord
  dsimp only
  rw [ite_eq_left (show p * 8 + 8 ≤ t.size by omega), ite_eq_left hp]
  simp only [readU16LE, readU32LE, show p * 8 + 2 + 1 = p * 8 + 3 by omega, show p * 8 + 4 + 1 = p * 8 + 5 by omega, show p * 8 + 4 + 2 = p * 8 + 6 by omega,
    show p * 8 + 4 + 3 = p * 8 + 7 by omega, e0, e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega), e 6 (by omega), e 7 (by omega)]

/-- **An instruction in a longer text.** -/
theorem decode_pushed {ver : Version} {b t : ByteArray} {i : Insn} {p : Nat} {perm : Bool} (hw : writable ver i = true) (hb : b.size = p * 8) (h : Begins (pushInsn ver b i) t) :
    decodeAtWithMode ver t p perm = .ok i := by
  obtain ⟨r1, r2⟩ := words_regs (pc := 0) hw
  have hs := pushInsn_size ver b i
  have two := words_two (ver := ver) (pc := 0) i
  have h16 : (0 : UInt8) < 16 := by decide
  have low : Begins (pushRawWord b (encodeInsnRaw ver 0 i).1) (pushInsn ver b i) := by
    unfold pushInsn
    split <;> rename_i e <;> rw [e]
    · exact .rfl
    · exact word_begins ..
  refine decode_words (pc := 0) hw ?_ ?_
  · rw [(low.trans h).word (by rw [pushRawWord_size]; omega)]
    exact readRawWord_pushRawWord_at b _ hb r1 r2
  · intro w e
    rw [e] at two
    dsimp only at two
    have hr : w.dst < 16 ∧ w.src < 16 := by
      cases i <;> simp only [encodeInsnRaw] at e <;> first
        | (cases e; exact ⟨h16, h16⟩)
        | cases e
        | (cases hw; done)
    rw [h.word (by omega)]
    have : pushInsn ver b i = pushRawWord (pushRawWord b (encodeInsnRaw ver 0 i).1) w := by
      unfold pushInsn; split <;> rename_i e' <;> rw [e'] at e <;> cases e; rw [e']
    rw [this]
    exact readRawWord_pushRawWord_at _ w (by rw [pushRawWord_size, hb]; omega) hr.1 hr.2

/-- What the verifier gives is what its first pass read. -/
theorem verified_reads {ver : Version} {text : ByteArray} {entry : Nat} {cfg : AgaveConfig} {prog : VerifiedProgram} (h : verifyProgramWithConfig ver text entry cfg = .ok prog) :
    prog.version = ver ∧ prog.cfg = cfg ∧ prog.entryPc = entry ∧ prog.numSlots = text.size / 8 ∧
      verifyDecodeLoopWithMode ver text (text.size / 8) 0 (Array.replicate (text.size / 8) none) ver.staticSyscalls = .ok prog.insns := by
  dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i insns hdec
  split at h; · cases h
  injection h with hp; subst hp
  exact ⟨rfl, rfl, rfl, rfl, hdec⟩

end Trjitt.Sbpf.Encode

#trjitt_verify_axioms Trjitt.Sbpf.Encode.decode_pushed
