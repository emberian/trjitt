import Trjitt.SbpfSem

/-! Byte-level frame laws shared by the optimizer and the decompiler. -/

namespace Trjitt.Ir

open Trjitt.Sbpf

theorem byteArray_get!_set!_self_pb (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) :
    (b.set! i v).get! i = v :=
  getElem_bang_set_bang_self b.data i v h

theorem byteArray_get!_set!_ne_pb (b : ByteArray) (i j : Nat) (v : UInt8) (hne : i ≠ j) :
    (b.set! i v).get! j = b.get! j :=
  getElem_bang_set_bang_ne b.data i j v hne

theorem writeBytesLE_get!_out (buf : ByteArray) (off j : Nat) (w : MemWidth) (v : UInt64)
    (hout : j < off ∨ off + w.bytes.toNat ≤ j) :
    (writeBytesLE buf off w v).get! j = buf.get! j := by
  cases w with
  | b1 =>
    have h1 : (MemWidth.b1.bytes).toNat = 1 := rfl
    rw [h1] at hout
    unfold writeBytesLE
    exact byteArray_get!_set!_ne_pb _ _ _ _ (by omega)
  | b2 =>
    have h2 : (MemWidth.b2.bytes).toNat = 2 := rfl
    rw [h2] at hout
    unfold writeBytesLE
    repeat rw [byteArray_get!_set!_ne_pb _ _ _ _ (by omega)]
  | b4 =>
    have h4 : (MemWidth.b4.bytes).toNat = 4 := rfl
    rw [h4] at hout
    unfold writeBytesLE
    repeat rw [byteArray_get!_set!_ne_pb _ _ _ _ (by omega)]
  | b8 =>
    have h8 : (MemWidth.b8.bytes).toNat = 8 := rfl
    rw [h8] at hout
    unfold writeBytesLE
    repeat rw [byteArray_get!_set!_ne_pb _ _ _ _ (by omega)]

theorem readU64LE_writeBytesLE_disjoint (buf : ByteArray) (off1 off2 : Nat)
    (w : MemWidth) (val : UInt64)
    (hdisj : off1 + w.bytes.toNat ≤ off2 ∨ off2 + 8 ≤ off1) :
    readU64LE (writeBytesLE buf off1 w val) off2 = readU64LE buf off2 := by
  unfold readU64LE readU32LE
  repeat rw [writeBytesLE_get!_out buf off1 _ w val (by omega)]

end Trjitt.Ir
