-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64CodeBuf

/-!
# Pieces of code that know their size before they are written

A guard jumps over what comes behind it, and its own form depends on that length. As lists, each guard builds its rest for the length and copies it
for the bytes. A `StubCode` has its size by arithmetic and is written once, straight into the buffer.
-/

set_option autoImplicit false
namespace Trjitt.Backend
open ZellicX86 Trjitt.Emit.X64Encoder Trjitt.Tactics.FrameSpec Trjitt.Backend.X64CodeBuf

structure StubCode where
  size : Nat
  write : ByteArray → ByteArray

namespace StubCode

/-- `c` writes the bytes `l`. -/
structure Is (c : StubCode) (l : List Byte) : Prop where
  size : c.size = l.length
  write : ∀ buf, c.write buf = pushByteList buf l

def list (bs : List Byte) : StubCode := ⟨bs.length, fun buf => pushByteList buf bs⟩
def app (a b : StubCode) : StubCode := ⟨a.size + b.size, fun buf => b.write (a.write buf)⟩
infixr:65 " +> " => StubCode.app

theorem Is.of_eq {c : StubCode} {l l' : List Byte} (h : c.Is l) (e : l = l') : c.Is l' := e ▸ h

theorem Is.list (bs : List Byte) : (StubCode.list bs).Is bs := ⟨rfl, fun _ => rfl⟩

theorem Is.app {a b : StubCode} {x y : List Byte} (ha : a.Is x) (hb : b.Is y) : (a +> b).Is (x ++ y) :=
  ⟨by rw [List.length_append, ← ha.size, ← hb.size]; rfl, fun buf => by rw [pushByteList_append, ← ha.write, ← hb.write]; rfl⟩

/-! ## Single instructions -/

@[inline] def movRR (buf : ByteArray) (d s : X64Reg) : ByteArray :=
  CodeBuf.pushTriple buf (rexU8 true (s.val ≥ 8) false (d.val ≥ 8)) 0x89 (modrmU8 3 s.val d.val)
@[inline] def aluRR (buf : ByteArray) (op : X64AluOp) (d s : X64Reg) : ByteArray :=
  CodeBuf.pushTriple buf (rexU8 true (s.val ≥ 8) false (d.val ≥ 8)) (byteToU8 op.rmRegOpc) (modrmU8 3 s.val d.val)
@[inline] def mulRR (buf : ByteArray) (d s : X64Reg) : ByteArray :=
  (CodeBuf.pushTriple buf (rexU8 true (d.val ≥ 8) false (s.val ≥ 8)) 0x0F 0xAF).push (modrmU8 3 d.val s.val)
@[inline] def aluRI (buf : ByteArray) (op : X64AluOp) (d : X64Reg) (v : Int32) : ByteArray :=
  if fitsInt8 v then (CodeBuf.pushTriple buf (rexU8 true false false (d.val ≥ 8)) 0x83 (modrmU8 3 op.grp1Ext d.val)).push v.toUInt32.toUInt8
  else pushLe32i (CodeBuf.pushTriple buf (rexU8 true false false (d.val ≥ 8)) 0x81 (modrmU8 3 op.grp1Ext d.val)) v
@[inline] def shiftI (buf : ByteArray) (op : X64ShiftOp) (d : X64Reg) (n : UInt8) : ByteArray :=
  (CodeBuf.pushTriple buf (rexU8 true false false (d.val ≥ 8)) 0xC1 (modrmU8 3 op.grp2Ext d.val)).push (imm8U8 n)
@[inline] def store (buf : ByteArray) (base : X64Reg) (disp : Int32) (s : X64Reg) : ByteArray :=
  pushMemRM (CodeBuf.pushPair buf (rexU8 true (s.val ≥ 8) false (base.val ≥ 8)) 0x89) s.val base disp
@[inline] def movI32 (buf : ByteArray) (d : X64Reg) (v : UInt32) : ByteArray :=
  pushLe32 ((pushRexOpt buf false false (d.val ≥ 8)).push (0xB8 + d.val % 8).toUInt8) v
@[inline] def movI64 (buf : ByteArray) (d : X64Reg) (v : UInt64) : ByteArray :=
  pushLe64 (CodeBuf.pushPair buf (rexU8 true false false (d.val ≥ 8)) (0xB8 + d.val % 8).toUInt8) v

theorem movRR_eq (buf : ByteArray) (d s : X64Reg) : movRR buf d s = pushByteList buf (mov64rr d s) := rfl
theorem aluRR_eq (buf : ByteArray) (op : X64AluOp) (d s : X64Reg) : aluRR buf op d s = pushByteList buf (alu64rr op d s) := rfl
theorem mulRR_eq (buf : ByteArray) (d s : X64Reg) : mulRR buf d s = pushByteList buf (imul64rr d s) := rfl
theorem aluRI_eq (buf : ByteArray) (op : X64AluOp) (d : X64Reg) (v : Int32) : aluRI buf op d v = pushByteList buf (alu64ri32 op d v) := by
  unfold aluRI alu64ri32; split <;> rfl
theorem shiftI_eq (buf : ByteArray) (op : X64ShiftOp) (d : X64Reg) (n : UInt8) : shiftI buf op d n = pushByteList buf (shift64imm op d n) := rfl
theorem store_eq (buf : ByteArray) (base : X64Reg) (disp : Int32) (s : X64Reg) : store buf base disp s = pushByteList buf (mov64mr base disp s) := by
  unfold store mov64mr; rw [pushMemRM_eq, pushByteList_append]; rfl
theorem movI32_eq (buf : ByteArray) (d : X64Reg) (v : UInt32) : movI32 buf d v = pushByteList buf (mov32ri d v) := by
  unfold movI32 mov32ri; rw [pushRexOpt_eq, pushByteList_append, pushByteList_append]; rfl
theorem movI64_eq (buf : ByteArray) (d : X64Reg) (v : UInt64) : movI64 buf d v = pushByteList buf (mov64ri d v) := rfl

/-- The bytes of `store` with the base RBP, which always has a displacement. -/
theorem store_size (disp : Int32) (s : X64Reg) : (mov64mr rbp disp s).length = if fitsInt8 disp then 4 else 7 := by
  have h : (disp == 0 && rbp.val % 8 != 5) = false := by rw [show (rbp.val % 8 != 5) = false from rfl, Bool.and_false]
  unfold mov64mr encodeMemRM
  dsimp only
  rw [ite_eq_right (by rw [h]; decide)]
  split <;> rfl

theorem aluRI_size (op : X64AluOp) (d : X64Reg) (v : Int32) : (alu64ri32 op d v).length = if fitsInt8 v then 4 else 7 := by
  unfold alu64ri32; split <;> rfl

#trjitt_verify_axioms store_size
#trjitt_verify_axioms movI32_eq

end StubCode
end Trjitt.Backend
