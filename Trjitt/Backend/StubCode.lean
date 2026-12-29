-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64CodeBuf

/-!
# Zero-Allocation `ByteArray` Instruction Writers for Specialized Arithmetic Stubs

Direct scalar size formulas and `@[inline]` `ByteArray` writers for 128-bit multiply and division
stubs (`0` closures, `0` intermediate `List Byte` allocations), paired with erased `Prop`
refinement combinators (`Writes`).
-/

set_option autoImplicit false
namespace Trjitt.Backend.StubCode
open ZellicX86 Trjitt.Emit.X64Encoder Trjitt.Tactics.FrameSpec Trjitt.Backend.X64CodeBuf

@[inline] def movRR (buf : ByteArray) (d s : X64Reg) : ByteArray :=
  CodeBuf.pushTriple buf (rexU8 true (s.val ≥ 8) false (d.val ≥ 8)) 0x89 (modrmU8 3 s.val d.val)
@[inline] def mov32RR (buf : ByteArray) (d s : X64Reg) : ByteArray :=
  CodeBuf.pushPair (pushRexOpt buf (s.val ≥ 8) false (d.val ≥ 8)) 0x89 (modrmU8 3 s.val d.val)
@[inline] def aluRR (buf : ByteArray) (op : X64AluOp) (d s : X64Reg) : ByteArray :=
  CodeBuf.pushTriple buf (rexU8 true (s.val ≥ 8) false (d.val ≥ 8)) (byteToU8 op.rmRegOpc) (modrmU8 3 s.val d.val)
@[inline] def mulRR (buf : ByteArray) (d s : X64Reg) : ByteArray :=
  (CodeBuf.pushTriple buf (rexU8 true (d.val ≥ 8) false (s.val ≥ 8)) 0x0F 0xAF).push (modrmU8 3 d.val s.val)
@[inline] def bsrRR (buf : ByteArray) (d s : X64Reg) : ByteArray :=
  (CodeBuf.pushTriple buf (rexU8 true (d.val ≥ 8) false (s.val ≥ 8)) 0x0F 0xBD).push (modrmU8 3 d.val s.val)
@[inline] def mulOne (buf : ByteArray) (s : X64Reg) : ByteArray :=
  CodeBuf.pushTriple buf (rexU8 true false false (s.val ≥ 8)) 0xF7 (modrmU8 3 4 s.val)
@[inline] def divOne (buf : ByteArray) (s : X64Reg) : ByteArray :=
  CodeBuf.pushTriple buf (rexU8 true false false (s.val ≥ 8)) 0xF7 (modrmU8 3 6 s.val)
@[inline] def negR (buf : ByteArray) (d : X64Reg) : ByteArray :=
  CodeBuf.pushTriple buf (rexU8 true false false (d.val ≥ 8)) 0xF7 (modrmU8 3 3 d.val)
@[inline] def shiftCL (buf : ByteArray) (op : X64ShiftOp) (d : X64Reg) : ByteArray :=
  CodeBuf.pushTriple buf (rexU8 true false false (d.val ≥ 8)) 0xD3 (modrmU8 3 op.grp2Ext d.val)
@[inline] def adcRI8 (buf : ByteArray) (d : X64Reg) (imm : Int8) : ByteArray :=
  (CodeBuf.pushTriple buf (rexU8 true false false (d.val ≥ 8)) 0x83 (modrmU8 3 2 d.val)).push (imm8U8 imm.toUInt8)
@[inline] def aluRI (buf : ByteArray) (op : X64AluOp) (d : X64Reg) (v : Int32) : ByteArray :=
  if fitsInt8 v then (CodeBuf.pushTriple buf (rexU8 true false false (d.val ≥ 8)) 0x83 (modrmU8 3 op.grp1Ext d.val)).push v.toUInt32.toUInt8
  else pushLe32i (CodeBuf.pushTriple buf (rexU8 true false false (d.val ≥ 8)) 0x81 (modrmU8 3 op.grp1Ext d.val)) v
@[inline] def aluRISize (v : Int32) : Nat := if fitsInt8 v then 4 else 7
@[inline] def shiftI (buf : ByteArray) (op : X64ShiftOp) (d : X64Reg) (n : UInt8) : ByteArray :=
  (CodeBuf.pushTriple buf (rexU8 true false false (d.val ≥ 8)) 0xC1 (modrmU8 3 op.grp2Ext d.val)).push (imm8U8 n)
@[inline] def store (buf : ByteArray) (base : X64Reg) (disp : Int32) (s : X64Reg) : ByteArray :=
  pushMemRM (CodeBuf.pushPair buf (rexU8 true (s.val ≥ 8) false (base.val ≥ 8)) 0x89) s.val base disp
@[inline] def storeRbpSize (disp : Int32) : Nat := if fitsInt8 disp then 4 else 7
@[inline] def load (buf : ByteArray) (d base : X64Reg) (disp : Int32) : ByteArray :=
  pushMemRM (CodeBuf.pushPair buf (rexU8 true (d.val ≥ 8) false (base.val ≥ 8)) 0x8B) d.val base disp
@[inline] def movI32 (buf : ByteArray) (d : X64Reg) (v : UInt32) : ByteArray :=
  pushLe32 ((pushRexOpt buf false false (d.val ≥ 8)).push (0xB8 + d.val % 8).toUInt8) v
@[inline] def movI32Size (d : X64Reg) : Nat := if d.val ≥ 8 then 6 else 5
@[inline] def movI64 (buf : ByteArray) (d : X64Reg) (v : UInt64) : ByteArray :=
  pushLe64 (CodeBuf.pushPair buf (rexU8 true false false (d.val ≥ 8)) (0xB8 + d.val % 8).toUInt8) v
@[inline] def jcc8W (buf : ByteArray) (cc : X64Cond) (off : Int8) : ByteArray :=
  CodeBuf.pushPair buf (0x70 + cc.code).toUInt8 (imm8U8 off.toUInt8)
@[inline] def jcc32W (buf : ByteArray) (cc : X64Cond) (off : Int32) : ByteArray :=
  pushLe32i (CodeBuf.pushPair buf 0x0F (0x80 + cc.code).toUInt8) off
@[inline] def guardJccBytes (cc : X64Cond) (n : Nat) : List Byte :=
  if n < 128 then jccRel8 cc (Int8.ofInt n) else jccRel32 cc (Int32.ofInt n)
@[inline] def guardJccW (buf : ByteArray) (cc : X64Cond) (n : Nat) : ByteArray :=
  if n < 128 then jcc8W buf cc (Int8.ofInt n) else jcc32W buf cc (Int32.ofInt n)
@[inline] def guardJccSize (n : Nat) : Nat := if n < 128 then 2 else 6
@[inline] def retW (buf : ByteArray) : ByteArray := buf.push 0xC3

theorem movRR_eq (buf : ByteArray) (d s : X64Reg) : movRR buf d s = pushByteList buf (mov64rr d s) := rfl
theorem mov32RR_eq (buf : ByteArray) (d s : X64Reg) : mov32RR buf d s = pushByteList buf (mov32rr d s) := by
  unfold mov32RR mov32rr; rw [pushRexOpt_eq, pushByteList_append]; rfl
theorem aluRR_eq (buf : ByteArray) (op : X64AluOp) (d s : X64Reg) : aluRR buf op d s = pushByteList buf (alu64rr op d s) := rfl
theorem mulRR_eq (buf : ByteArray) (d s : X64Reg) : mulRR buf d s = pushByteList buf (imul64rr d s) := rfl
theorem mulOne_eq (buf : ByteArray) (s : X64Reg) : mulOne buf s = pushByteList buf (mul64 s) := rfl
theorem divOne_eq (buf : ByteArray) (s : X64Reg) : divOne buf s = pushByteList buf (div64 s) := rfl
theorem negR_eq (buf : ByteArray) (d : X64Reg) : negR buf d = pushByteList buf (neg64 d) := rfl
theorem shiftCL_eq (buf : ByteArray) (op : X64ShiftOp) (d : X64Reg) : shiftCL buf op d = pushByteList buf (shift64cl op d) := rfl
theorem adcRI8_eq (buf : ByteArray) (d : X64Reg) (imm : Int8) : adcRI8 buf d imm = pushByteList buf (adc64ri8 d imm) := rfl
theorem aluRI_eq (buf : ByteArray) (op : X64AluOp) (d : X64Reg) (v : Int32) : aluRI buf op d v = pushByteList buf (alu64ri32 op d v) := by
  unfold aluRI alu64ri32; split <;> rfl
theorem shiftI_eq (buf : ByteArray) (op : X64ShiftOp) (d : X64Reg) (n : UInt8) : shiftI buf op d n = pushByteList buf (shift64imm op d n) := rfl
theorem store_eq (buf : ByteArray) (base : X64Reg) (disp : Int32) (s : X64Reg) : store buf base disp s = pushByteList buf (mov64mr base disp s) := by
  unfold store mov64mr; rw [pushMemRM_eq, pushByteList_append]; rfl
theorem load_eq (buf : ByteArray) (d base : X64Reg) (disp : Int32) : load buf d base disp = pushByteList buf (mov64rm d base disp) := by
  unfold load mov64rm; rw [pushMemRM_eq, pushByteList_append]; rfl
theorem movI32_eq (buf : ByteArray) (d : X64Reg) (v : UInt32) : movI32 buf d v = pushByteList buf (mov32ri d v) := by
  unfold movI32 mov32ri; rw [pushRexOpt_eq, pushByteList_append, pushByteList_append]; rfl
theorem movI64_eq (buf : ByteArray) (d : X64Reg) (v : UInt64) : movI64 buf d v = pushByteList buf (mov64ri d v) := rfl
theorem jcc8W_eq (buf : ByteArray) (cc : X64Cond) (off : Int8) : jcc8W buf cc off = pushByteList buf (jccRel8 cc off) := by
  unfold jcc8W jccRel8
  have hc : (0x70 + cc.code).toUInt8 = byteToU8 (BitVec.ofNat 8 (0x70 + cc.code)) := by cases cc <;> rfl
  have ho : imm8U8 off.toUInt8 = byteToU8 (BitVec.ofNat 8 off.toUInt8.toNat) := by
    apply UInt8.toNat_inj.mp; simp [imm8U8, byteToU8, Nat.toUInt8]
  rw [hc, ho]; rfl
theorem jcc32W_eq (buf : ByteArray) (cc : X64Cond) (off : Int32) : jcc32W buf cc off = pushByteList buf (jccRel32 cc off) := by
  unfold jcc32W jccRel32
  have hc : (0x80 + cc.code).toUInt8 = byteToU8 (BitVec.ofNat 8 (0x80 + cc.code)) := by cases cc <;> rfl
  rw [pushLe32i_eq, pushByteList_append, hc]; rfl
theorem guardJccW_eq (buf : ByteArray) (cc : X64Cond) (n : Nat) :
    guardJccW buf cc n = pushByteList buf (guardJccBytes cc n) := by
  unfold guardJccW guardJccBytes; split <;> simp [jcc8W_eq, jcc32W_eq]
theorem guardJccSize_eq (cc : X64Cond) (n : Nat) :
    guardJccSize n = (guardJccBytes cc n).length := by
  unfold guardJccSize guardJccBytes
  split
  · rfl
  · simp [jccRel32, le32i, le32]
theorem retW_eq (buf : ByteArray) : retW buf = pushByteList buf ret := rfl

/-- The bytes of `store` with the base RBP, which always has a displacement. -/
theorem store_size (disp : Int32) (s : X64Reg) : (mov64mr rbp disp s).length = if fitsInt8 disp then 4 else 7 := by
  have h : (disp == 0 && rbp.val % 8 != 5) = false := by rw [show (rbp.val % 8 != 5) = false from rfl, Bool.and_false]
  unfold mov64mr encodeMemRM
  dsimp only
  rw [ite_eq_right (by rw [h]; decide)]
  split <;> rfl

theorem aluRI_size (op : X64AluOp) (d : X64Reg) (v : Int32) : (alu64ri32 op d v).length = if fitsInt8 v then 4 else 7 := by
  unfold alu64ri32; split <;> rfl

theorem movI32_size (d : X64Reg) (v : UInt32) : (mov32ri d v).length = movI32Size d := by
  unfold mov32ri rexOpt movI32Size
  simp only [Bool.false_or, decide_eq_true_eq]
  split <;> rfl

/-- Erased `Prop` linking a scalar byte count `sz` and a direct `ByteArray → ByteArray` writer `w`
    to a specification byte list `l`. Zero runtime representation! -/
structure Writes (sz : Nat) (w : ByteArray → ByteArray) (l : List Byte) : Prop where
  size  : sz = l.length
  write : ∀ buf, w buf = pushByteList buf l

theorem Writes.nil : Writes 0 id [] := ⟨rfl, fun _ => rfl⟩

theorem Writes.of_eq {sz : Nat} {w : ByteArray → ByteArray} {l l' : List Byte}
    (h : Writes sz w l) (e : l = l') : Writes sz w l' := e ▸ h

theorem Writes.seq {n1 n2 : Nat} {w1 w2 : ByteArray → ByteArray} {x y : List Byte}
    (h1 : Writes n1 w1 x) (h2 : Writes n2 w2 y) :
    Writes (n1 + n2) (fun buf => w2 (w1 buf)) (x ++ y) where
  size := by rw [List.length_append, h1.size, h2.size]
  write := fun buf => by rw [h2.write, h1.write, ← pushByteList_append]

theorem Writes.movRR (d s : X64Reg) : Writes 3 (fun b => StubCode.movRR b d s) (mov64rr d s) :=
  ⟨rfl, fun b => movRR_eq b d s⟩
theorem Writes.aluRR (op : X64AluOp) (d s : X64Reg) : Writes 3 (fun b => StubCode.aluRR b op d s) (alu64rr op d s) :=
  ⟨rfl, fun b => aluRR_eq b op d s⟩
theorem Writes.mulRR (d s : X64Reg) : Writes 4 (fun b => StubCode.mulRR b d s) (imul64rr d s) :=
  ⟨rfl, fun b => mulRR_eq b d s⟩
theorem Writes.mulOne (s : X64Reg) : Writes 3 (fun b => StubCode.mulOne b s) (mul64 s) :=
  ⟨rfl, fun b => mulOne_eq b s⟩
theorem Writes.divOne (s : X64Reg) : Writes 3 (fun b => StubCode.divOne b s) (div64 s) :=
  ⟨rfl, fun b => divOne_eq b s⟩
theorem Writes.negR (d : X64Reg) : Writes 3 (fun b => StubCode.negR b d) (neg64 d) :=
  ⟨rfl, fun b => negR_eq b d⟩
theorem Writes.shiftCL (op : X64ShiftOp) (d : X64Reg) : Writes 3 (fun b => StubCode.shiftCL b op d) (shift64cl op d) :=
  ⟨rfl, fun b => shiftCL_eq b op d⟩
theorem Writes.adcRI8 (d : X64Reg) (imm : Int8) : Writes 4 (fun b => StubCode.adcRI8 b d imm) (adc64ri8 d imm) :=
  ⟨rfl, fun b => adcRI8_eq b d imm⟩
theorem Writes.aluRI (op : X64AluOp) (d : X64Reg) (v : Int32) :
    Writes (aluRISize v) (fun b => StubCode.aluRI b op d v) (alu64ri32 op d v) :=
  ⟨(aluRI_size op d v).symm, fun b => aluRI_eq b op d v⟩
theorem Writes.shiftI (op : X64ShiftOp) (d : X64Reg) (n : UInt8) :
    Writes 4 (fun b => StubCode.shiftI b op d n) (shift64imm op d n) :=
  ⟨rfl, fun b => shiftI_eq b op d n⟩
theorem Writes.storeRbp (disp : Int32) (s : X64Reg) :
    Writes (storeRbpSize disp) (fun b => StubCode.store b rbp disp s) (mov64mr rbp disp s) :=
  ⟨(store_size disp s).symm, fun b => store_eq b rbp disp s⟩
theorem Writes.loadRsp8 (d : X64Reg) (disp : Int32) (h : (mov64rm d rsp disp).length = 5) :
    Writes 5 (fun b => StubCode.load b d rsp disp) (mov64rm d rsp disp) :=
  ⟨h.symm, fun b => load_eq b d rsp disp⟩
theorem Writes.movI32 (d : X64Reg) (v : UInt32) :
    Writes (movI32Size d) (fun b => StubCode.movI32 b d v) (mov32ri d v) :=
  ⟨(movI32_size d v).symm, fun b => movI32_eq b d v⟩
theorem Writes.movI64 (d : X64Reg) (v : UInt64) :
    Writes 10 (fun b => StubCode.movI64 b d v) (mov64ri d v) :=
  ⟨rfl, fun b => movI64_eq b d v⟩
theorem Writes.guardJcc (cc : X64Cond) (n : Nat) :
    Writes (guardJccSize n) (fun b => StubCode.guardJccW b cc n) (guardJccBytes cc n) :=
  ⟨guardJccSize_eq cc n, fun b => guardJccW_eq b cc n⟩
theorem Writes.ret : Writes 1 StubCode.retW Trjitt.Emit.X64Encoder.ret :=
  ⟨rfl, fun b => retW_eq b⟩

#trjitt_verify_axioms store_size
#trjitt_verify_axioms movI32_eq
#trjitt_verify_axioms jcc8W_eq
#trjitt_verify_axioms jcc32W_eq
#trjitt_verify_axioms Writes.seq

end Trjitt.Backend.StubCode
