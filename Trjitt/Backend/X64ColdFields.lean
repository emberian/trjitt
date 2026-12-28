import Trjitt.Backend.X64ColdInv

/-!
# What the encoder puts in a word

For each straight-line instruction the fields `unpackColdWord` reads back, in the terms the stepper's cases
use: the tag, the two form bits, the registers and the immediate.
-/

namespace Trjitt.Backend.X64ColdSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend.ColdOp

set_option maxRecDepth 8192

/-- The fields of an ALU word. -/
structure AluFields (ver : Version) (w32 imm : Bool) (op : AluOp) (d : UInt8) (f : Fields) : Prop where
  tag  : f.opc &&& coldOpcMask = if w32 then tag32 ver imm op else tag64 ver imm op
  form : ((f.opc &&& coldFlagReg) == 0) = imm
  sext : w32 = true → ((f.opc &&& coldFlagSext) != 0) = coldAlu32NeedsSext ver op imm
  dst  : f.dst = d
  ok   : if w32 then Is32 op else (op = .hor64 → imm = true)

theorem zero16 : (0 : UInt8).toNat < 16 := by decide

theorem fields_alu64Imm {ver : Version} {op : AluOp} {d : UInt8} {i : Int32} {w : UInt64} {lit : Option UInt64}
    (hd : d.toNat < 16) (h : encodeColdInsn ver (.alu64Imm op d i) = some (w, lit)) :
    AluFields ver false true op d (unpackColdWord w) ∧ (unpackColdWord w).imm = i.toUInt32 := by
  cases op <;> simp only [encodeColdInsn, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, -⟩ := h <;> rw [unpack_packColdWord _ _ _ _ _ hd zero16] <;>
    refine ⟨⟨?_, ?_, fun h => (by cases h), rfl, fun _ => rfl⟩, rfl⟩ <;> cases ver <;> first | rfl | (dsimp only; decide)

theorem fields_alu64Reg {ver : Version} {op : AluOp} {d s : UInt8} {w : UInt64} {lit : Option UInt64}
    (hd : d.toNat < 16) (hs : s.toNat < 16) (h : encodeColdInsn ver (.alu64Reg op d s) = some (w, lit)) :
    AluFields ver false false op d (unpackColdWord w) ∧ (unpackColdWord w).src = s := by
  cases op <;> simp only [encodeColdInsn, Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, -⟩ := h <;> rw [unpack_packColdWord _ _ _ _ _ hd hs] <;>
    refine ⟨⟨?_, ?_, fun h => (by cases h), rfl, fun h => (by cases h)⟩, rfl⟩ <;> cases ver <;> first | rfl | (dsimp only; decide)

theorem fields_alu32Imm {ver : Version} {op : AluOp} {d : UInt8} {i : Int32} {w : UInt64} {lit : Option UInt64}
    (hd : d.toNat < 16) (h : encodeColdInsn ver (.alu32Imm op d i) = some (w, lit)) :
    AluFields ver true true op d (unpackColdWord w) ∧ (unpackColdWord w).imm = i.toUInt32 := by
  cases op <;> simp only [encodeColdInsn, Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, -⟩ := h <;> rw [unpack_packColdWord _ _ _ _ _ hd zero16] <;>
    refine ⟨⟨?_, ?_, fun _ => ?_, rfl, trivial⟩, rfl⟩ <;> cases ver <;> first | rfl | (dsimp only; decide)

theorem fields_alu32Reg {ver : Version} {op : AluOp} {d s : UInt8} {w : UInt64} {lit : Option UInt64}
    (hd : d.toNat < 16) (hs : s.toNat < 16) (h : encodeColdInsn ver (.alu32Reg op d s) = some (w, lit)) :
    AluFields ver true false op d (unpackColdWord w) ∧ (unpackColdWord w).src = s := by
  cases op <;> simp only [encodeColdInsn, Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, -⟩ := h <;> rw [unpack_packColdWord _ _ _ _ _ hd hs] <;>
    refine ⟨⟨?_, ?_, fun _ => ?_, rfl, trivial⟩, rfl⟩ <;> cases ver <;> first | rfl | (dsimp only; decide)

/-- The tag of a byte-order conversion. -/
def endTag : EndianKind → UInt8
  | .le16 => coldOpcLe16 | .le32 => coldOpcLe32 | .le64 => coldOpcLe64
  | .be16 => coldOpcBe16 | .be32 => coldOpcBe32 | .be64 => coldOpcBe64

def ldxTag : MemWidth → UInt8
  | .b1 => coldOpcLdx1 | .b2 => coldOpcLdx2 | .b4 => coldOpcLdx4 | .b8 => coldOpcLdx8

def stTag : MemWidth → UInt8
  | .b1 => coldOpcSt1 | .b2 => coldOpcSt2 | .b4 => coldOpcSt4 | .b8 => coldOpcSt8

theorem fields_lddw {ver : Version} {d : UInt8} {v : UInt64} {w : UInt64} {lit : Option UInt64}
    (hd : d.toNat < 16) (h : encodeColdInsn ver (.lddw d v) = some (w, lit)) :
    unpackColdWord w = ⟨coldOpcLddw, d, 0, 0, 0⟩ ∧ lit = some v := by
  simp only [encodeColdInsn, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨unpack_packColdWord _ _ _ _ _ hd zero16, rfl⟩

theorem fields_endian {ver : Version} {d : UInt8} {k : EndianKind} {w : UInt64} {lit : Option UInt64}
    (hd : d.toNat < 16) (h : encodeColdInsn ver (.endian k d) = some (w, lit)) :
    unpackColdWord w = ⟨endTag k, d, 0, 0, 0⟩ := by
  simp only [encodeColdInsn, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  rw [unpack_packColdWord _ _ _ _ _ hd zero16]
  cases k <;> rfl

theorem fields_ldx {ver : Version} {d s : UInt8} {wd : MemWidth} {o : Int16} {w : UInt64} {lit : Option UInt64}
    (hd : d.toNat < 16) (hs : s.toNat < 16) (h : encodeColdInsn ver (.ldx wd d s o) = some (w, lit)) :
    unpackColdWord w = ⟨ldxTag wd ||| coldFlagReg, d, s, o, 0⟩ := by
  simp only [encodeColdInsn, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  rw [unpack_packColdWord _ _ _ _ _ hd hs]
  cases wd <;> rfl

theorem fields_stx {ver : Version} {d s : UInt8} {wd : MemWidth} {o : Int16} {w : UInt64} {lit : Option UInt64}
    (hd : d.toNat < 16) (hs : s.toNat < 16) (h : encodeColdInsn ver (.stx wd d s o) = some (w, lit)) :
    unpackColdWord w = ⟨stTag wd ||| coldFlagReg, d, s, o, 0⟩ := by
  simp only [encodeColdInsn, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  rw [unpack_packColdWord _ _ _ _ _ hd hs]
  cases wd <;> rfl

theorem fields_stImm {ver : Version} {d : UInt8} {wd : MemWidth} {o : Int16} {i : Int32} {w : UInt64}
    {lit : Option UInt64} (hd : d.toNat < 16) (h : encodeColdInsn ver (.stImm wd d o i) = some (w, lit)) :
    unpackColdWord w = ⟨stTag wd, d, 0, o, i.toUInt32⟩ := by
  simp only [encodeColdInsn, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  rw [unpack_packColdWord _ _ _ _ _ hd zero16]
  cases wd <;> rfl

#trjitt_verify_axioms fields_alu64Imm
#trjitt_verify_axioms fields_alu64Reg
#trjitt_verify_axioms fields_alu32Imm
#trjitt_verify_axioms fields_alu32Reg

end Trjitt.Backend.X64ColdSim
