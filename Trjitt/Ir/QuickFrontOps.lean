import Trjitt.Ir.QuickFrontModel

/-! # The operations of the lifted slots, kind by kind -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

def tagE (ver : Version) (opc : UInt8) : UInt8 := (headE ver opc).toUInt8
def subE (ver : Version) (opc : UInt8) : UInt8 := (headE ver opc ▷ 8).toUInt8

/-- What the table says of an opcode, by its kind. -/
structure KindOk (ver : Version) (opc : UInt8) : Prop where
  head : headE ver opc = (tagE ver opc).toUInt64 ||| ((subE ver opc).toUInt64 ◁ 8)
  le16 : kindE ver opc ≤ 16
  acc  : kindE ver opc < 3 → entryOf ver opc ≠ 0 → tagE ver opc = kindE ver opc + 7 ∧ subE ver opc < 4 ∧
    ((entryOf ver opc) ▷ 8).toUInt8 = (1 : UInt8) ◁ subE ver opc
  k3   : kindE ver opc = 3 → (tagE ver opc = 2 ∧ aluOpOfU8 (subE ver opc) ≠ .mov) ∨ tagE ver opc = 4 ∨
    ((tagE ver opc = 1 ∨ tagE ver opc = 3) ∧ subE ver opc = 8)
  k4   : kindE ver opc = 4 → (tagE ver opc = 1 ∧ aluOpOfU8 (subE ver opc) ≠ .add ∧ (aluOpOfU8 (subE ver opc) = .sub → ver.swapSubImm = true) ∧
      aluOpOfU8 (subE ver opc) ≠ .lsh ∧ aluOpOfU8 (subE ver opc) ≠ .rsh) ∨ tagE ver opc = 3
  k5   : kindE ver opc = 5 → tagE ver opc = 12 ∨ tagE ver opc = 14
  k6   : kindE ver opc = 6 → tagE ver opc = 11 ∨ tagE ver opc = 13
  k7   : kindE ver opc = 7 → (opc = 0x05 ∧ headE ver opc = 10) ∨ (opc = 0x95 ∧ headE ver opc = 18)
  k8   : kindE ver opc = 8 ↔ opc = 0xbf
  k9   : kindE ver opc = 9 ↔ opc = 0x07
  k10  : kindE ver opc = 10 → opc = 0x17 ∧ ver.swapSubImm = false
  k11  : kindE ver opc = 11 ↔ opc = 0x67
  k12  : kindE ver opc = 12 ↔ opc = 0x77
  k13  : kindE ver opc = 13 ↔ opc = 0x85
  k14  : kindE ver opc = 14 ↔ opc = 0x18
  k15  : kindE ver opc = 15 ↔ opc = 0x8d
  k16  : kindE ver opc = 16 → tagE ver opc = 5
  h8   : opc = 0xbf → headE ver opc = 0x0B02
  h9   : opc = 0x07 → headE ver opc = 0x0001
  h10  : opc = 0x17 → headE ver opc = 0x0101
  h11  : opc = 0x67 → headE ver opc = 0x0601
  h12  : opc = 0x77 → headE ver opc = 0x0701
  and' : (kindE ver opc = 4 ∧ headE ver opc = 0x0501) ↔ opc = 0x57
  arsh : (kindE ver opc = 4 ∧ headE ver opc = 0x0C01) ↔ opc = 0xc7
  zero : opc = 0 → entryOf ver opc = 0

/-- The same as a test that the kernel runs. -/
def kindTest (ver : Version) (opc : UInt8) : Bool :=
  decide (headE ver opc = (tagE ver opc).toUInt64 ||| ((subE ver opc).toUInt64 ◁ 8)) &&
  decide (kindE ver opc ≤ 16) &&
  decide (kindE ver opc < 3 → entryOf ver opc ≠ 0 → tagE ver opc = kindE ver opc + 7 ∧ subE ver opc < 4 ∧ ((entryOf ver opc) ▷ 8).toUInt8 = (1 : UInt8) ◁ subE ver opc) &&
  decide (kindE ver opc = 3 → (tagE ver opc = 2 ∧ aluOpOfU8 (subE ver opc) ≠ .mov) ∨ tagE ver opc = 4 ∨ ((tagE ver opc = 1 ∨ tagE ver opc = 3) ∧ subE ver opc = 8)) &&
  decide (kindE ver opc = 4 → (tagE ver opc = 1 ∧ aluOpOfU8 (subE ver opc) ≠ .add ∧ (aluOpOfU8 (subE ver opc) = .sub → ver.swapSubImm = true) ∧ aluOpOfU8 (subE ver opc) ≠ .lsh ∧ aluOpOfU8 (subE ver opc) ≠ .rsh) ∨ tagE ver opc = 3) &&
  decide (kindE ver opc = 5 → tagE ver opc = 12 ∨ tagE ver opc = 14) &&
  decide (kindE ver opc = 6 → tagE ver opc = 11 ∨ tagE ver opc = 13) &&
  decide (kindE ver opc = 7 → (opc = 0x05 ∧ headE ver opc = 10) ∨ (opc = 0x95 ∧ headE ver opc = 18)) &&
  decide (kindE ver opc = 8 ↔ opc = 0xbf) &&
  decide (kindE ver opc = 9 ↔ opc = 0x07) &&
  decide (kindE ver opc = 10 → opc = 0x17 ∧ ver.swapSubImm = false) &&
  decide (kindE ver opc = 11 ↔ opc = 0x67) &&
  decide (kindE ver opc = 12 ↔ opc = 0x77) &&
  decide (kindE ver opc = 13 ↔ opc = 0x85) &&
  decide (kindE ver opc = 14 ↔ opc = 0x18) &&
  decide (kindE ver opc = 15 ↔ opc = 0x8d) &&
  decide (kindE ver opc = 16 → tagE ver opc = 5) &&
  decide (opc = 0xbf → headE ver opc = 0x0B02) &&
  decide (opc = 0x07 → headE ver opc = 0x0001) &&
  decide (opc = 0x17 → headE ver opc = 0x0101) &&
  decide (opc = 0x67 → headE ver opc = 0x0601) &&
  decide (opc = 0x77 → headE ver opc = 0x0701) &&
  decide ((kindE ver opc = 4 ∧ headE ver opc = 0x0501) ↔ opc = 0x57) &&
  decide ((kindE ver opc = 4 ∧ headE ver opc = 0x0C01) ↔ opc = 0xc7) &&
  decide (opc = 0 → entryOf ver opc = 0)

private theorem kindTest_all (ver : Version) (opc : UInt8) : kindTest ver opc = true := by
  have h : ∀ ver : Version, ((List.finRange 256).all fun k => kindTest ver k.val.toUInt8) = true := by intro ver; cases ver <;> decide +kernel
  have h := List.all_eq_true.mp (h ver) ⟨opc.toNat, opc.toNat_lt⟩ (List.mem_finRange _)
  have ht : opc.toNat.toUInt8 = opc := UInt8.toNat_inj.mp (Nat.mod_eq_of_lt opc.toNat_lt)
  simpa only [ht] using h

theorem kindOk (ver : Version) (opc : UInt8) : KindOk ver opc := by
  have h := kindTest_all ver opc
  unfold kindTest at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩, a14⟩, a15⟩, a16⟩, a17⟩, a18⟩, a19⟩, a20⟩, a21⟩, a22⟩, a23⟩, a24⟩ := h
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24⟩

/-! ## Words made of fields -/

theorem or0 (x : UInt64) : x ||| 0 = x := by simp
theorem dst0 : dstIn 0 = 0 := by decide
theorem src0 : srcIn 0 = 0 := by decide
theorem off0 : offIn 0 = 0 := by decide

/-- A word of the front end as the codec writes it. -/
theorem pack_fields (tag sub d s : UInt8) (off : UInt16) :
    ((tag.toUInt64 ||| (sub.toUInt64 ◁ 8)) ||| dstIn d ||| srcIn s ||| offIn off) = IrOpView.packLo tag sub d s off 0 := by
  unfold IrOpView.packLo dstIn srcIn offIn
  rw [show (0 : UInt16).toUInt64 <<< 48 = 0 by decide, or0]
  rfl

theorem head_fields (ver : Version) (opc d s : UInt8) (off : UInt16) :
    (headE ver opc ||| dstIn d ||| srcIn s ||| offIn off) = IrOpView.packLo (tagE ver opc) (subE ver opc) d s off 0 := by
  rw [(kindOk ver opc).head, pack_fields]

theorem head_ds (ver : Version) (opc d s : UInt8) : (headE ver opc ||| dstIn d ||| srcIn s) = IrOpView.packLo (tagE ver opc) (subE ver opc) d s 0 0 := by
  rw [← head_fields, off0, or0]
theorem head_d (ver : Version) (opc d : UInt8) : (headE ver opc ||| dstIn d) = IrOpView.packLo (tagE ver opc) (subE ver opc) d 0 0 0 := by
  rw [← head_ds, src0, or0]
theorem head_do (ver : Version) (opc d : UInt8) (off : UInt16) :
    (headE ver opc ||| dstIn d ||| offIn off) = IrOpView.packLo (tagE ver opc) (subE ver opc) d 0 off 0 := by
  rw [← head_fields, src0, or0]
theorem head_o (ver : Version) (opc : UInt8) (off : UInt16) : (headE ver opc ||| offIn off) = IrOpView.packLo (tagE ver opc) (subE ver opc) 0 0 off 0 := by
  rw [← head_do, dst0, or0]

theorem hi_word (x : UInt32) : x.toUInt64 = IrOpView.packHi x 0 := by
  unfold IrOpView.packHi; rw [show (0 : UInt32).toUInt64 <<< 32 = 0 by decide, or0]

theorem word0_u32 (x : UInt32) : IrOpView.word0 x.toUInt64 = x := by rw [hi_word, IrOpView.word0_packHi]

theorem endian_sub (ver : Version) (opc : UInt8) (hk : kindE ver opc = 16) : subE ver opc ≤ 3 := by
  have h : ∀ ver : Version, ((List.finRange 256).all fun k => !(kindE ver k.val.toUInt8 == 16) || decide (subE ver k.val.toUInt8 ≤ 3)) = true := by
    intro ver; cases ver <;> decide +kernel
  have h := List.all_eq_true.mp (h ver) ⟨opc.toNat, opc.toNat_lt⟩ (List.mem_finRange _)
  have ht : opc.toNat.toUInt8 = opc := UInt8.toNat_inj.mp (Nat.mod_eq_of_lt opc.toNat_lt)
  simpa [ht, hk] using h

/-- A packed word as a number. -/
theorem packLo_nat (b0 b1 b2 b3 : UInt8) (a b : UInt16) :
    (IrOpView.packLo b0 b1 b2 b3 a b).toNat =
      b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat + 4294967296 * a.toNat + 281474976710656 * b.toNat := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt; have h4 := a.toNat_lt; have h5 := b.toNat_lt
  unfold IrOpView.packLo
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt16.toNat_toUInt64, show (8 : UInt64).toNat % 64 = 8 from rfl,
    show (16 : UInt64).toNat % 64 = 16 from rfl, show (24 : UInt64).toNat % 64 = 24 from rfl, show (32 : UInt64).toNat % 64 = 32 from rfl,
    show (48 : UInt64).toNat % 64 = 48 from rfl]
  have join : ∀ (x y i : Nat), x < 2 ^ i → y * 2 ^ i < 2 ^ 64 → x ||| (y <<< i % 2 ^ 64) = x + 2 ^ i * y := by
    intro x y i hx hy
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hy, Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]
    rw [Nat.mul_comm y, Nat.add_comm]
  rw [join _ _ 8 (by omega) (by omega), join _ _ 16 (by omega) (by omega), join _ _ 24 (by omega) (by omega), join _ _ 32 (by omega) (by omega),
    join _ _ 48 (by omega) (by omega)]

end Trjitt.Ir.QuickFront.Fuse
