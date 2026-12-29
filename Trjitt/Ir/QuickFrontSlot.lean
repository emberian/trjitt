import Trjitt.Ir.QuickFrontTable

/-! # The slot of one instruction

`slot_is`: an instruction that the first walk lets pass is accepted by the verifier, and the lift writes `slot0`. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Trjitt.Ir.QuickFront.Text
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor
open Trjitt.Backend.X64Lazy (classLit0 classLit1 classLit2 classLit3 classes_v0 classes_v1 classes_v2 classes_v3)

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

def tagE (ver : Version) (opc : UInt8) : UInt8 := (entryOf ver opc ▷ 16).toUInt8
def subE (ver : Version) (opc : UInt8) : UInt8 := (entryOf ver opc ▷ 24).toUInt8

theorem ver_all {P : Version → UInt8 → Prop} (h0 : ∀ k : Fin 256, P .v0 k.val.toUInt8) (h1 : ∀ k : Fin 256, P .v1 k.val.toUInt8)
    (h2 : ∀ k : Fin 256, P .v2 k.val.toUInt8) (h3 : ∀ k : Fin 256, P .v3 k.val.toUInt8) (ver : Version) (o : UInt8) : P ver o := by
  cases ver
  · exact u8_all h0 o
  · exact u8_all h1 o
  · exact u8_all h2 o
  · exact u8_all h3 o

theorem head_eq (ver : Version) (o : UInt8) : headE ver o = IrOpView.packLo (tagE ver o) (subE ver o) 0 0 0 0 := by
  revert ver o
  exact ver_all (P := fun ver o => headE ver o = IrOpView.packLo (tagE ver o) (subE ver o) 0 0 0 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The class of an opcode for the checks. -/
def cls (ver : Version) (o : UInt8) : UInt8 := (match ver with | .v0 => classLit0 | .v1 => classLit1 | .v2 => classLit2 | .v3 => classLit3).get! o.toNat

theorem cls_eq (ver : Version) (o : UInt8) : (Trjitt.Backend.X64Lazy.classes ver).get! o.toNat = cls ver o := by
  unfold cls
  cases ver
  · rw [classes_v0]
  · rw [classes_v1]
  · rw [classes_v2]
  · rw [classes_v3]

/-- What a class says of the word for the opcode. -/
def ClsOk (ver : Version) (o k : UInt8) : Prop :=
  k ≤ 11 ∧ (k ≠ 0 → entryOf ver o ≠ 0 ∧ kindE ver o ≤ 16 ∧ o ≠ 0) ∧
  (k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 9 ∨ k = 10 → tagE ver o ≤ 9 ∧ tagE ver o ≠ 6 ∧ kindE ver o ≠ 13 ∧ kindE ver o ≠ 14 ∧ kindE ver o ≠ 15 ∧ kindE ver o ≠ 7) ∧
  (k = 6 → kindE ver o = 1 ∨ kindE ver o = 2) ∧
  (k = 7 → 10 ≤ tagE ver o ∧ tagE ver o ≤ 14 ∧ (kindE ver o = 5 ∨ kindE ver o = 6 ∨ (kindE ver o = 7 ∧ o = 0x05))) ∧
  (k = 11 → o = 0x95) ∧ (k = 8 ↔ (o = 0x18 ∧ ver.disableLddw = false)) ∧ (k = 2 → o = 0x8d) ∧ (k = 1 → o = 0x85) ∧
  (k = 4 → o = 0xd4 ∧ ver.disableLe = false ∨ o = 0xdc)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 0 in
instance (ver : Version) (o k : UInt8) : Decidable (ClsOk ver o k) := by unfold ClsOk; infer_instance

theorem cls_ok (ver : Version) (o : UInt8) : ClsOk ver o (cls ver o) := by
  revert ver o
  exact ver_all (P := fun ver o => ClsOk ver o (cls ver o)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `slot0` with its words packed. -/
def slotW (ver : Version) (opc d s : UInt8) (off : UInt16) (imm imm' n dest : UInt32) : UInt64 × UInt64 :=
  let kind := kindE ver opc
  let p := IrOpView.packLo (tagE ver opc) (subE ver opc)
  if opc = 0 then (0, 0)
  else if kind < 2 then (p d s off 0, 0)
  else if kind = 2 then (p d 0 off 0, IrOpView.packHi imm 0)
  else if kind = 3 then (p d (if opc &&& 0xF7 == 0x84 || opc == 0x87 then 0 else s) 0 0, 0)
  else if kind = 4 then (p d 0 0 0, IrOpView.packHi imm 0)
  else if kind = 5 then (p d s off 0, 0)
  else if kind = 6 then (p d 0 off 0, IrOpView.packHi imm 0)
  else if kind = 7 then (p 0 0 (if opc == 0x05 then off else 0) 0, 0)
  else if kind = 8 then (p d s 0 0, 0)
  else if kind < 13 then (p d 0 0 0, IrOpView.packHi imm 0)
  else if kind = 13 then
    if s == 1 || (s != 0 && ver == .v3) then (IrOpView.packLo 15 0 0 0 0 0, IrOpView.packHi (if s == 1 && dest < n then dest else n) 0)
    else (IrOpView.packLo 16 0 0 0 0 0, IrOpView.packHi imm 0)
  else if kind = 14 then (IrOpView.packLo 6 0 d 0 0 0, pair imm imm')
  else if kind = 15 then (IrOpView.packLo 17 0 (if ver == .v3 then d else if ver == .v2 then s else imm.toUInt8 &&& 15) 0 0 0, 0)
  else (p d 0 0 0 + (((imm ▷ 5) &&& 3).toUInt64 ◁ 8), 0)

theorem slot0_eq (ver : Version) (T : ByteArray) (n q : Nat) :
    slot0 ver T n q = slotW ver (opcT T q) (regsT T q &&& 15) (regsT T q ▷ 4) (offT T q) (immT T q) (immT T (q + 1)) n.toUInt32 (q.toUInt32 + 1 + immT T q) := by
  have z0 : ∀ x : UInt64, 0 ||| x = x := fun x => by simp
  have z : ∀ x : UInt64, x ||| 0 = x := fun x => by simp
  have z1 : (0 : UInt8).toUInt64 <<< 16 = 0 := by decide
  have z2 : (0 : UInt8).toUInt64 <<< 24 = 0 := by decide
  have z3 : (0 : UInt16).toUInt64 <<< 32 = 0 := by decide
  have z4 : (0 : UInt16).toUInt64 <<< 48 = 0 := by decide
  have z5 : (0 : UInt32).toUInt64 <<< 32 = 0 := by decide
  have z6 : (0 : UInt8).toUInt64 <<< 8 = 0 := by decide
  have e15 : (15 : UInt8).toUInt64 = 15 := by decide
  have e16 : (16 : UInt8).toUInt64 = 16 := by decide
  have e17 : (17 : UInt8).toUInt64 = 17 := by decide
  have e6 : (6 : UInt8).toUInt64 = 6 := by decide
  have same : ∀ {α : Type} (c : Prop) [Decidable c] {a a' b b' : α}, a = a' → b = b' → (if c then a else b) = if c then a' else b' := fun c _ _ _ _ _ h1 h2 => by rw [h1, h2]
  unfold slot0 slotW
  dsimp only
  rw [head_eq]
  unfold IrOpView.packLo IrOpView.packHi dstIn srcIn offIn
  simp only [z1, z2, z3, z4, z5, z6, z, z0, e15, e16, e17, e6]
  generalize (tagE ver (opcT T q)).toUInt64 = t
  generalize (subE ver (opcT T q)).toUInt64 = u
  generalize kindE ver (opcT T q) = kind
  refine same _ rfl <| same _ ?_ <| same _ ?_ <| same _ ?_ <| same _ ?_ <| same _ ?_ <| same _ ?_ <| same _ ?_ <| same _ ?_ <| same _ ?_ <| same _ (same _ ?_ ?_) <|
    same _ ?_ <| same _ ?_ ?_
  case refine_7 => cases (opcT T q == 0x05) <;> simp only [Bool.false_eq_true, ↓reduceIte, z3, z] <;> rfl
  all_goals first | rfl | (simp only [z]; rfl) | (rw [show (UInt8.toUInt64 0) ◁ 24 = 0 from z2, z]; rfl)

#trjitt_verify_axioms cls_ok
#trjitt_verify_axioms slot0_eq

end Trjitt.Ir.QuickFront.Text
