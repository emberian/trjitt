import Trjitt.Ir.QuickFrontTextStep

/-! # The other opcodes -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Trjitt.Ir.QuickFront.Text
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor FastFrontend

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.FastFrontend.regs_ok Trjitt.Ir.FastFrontend.regs_store Trjitt.Ir.FastFrontend.u8_ne10 Trjitt.Ir.FastFrontend.le10 from Trjitt.Ir.FastFrontend

theorem le9 {d : UInt8} (h : d < 10) : d ≤ 9 := u8_all (P := fun d => d < 10 → d ≤ 9) (by decide +kernel) d h

/-- The opcodes without a word in the lift's own table. -/
def rare : Version → List UInt8
  | .v0 | .v1 => [0x34, 0x37, 0x84, 0x87, 0x94, 0x97]
  | .v2 => [0x27, 0x2c, 0x2f, 0x36, 0x37, 0x3c, 0x3e, 0x3f, 0x46, 0x4e, 0x56, 0x5e, 0x66, 0x6e, 0x76, 0x7e, 0x86, 0x87, 0x8c, 0x8e, 0x8f, 0x96, 0x97, 0x9c,
      0x9e, 0x9f, 0xb6, 0xbe, 0xc6, 0xce, 0xd6, 0xde, 0xe6, 0xee, 0xf6, 0xf7, 0xfe]
  | .v3 => [0x16, 0x1e, 0x26, 0x2e, 0x34, 0x36, 0x37, 0x3e, 0x46, 0x4e, 0x56, 0x5e, 0x66, 0x6e, 0x76, 0x7e, 0x84, 0x87, 0x94, 0x97, 0xa6, 0xae, 0xb6, 0xbe, 0xc6,
      0xce, 0xd6, 0xde]

theorem rare_mem (ver : Version) (o : UInt8) : wordClass ver o = 0 → cls ver o = 0 ∨ cls ver o = 1 ∨ cls ver o = 2 ∨ cls ver o = 4 ∨ cls ver o = 8 ∨ o ∈ rare ver := by
  revert ver o
  exact ver_all (P := fun ver o => wordClass ver o = 0 → cls ver o = 0 ∨ cls ver o = 1 ∨ cls ver o = 2 ∨ cls ver o = 4 ∨ cls ver o = 8 ∨ o ∈ rare ver)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

section
variable {ver : Version} {T : ByteArray} {n pc : Nat} {d s : UInt8} {off : UInt16} {imm imm' : UInt32}

set_option hygiene false in
/-- One opcode of one version: the decoder, the two checks, the words. -/
macro "rare_op " a:ident hr:ident : tactic => `(tactic|
  (have hs := ($a).src
   have hj := ($a).jump
   have h3 := ($a).div
   have hd := ($a).dst
   refine ⟨_, _, $hr, by unfold decodeAtWithMode; rw [$hr:ident]; rfl, rfl, ?_, ?_, rfl⟩
   · first
     | exact regs_store _ pc _ _ hs (hd.imp le9 And.left) rfl
     | (have hd9 : d ≤ 9 := le9 (hd.resolve_right (by rintro ⟨_, h | ⟨h, _⟩⟩ <;> revert h <;> decide +kernel)); exact regs_ok _ pc _ _ hs hd9)
   · first
     | (have n1 : ¬ d > 10 := le10 (hd.imp le9 And.left)
        have hs' : ¬ s > 10 := UInt8.not_lt.mpr hs
        unfold checkInsnStaticWithMode
        simp only [n1, hs', ↓reduceIte, bind, Except.bind, pure, Except.pure]
        done)
     | (have hd9 : d ≤ 9 := le9 (hd.resolve_right (by rintro ⟨_, h | ⟨h, _⟩⟩ <;> revert h <;> decide +kernel))
        obtain ⟨n1, n2⟩ := u8_ne10 hd9
        have hs' : ¬ s > 10 := UInt8.not_lt.mpr hs
        unfold checkInsnStaticWithMode
        first
        | (simp only [n1, n2, hs', Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]; done)
        | (have h0 : (Int32.ofUInt32 imm == 0) = false := beq_eq_false_iff_ne.mpr (Trjitt.Backend.X64Lazy.int32_ne_zero imm (h3 (by decide +kernel)))
           simp only [n1, n2, h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]; done)
        | (have hj := hj (by decide +kernel)
           have hj' : (decide ((pc : Int) + 1 + (Int16.ofUInt16 off).toInt < 0) || decide ((pc : Int) + 1 + (Int16.ofUInt16 off).toInt ≥ n)) = false := by
             rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
           simp only [n1, n2, hs', hj', Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]; done))))

theorem rare_v0 {opc : UInt8} (hr : readRawWord T pc = some ⟨opc, d, s, Int16.ofUInt16 off, imm⟩) (a : Acc .v0 T n pc opc d s off imm) (h : opc ∈ rare .v0) (x y : UInt32) :
    Is .v0 T n pc (slotW .v0 opc d s off imm imm' x y) 1 := by
  simp only [rare, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rare_op a hr

theorem rare_v1 {opc : UInt8} (hr : readRawWord T pc = some ⟨opc, d, s, Int16.ofUInt16 off, imm⟩) (a : Acc .v1 T n pc opc d s off imm) (h : opc ∈ rare .v1) (x y : UInt32) :
    Is .v1 T n pc (slotW .v1 opc d s off imm imm' x y) 1 := by
  simp only [rare, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rare_op a hr

end
#trjitt_verify_axioms rare_v0
#trjitt_verify_axioms rare_v1
end Trjitt.Ir.QuickFront.Text
