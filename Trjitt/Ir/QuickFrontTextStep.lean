import Trjitt.Ir.QuickFrontSlot
import Trjitt.Tactics.OpenPrivate

/-! # The usual opcodes: what the first walk lets pass, the verifier accepts, and the lift writes `slot0` -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Trjitt.Ir.QuickFront.Text
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor FastFrontend

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

/-- What the first walk asks of the word `opc`, `d`, `s`, `off`, `imm` at `pc`. -/
structure Acc (ver : Version) (T : ByteArray) (n pc : Nat) (opc d s : UInt8) (off : UInt16) (imm : UInt32) : Prop where
  known : cls ver opc ≠ 0
  src  : s ≤ 10
  dst  : d < 10 ∨ (d = 10 ∧ (cls ver opc = 6 ∨ (opc = 0x07 ∧ ver.manualStackFrameBump = true ∧ imm &&& 63 = 0)))
  call : cls ver opc = 1 → ver.staticSyscalls = false → s = 1 → pc.toUInt32 + 1 + imm < n.toUInt32
  callx : cls ver opc = 2 → (if ver.callxUsesDst then true else if ver.callxUsesSrc then decide (s < 10) else decide (imm < 10)) = true
  div  : cls ver opc = 3 → imm ≠ 0
  endi : cls ver opc = 4 → imm = 16 ∨ imm = 32 ∨ imm = 64
  s32  : cls ver opc = 9 → imm < 32
  s64  : cls ver opc = 10 → imm < 64
  jump : cls ver opc = 7 → 0 ≤ (pc : Int) + 1 + (Int16.ofUInt16 off).toInt ∧ (pc : Int) + 1 + (Int16.ofUInt16 off).toInt < n
  wide : cls ver opc = 8 → pc + 1 < n ∧ opcT T (pc + 1) = 0

/-- The checks let the instruction at `pc` pass, and it is written as `x`. (`FrontWalk.StepIs`, by its fields.) -/
def Is (ver : Version) (T : ByteArray) (n pc : Nat) (x : UInt64 × UInt64) (len : Nat) : Prop :=
  ∃ w i, readRawWord T pc = some w ∧ decodeAtWithMode ver T pc ver.staticSyscalls = .ok i ∧ i.slots = len ∧ checkRegistersRaw ver pc w i = .ok () ∧
    checkInsnStaticWithMode ver pc n i ver.staticSyscalls = .ok () ∧ (IrOpView.ofInsn i).encodeSlot = x

def flagsOf (kind : UInt8) (neg ja : Bool) : Bool × Bool × Bool × Bool :=
  if kind < 2 then (false, true, true, true) else if kind = 2 then (false, false, true, false) else if kind = 3 then (false, !neg, false, true)
  else if kind = 4 then (false, false, false, false) else if kind = 5 then (false, true, true, true) else if kind = 6 then (false, false, true, false)
  else if kind = 7 then (true, false, ja, true) else if kind = 8 then (false, true, false, true) else (false, false, false, false)

def Common (ver : Version) (o : UInt8) (c : UInt32) (k : UInt8) : Prop :=
  c = 0 ∨ k = 0 ∨ (o ≠ 0 ∧ tagE ver o = (c >>> 8).toUInt8 ∧ subE ver o = (c >>> 16).toUInt8 ∧ kindE ver o < 13 ∧
    (oneOf 0xC00 c.toUInt8, oneOf 0x9C c.toUInt8, oneOf 0x4F8 c.toUInt8, oneOf 0xC9C c.toUInt8) = flagsOf (kindE ver o) (o &&& 0xF7 == 0x84 || o == 0x87) (o == 0x05) ∧
    (k = 6 → c.toUInt8 = 4 ∨ c.toUInt8 = 5) ∧ (c.toUInt8 = 8 → k = 10) ∧ (c.toUInt8 = 9 → k = 9) ∧ (c.toUInt8 = 6 ∨ c.toUInt8 = 7 ∨ c.toUInt8 = 10 → k = 7))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 0 in
instance (ver : Version) (o : UInt8) (c : UInt32) (k : UInt8) : Decidable (Common ver o c k) := by unfold Common; infer_instance

theorem common (ver : Version) (o : UInt8) : Common ver o (wordClass ver o) (cls ver o) := by
  revert ver o
  exact ver_all (P := fun ver o => Common ver o (wordClass ver o) (cls ver o)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The usual kinds: what `slotW` packs for them is what the flags of the class leave. -/
theorem arms (kind : UInt8) (h13 : kind < 13) (neg ja : Bool) (p : UInt8 → UInt8 → UInt16 → UInt16 → UInt64) (d s : UInt8) (off : UInt16) (hi : UInt64)
    (r : UInt64 × UInt64) :
    (let f := flagsOf kind neg ja
     (p (if f.1 then 0 else d) (if f.2.1 then s else 0) (if f.2.2.1 then off else 0) 0, if f.2.2.2 then 0 else hi)) =
      if kind < 2 then (p d s off 0, 0) else if kind = 2 then (p d 0 off 0, hi) else if kind = 3 then (p d (if neg then 0 else s) 0 0, 0)
      else if kind = 4 then (p d 0 0 0, hi) else if kind = 5 then (p d s off 0, 0) else if kind = 6 then (p d 0 off 0, hi)
      else if kind = 7 then (p 0 0 (if ja then off else 0) 0, 0) else if kind = 8 then (p d s 0 0, 0) else if kind < 13 then (p d 0 0 0, hi) else r := by
  unfold flagsOf
  by_cases h : kind < 2
  · simp only [h, ↓reduceIte, Bool.false_eq_true]
  by_cases h2 : kind = 2
  · simp only [h, h2, ↓reduceIte, Bool.false_eq_true, show ¬ (2 : UInt8) < 2 by decide]
  by_cases h3 : kind = 3
  · subst h3; cases neg <;> simp only [h, h2, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false]
  by_cases h4 : kind = 4
  · subst h4; simp only [h, h2, h3, ↓reduceIte, Bool.false_eq_true]
  by_cases h5 : kind = 5
  · subst h5; simp only [h, h2, h3, h4, ↓reduceIte, Bool.false_eq_true]
  by_cases h6 : kind = 6
  · subst h6; simp only [h, h2, h3, h4, h5, ↓reduceIte, Bool.false_eq_true]
  by_cases h7 : kind = 7
  · subst h7; simp only [h, h2, h3, h4, h5, h6, ↓reduceIte, Bool.false_eq_true]
  by_cases h8 : kind = 8
  · subst h8; simp only [h, h2, h3, h4, h5, h6, h7, ↓reduceIte, Bool.false_eq_true]
  · simp only [h, h2, h3, h4, h5, h6, h7, h8, h13, ↓reduceIte, Bool.false_eq_true]

theorem common_words {ver : Version} {o : UInt8} (hc : wordClass ver o ≠ 0) (hk : cls ver o ≠ 0) (d s : UInt8) (off : UInt16) (imm imm' n dest : UInt32) :
    (wordLo (wordClass ver o) d s (Int16.ofUInt16 off), wordHi (wordClass ver o) imm) = slotW ver o d s off imm imm' n dest := by
  obtain ⟨h0, h1, h2, h13, hf, -⟩ := ((common ver o).resolve_left hc).resolve_left hk
  obtain ⟨ha, hf⟩ := Prod.mk.inj hf
  obtain ⟨hb, hf⟩ := Prod.mk.inj hf
  obtain ⟨hc, he⟩ := Prod.mk.inj hf
  unfold wordLo wordHi slotW
  dsimp only
  rw [h1, h2, ha, hb, hc, he, ite_eq_right h0]
  exact arms _ h13 _ _ (IrOpView.packLo _ _) d s off _ _

theorem common_is {ver : Version} {T : ByteArray} {n pc : Nat} {opc d s : UInt8} {off : UInt16} {imm imm' : UInt32}
    (hr : readRawWord T pc = some ⟨opc, d, s, Int16.ofUInt16 off, imm⟩) (a : Acc ver T n pc opc d s off imm) (hc : wordClass ver opc ≠ 0)
    (hd : d < 10 ∨ cls ver opc = 6) :
    Is ver T n pc (slotW ver opc d s off imm imm' n.toUInt32 (pc.toUInt32 + 1 + imm)) 1 := by
  obtain ⟨-, -, -, -, -, h6, h8, h9, hj⟩ := ((common ver opc).resolve_left hc).resolve_left a.known
  have ok : wordOk (wordClass ver opc).toUInt8 n pc d s (Int16.ofUInt16 off) imm = true := by
    unfold wordOk
    generalize (wordClass ver opc).toUInt8 = c at *
    have h10 : d < 10 → d ≤ 9 := fun h => u8_all (P := fun d => d < 10 → d ≤ 9) (by decide +kernel) d h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
    refine ⟨⟨⟨⟨a.src, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rcases a.dst with h | ⟨h, h'⟩
      · exact .inl (h10 h)
      · rcases hd with g | g
        · exact .inl (h10 g)
        · exact .inr ⟨h, h6 g⟩
    · by_cases e : c = 8
      · exact .inr (a.s64 (h8 e))
      · exact .inl e
    · by_cases e : c = 9
      · exact .inr (a.s32 (h9 e))
      · exact .inl e
    · by_cases e : c = 6 ∨ c = 7 ∨ c = 10
      · have := a.jump (hj e)
        right
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
        omega
      · left; simp only [not_or] at e; exact ⟨⟨e.1, e.2.1⟩, e.2.2⟩
  obtain ⟨i, h1, h2, h3, h4, h5⟩ := word_ok ver T n pc ver.staticSyscalls opc d s (Int16.ofUInt16 off) imm hr hc ok
  exact ⟨_, i, hr, h1, h2, h3, h4, h5.trans (common_words hc a.known d s off imm imm' _ _)⟩

#trjitt_verify_axioms common_is

end Trjitt.Ir.QuickFront.Text
