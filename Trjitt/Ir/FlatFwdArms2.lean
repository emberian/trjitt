-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatFwdArms

/-!
# One slot of `forward`: arithmetic, branches, calls
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Fwd

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.IrOpView (packLo packHi)
open Trjitt.Ir.FusedPipeline (CopySlotRel ForwardSlotRel)

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

section
variable {p : PackedIrProg} {nb : Nat} {C : Ctx} {op : IrOpView} {pc e : UInt32} {c o l k : UInt64} {s F : ByteArray}

/-- Branches that call nothing, and `nop`. -/
def IsPlain : IrOpView → Prop
  | .ja _ | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .nop _ => True
  | _ => False
theorem leads_isPlain (h : IsPlain op) : Leads p op (Holds p c o l k F) (Holds p c o l k F) := by
  cases op <;> first | exact leads_plain trivial | exact h.elim

/-- The walk goes on to slot `pc'` with `Adv`. -/
def Goes (p : PackedIrProg) (op : IrOpView) (C : Ctx) (i b pc pc' e : UInt32) (c o l k : UInt64) (live : UInt32) (s F X T B : ByteArray) : Prop :=
  ∃ c' o' l' k' live' s' F' T', forward C i b pc e c o l k live s F X T B = forward C i b pc' e c' o' l' k' live' s' F' X T' B ∧ Adv p op pc c o l k live s F T c' o' l' k' live' s' F' T'

theorem Here.stay (h : Here p nb C op pc e c o l k s F) (h0 : Early op) (hs : Small op) {K : VmState → Prop} : Put p K op pc s s op := ⟨rfl, fun _ _ => rfl, h.raw, .refl h0 hs⟩

/-- A register changes, and nothing is learned. -/
theorem adv_set (h : Here p nb C op pc e c o l k s F) {D : UInt32} (hD : D < 16) (hw : writes op = some D.toUInt8) {s' : ByteArray} {op' : IrOpView} (hp : Put p (Holds p c o l k F) op pc s s' op') (live : UInt32) (T : ByteArray) :
    Adv p op pc c o l k live s F T (killReg c D) (killReg o D) (killIn l D) (killIn k D) (live &&& ~~~(bitR D)) s' F T :=
  ⟨⟨_, hp, .none rfl fun _ _ hb => bit_and _ _ _ hb⟩, rfl, h.wf.kill hD, leads_set h.wf hD hw⟩

theorem op_lt (a : AluOp) : aluOpToU8 a < 32 := by cases a <;> decide

/-! ## Register to register -/

theorem arm_reg64 {a : AluOp} {D S : UInt32} (hD : D < 16) (hS : S < 16) (h : Here p nb C (.alu64Reg a D.toUInt8 S.toUInt8) pc e c o l k s F) (i b live : UInt32) (X T B : ByteArray) :
    Goes p (.alu64Reg a D.toUInt8 S.toUInt8) C i b pc (pc + 1) e c o l k live s F X T B := by
  have elo : r64 s (pc <<< 4) = packLo 2 (aluOpToU8 a) D.toUInt8 S.toUInt8 0 0 := h.lo
  have hF := h.wf
  have eq := forward.eq_1 C i b pc e c o l k live s F X T B
  rw [ite_eq_left h.lt] at eq
  replace eq := eq.trans (ite_eq_left (by rw [elo, tag_pack]; decide))
  replace eq := eq.trans (ite_eq_left (by rw [elo, tag_pack]; decide))
  rw [elo, dst_pack, src_pack, back8 hD, back8 hS] at eq
  extract_lets +onlyGivenNames r r' s' at eq
  have hr := hF.shape.c.copyOf hS
  have hr16 := hF.shape.c.copyOf_lt hS
  have ev : ∀ vm, Holds p c o l k F vm → Rg vm r' = Rg vm S := fun vm hk => Known.copyOf hk hS
  have wv : withSrc (packLo 2 (aluOpToU8 a) D.toUInt8 S.toUInt8 0 0) r' = (IrOpView.alu64Reg a D.toUInt8 r'.toUInt8).encodeSlot.1 := withSrc_pack _ _ _ _ _ _ hr16
  have hP : Put p (Holds p c o l k F) (.alu64Reg a D.toUInt8 S.toUInt8) pc s s' (.alu64Reg a D.toUInt8 r'.toUInt8) :=
    h.keep wv rfl (.of trivial (small_of rfl (early_small hD) (early_small hr16)) (.intro _ ⟨_, _, .alu64Reg _ _ _ _ (regSub hr), .refl _, .refl _, .refl _⟩) (same_alu ev).1) (fun hp => by
      rw [wv, show r' = S from eq_of_beq hp])
  by_cases hm : (keyOf (packLo 2 (aluOpToU8 a) D.toUInt8 S.toUInt8 0 0) == 0x0B02 && decide (D < 11) && decide (S < 11)) = true
  · replace eq := eq.trans (ite_eq_left hm)
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
    obtain ⟨⟨h1, hd⟩, hs⟩ := hm
    have ha : a = .mov := by have := ((key_pack _ _ _ _ _ _ (op_lt a)).mp h1).2; revert this; cases a <;> decide
    subst ha
    extract_lets +onlyGivenNames c' at eq
    generalize hq : (if (D == r') = true then (o, r32 F (32 + (D <<< 2))) else
      have v := if (o == 0) = true then 0 else nib o r'
      if (v != 0 && v != D + 1) = true then (ins (killReg o D) D v, r32 F (32 + (r' <<< 2))) else (ins (killReg o D) D (r' + 1), 0)) = q at eq
    obtain ⟨o', w⟩ := q
    dsimp only at eq
    have L := leads_mov (p := p) hF hd hs (c' := c') (o' := o') (w := w) rfl (by
      rw [← hq]
      show _ = if (D == r') = true then (o, r32 F (32 + (D <<< 2))) else if (nib o r' != 0 && nib o r' != D + 1) = true then (ins (killReg o D) D (nib o r'), r32 F (32 + (r' <<< 2))) else (ins (killReg o D) D (r' + 1), 0)
      dsimp only; rw [nib_guard])
    exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, hP, .none rfl fun _ _ hb => bit_and _ _ _ hb⟩, (w32_row F hF.size hd w).1, L.1, L.2⟩
  · replace eq := eq.trans (ite_eq_right hm)
    exact ⟨_, _, _, _, _, _, _, _, eq, adv_set h hD rfl hP live T⟩

theorem arm_reg32 {a : AluOp} {D S : UInt32} (hD : D < 16) (hS : S < 16) (h : Here p nb C (.alu32Reg a D.toUInt8 S.toUInt8) pc e c o l k s F) (i b live : UInt32) (X T B : ByteArray) :
    Goes p (.alu32Reg a D.toUInt8 S.toUInt8) C i b pc (pc + 1) e c o l k live s F X T B := by
  have elo : r64 s (pc <<< 4) = packLo 4 (aluOpToU8 a) D.toUInt8 S.toUInt8 0 0 := h.lo
  have hF := h.wf
  have eq := forward.eq_1 C i b pc e c o l k live s F X T B
  rw [ite_eq_left h.lt] at eq
  replace eq := eq.trans (ite_eq_left (by rw [elo, tag_pack]; decide))
  replace eq := eq.trans (ite_eq_left (by rw [elo, tag_pack]; decide))
  rw [elo, dst_pack, src_pack, back8 hD, back8 hS] at eq
  extract_lets +onlyGivenNames r r' s' at eq
  have hr := hF.shape.c.copyOf hS
  have hr16 := hF.shape.c.copyOf_lt hS
  have ev : ∀ vm, Holds p c o l k F vm → Rg vm r' = Rg vm S := fun vm hk => Known.copyOf hk hS
  have wv : withSrc (packLo 4 (aluOpToU8 a) D.toUInt8 S.toUInt8 0 0) r' = (IrOpView.alu32Reg a D.toUInt8 r'.toUInt8).encodeSlot.1 := withSrc_pack _ _ _ _ _ _ hr16
  have hP : Put p (Holds p c o l k F) (.alu32Reg a D.toUInt8 S.toUInt8) pc s s' (.alu32Reg a D.toUInt8 r'.toUInt8) :=
    h.keep wv rfl (.of trivial (small_of rfl (early_small hD) (early_small hr16)) (.intro _ ⟨_, _, .alu32Reg _ _ _ _ (regSub hr), .refl _, .refl _, .refl _⟩) (same_alu ev).2) (fun hp => by
      rw [wv, show r' = S from eq_of_beq hp])
  have hm : ¬ (keyOf (packLo 4 (aluOpToU8 a) D.toUInt8 S.toUInt8 0 0) == 0x0B02 && decide (D < 11) && decide (S < 11)) = true := by
    intro hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    exact absurd ((key_pack _ _ _ _ _ _ (op_lt a)).mp hm.1.1).1 (by decide)
  replace eq := eq.trans (ite_eq_right hm)
  exact ⟨_, _, _, _, _, _, _, _, eq, adv_set h hD rfl hP live T⟩

/-! ## Constants -/

theorem low_hi (W W2 : UInt32) : (packHi W W2).toUInt32 = W := IrOpView.word0_packHi W W2

theorem arm_imm64 {a : AluOp} {D W : UInt32} (hD : D < 16) (h : Here p nb C (.alu64Imm a D.toUInt8 W.toInt32) pc e c o l k s F) (i b live : UInt32) (X T B : ByteArray) :
    Goes p (.alu64Imm a D.toUInt8 W.toInt32) C i b pc (pc + 1) e c o l k live s F X T B := by
  have elo : r64 s (pc <<< 4) = packLo 1 (aluOpToU8 a) D.toUInt8 0 0 0 := h.lo
  have ehi : (r64 s ((pc <<< 4) + 8)).toUInt32 = W := by rw [h.hi]; exact low_hi W 0
  have hF := h.wf
  have stay : ∀ {K : VmState → Prop}, Put p K (.alu64Imm a D.toUInt8 W.toInt32) pc s s (.alu64Imm a D.toUInt8 W.toInt32) := h.stay trivial (small_of rfl (early_small hD) (by decide))
  have plain := adv_set h hD rfl (stay (K := Holds p c o l k F)) live T
  have eq := forward.eq_1 C i b pc e c o l k live s F X T B
  rw [ite_eq_left h.lt] at eq
  replace eq := eq.trans (ite_eq_left (by rw [elo, tag_pack]; decide))
  replace eq := eq.trans (ite_eq_right (by rw [elo, tag_pack]; decide))
  replace eq := eq.trans (ite_eq_left (by rw [elo, tag_pack]; decide))
  rw [elo, dst_pack, op_pack, back8 hD] at eq
  extract_lets +onlyGivenNames op1 at eq
  by_cases h2 : op1 < 2
  · replace eq := eq.trans (ite_eq_left h2)
    have ha : a = .add ∨ a = .sub := by revert h2; show (aluOpToU8 a).toUInt32 < 2 → _; cases a <;> decide
    by_cases hb : (D == 10 && C.manual && op1 == 0) = true
    · -- the frame moves by hand
      replace eq := eq.trans (ite_eq_left hb)
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      obtain ⟨⟨h10, hm⟩, h0⟩ := hb
      have ha : a = .add := ha.resolve_right (fun e => by rw [show op1 = (aluOpToU8 a).toUInt32 from rfl, e] at h0; exact absurd h0 (by decide))
      subst h10 ha
      have hP : Put p (Holds p c o l k F) (.alu64Imm .add (10 : UInt32).toUInt8 W.toInt32) pc s (w64 s (pc <<< 4) 20) (.frameBump W.toInt32) := h.put (show (20 : UInt64) = packLo 20 0 0 0 0 0 by decide) rfl (became_bump _ (h.ctx.manual ▸ hm))
      have hhi : (r64 (w64 s (pc <<< 4) 20) ((pc <<< 4) + 8)).toUInt32 = W := by
        have h' : Here p nb C (.frameBump W.toInt32) pc e c o l k (w64 s (pc <<< 4) 20) F := ⟨h.lt, h.low, by rw [hP.size]; exact h.room, hP.slot, h.ctx, hF⟩
        rw [h'.hi]; exact low_hi W 0
      have killed := adv_set h hD rfl hP live T
      rw [killIn_ten, killIn_ten] at killed
      extract_lets +onlyGivenNames s' v at eq
      by_cases hv : (v != 0 && v != 10 + 1) = true
      · rw [ite_eq_left hv] at eq
        have ev : v = nib o 10 := nib_guard _ _
        rw [show r64 s' ((pc <<< 4) + 8) = r64 (w64 s (pc <<< 4) 20) ((pc <<< 4) + 8) from rfl, hhi] at eq
        extract_lets +onlyGivenNames z at eq
        by_cases hz : (z == z.toInt32.toInt64) = true
        · rw [ite_eq_left hz, ev] at eq
          rw [ev] at hv
          simp only [Bool.and_eq_true, bne_iff_ne] at hv
          have L := leads_add (p := p) hF (d := 10) (w := W) hD false (fun h => by cases h) hv.1 hv.2 (a := z) (by rw [ite_eq_right (by decide)]; rfl) hz
          rw [killIn_ten, killIn_ten] at L
          exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, hP, .none rfl fun _ _ hb => bit_and _ _ _ hb⟩, (w32_row F hF.size (by decide) _).1, L.1, L.2⟩
        · rw [ite_eq_right hz] at eq
          exact ⟨_, _, _, _, _, _, _, _, eq, killed⟩
      · rw [ite_eq_right hv] at eq
        exact ⟨_, _, _, _, _, _, _, _, eq, killed⟩
    · replace eq := eq.trans (ite_eq_right hb)
      extract_lets +onlyGivenNames v at eq
      by_cases hv : (v != 0 && v != D + 1) = true
      · rw [ite_eq_left hv, ehi] at eq
        extract_lets +onlyGivenNames x y z at eq
        by_cases hz : (z == z.toInt32.toInt64) = true
        · rw [ite_eq_left hz] at eq
          simp only [Bool.and_eq_true, bne_iff_ne] at hv
          have hg : ¬ (o == 0 || (op1 == 1 && C.swap)) = true := fun hc => hv.1 (ite_eq_left hc)
          have ev : v = nib o D := ite_eq_right hg
          rw [ev] at eq hv
          have L : WfF (killReg c D) (ins (killReg o D) D (nib o D)) (killIn l D) (killIn k D) (w32 F (32 + (D <<< 2)) z.toInt32.toUInt32) ∧ Leads p (.alu64Imm a D.toUInt8 W.toInt32) (Holds p c o l k F)
              (Holds p (killReg c D) (ins (killReg o D) D (nib o D)) (killIn l D) (killIn k D) (w32 F (32 + (D <<< 2)) z.toInt32.toUInt32)) := by
            rcases ha with rfl | rfl
            · have ez : z = y + x := ite_eq_left (by decide)
              exact leads_add (p := p) hF (d := D) (w := W) hD false (fun h => by cases h) hv.1 hv.2 (a := z) (by rw [ez, ite_eq_right (by decide)]; rfl) hz
            · have ez : z = y - x := ite_eq_right (by decide)
              refine leads_add (p := p) hF (d := D) (w := W) hD true (fun _ => ?_) hv.1 hv.2 (a := z) (by rw [ez, ite_eq_left rfl]; rfl) hz
              rw [← h.ctx.swap]
              cases hs : C.swap with
              | false => rfl
              | true => exact absurd (by rw [hs, show op1 = 1 from rfl]; simp) hg
          exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, stay, .none rfl fun _ _ hb => bit_and _ _ _ hb⟩, (w32_row F hF.size (hF.shape.o D hD hv.1).1 _).1, L.1, L.2⟩
        · rw [ite_eq_right hz] at eq
          exact ⟨_, _, _, _, _, _, _, _, eq, plain⟩
      · rw [ite_eq_right hv] at eq
        exact ⟨_, _, _, _, _, _, _, _, eq, plain⟩
  · replace eq := eq.trans (ite_eq_right h2)
    exact ⟨_, _, _, _, _, _, _, _, eq, plain⟩

/-! ## The other operations that write a register -/

/-- 32-bit constants, byte swaps and `lddw`. -/
theorem arm_set {t b1 : UInt8} {D : UInt32} (hD : D < 16) (h : Here p nb C op pc e c o l k s F) (elo : op.encodeSlot.1 = packLo t b1 D.toUInt8 0 0 0) (ht : t = 3 ∨ t = 5 ∨ t = 6) (hw : writes op = some D.toUInt8)
    (h0 : Early op) (i b live : UInt32) (X T B : ByteArray) : Goes p op C i b pc (if (t.toUInt32 == 6 && decide (pc + 1 < e)) = true then pc + 2 else pc + 1) e c o l k live s F X T B := by
  have elo' := h.lo.trans elo
  have eq := forward.eq_1 C i b pc e c o l k live s F X T B
  rw [ite_eq_left h.lt] at eq
  replace eq := eq.trans (ite_eq_left (by rw [elo', tag_pack]; rcases ht with rfl | rfl | rfl <;> decide))
  replace eq := eq.trans (ite_eq_right (by rw [elo', tag_pack]; rcases ht with rfl | rfl | rfl <;> decide))
  replace eq := eq.trans (ite_eq_right (by rw [elo', tag_pack]; rcases ht with rfl | rfl | rfl <;> decide))
  rw [elo', dst_pack, tag_pack, back8 hD] at eq
  exact ⟨_, _, _, _, _, _, _, _, eq, adv_set h hD hw (h.stay h0 (small_of elo (early_small hD) (by decide))) live T⟩

/-! ## Branches -/

/-- What stands there goes on unchanged, and so does what is known. -/
theorem adv_plain (h : Here p nb C op pc e c o l k s F) {s' : ByteArray} {op' : IrOpView} (hp : Put p (Holds p c o l k F) op pc s s' op')
    (hop : IsPlain op) (live : UInt32) (T : ByteArray) :
    Adv p op pc c o l k live s F T c o l k live s' F T := ⟨⟨_, hp, .none rfl fun _ _ h => h⟩, rfl, h.wf, leads_isPlain hop⟩

theorem arm_jcc {t b1 : UInt8} {D S : UInt32} {A : UInt16} (hD : D < 16) (hS : S < 16) (h : Here p nb C op pc e c o l k s F) (elo : op.encodeSlot.1 = packLo t b1 D.toUInt8 S.toUInt8 A 0)
    (ht : ((t = 11 ∨ t = 13) ∧ S = 0) ∨ t = 12 ∨ t = 14) (hop : IsPlain op) (h0 : Early op)
    (hb : ∀ D' S', (D' = D ∨ D' < 11) → D' < 16 → (if t = 11 ∨ t = 13 then S' = S else (S' = S ∨ S' < 11)) → S' < 16 → (∀ vm, Holds p c o l k F vm → Rg vm D' = Rg vm D ∧ Rg vm S' = Rg vm S) →
      ∃ op', op'.encodeSlot = (packLo t b1 D'.toUInt8 S'.toUInt8 A 0, op.encodeSlot.2) ∧ Became p (Holds p c o l k F) op' op) (i b live : UInt32) (X T B : ByteArray) :
    Goes p op C i b pc (pc + 1) e c o l k live s F X T B := by
  have elo' := h.lo.trans elo
  have hF := h.wf
  have eq := forward.eq_1 C i b pc e c o l k live s F X T B
  rw [ite_eq_left h.lt] at eq
  replace eq := eq.trans (ite_eq_right (by rw [elo', tag_pack]; rcases ht with ⟨rfl | rfl, _⟩ | rfl | rfl <;> decide))
  replace eq := eq.trans (ite_eq_right (by rw [elo', tag_pack]; rcases ht with ⟨rfl | rfl, _⟩ | rfl | rfl <;> decide))
  replace eq := eq.trans (ite_eq_right (by rw [elo', tag_pack]; rcases ht with ⟨rfl | rfl, _⟩ | rfl | rfl <;> decide))
  replace eq := eq.trans (ite_eq_left (by rw [elo', tag_pack]; rcases ht with ⟨rfl | rfl, _⟩ | rfl | rfl <;> decide))
  by_cases hc : (c == 0) = true
  · replace eq := eq.trans (ite_eq_left hc)
    exact ⟨_, _, _, _, _, _, _, _, eq, adv_plain h (h.stay h0 (small_of elo (early_small hD) (early_small hS))) hop live T⟩
  · replace eq := eq.trans (ite_eq_right hc)
    rw [elo', tag_pack, dst_pack, src_pack, back8 hD, back8 hS] at eq
    extract_lets +onlyGivenNames D' at eq
    have hr := hF.shape.c.copyOf hD
    have hr16 := hF.shape.c.copyOf_lt hD
    have ev : ∀ vm, Holds p c o l k F vm → Rg vm D' = Rg vm D := fun vm hk => Known.copyOf hk hD
    have w1 : (if (D' == D) = true then packLo t b1 D.toUInt8 S.toUInt8 A 0 else withDst (packLo t b1 D.toUInt8 S.toUInt8 A 0) D') = packLo t b1 D'.toUInt8 S.toUInt8 A 0 := by
      split
      · rename_i hh; rw [eq_of_beq hh]
      · exact withDst_pack _ _ _ _ _ _ hr16
    rw [w1] at eq
    have w2 : ∃ S', (if (t.toUInt32 &&& 1 == 1) = true then packLo t b1 D'.toUInt8 S.toUInt8 A 0 else
        if (copyOf c S == S) = true then packLo t b1 D'.toUInt8 S.toUInt8 A 0 else withSrc (packLo t b1 D'.toUInt8 S.toUInt8 A 0) (copyOf c S)) = packLo t b1 D'.toUInt8 S'.toUInt8 A 0 ∧
        (if t = 11 ∨ t = 13 then S' = S else (S' = S ∨ S' < 11)) ∧ S' < 16 ∧ ∀ vm, Holds p c o l k F vm → Rg vm S' = Rg vm S := by
      rcases ht with ⟨ht, _⟩ | ht
      · exact ⟨S, ite_eq_left (by rcases ht with rfl | rfl <;> decide), by rw [ite_eq_left ht], hS, fun _ _ => rfl⟩
      · refine ⟨copyOf c S, ?_, by rw [ite_eq_right (by rcases ht with rfl | rfl <;> decide)]; exact hF.shape.c.copyOf hS, hF.shape.c.copyOf_lt hS, fun vm hk => Known.copyOf hk hS⟩
        rw [ite_eq_right (by rcases ht with rfl | rfl <;> decide)]
        split
        · rename_i hh; rw [eq_of_beq hh]
        · exact withSrc_pack _ _ _ _ _ _ (hF.shape.c.copyOf_lt hS)
    obtain ⟨S', w2, g1, g2, g3⟩ := w2
    replace eq := eq.trans (congrArg (fun v => forward C i b (pc + 1) e c o l k live (if (v == packLo t b1 D.toUInt8 S.toUInt8 A 0) = true then s else w64 s (pc <<< 4) v) F X T B) w2)
    obtain ⟨op', e1, hbec⟩ := hb D' S' hr hr16 g1 g2 (fun vm hk => ⟨ev vm hk, g3 vm hk⟩)
    have hP := h.keep (op' := op') (v := packLo t b1 D'.toUInt8 S'.toUInt8 A 0) (by rw [e1]) (by rw [e1]) hbec (P := (packLo t b1 D'.toUInt8 S'.toUInt8 A 0 == packLo t b1 D.toUInt8 S.toUInt8 A 0) = true) (fun hh => (eq_of_beq hh).trans elo.symm)
    exact ⟨_, _, _, _, _, _, _, _, eq, adv_plain h hP hop live T⟩

/-- `ja` and `nop`. -/
theorem arm_plain {t : UInt8} (h : Here p nb C op pc e c o l k s F) (elo : tagOf op.encodeSlot.1 = t.toUInt32) (ht : t = 10 ∨ t = 19)
    (hop : IsPlain op) (h0 : Early op) (hs : Small op) (i b live : UInt32) (X T B : ByteArray) :
    Goes p op C i b pc (pc + 1) e c o l k live s F X T B := by
  have elo' : tagOf (r64 s (pc <<< 4)) = t.toUInt32 := by rw [h.lo]; exact elo
  have eq := forward.eq_1 C i b pc e c o l k live s F X T B
  rw [ite_eq_left h.lt] at eq
  replace eq := eq.trans (ite_eq_right (by rw [elo']; rcases ht with rfl | rfl <;> decide))
  replace eq := eq.trans (ite_eq_right (by rw [elo']; rcases ht with rfl | rfl <;> decide))
  replace eq := eq.trans (ite_eq_right (by rw [elo']; rcases ht with rfl | rfl <;> decide))
  replace eq := eq.trans (ite_eq_right (by rw [elo']; rcases ht with rfl | rfl <;> decide))
  replace eq := eq.trans (ite_eq_left (by rw [elo']; rcases ht with rfl | rfl <;> decide))
  exact ⟨_, _, _, _, _, _, _, _, eq, adv_plain h (h.stay h0 hs) hop live T⟩

/-- Calls, returns, and the second half of an `lddw`: nothing is known behind them. -/
theorem arm_call {t : UInt8} (h : Here p nb C op pc e c o l k s F) (elo : tagOf op.encodeSlot.1 = t.toUInt32) (ht : t = 0 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18) (h0 : Early op) (hs : Small op) (i b live : UInt32) (X T B : ByteArray) :
    ∃ s' , s' = s ∧ forward C i b pc e c o l k live s F X T B = forward C i b (pc + 1) e 0 0 0 0 live s F X T B ∧ Adv p op pc c o l k live s F T 0 0 0 0 live s F T := by
  have elo' : tagOf (r64 s (pc <<< 4)) = t.toUInt32 := by rw [h.lo]; exact elo
  have eq := forward.eq_1 C i b pc e c o l k live s F X T B
  rw [ite_eq_left h.lt] at eq
  replace eq := eq.trans (ite_eq_right (by rw [elo']; rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide))
  replace eq := eq.trans (ite_eq_right (by rw [elo']; rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide))
  replace eq := eq.trans (ite_eq_right (by rw [elo']; rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide))
  replace eq := eq.trans (ite_eq_right (by rw [elo']; rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide))
  replace eq := eq.trans (ite_eq_right (by rw [elo']; rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide))
  exact ⟨s, rfl, eq, ⟨_, h.stay h0 hs, .none rfl fun _ _ h => h⟩, rfl, ⟨h.wf.size, ⟨.zero, .zero, .zero, .zero⟩⟩, .true _ _ _ _ Holds.none⟩

end

end Trjitt.Ir.FlatOptimizer.Fwd
