import Trjitt.Ir.QuickFrontTextTag

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Trjitt.Ir.QuickFront.Text
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor FastFrontend
open Trjitt.Backend.X64Lazy (nibble_ge nibble_lt)

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.FastFrontend.branchTo_lt from Trjitt.Ir.FrontWalk

/-! ## What one slot does to the marks -/

def tgtOf (pc : UInt32) (x : UInt64 × UInt64) : UInt32 :=
  if IrOpView.byte0 x.1 == 15 then IrOpView.word0 x.2 else branchTo pc (Int16.ofUInt16 (IrOpView.half2 x.1))

def nextIn (n pc : UInt32) (b : ByteArray) : ByteArray := if pc + 1 < n then setU32 b (pc + 1) else b

def leadOut (n pc : UInt32) (x : UInt64 × UInt64) (b : ByteArray) : ByteArray :=
  let tag := IrOpView.byte0 x.1
  if tag < 10 then b else if tag ≥ 16 then nextIn n pc b else nextIn n pc (if tgtOf pc x < n then setU32 b (tgtOf pc x) else b)

def barrOut (n pc : UInt32) (x : UInt64 × UInt64) (b : ByteArray) : ByteArray :=
  let tag := IrOpView.byte0 x.1
  if tag < 10 then b else if tag = 18 then b else if tag ≥ 16 then nextIn n pc b else if tgtOf pc x < n then setU32 b (tgtOf pc x) else b

def flOut (x : UInt64 × UInt64) (fl : UInt32) : UInt32 :=
  let tag := IrOpView.byte0 x.1
  if tag = 15 then fl ||| 1 else if tag = 16 then fl ||| 2 else if tag = 17 then fl ||| 5 else fl

/-- The tag is one of the lift's, and a target inside the text is an instruction. -/
structure StepOk (perm : Bool) (T : ByteArray) (n pc : UInt32) (x : UInt64 × UInt64) : Prop where
  le  : IrOpView.byte0 x.1 ≤ 18
  tgt : 10 ≤ IrOpView.byte0 x.1 → IrOpView.byte0 x.1 < 16 →
    (tgtOf pc x < n ∧ opcT T (tgtOf pc x).toNat ≠ 0) ∨ (¬ tgtOf pc x < n ∧ IrOpView.byte0 x.1 = 15 ∧ perm = true)

theorem markThen_out {α : Type} {perm : Bool} {T : ByteArray} {n pc : UInt32} {x : UInt64 × UInt64} (h : StepOk perm T n pc x) (hn : n.toNat < 2 ^ 27)
    (ht : T.size = 8 * n.toNat) (b : ByteArray) (f : ByteArray → Option α) : markThen T perm n pc x.1 x.2 b f = f (leadOut n pc x b) := by
  obtain ⟨h1, h2⟩ := h
  have read : tgtOf pc x < n → (baReadU64LE T (tgtOf pc x <<< 3).toNat).toUInt8 = opcT T (tgtOf pc x).toNat := fun hq => by
    have hq := UInt32.lt_iff_toNat_lt.mp hq
    have e := shl3 (pc := tgtOf pc x) (by omega)
    rw [show (tgtOf pc x <<< 3).toNat = 8 * (tgtOf pc x).toNat from e]
    exact (word_parts (by omega)).1
  unfold markThen leadOut
  dsimp only
  have same : (if IrOpView.byte0 x.1 == 15 then IrOpView.word0 x.2 else branchTo pc (Int16.ofUInt16 (IrOpView.half2 x.1))) = tgtOf pc x := rfl
  rw [same]
  generalize tgtOf pc x = tgt at *
  generalize IrOpView.byte0 x.1 = tag at *
  by_cases a : tag < 10
  · rw [ite_eq_left a, ite_eq_left (u8_all (P := fun t => t < 10 → t - 10 ≥ 9) (by decide +kernel) _ a)]
  · rw [ite_eq_right a, ite_eq_right (u8_all (P := fun t => ¬ t < 10 → t ≤ 18 → ¬ t - 10 ≥ 9) (by decide +kernel) _ a h1)]
    by_cases b16 : tag ≥ 16
    · rw [ite_eq_left b16, ite_eq_left b16]; rfl
    · rw [ite_eq_right b16, ite_eq_right b16]
      rcases h2 (UInt8.not_lt.mp a) (UInt8.not_le.mp b16) with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩
      · rw [ite_eq_left g1, ite_eq_left g1, read g1, ite_eq_left (bne_iff_ne.mpr g2)]; rfl
      · rw [ite_eq_right g1, ite_eq_right g1, g2, g3, ite_eq_left (by decide)]; rfl

section
variable {n pc : UInt32} {x : UInt64 × UInt64} {T : ByteArray} {perm : Bool} (l b : ByteArray) (fl : UInt32)

theorem out_low (h : IrOpView.byte0 x.1 ≤ 9) : StepOk perm T n pc x ∧ leadOut n pc x l = l ∧ barrOut n pc x b = b ∧ flOut x fl = fl := by
  have h1 : IrOpView.byte0 x.1 < 10 := u8_all (P := fun t => t ≤ 9 → t < 10) (by decide +kernel) _ h
  obtain ⟨h2, h3, h4, h5⟩ := u8_all (P := fun t => t ≤ 9 → t ≤ 18 ∧ t ≠ 15 ∧ t ≠ 16 ∧ t ≠ 17) (by decide +kernel) _ h
  unfold leadOut barrOut flOut
  dsimp only
  exact ⟨⟨h2, fun g => absurd h1 (UInt8.not_lt.mpr g)⟩, ite_eq_left h1, ite_eq_left h1, by rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]⟩

theorem out_high (h : IrOpView.byte0 x.1 = 16 ∨ IrOpView.byte0 x.1 = 17 ∨ IrOpView.byte0 x.1 = 18) :
    StepOk perm T n pc x ∧ leadOut n pc x l = nextIn n pc l ∧ barrOut n pc x b = (if IrOpView.byte0 x.1 = 18 then b else nextIn n pc b) ∧
      flOut x fl = (if IrOpView.byte0 x.1 = 16 then fl ||| 2 else if IrOpView.byte0 x.1 = 17 then fl ||| 5 else fl) := by
  unfold leadOut barrOut flOut
  dsimp only
  refine ⟨⟨?_, fun _ g => absurd g ?_⟩, ?_, ?_, ?_⟩ <;> rcases h with h | h | h <;> rw [h] <;> first | decide | rfl

theorem out_in (h1 : 10 ≤ IrOpView.byte0 x.1) (h2 : IrOpView.byte0 x.1 ≤ 15) (h3 : tgtOf pc x < n) (h4 : opcT T (tgtOf pc x).toNat ≠ 0) :
    StepOk perm T n pc x ∧ leadOut n pc x l = nextIn n pc (setU32 l (tgtOf pc x)) ∧ barrOut n pc x b = setU32 b (tgtOf pc x) ∧
      flOut x fl = (if IrOpView.byte0 x.1 = 15 then fl ||| 1 else fl) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := u8_all (P := fun t => 10 ≤ t → t ≤ 15 → t ≤ 18 ∧ ¬ t < 10 ∧ ¬ t ≥ 16 ∧ t ≠ 18 ∧ t ≠ 16 ∧ t ≠ 17) (by decide +kernel) _ h1 h2
  unfold leadOut barrOut flOut
  dsimp only
  rw [ite_eq_right g2, ite_eq_right g3, ite_eq_right g2, ite_eq_right g4, ite_eq_right g3, ite_eq_left h3, ite_eq_left h3, ite_eq_right g5, ite_eq_right g6]
  exact ⟨⟨g1, fun _ _ => .inl ⟨h3, h4⟩⟩, rfl, rfl, rfl⟩

theorem out_off (h : IrOpView.byte0 x.1 = 15) (h3 : ¬ tgtOf pc x < n) (hp : perm = true) :
    StepOk perm T n pc x ∧ leadOut n pc x l = nextIn n pc l ∧ barrOut n pc x b = b ∧ flOut x fl = fl ||| 1 := by
  refine ⟨⟨by rw [h]; decide, fun _ _ => .inr ⟨h3, h, hp⟩⟩, ?_, ?_, ?_⟩
  · unfold leadOut; dsimp only; rw [h, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right h3]
  · unfold barrOut; dsimp only; rw [h, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right h3]
  · unfold flOut; dsimp only; rw [h, ite_eq_left rfl]
end

theorem ite_or {α : Type} {c : Prop} [Decidable c] {a b r : α} (h : (if c then a else b) = r) : (c ∧ a = r) ∨ (¬ c ∧ b = r) := by
  by_cases hc : c
  · exact .inl ⟨hc, by rw [← h, ite_eq_left hc]⟩
  · exact .inr ⟨hc, by rw [← h, ite_eq_right hc]⟩

/-- **One step of the first walk**, with the calls resolved: the instruction at `pc` is let pass, its slot decides the marks, and the walk goes on behind it. -/
theorem mark_step {ver : Version} {reg funcs : ByteArray} {hg} {n : UInt32} {hn : n.toNat < 2 ^ 27} {pc fl : UInt32} {T lead barr : ByteArray} {ht : T.size = 8 * n.toNat} {r : Marks}
    (hlt : pc < n) (h : mark ver true reg funcs (Trjitt.Backend.X64Lazy.classes ver) hg n hn pc fl T lead barr ht = r) (hr : r.fine = true) :
    let x := slot0 ver T n.toNat pc.toNat
    Acc ver T n.toNat pc.toNat (opcT T pc.toNat) (regsT T pc.toNat &&& 15) (regsT T pc.toNat ▷ 4) (offT T pc.toNat) (immT T pc.toNat) ∧
    StepOk ver.staticSyscalls T n pc x ∧
    mark ver true reg funcs (Trjitt.Backend.X64Lazy.classes ver) hg n hn (pc + (if cls ver (opcT T pc.toNat) = 8 then 2 else 1)) (flOut x fl) T (leadOut n pc x lead)
      (barrOut n pc x barr) ht = r := by
  have here : In T n pc := ⟨hlt, hn, ht⟩
  have hpc := here.pos.2.2
  have p1 : (pc + 1).toNat = pc.toNat + 1 := u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega)
  rw [mark, dite_eq_left hlt] at h
  dsimp only at h
  obtain ⟨w1, w2, w3, w4⟩ := word_parts here.pos.2.1
  simp only [opcAt_eq here, regsAt_eq here, wordAt_eq here, opc_get here ver hg, w1, w2, w3, w4, ↓reduceIte, beq_self_eq_true] at h
  have halfOp : pc + 1 < n → byteAt T ((pc + 1) ◁ 3) = opcT T (pc.toNat + 1) := fun hq => by rw [byteAt_text hq hn ht, p1]
  have tgtOp : ∀ q, q < n → byteAt T (q ◁ 3) = opcT T q.toNat := fun q hq => byteAt_text hq hn ht
  dsimp only
  rw [slot0_eq]
  have e1 : pc.toNat.toUInt32 = pc := by simp
  have e2 : n.toNat.toUInt32 = n := by simp
  rw [e1, e2]
  have tags := @slot_tag ver (opcT T pc.toNat) (regsT T pc.toNat &&& 15) (regsT T pc.toNat ▷ 4) (offT T pc.toNat) (immT T pc.toNat) (immT T (pc.toNat + 1)) n
    (pc + 1 + immT T pc.toNat)
  have ok := cls_ok ver (opcT T pc.toNat)
  have h7op : opcT T pc.toNat = 7 → cls ver (opcT T pc.toNat) = 5 := fun e => by rw [e]; cases ver <;> decide +kernel
  generalize immT T (pc.toNat + 1) = imm' at *
  generalize opcT T pc.toNat = opc at *
  generalize regsT T pc.toNat = regs at *
  generalize offT T pc.toNat = off at *
  generalize immT T pc.toNat = imm at *
  have hregs : regs < 0xb0 ↔ regs ▷ 4 ≤ 10 := by
    have := nibble_ge regs
    constructor
    · intro h; exact UInt8.not_lt.mp fun g => UInt8.not_le.mpr h (this.mpr g)
    · intro h; exact UInt8.not_le.mp fun g => UInt8.not_lt.mpr h (this.mp g)
  have hregs9 : regs < 0xa0 ↔ regs ▷ 4 < 10 := nibble_lt regs
  generalize hX : slotW ver opc (regs &&& 15) (regs ▷ 4) off imm imm' n (pc + 1 + imm) = X at *
  have fin : ∀ {len fl' : UInt32} {lead' barr' : ByteArray}, Acc ver T n.toNat pc.toNat opc (regs &&& 15) (regs ▷ 4) off imm →
      StepOk ver.staticSyscalls T n pc X ∧ leadOut n pc X lead = lead' ∧ barrOut n pc X barr = barr' ∧ flOut X fl = fl' →
      (if cls ver opc = 8 then 2 else 1) = len →
      mark ver true reg funcs (Trjitt.Backend.X64Lazy.classes ver) hg n hn (pc + len) fl' T lead' barr' ht = r →
      Acc ver T n.toNat pc.toNat opc (regs &&& 15) (regs ▷ 4) off imm ∧ StepOk ver.staticSyscalls T n pc X ∧
        mark ver true reg funcs (Trjitt.Backend.X64Lazy.classes ver) hg n hn (pc + (if cls ver opc = 8 then 2 else 1)) (flOut X fl) T (leadOut n pc X lead) (barrOut n pc X barr) ht = r :=
    fun {len fl' lead' barr'} a s e m => by
      obtain ⟨s1, s2, s3, s4⟩ := s
      rw [e, s2, s3, s4]; exact ⟨a, s1, m⟩
  have bad : ∀ {P : Prop} {t l b : ByteArray} {st f : UInt32}, (⟨t, l, b, st, f, false⟩ : Marks) = r → P := fun {P t l b st f} e => by
    rw [← e] at hr; exact absurd hr Bool.false_ne_true
  -- the instruction of class `k`, whose other conditions are void
  have acc : ∀ k, cls ver opc = k → k ≠ 0 → regs ▷ 4 ≤ 10 → (regs &&& 15 < 10 ∨ (regs &&& 15 = 10 ∧ (k = 6 ∨ (opc = 0x07 ∧ ver.manualStackFrameBump = true ∧ imm &&& 63 = 0)))) →
      (k = 1 → ver.staticSyscalls = false → regs ▷ 4 = 1 → pc + 1 + imm < n) →
      (k = 2 → (if ver.callxUsesDst then true else if ver.callxUsesSrc then decide (regs ▷ 4 < 10) else decide (imm < 10)) = true) →
      (k = 3 → imm ≠ 0) → (k = 4 → imm = 16 ∨ imm = 32 ∨ imm = 64) → (k = 9 → imm < 32) → (k = 10 → imm < 64) →
      (k = 7 → 0 ≤ (pc.toNat : Int) + 1 + (Int16.ofUInt16 off).toInt ∧ (pc.toNat : Int) + 1 + (Int16.ofUInt16 off).toInt < n.toNat) →
      (k = 8 → pc.toNat + 1 < n.toNat ∧ opcT T (pc.toNat + 1) = 0) → Acc ver T n.toNat pc.toNat opc (regs &&& 15) (regs ▷ 4) off imm :=
    fun k hk h0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
      subst hk
      exact ⟨h0, a1, a2, fun g1 g2 g3 => by rw [e1, e2]; exact a3 g1 g2 g3, a4, a5, a6, a7, a8, a9, a10⟩
  obtain ⟨t1, t7, t11, t8, t2, tc⟩ := tags fun e => by
    -- an endian word has one of the three widths, or the walk stops
    rw [e] at h
    by_cases hr1 : regs ≥ 0xb0
    · simp only [hr1, show ¬ regs < 0xb0 from UInt8.not_lt.mpr hr1, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, show ((4 : UInt8) == 7) = false by decide,
        show ((4 : UInt8) == 1) = false by decide] at h
      exact bad h
    · by_cases hd : regs &&& 15 ≥ 10
      · have h7 : (opc == 7) = false := beq_eq_false_iff_ne.mpr fun g => absurd (e.symm.trans (h7op g)) (by decide)
        simp only [hr1, hd, show ¬ regs &&& 15 < 10 from UInt8.not_lt.mpr hd, h7, decide_false, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          show ((4 : UInt8) == 7) = false by decide, show ((4 : UInt8) == 1) = false by decide, show ((4 : UInt8) == 6) = false by decide] at h
        exact bad h
      · simp only [hr1, hd, decide_false, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          show ¬ ((4 : UInt8) - 5 < 2) by decide, show ((4 : UInt8) == 7) = false by decide, show ((4 : UInt8) == 1) = false by decide, show ((4 : UInt8) == 8) = false by decide,
          show ((4 : UInt8) == 11) = false by decide, show ((4 : UInt8) == 2) = false by decide, show ((4 : UInt8) == 9) = false by decide, show ((4 : UInt8) == 10) = false by decide,
          show ((4 : UInt8) == 3) = false by decide, show ((4 : UInt8) == 4) = true by decide] at h
        split at h
        · rename_i g; simpa only [Bool.or_eq_true, beq_iff_eq, or_assoc] using g
        · exact bad h
  have no : ∀ {P : Prop} {a b : UInt8}, a ≠ b → a = b → P := fun h g => absurd g h
  have low : ∀ {k : UInt8}, cls ver opc = k → (k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 9 ∨ k = 10) → IrOpView.byte0 X.1 ≤ 9 := fun e g => (t1 (e ▸ g)).1
  rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
  · -- 5 and 6: nothing but registers to check
    rename_i g
    simp only [Bool.and_eq_true, decide_eq_true_eq] at g
    obtain ⟨⟨g1, g2⟩, g3⟩ := g
    rcases u8_all (P := fun k => k - 5 < 2 → k = 5 ∨ k = 6) (by decide +kernel) _ g1 with e | e
    · exact fin (acc 5 e (by decide) (hregs.mp g3) (.inl g2) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)))
        (out_low _ _ _ (low e (by decide))) (by rw [e]; rfl) h
    · exact fin (acc 6 e (by decide) (hregs.mp g3) (.inl g2) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)))
        (out_low _ _ _ (low e (by decide))) (by rw [e]; rfl) h
  rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
  · -- 7: a branch
    rename_i e; have e := beq_iff_eq.mp e
    rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
    · rename_i g
      simp only [Bool.and_eq_true, decide_eq_true_eq] at g
      obtain ⟨⟨g1, g2⟩, g3⟩ := g
      rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
      · exact bad h
      · rename_i z
        obtain ⟨b1, b2, b3⟩ := t7 e
        have hT : tgtOf pc X = branchTo pc (Int16.ofUInt16 off) := by
          unfold tgtOf
          rw [ite_eq_right (by rw [beq_iff_eq]; exact u8_all (P := fun t => t ≤ 14 → ¬ t = 15) (by decide +kernel) _ b2), b3]
        have hb := branchTo_lt hn hpc g3
        have hz : opcT T (tgtOf pc X).toNat ≠ 0 := by
          rw [hT]; exact fun g => z (beq_iff_eq.mpr ((tgtOp _ g3).trans g))
        have o := out_in (perm := ver.staticSyscalls) lead barr fl b1 (u8_all (P := fun t => t ≤ 14 → t ≤ 15) (by decide +kernel) _ b2) (by rw [hT]; exact g3) hz
        rw [hT, ite_eq_right (u8_all (P := fun t => t ≤ 14 → ¬ t = 15) (by decide +kernel) _ b2)] at o
        exact fin (acc 7 e (by decide) (hregs.mp g2) (.inl g1) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide))
          (fun _ => ⟨hb.1, hb.2.1⟩) (no (by decide))) o (by rw [e]; rfl) h
    · exact bad h
  rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
  · -- 1: a call
    rename_i e; have e := beq_iff_eq.mp e
    have tc := tc e
    have ac := fun (g1 : regs &&& 15 < 10) (g2 : regs < 0xb0) (g3 : ver.staticSyscalls = false → regs ▷ 4 = 1 → pc + 1 + imm < n) =>
      acc 1 e (by decide) (hregs.mp g2) (.inl g1) (fun _ => g3) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide))
    have st : ver.staticSyscalls = (ver == .v3) := by cases ver <;> rfl
    have hT : IrOpView.byte0 X.1 = 15 → tgtOf pc X = IrOpView.word0 X.2 := fun g => by unfold tgtOf; rw [g]; rfl
    have inside : regs ▷ 4 = 1 → pc + 1 + imm < n → ¬ (byteAt T ((pc + 1 + imm) ◁ 3) == 0) = true →
        StepOk ver.staticSyscalls T n pc X ∧ leadOut n pc X lead = nextIn n pc (setU32 lead (pc + 1 + imm)) ∧ barrOut n pc X barr = setU32 barr (pc + 1 + imm) ∧ flOut X fl = fl ||| 1 :=
      fun g1 g2 g3 => by
        rw [g1] at tc
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, g2, decide_true, Bool.and_self] at tc
        have hT := (hT tc.1).trans tc.2
        have o := out_in (perm := ver.staticSyscalls) lead barr fl (by rw [tc.1]; decide) (by rw [tc.1]; decide) (by rw [hT]; exact g2)
          (by rw [hT, ← tgtOp _ g2]; exact fun g => g3 (beq_iff_eq.mpr g))
        rw [hT, ite_eq_left tc.1] at o
        exact o
    have syscall : ¬ (regs ▷ 4 == 1 || (regs ▷ 4 != 0 && ver == .v3)) = true →
        StepOk ver.staticSyscalls T n pc X ∧ leadOut n pc X lead = nextIn n pc lead ∧ barrOut n pc X barr = nextIn n pc barr ∧ flOut X fl = fl ||| 2 := fun g => by
      rw [ite_eq_right g] at tc
      have o := out_high (perm := ver.staticSyscalls) (T := T) (n := n) (pc := pc) lead barr fl (.inl tc)
      rw [tc, ite_eq_right (by decide), ite_eq_left rfl] at o
      exact o
    rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
    · rename_i hv
      rw [st] at hv
      rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
      · rename_i g
        simp only [Bool.and_eq_true, decide_eq_true_eq] at g
        have ac := ac g.1 g.2 (fun g => by rw [st, hv] at g; exact absurd g (by decide))
        rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
        · rename_i g1; have g1 := beq_iff_eq.mp g1
          rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
          · rename_i g2
            rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
            · exact bad h
            · rename_i g3; exact fin ac (inside g1 g2 g3) (by rw [e]; rfl) h
          · rename_i g2
            rw [g1] at tc
            simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, g2, decide_false, Bool.and_false, Bool.false_eq_true] at tc
            exact fin ac (out_off _ _ _ tc.1 (by rw [(hT tc.1).trans tc.2]; exact UInt32.lt_irrefl _) (st.trans hv)) (by rw [e]; rfl) h
        · rename_i g1
          have g1' : (regs ▷ 4 == 1) = false := by simpa using g1
          rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
          · rename_i g2; have g2 := beq_iff_eq.mp g2
            exact fin ac (syscall (by rw [g2]; cases ver <;> decide)) (by rw [e]; rfl) h
          · rename_i g2
            have g2' : (regs ▷ 4 != 0) = true := by simpa using g2
            simp only [g1', g2', hv, Bool.false_or, Bool.true_and, Bool.false_and, ↓reduceIte, Bool.false_eq_true] at tc
            exact fin ac (out_off _ _ _ tc.1 (by rw [(hT tc.1).trans tc.2]; exact UInt32.lt_irrefl _) (st.trans hv)) (by rw [e]; rfl) h
      · exact bad h
    · rename_i hv
      have hv : ver.staticSyscalls = false := by simpa using hv
      rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
      · rename_i g
        simp only [Bool.and_eq_true, decide_eq_true_eq] at g
        rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
        · rename_i g1; have g1 := beq_iff_eq.mp g1
          rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
          · rename_i g2
            rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
            · exact bad h
            · rename_i g3; exact fin (ac g.1 g.2 fun _ _ => g2) (inside g1 g2 g3) (by rw [e]; rfl) h
          · exact bad h
        · rename_i g1
          have g1' : (regs ▷ 4 == 1) = false := by simpa using g1
          exact fin (ac g.1 g.2 fun _ g => absurd (beq_iff_eq.mpr g) g1) (syscall (by rw [g1', ← st, hv, Bool.and_false]; decide)) (by rw [e]; rfl) h
      · exact bad h
  rename_i n56 n7 n1
  rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
  · exact bad h
  rename_i g2
  have g2 : regs < 0xb0 := UInt8.not_le.mp g2
  rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
  · -- r10 as the base of a store, or moved by hand
    rename_i g1
    rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
    · rename_i g
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at g
      obtain ⟨g3, g4⟩ := g
      rcases g4 with e | ⟨⟨g4, g5⟩, g6⟩
      · exact fin (acc 6 e (by decide) (hregs.mp g2) (.inr ⟨g3, .inl rfl⟩) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)))
          (out_low _ _ _ (low e (by decide))) (by rw [e]; rfl) h
      · have e := h7op g4
        exact fin (acc 5 e (by decide) (hregs.mp g2) (.inr ⟨g3, .inr ⟨g4, g5, g6⟩⟩) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)))
          (out_low _ _ _ (low e (by decide))) (by rw [e]; rfl) h
    · exact bad h
  rename_i g1
  have g1 : regs &&& 15 < 10 := UInt8.not_le.mp g1
  rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
  · -- 8: a wide constant
    rename_i e; have e := beq_iff_eq.mp e
    rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
    · rename_i g3
      rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
      · rename_i g4
        rw [halfOp g3] at g4
        have g3' := UInt32.lt_iff_toNat_lt.mp g3
        rw [p1] at g3'
        exact fin (acc 8 e (by decide) (hregs.mp g2) (.inl g1) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide))
          (fun _ => ⟨g3', beq_iff_eq.mp g4⟩)) (out_low _ _ _ (by rw [t8 e]; decide)) (by rw [e]; rfl) h
      · exact bad h
    · exact bad h
  rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
  · -- 11: exit
    rename_i e; have e := beq_iff_eq.mp e
    have o := out_high (perm := ver.staticSyscalls) (T := T) (n := n) (pc := pc) lead barr fl (.inr (.inr (t11 e)))
    rw [t11 e, ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide)] at o
    exact fin (acc 11 e (by decide) (hregs.mp g2) (.inl g1) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)))
      o (by rw [e]; rfl) h
  rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
  · -- 2: an indirect call
    rename_i e; have e := beq_iff_eq.mp e
    rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
    · rename_i g
      have o := out_high (perm := ver.staticSyscalls) (T := T) (n := n) (pc := pc) lead barr fl (.inr (.inl (t2 e)))
      rw [t2 e, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at o
      simp only [hregs9] at g
      exact fin (acc 2 e (by decide) (hregs.mp g2) (.inl g1) (no (by decide)) (fun _ => g) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)))
        o (by rw [e]; rfl) h
    · exact bad h
  rcases ite_or h with ⟨_, h⟩ | ⟨_, h⟩
  · -- the shifts, a constant divisor, a byte swap
    rename_i g
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at g
    rcases g with ((⟨e, g⟩ | ⟨e, g⟩) | ⟨e, g⟩) | ⟨e, g⟩
    · exact fin (acc 9 e (by decide) (hregs.mp g2) (.inl g1) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (fun _ => g) (no (by decide)) (no (by decide)) (no (by decide)))
        (out_low _ _ _ (low e (by decide))) (by rw [e]; rfl) h
    · exact fin (acc 10 e (by decide) (hregs.mp g2) (.inl g1) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (fun _ => g) (no (by decide)) (no (by decide)))
        (out_low _ _ _ (low e (by decide))) (by rw [e]; rfl) h
    · exact fin (acc 3 e (by decide) (hregs.mp g2) (.inl g1) (no (by decide)) (no (by decide)) (fun _ => g) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)))
        (out_low _ _ _ (low e (by decide))) (by rw [e]; rfl) h
    · exact fin (acc 4 e (by decide) (hregs.mp g2) (.inl g1) (no (by decide)) (no (by decide)) (no (by decide)) (fun _ => or_assoc.mp g) (no (by decide)) (no (by decide)) (no (by decide)) (no (by decide)))
        (out_low _ _ _ (low e (by decide))) (by rw [e]; rfl) h
  · exact bad h

#trjitt_verify_axioms mark_step
end Trjitt.Ir.QuickFront.Text
