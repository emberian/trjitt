import Trjitt.Ir.QuickFrontFuse

/-! # The macro at a slot, in `lower` and in main's matcher -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor QuickMacroFusion

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

def MacKind (k : UInt8) : Prop := k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 11

/-- The macro `op` of `sp` slots at `q` is written as `mac` and `macroHi`. -/
structure MacOk (T lead : ByteArray) (n q : Nat) (op : IrOpView) (sp : Nat) (mac : UInt64) : Prop where
  enc  : op.encodeSlot = (mac, macroHi T q.toUInt32 mac)
  form : ∃ k sp' s, MacKind k ∧ (sp' = 2 ∨ sp' = 3) ∧ sp = sp'.toNat ∧ s ≤ 10 ∧ mac = macWord k sp' (regsT T q &&& 15) s
  tail : ∀ r, q < r → r < q + sp → r < n ∧ (⟨n, lead⟩ : BitSet).test r = false ∧ regsT T r &&& 15 = regsT T q &&& 15 ∧
    (opcT T r = 0x07 ∨ opcT T r = 0x67 ∨ opcT T r = 0x77 ∨ opcT T r = 0xc7 ∨ opcT T r = 0x57)

/-- The macro that `lower` finds at `q`, or 0. -/
def macAt (T lead : ByteArray) (n q : Nat) : UInt64 :=
  if decide (q + 1 < n) && (opcT T q != 0xbf || opcT T (q + 1) &&& 0x8F == 7) && regsT T (q + 1) &&& 15 == regsT T q &&& 15 && !(⟨n, lead⟩ : BitSet).test (q + 1) then
    macroLo T lead n.toUInt32 q.toUInt32 (wordAt T q.toUInt32) (wordAt T (q + 1).toUInt32) else 0

theorem macroHi_eq {T : ByteArray} {n q : Nat} (hT : T.size = 8 * n) (hn : n < 2 ^ 25) {k sp : UInt8} (hk : MacKind k) (hsp : sp = 2 ∨ sp = 3) {d s : UInt8}
    (hd : d ≤ 10) (hs : s ≤ 10) (hq : q + sp.toNat ≤ n) :
    macroHi T q.toUInt32 (macWord k sp d s) =
      if k == 11 then (immT T (q + sp.toNat - 1)).toUInt64
      else if k == 9 then (immT T (q + sp.toNat - 2)).toUInt64 ||| ((maskWidth (immT T (q + sp.toNat - 1))).toUInt64 ◁ 32)
      else (zextWidth (immT T (q + sp.toNat - 1))).toUInt64 := by
  obtain ⟨_, h1, h2, _, _⟩ := mac_read true hk hsp hd hs
  have hs2 : 2 ≤ sp.toNat ∧ sp.toNat ≤ 3 := by rcases hsp with rfl | rfl <;> decide
  have hl : q.toUInt32 + (sp.toUInt32 - 1) = (q + sp.toNat - 1).toUInt32 := UInt32.toNat_inj.mp (by
    have e : (sp.toUInt32 - 1).toNat = sp.toNat - 1 := by rcases hsp with rfl | rfl <;> rfl
    rw [UInt32.toNat_add, e, toUInt32_toNat (by omega), toUInt32_toNat (by omega)]; omega)
  have hl2 : (q + sp.toNat - 1).toUInt32 - 1 = (q + sp.toNat - 2).toUInt32 := UInt32.toNat_inj.mp (by
    rw [UInt32.toNat_sub, toUInt32_toNat (by omega), toUInt32_toNat (by omega), show (1 : UInt32).toNat = 1 from rfl]; omega)
  obtain ⟨_, _, _, a⟩ := word_fields T (q + sp.toNat - 1) (by omega) (by omega)
  obtain ⟨_, _, _, b⟩ := word_fields T (q + sp.toNat - 2) (by omega) (by omega)
  unfold macroHi
  dsimp only
  rw [h1, h2, hl, hl2, a, b, UInt32.toUInt32_toUInt64]

section
variable {ver : Version} {T lead : ByteArray} {n q : Nat} {p : PackedIrProg} {barr : BitSet}

local notation "opc" => opcT T q
local notation "dst" => (regsT T q &&& 15)
local notation "src" => (regsT T q ▷ 4)

/-- What the two sides know of the program. -/
structure Near (ver : Version) (T lead : ByteArray) (n q : Nat) (p : PackedIrProg) (barr : BitSet) : Prop where
  num   : p.numSlots = n
  size  : T.size = 8 * n
  small : n < 2 ^ 25
  slot  : ∀ r, q ≤ r → r < n → p.getSlot r = op0 ver T n r
  free  : ∀ r, q < r → r < n → interiorFree p barr r = !(⟨n, lead⟩ : BitSet).test r
  entry : ∀ r < n, opcT T r ≠ 0 → entryOf ver (opcT T r) ≠ 0

/-- The macro of a pair: `a` shifts by a constant, and `a + 1` is the last slot. -/
theorem pair_ok (N : Near ver T lead n q p barr) {a : Nat} (ha : a = q ∨ a = q + 1) (hd : dst < 10) {s : UInt8} (hs : s ≤ 10) (h1 : a + 1 < n)
    (hda : regsT T a &&& 15 = dst) (hdb : regsT T (a + 1) &&& 15 = dst)
    (hfa : a = q ∨ (⟨n, lead⟩ : BitSet).test a = false) (hfb : (⟨n, lead⟩ : BitSet).test (a + 1) = false) (hopa : opcT T a = 0x67 ∨ opcT T a = 0x77)
    {sp : UInt8} (hsp : sp.toNat = a + 2 - q) (hsp' : sp = 2 ∨ sp = 3) :
    (opcT T a = 0x67 → opcT T (a + 1) = 0x77 → (immT T a == immT T (a + 1) && (immT T a == 32 || immT T a == 48 || immT T a == 56)) = true →
      MacOk T lead n q (.macroOp .zextShift64 sp sp sp dst s 0 0 (if immT T a == 56 then 8 else if immT T a == 48 then 16 else 32) 0) sp.toNat (macWord 7 sp dst s)) ∧
    (opcT T a = 0x67 → opcT T (a + 1) = 0xc7 → (immT T a == immT T (a + 1) && (immT T a == 32 || immT T a == 48 || immT T a == 56)) = true →
      MacOk T lead n q (.macroOp .sextShift64 sp sp sp dst s 0 0 (if immT T a == 56 then 8 else if immT T a == 48 then 16 else 32) 0) sp.toNat (macWord 8 sp dst s)) ∧
    (opcT T a = 0x77 → opcT T (a + 1) = 0x57 → MacOk T lead n q (.macroOp .ubfx64 sp sp sp dst s 0 0 (immT T a) (maskWidthU32 (immT T (a + 1)))) sp.toNat (macWord 9 sp dst s)) := by
  have hd' : dst ≤ 10 := UInt8.le_iff_toNat_le.mpr (by have := UInt8.lt_iff_toNat_lt.mp hd; have e : (10 : UInt8).toNat = 10 := rfl; omega)
  have tail : ∀ {o : UInt8}, opcT T (a + 1) = o → (o = 0x77 ∨ o = 0xc7 ∨ o = 0x57) → ∀ r, q < r → r < q + sp.toNat →
      r < n ∧ (⟨n, lead⟩ : BitSet).test r = false ∧ regsT T r &&& 15 = dst ∧ (opcT T r = 0x07 ∨ opcT T r = 0x67 ∨ opcT T r = 0x77 ∨ opcT T r = 0xc7 ∨ opcT T r = 0x57) := by
    intro o ho hoo r h2 h3
    have : r = a + 1 ∨ (r = a ∧ a ≠ q) := by omega
    rcases this with rfl | ⟨rfl, hne⟩
    · refine ⟨h1, hfb, hdb, ?_⟩
      rw [ho]; rcases hoo with rfl | rfl | rfl <;> simp
    · refine ⟨by omega, hfa.resolve_left hne, hda, ?_⟩
      rcases hopa with h | h <;> rw [h] <;> simp
  have e1 : q + sp.toNat - 1 = a + 1 := by omega
  have e2 : q + sp.toNat - 2 = a := by omega
  have hh := fun {k} (hk : MacKind k) => macroHi_eq (T := T) N.size N.small hk hsp' hd' hs (q := q) (by omega)
  simp only [e1, e2] at hh
  have enc := fun a0 a1 => (mac_encode dst s a0 a1).2 sp hsp'
  have wide : (immT T a == immT T (a + 1) && (immT T a == 32 || immT T a == 48 || immT T a == 56)) = true →
      IrOpView.packHi (if immT T a == 56 then 8 else if immT T a == 48 then 16 else 32) 0 = (zextWidth (immT T (a + 1))).toUInt64 := by
    intro h
    rw [Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1, zext_val h.2, hi_word]
  refine ⟨fun _ ho hw => ⟨?_, ⟨7, sp, s, .inl rfl, hsp', rfl, hs, rfl⟩, tail ho (.inl rfl)⟩, fun _ ho hw => ⟨?_, ⟨8, sp, s, .inr (.inl rfl), hsp', rfl, hs, rfl⟩, tail ho (.inr (.inl rfl))⟩,
    fun _ ho => ⟨?_, ⟨9, sp, s, .inr (.inr (.inl rfl)), hsp', rfl, hs, rfl⟩, tail ho (.inr (.inr rfl))⟩⟩
  · rw [(enc _ _).1, hh (.inl rfl), wide hw]; rfl
  · rw [(enc _ _).2.1, hh (.inr (.inl rfl)), wide hw]; rfl
  · rw [(enc _ _).2.2, hh (.inr (.inr (.inl rfl))), ← maskWidth_eq]; rfl

/-- What `match_eq` says of the two sides. -/
def Agree (T lead : ByteArray) (n q : Nat) (x : Option (IrOpView × Nat)) (mac : UInt64) : Prop :=
  match x with
  | none => mac = 0
  | some (op, sp) => MacOk T lead n q op sp mac

theorem agree_if {c : Prop} [Decidable c] {x : IrOpView × Nat} {w : UInt64} (h : c → MacOk T lead n q x.1 x.2 w) :
    Agree T lead n q (if c then some x else none) (if c then w else 0) := by
  split
  · rename_i hc; exact h hc
  · exact rfl

theorem ofu (x : UInt32) : (Int32.ofUInt32 x).toUInt32 = x := rfl

/-- A pair behind `q`, as the matcher looks at its second slot `a + 1`. -/
theorem second (N : Near ver T lead n q p barr) {a : Nat} (hqa : q ≤ a) (h1 : a + 1 < n) :
    (opcT T (a + 1) = 0x07 ∧ p.getSlot (a + 1) = .alu64Imm .add (regsT T (a + 1) &&& 15) (Int32.ofUInt32 (immT T (a + 1)))) ∨
    (opcT T (a + 1) = 0x67 ∧ p.getSlot (a + 1) = .alu64Imm .lsh (regsT T (a + 1) &&& 15) (Int32.ofUInt32 (immT T (a + 1)))) ∨
    (opcT T (a + 1) = 0x77 ∧ p.getSlot (a + 1) = .alu64Imm .rsh (regsT T (a + 1) &&& 15) (Int32.ofUInt32 (immT T (a + 1)))) ∨
    (opcT T (a + 1) = 0xc7 ∧ p.getSlot (a + 1) = .alu64Imm .arsh (regsT T (a + 1) &&& 15) (Int32.ofUInt32 (immT T (a + 1)))) ∨
    (opcT T (a + 1) = 0x57 ∧ p.getSlot (a + 1) = .alu64Imm .and (regsT T (a + 1) &&& 15) (Int32.ofUInt32 (immT T (a + 1)))) ∨
    ((opcT T (a + 1) ≠ 0x07 ∧ opcT T (a + 1) ≠ 0x67 ∧ opcT T (a + 1) ≠ 0x77 ∧ opcT T (a + 1) ≠ 0xc7 ∧ opcT T (a + 1) ≠ 0x57) ∧ Dull (p.getSlot (a + 1))) := by
  rw [N.slot (a + 1) (by omega) h1]
  exact view (N.entry (a + 1) h1)

theorem mask_byte {B : UInt8} (h : B &&& 0x8F ≠ 7) : B ≠ 0x07 ∧ B ≠ 0x67 ∧ B ≠ 0x77 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact h (by decide)

@[simp] theorem agree_none : Agree T lead n q none 0 := rfl

theorem le10 {x : UInt8} (h : x < 10) : x ≤ 10 :=
  UInt8.le_iff_toNat_le.mpr (by have := UInt8.lt_iff_toNat_lt.mp h; have e : (10 : UInt8).toNat = 10 := rfl; omega)

theorem op_view {o : AluOp} (N : Near ver T lead n q p barr) (hq : q < n)
    (hA : (opc = 0x07 ∧ o = .add) ∨ (opc = 0x17 ∧ kindE ver opc = 10 ∧ o = .sub) ∨ (opc = 0x67 ∧ o = .lsh) ∨ (opc = 0x77 ∧ o = .rsh)) :
    p.getSlot q = .alu64Imm o dst (Int32.ofUInt32 (immT T q)) := by rw [N.slot q (Nat.le_refl _) hq]; exact op_imm o hA

theorem match_lsh (N : Near ver T lead n q p barr) (hq : q < n) (hd : dst < 10) (hA : opc = 0x67) : Agree T lead n q (matchQuickMacro p barr q) (macAt T lead n q) := by
  have hop := op_view (o := .lsh) N hq (.inr (.inr (.inl ⟨hA, rfl⟩)))
  have hdn : decide ((dst).toNat < 10) = true := decide_eq_true (UInt8.lt_iff_toNat_lt.mp hd)
  obtain ⟨_, _, _, _, w7, w8, _⟩ := mac_words (le10 hd) (le10 hd)
  unfold matchQuickMacro macAt
  rw [hop]
  dsimp only
  rw [N.num, hdn, Bool.true_and]
  by_cases h1 : q + 1 < n
  · rw [N.free (q + 1) (by omega) h1, decide_eq_true h1, decide_eq_true (by omega : q + 2 ≤ n), macroLo_eq N.size N.small h1, hA]
    cases hf : (⟨n, lead⟩ : BitSet).test (q + 1)
    · by_cases hdd : regsT T (q + 1) &&& 15 = dst
      · have P := pair_ok N (.inl rfl) hd (le10 hd) h1 rfl hdd (.inl rfl) hf (.inl hA) (sp := 2) (by show 2 = _; omega) (.inl rfl)
        rcases second N (Nat.le_refl _) h1 with ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨⟨_, _, hB, hB', _⟩, hv⟩
        · rw [hv, hB]; simp [shW]
        · rw [hv, hB]; simp [shW]
        · rw [hv, hB]
          simp only [shW, zext_iff, ofu, hdd, beq_self_eq_true, Bool.true_and, Bool.not_false, Bool.and_true, ↓reduceIte, w7]
          exact agree_if (P.1 hA hB)
        · rw [hv, hB]
          simp only [shW, zext_iff, ofu, hdd, beq_self_eq_true, Bool.true_and, Bool.not_false, Bool.and_true, ↓reduceIte, w8]
          exact agree_if (P.2.1 hA hB)
        · rw [hv, hB]; simp [shW]
        · generalize p.getSlot (q + 1) = o1 at hv
          simp only [shW, beq_eq_false_iff_ne.mpr hB, beq_eq_false_iff_ne.mpr hB']
          cases o1 with
          | alu64Imm o x i => obtain ⟨_, _, h3, h4, _⟩ := hv _ _ _ rfl; cases o <;> first | exact absurd rfl h3 | exact absurd rfl h4 | simp
          | _ => simp
      · rcases second N (Nat.le_refl _) h1 with ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨⟨_, _, hB, hB', _⟩, hv⟩
        iterate 5 (rw [hv]; simp [hdd])
        generalize p.getSlot (q + 1) = o1 at hv
        cases o1 with
        | alu64Imm o x i => obtain ⟨_, _, h3, h4, _⟩ := hv _ _ _ rfl; cases o <;> first | exact absurd rfl h3 | exact absurd rfl h4 | simp [hdd]
        | _ => simp [hdd]
    · simp
  · rw [decide_eq_false h1, decide_eq_false (by omega)]; simp

theorem match_rsh (N : Near ver T lead n q p barr) (hq : q < n) (hd : dst < 10) (hA : opc = 0x77) : Agree T lead n q (matchQuickMacro p barr q) (macAt T lead n q) := by
  have hop := op_view (o := .rsh) N hq (.inr (.inr (.inr ⟨hA, rfl⟩)))
  have hdn : decide ((dst).toNat < 10) = true := decide_eq_true (UInt8.lt_iff_toNat_lt.mp hd)
  obtain ⟨_, _, _, _, _, _, w9⟩ := mac_words (le10 hd) (le10 hd)
  unfold matchQuickMacro macAt
  rw [hop]
  dsimp only
  rw [N.num, hdn, Bool.true_and]
  by_cases h1 : q + 1 < n
  · rw [N.free (q + 1) (by omega) h1, decide_eq_true h1, decide_eq_true (by omega : q + 2 ≤ n), macroLo_eq N.size N.small h1, hA]
    simp only [ofu, ← lsb_iff]
    cases hf : (⟨n, lead⟩ : BitSet).test (q + 1)
    · by_cases hl : decide (immT T q - 1 < 63) = true
      · by_cases hdd : regsT T (q + 1) &&& 15 = dst
        · have P := pair_ok N (.inl rfl) hd (le10 hd) h1 rfl hdd (.inl rfl) hf (.inr hA) (sp := 2) (by show 2 = _; omega) (.inl rfl)
          rcases second N (Nat.le_refl _) h1 with ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨⟨_, _, _, _, hB⟩, hv⟩
          iterate 4 (rw [hv, hB]; simp [fdW])
          · rw [hv, hB]
            simp only [fdW, maskWidth_eq, ofu, hdd, hl, beq_self_eq_true, Bool.true_and, Bool.not_false, Bool.and_true, ↓reduceIte, w9]
            exact agree_if fun _ => P.2.2 hA hB
          · generalize p.getSlot (q + 1) = o1 at hv
            simp only [fdW, beq_eq_false_iff_ne.mpr hB]
            cases o1 with
            | alu64Imm o x i => obtain ⟨_, _, _, _, h5⟩ := hv _ _ _ rfl; cases o <;> first | exact absurd rfl h5 | simp
            | _ => simp
        · rcases second N (Nat.le_refl _) h1 with ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨⟨_, _, _, _, hB⟩, hv⟩
          iterate 5 (rw [hv]; simp [hdd])
          generalize p.getSlot (q + 1) = o1 at hv
          cases o1 with
          | alu64Imm o x i => obtain ⟨_, _, _, _, h5⟩ := hv _ _ _ rfl; cases o <;> first | exact absurd rfl h5 | simp [hdd]
          | _ => simp [hdd]
      · simp only [fdW, Bool.eq_false_iff.mpr hl]; simp
    · simp
  · rw [decide_eq_false h1, decide_eq_false (by omega)]; simp

end
end Trjitt.Ir.QuickFront.Fuse
