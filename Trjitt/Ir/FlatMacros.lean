-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatMacroPick7
import Trjitt.Ir.FlatMacroRun

/-! # The macro walk applies rules of main from left to right -/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab Trjitt.Ir.IrOpView

/-! ## Block starts -/

theorem clearBit_eq (n : Nat) (t : ByteArray) (i : UInt32) : (⟨n, clearBit t i⟩ : BitSet) = (⟨n, t⟩ : BitSet).clear i.toNat := by
  have h8 : (i &&& 7).toUInt8 = (i.toNat % 8).toUInt8 := by
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, SlabCursor.u32_and7]
    exact (UInt8.toNat_ofNat').symm
  have hu : ∀ (j : USize) (v : UInt8) (h : j.toNat < t.size), t.uset j v h = t.set! j.toNat v := fun j v h => by
    show (⟨t.data.set j.toNat v h⟩ : ByteArray) = ⟨t.data.setIfInBounds j.toNat v⟩
    unfold Array.setIfInBounds
    exact congrArg ByteArray.mk (dite_eq_left h).symm
  have hk : (ShiftRight.shiftRight i (3 : UInt32)).toNat = i.toNat / 8 := SlabCursor.u32_shr3 i
  unfold clearBit w8 r8 BitSet.clear
  dsimp only
  simp only [SlabCursor.uget_eq_get!, SlabCursor.u32_toUSize_toNat, hk, h8, hu]
  split
  · rfl
  · rfl

theorem clearSpan_eq (n : Nat) {entry pc : UInt32} : ∀ (k : Nat) (m : UInt32) (t : ByteArray), m.toNat = k → pc.toNat + k < 2 ^ 32 →
    (⟨n, clearSpan entry pc m t⟩ : BitSet) = clearLeadersSpan entry.toNat ⟨n, t⟩ pc.toNat k
  | 0, m, t, hm, _ => by
    have : m = 0 := UInt32.toNat_inj.mp hm
    subst this; unfold clearSpan; rfl
  | k + 1, m, t, hm, hp => by
    have h0 : m ≠ 0 := fun e => by rw [e] at hm; exact absurd hm (by show ¬ (0 = k + 1); omega)
    have h1 : (m - 1).toNat = k := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by show 1 ≤ _; omega))]; show m.toNat - 1 = k; omega
    have ha : (pc + m).toNat = pc.toNat + k + 1 := by rw [SlabCursor.u32_add_toNat (by omega)]; omega
    unfold clearSpan clearLeadersSpan
    rw [dite_eq_right h0, clearSpan_eq n k _ _ h1 (by omega)]
    congr 1
    by_cases e : pc + m = entry
    · have e' : pc.toNat + k + 1 = entry.toNat := by rw [← ha, e]
      simp [e, e']
    · have e' : pc.toNat + k + 1 ≠ entry.toNat := fun h => e (UInt32.toNat_inj.mp (by rw [ha, h]))
      simp only [beq_iff_eq, e, ↓reduceIte, bne_iff_ne, ne_eq, e', not_false_eq_true]
      rw [clearBit_eq, ha]

/-! ## The loop -/

theorem code_tag (op : IrOpView) : tagOf op.encodeSlot.1 ≠ 255 := by
  rw [tagOf_eq]
  cases op <;> first | decide | simp [encodeSlot]

section
variable {p : PackedIrProg} {L : ByteArray} {E : Env}

/-- `p` with other slots and other block starts. -/
abbrev swapped (p : PackedIrProg) (s lead : ByteArray) : PackedIrProg := { p with slots := s, leaders := ⟨p.numSlots, lead⟩ }

/-- Where the walk stands. -/
structure Stand (p : PackedIrProg) (L : ByteArray) (E : Env) (pc : UInt32) (s lead : ByteArray) : Prop where
  run : Run p (scanProgFlags p) (exitMask p) L (ghost p E) pc.toNat (swapped p s lead)
  raw : ∀ q, pc.toNat ≤ q → (swapped p s lead).getSlotRaw q = p.getSlotRaw q

theorem write_eq {pc : UInt32} {s lead : ByteArray} {op : IrOpView} {w hi : UInt64} (hc : op.encodeSlot = (w, hi)) (hs : s.size = 16 * p.numSlots) (hp : pc.toNat < p.numSlots)
    (hl : p.numSlots < 2 ^ 27) :
    (swapped p s lead).setSlot pc.toNat op = swapped p (w64 (w64 s (ShiftLeft.shiftLeft pc (4 : UInt32)) w) (ShiftLeft.shiftLeft pc (4 : UInt32) + 8) hi) lead := by
  have e4 : (ShiftLeft.shiftLeft pc (4 : UInt32)).toNat = 16 * pc.toNat := SlabCursor.u32_shl4_toNat (by omega)
  have e8 : (ShiftLeft.shiftLeft pc (4 : UInt32) + 8).toNat = 16 * pc.toNat + 8 := by
    rw [SlabCursor.u32_add_toNat (k := 8) (by rw [e4]; show _ + 8 < _; omega), e4]; rfl
  rw [← SlabCursor.mk_writeSlotRawSlots_eq_setSlot]
  unfold SlabCursor.writeSlotRawSlots w64
  rw [ite_eq_left (by show _ ≤ s.size; omega), hc, e4, e8]

/-- One rule: the words written, the starts cleared, and the walk behind it. -/
theorem Stand.rule {pc : UInt32} {s lead : ByteArray} {w hi : UInt64} (S : Stand p L E pc s lead) (ok : EnvOk p L E) (hsz : p.slots.size = 16 * p.numSlots) (hp : pc.toNat < p.numSlots)
    (he : p.entryPc < p.numSlots) (G : Fires p L E pc.toNat w hi) : pc < pc + spanOf w ∧ (pc + spanOf w).toNat ≤ p.numSlots ∧
    Stand p L E (pc + spanOf w) (w64 (w64 s (ShiftLeft.shiftLeft pc (4 : UInt32)) w) (ShiftLeft.shiftLeft pc (4 : UInt32) + 8) hi)
      (if clrOf E w then clearSpan p.entryPc.toUInt32 pc (spanOf w - 1) lead else lead) := by
  obtain ⟨r, hM, hc, hn, hcl, hs⟩ := G
  have hl := ok.lt
  have r1 := r.span_pos
  have r2 := r.pc_end_le
  have I := run_ok hsz S.run
  have hsz2 : s.size = 16 * p.numSlots := I.size.trans hsz
  have ea : (pc + spanOf w).toNat = pc.toNat + r.span := by rw [SlabCursor.u32_add_toNat (by omega), ← hn]
  have hout : apply (swapped p s lead) r = swapped p (w64 (w64 s (ShiftLeft.shiftLeft pc (4 : UInt32)) w) (ShiftLeft.shiftLeft pc (4 : UInt32) + 8) hi)
      (if clrOf E w then clearSpan p.entryPc.toUInt32 pc (spanOf w - 1) lead else lead) := by
    unfold apply
    rw [write_eq hc hsz2 hp hl, hcl]
    cases clrOf E w
    · rfl
    · have hk : (spanOf w - 1).toNat = r.span - 1 := by
        rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by show 1 ≤ _; omega)), hn]; rfl
      have k := clearSpan_eq p.numSlots (entry := p.entryPc.toUInt32) (pc := pc) (r.span - 1) (spanOf w - 1) lead hk (by omega)
      rw [SlabCursor.toUInt32_toNat (by omega)] at k
      simp only [↓reduceIte, swapped, k]
  refine ⟨UInt32.lt_iff_toNat_lt.mpr (by omega), by omega, ?_, fun q hq => ?_⟩
  · rw [ea, ← hout]; exact .rule r hM hs S.run
  · rw [ea] at hq
    rw [← S.raw q (by omega), ← PackedIrProg.getSlotRaw_setSlot_ne (swapped p s lead) pc.toNat q r.op2 (by omega), ← hout]
    unfold apply; split <;> rfl

theorem Stand.at_ {pc : UInt32} {s lead : ByteArray} (S : Stand p L E pc s lead) (ok : EnvOk p L E) (hsz : p.slots.size = 16 * p.numSlots) (hp : pc.toNat < p.numSlots)
    (hpl : ∀ q < p.numSlots, PlainAt p q) (hw : NoWindow p) : At p L E s pc := by
  refine ⟨ok, hpl, hp, hw, fun q h1 h2 => ?_⟩
  have hs : s.size = 16 * p.numSlots := (run_ok hsz S.run).size.trans hsz
  rw [← S.raw q h1, PackedIrProg.getSlotRaw_eq_fast]
  unfold PackedIrProg.getSlotRawFast
  dsimp only
  rw [ite_eq_left (by omega)]

theorem macros_run (ok : EnvOk p L E) (hsz : p.slots.size = 16 * p.numSlots) (he : p.entryPc < p.numSlots) (hpl : ∀ q < p.numSlots, PlainAt p q)
    (ht : ∀ q < p.numSlots, tagOf (p.getSlotRaw q).1 ≤ 27) (hw : NoWindow p) : ∀ (k : Nat) (pc : UInt32) (a : UInt64) (s lead : ByteArray), p.numSlots - pc.toNat = k → pc.toNat ≤ p.numSlots →
    a = slot s pc → Stand p L E pc s lead →
    Run p (scanProgFlags p) (exitMask p) L (ghost p E) p.numSlots (swapped p (macros E arms p.entryPc.toUInt32 pc a s lead).s (macros E arms p.entryPc.toUInt32 pc a s lead).lead) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro pc a s lead hk hle ea S
    have hl := ok.lt
    have next : ∀ {q : UInt32} {s' lead' : ByteArray}, pc < q → q.toNat ≤ p.numSlots → Stand p L E q s' lead' →
        Run p (scanProgFlags p) (exitMask p) L (ghost p E) p.numSlots (swapped p (macros E arms p.entryPc.toUInt32 q (slot s' q) s' lead').s (macros E arms p.entryPc.toUInt32 q (slot s' q) s' lead').lead) :=
      fun {q s' lead'} h1 h2 S' => ih (p.numSlots - q.toNat) (by have := UInt32.lt_iff_toNat_lt.mp h1; omega) q _ s' lead' rfl h2 rfl S'
    rw [macros]
    by_cases hp : pc < E.n
    case neg =>
      rw [dite_eq_right hp]
      have : ¬ pc.toNat < p.numSlots := fun h => hp (UInt32.lt_iff_toNat_lt.mpr (by rw [ok.nn]; exact h))
      have e : pc.toNat = p.numSlots := by omega
      rw [← e]; exact S.run
    have hp' : pc.toNat < p.numSlots := by have := UInt32.lt_iff_toNat_lt.mp hp; rwa [ok.nn] at this
    have H := S.at_ ok hsz hp' hpl hw
    rw [dite_eq_left hp]
    dsimp only
    have e1 : (pc + 1).toNat = pc.toNat + 1 := H.add (k := 1) (by decide)
    have on : Run p (scanProgFlags p) (exitMask p) L (ghost p E) p.numSlots
        (swapped p (macros E arms p.entryPc.toUInt32 (pc + 1) (slot s (pc + 1)) s lead).s (macros E arms p.entryPc.toUInt32 (pc + 1) (slot s (pc + 1)) s lead).lead) :=
      next (UInt32.lt_iff_toNat_lt.mpr (by omega)) (by omega) ⟨by rw [e1]; exact .skip hp' S.run, fun q hq => S.raw q (by omega)⟩
    generalize hi : ((ShiftRight.shiftRight a.toUInt32 (3 : UInt32) &&& 0x3E0) ||| (a.toUInt32 &&& 31)) = i
    split
    · exact on
    rename_i harm
    split
    · exact on
    rename_i hm0
    have hm0 : pick E s pc (r8 arms i).toUInt32 a (slot s (pc + 1)) ≠ 0 := by simpa using hm0
    have S0 := H.slot0
    rw [← ea] at S0
    have hta : tagOf a ≤ 27 := by
      have := ht _ hp'
      rw [← H.ahead _ (Nat.le_refl _) hp'] at this
      have e4 : (ShiftLeft.shiftLeft pc (4 : UInt32)).toNat = 16 * pc.toNat := SlabCursor.u32_shl4_toNat (by omega)
      rw [ea]; unfold slot r64; rw [e4]; exact this
    have A := arm_of S0 hta hi.symm (by simpa using harm)
    have P := pick_ok H ea rfl A rfl hm0
    generalize pick E s pc (r8 arms i).toUInt32 a (slot s (pc + 1)) = m at P hm0
    split
    · rename_i hff
      have hff : m = 0xFF := beq_iff_eq.mp hff
      rcases P with ⟨-, ⟨k1, k2⟩, G⟩ | ⟨r, -, c, -⟩
      · obtain ⟨q1, q2, S'⟩ := S.rule ok hsz hp' he G
        rw [k1] at q1 q2 S'
        rw [k2] at S'
        rw [dite_eq_left q1]
        exact next q1 q2 S'
      · exact absurd (by rw [c, hff]; show tagOf 255 = 255; decide) (code_tag r.op2)
    · rename_i hff
      rcases P with ⟨e, -⟩ | G
      · exact absurd (beq_iff_eq.mpr e) hff
      · obtain ⟨q1, q2, S'⟩ := S.rule ok hsz hp' he G
        have q1' : pc < pc + (if tagOf m == 28 then 2 else dstOf m) := q1
        rw [dite_eq_left q1']
        exact next q1 q2 S'

/-- **What the macro walk makes of a program is that program with rules of main applied.** -/
theorem macros_ok (p : PackedIrProg) (h : Plain 27 p) (hm : (scanProgFlags p).hasMacroOp = false) (hw : ∀ q < p.numSlots, ∀ ws wr b m n, p.getSlot q ≠ .checkedWindow ws wr b m n)
    (L : ByteArray) (_hs : 2 * p.numSlots ≤ L.size)
    (hk : ∀ q, q < 2 ^ 31 → liveAt L q.toUInt32 = (getSlotLive L p.numSlots q).toUInt32)
    (hl : ∀ q < p.numSlots, maskSub (slotLiveReq p (exitMask p) L q) (getSlotLive L p.numSlots q)) (E : Env) (hE : E.L = L ∧ E.n = p.numSlots.toUInt32 ∧ E.swap = p.version.swapSubImm ∧
      E.pqr = p.version.enablePqr ∧ (E.callx = true ↔ HasCallx p)) (hd : WaysIn p E.D) (hb : p.leaders.numBits = p.numSlots ∧ p.leaders.bytes.size = (p.numSlots + 7) / 8) :
    let r := macros E arms p.entryPc.toUInt32 0 (slot p.slots 0) p.slots p.leaders.bytes
    Fused p L r.s r.lead := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := hE
  have ok : EnvOk p L E := by
    refine ⟨h.lt, e2, e3, e4, ?_, hd, fun q hq => e1 ▸ hk q hq⟩
    cases hc : (scanProgFlags p).hasCallReg with
    | false =>
      cases hx : E.callx with
      | false => rfl
      | true => rw [scanProgFlags_callx (e5.mp hx)] at hc; cases hc
    | true =>
      refine e5.mpr ?_
      rcases scanFlagsLoop_callReg p _ _ _ hc with h | ⟨q, r, -, q2, q3⟩
      · cases h
      · exact ⟨q, r, by omega, q3⟩
  have start : swapped p p.slots p.leaders.bytes = p := by
    obtain ⟨hb, -⟩ := hb
    cases p with | mk v c en n s l t => cases l with | mk nb by_ => cases hb; rfl
  have R := macros_run ok h.slots h.entry h.at_ h.tags hw p.numSlots 0 (slot p.slots 0) p.slots p.leaders.bytes rfl (Nat.zero_le _) rfl
    ⟨by rw [start]; exact .start, fun q _ => by rw [start]⟩
  exact (run_ok h.slots R).fused h.slots h.entry (ghost_degs ok) hm hl
end

#trjitt_verify_axioms macros_ok

end Trjitt.Ir.FlatOptimizer
