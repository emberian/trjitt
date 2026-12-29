-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatFwdSlots

/-!
# One slot of `forward`

`Adv` says what the walk has done when it goes on to the next slot: the slot rewritten, the tables of what is known behind it, and the access recorded, if there is one.
Here the loads and stores; `FlatFwdArms2` has the other kinds.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Fwd

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.IrOpView (packLo packHi)

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

/-- What `T` and the open runs become. -/
inductive Rec (pc live live' : UInt32) (T T' : ByteArray) (op' : IrOpView) : Prop
  | none (h : T' = T) (hl : ∀ b < 11, live' &&& bitR b ≠ 0 → live &&& bitR b ≠ 0)
  | one (isOpen : Bool) (base lo bytes : UInt32) (h : T' = access T isOpen pc base lo bytes) (hb : base < 11) (ho : isOpen = true → live &&& bitR base ≠ 0)
      (hl : ∀ b < 11, live' &&& bitR b ≠ 0 → live &&& bitR b ≠ 0 ∨ b = base) (ha : IsAccess op')

/-- The slot rewritten. -/
structure Put (p : PackedIrProg) (K : VmState → Prop) (op : IrOpView) (pc : UInt32) (s s' : ByteArray) (op' : IrOpView) : Prop where
  size   : s'.size = s.size
  others : ∀ q, q ≠ pc.toNat → rawAt s' q = rawAt s q
  slot   : rawAt s' pc.toNat = op'.encodeSlot
  became : Became p K op' op

structure Adv (p : PackedIrProg) (op : IrOpView) (pc : UInt32) (c o l k : UInt64) (live : UInt32) (s F T : ByteArray) (c' o' l' k' : UInt64) (live' : UInt32) (s' F' T' : ByteArray) : Prop where
  slot  : ∃ op', Put p (Holds p c o l k F) op pc s s' op' ∧ Rec pc live live' T T' op'
  size  : F'.size = F.size
  wf    : WfF c' o' l' k' F'
  leads : Leads p op (Holds p c o l k F) (Holds p c' o' l' k' F')

/-- In front of slot `pc`. -/
structure Here (p : PackedIrProg) (nb : Nat) (C : Ctx) (op : IrOpView) (pc e : UInt32) (c o l k : UInt64) (s F : ByteArray) : Prop where
  lt   : pc < e
  low  : pc.toNat < 2 ^ 24
  room : 16 * pc.toNat + 16 ≤ s.size
  raw  : rawAt s pc.toNat = op.encodeSlot
  ctx  : CtxOf p nb C
  wf   : WfF c o l k F

section
variable {p : PackedIrProg} {nb : Nat} {C : Ctx} {op : IrOpView} {pc e : UInt32} {c o l k : UInt64} {s F : ByteArray}

theorem Here.lo (h : Here p nb C op pc e c o l k s F) : r64 s (pc <<< 4) = op.encodeSlot.1 := by
  rw [← h.raw]; show baReadU64LE s (HShiftLeft.hShiftLeft pc (4 : UInt32)).toNat = _; rw [SlabCursor.u32_shl4_toNat (Nat.lt_trans h.low (by decide))]; rfl
theorem Here.hi (h : Here p nb C op pc e c o l k s F) : r64 s ((pc <<< 4) + 8) = op.encodeSlot.2 := by
  have := h.low
  rw [← h.raw]; show baReadU64LE s (HShiftLeft.hShiftLeft pc (4 : UInt32) + 8).toNat = _
  rw [at_add (by rw [SlabCursor.u32_shl4_toNat (Nat.lt_trans h.low (by decide))]; show _ + 8 < _; omega), SlabCursor.u32_shl4_toNat (Nat.lt_trans h.low (by decide))]; rfl

/-- The first word written. -/
theorem Here.put (h : Here p nb C op pc e c o l k s F) {K : VmState → Prop} {op' : IrOpView} {v : UInt64} (hv : v = op'.encodeSlot.1) (hi : op'.encodeSlot.2 = op.encodeSlot.2) (hb : Became p K op' op) :
    Put p K op pc s (w64 s (pc <<< 4) v) op' := by
  obtain ⟨a1, a2, a3⟩ := w64_slot s (Nat.lt_trans h.low (by decide)) h.room v
  exact ⟨a1, a3, by rw [a2, h.raw, hv, ← hi], hb⟩
/-- The first word written, unless it is what stands there. -/
theorem Here.keep (h : Here p nb C op pc e c o l k s F) {K : VmState → Prop} {op' : IrOpView} {v : UInt64} (hv : v = op'.encodeSlot.1) (hi : op'.encodeSlot.2 = op.encodeSlot.2) (hb : Became p K op' op)
    {P : Prop} [Decidable P] (hp : P → v = op.encodeSlot.1) : Put p K op pc s (if P then s else w64 s (pc <<< 4) v) op' := by
  split
  · rename_i hP
    exact ⟨rfl, fun _ _ => rfl, by rw [h.raw]; exact Prod.ext ((hp hP).symm.trans hv) hi.symm, hb⟩
  · exact h.put hv hi hb

/-! ## Open runs -/

theorem bit_and (live m b : UInt32) (h : (live &&& m) &&& bitR b ≠ 0) : live &&& bitR b ≠ 0 := fun e => h (by rw [UInt32.and_assoc, UInt32.and_comm m, ← UInt32.and_assoc, e]; simp)
theorem bit_new {live base b : UInt32} (hb : base < 11) (hb1 : b < 11) (h : (live ||| bitR base) &&& bitR b ≠ 0) : live &&& bitR b ≠ 0 ∨ b = base := by
  by_cases e : live &&& bitR b = 0
  · right
    have : ∀ x y : Fin 11, bitR x.val.toUInt32 &&& bitR y.val.toUInt32 ≠ 0 → y = x := by decide
    have := this ⟨base.toNat, lt11 hb⟩ ⟨b.toNat, lt11 hb1⟩ (by
      simp only [u32_ofNat]; intro e2; apply h
      rw [show (live ||| bitR base) &&& bitR b = (live &&& bitR b) ||| (bitR base &&& bitR b) from ext32 fun i _ => by simp only [and32, or32, Bool.and_or_distrib_right], e, e2]; rfl)
    have t := Fin.mk.inj_iff.mp this
    exact UInt32.toNat_inj.mp t
  · exact .inl e

theorem width_bytes (w : MemWidth) : ((1 : UInt32) <<< (memWidthToU8 w).toUInt32).toNat = w.bytes.toNat := by cases w <;> rfl
theorem width_three (w : MemWidth) : (memWidthToU8 w).toUInt32 = 3 ↔ w = .b8 := by cases w <;> decide

theorem ten_bit : (1024 : UInt32) = bitR 10 := by decide

/-! ## Loads -/

theorem frameLoad8_word {D : UInt32} (hD : D < 16) (off : UInt32) : (21 : UInt64) ||| ((0x0300 : UInt32) ||| (D <<< 16)).toUInt64 ||| ((off &&& 0xFFFF).toUInt64 <<< 32) =
    (IrOpView.fastFrameLoad .b8 D.toUInt8 off.toUInt16.toInt16).encodeSlot.1 := frame_word (t := 21) (w := 3) (by decide) (by decide) hD
theorem frameLoad_word {D : UInt32} (hD : D < 16) (off : UInt32) (w : MemWidth) : (21 : UInt64) ||| (((memWidthToU8 w).toUInt32 <<< 8) ||| (D <<< 16)).toUInt64 ||| ((off &&& 0xFFFF).toUInt64 <<< 32) =
    (IrOpView.fastFrameLoad w D.toUInt8 off.toUInt16.toInt16).encodeSlot.1 :=
  (frame_word (t := 21) (w := (memWidthToU8 w).toUInt32) (off := off) (by decide) (by cases w <;> decide) hD).trans (by rw [UInt8.toUInt8_toUInt32]; rfl)
theorem frameStore_word {r : UInt32} (hr : r < 16) (off : UInt32) (w : MemWidth) : ((8 : UInt32) + 14).toUInt64 ||| (((memWidthToU8 w).toUInt32 <<< 8) ||| (r <<< 16)).toUInt64 ||| ((off &&& 0xFFFF).toUInt64 <<< 32) =
    (IrOpView.fastFrameStoreReg w r.toUInt8 off.toUInt16.toInt16).encodeSlot.1 :=
  (frame_word (t := 22) (w := (memWidthToU8 w).toUInt32) (off := off) (by decide) (by cases w <;> decide) hr).trans (by rw [UInt8.toUInt8_toUInt32]; rfl)
theorem frameStImm_word {r : UInt32} (hr : r = 0) (off : UInt32) (w : MemWidth) (I : Int32) : ((9 : UInt32) + 14).toUInt64 ||| (((memWidthToU8 w).toUInt32 <<< 8) ||| (r <<< 16)).toUInt64 ||| ((off &&& 0xFFFF).toUInt64 <<< 32) =
    (IrOpView.fastFrameStoreImm w off.toUInt16.toInt16 I).encodeSlot.1 := by
  subst hr
  exact (frame_word (t := 23) (w := (memWidthToU8 w).toUInt32) (off := off) (r := 0) (by decide) (by cases w <;> decide) (by decide)).trans (by rw [UInt8.toUInt8_toUInt32]; rfl)

theorem arm_load {w : MemWidth} {D S : UInt32} {A : UInt16} (hD : D < 16) (hS : S < 16) (h : Here p nb C (.ldx w D.toUInt8 S.toUInt8 A.toInt16) pc e c o l k s F) (i b live : UInt32) (X T B : ByteArray) :
    ∃ c' o' l' k' live' s' F' T', forward C i b pc e c o l k live s F X T B = forward C i b (pc + 1) e c' o' l' k' live' s' F' X T' B ∧
      Adv p (.ldx w D.toUInt8 S.toUInt8 A.toInt16) pc c o l k live s F T c' o' l' k' live' s' F' T' := by
  have elo : r64 s (pc <<< 4) = packLo 7 (memWidthToU8 w) D.toUInt8 S.toUInt8 A 0 := h.lo
  have hF := h.wf
  have eq := forward.eq_1 C i b pc e c o l k live s F X T B
  rw [ite_eq_left h.lt] at eq
  replace eq := eq.trans (ite_eq_right (by rw [elo, tag_pack]; decide))
  replace eq := eq.trans (ite_eq_left (by rw [elo, tag_pack]; decide))
  rw [elo, dst_pack, src_pack, op_pack, off_pack, back8 hD, back8 hS] at eq
  extract_lets +onlyGivenNames r0 r1 off0 v off1 moved base off wd c' o' k' gone at eq
  have m : Moved p c o l k F S A base off := moved_ok hF hS A (moved := moved) (by show (v != 0 && _) = _; rw [show v = nib o (copyOf c S) from nib_guard _ _]; rfl)
    (by show (if moved = true then v - 1 else r1) = _; rw [show v = nib o (copyOf c S) from nib_guard _ _]) rfl
  have hr := hF.shape.c.copyOf hS
  clear_value base off
  have hbase16 := m.lt
  have bits : ∀ b < 11, (live &&& gone) &&& bitR b ≠ 0 → live &&& bitR b ≠ 0 := fun b _ hb => bit_and _ _ _ hb
  -- the slot, when neither forwarded nor in the frame
  have wv : withOff (withSrc (packLo 7 (memWidthToU8 w) D.toUInt8 S.toUInt8 A 0) base) off = (IrOpView.ldx w D.toUInt8 base.toUInt8 off.toUInt16.toInt16).encodeSlot.1 := by
    rw [withSrc_pack _ _ _ _ _ _ m.lt, withOff_pack]; rfl
  have same : ∀ P : Prop, ∀ [Decidable P], (P → base = S ∧ off = ext16 A) → Put p (Holds p c o l k F) (.ldx w D.toUInt8 S.toUInt8 A.toInt16) pc s
      (if P then s else w64 s (pc <<< 4) (withOff (withSrc (packLo 7 (memWidthToU8 w) D.toUInt8 S.toUInt8 A 0) base) off)) (.ldx w D.toUInt8 base.toUInt8 off.toUInt16.toInt16) := fun P _ hP =>
    h.keep wv rfl (became_ldx m hr hD w) (fun hp => by
      obtain ⟨e1, e2⟩ := hP hp
      rw [wv, e1, e2, ext16_back])
  by_cases h8 : (base == 10 && wd == 3) = true
  · replace eq := eq.trans (ite_eq_left h8)
    simp only [Bool.and_eq_true, beq_iff_eq] at h8
    obtain ⟨hb10, hw3⟩ := h8
    have hw := (width_three w).mp hw3
    subst hw
    subst hb10
    extract_lets +onlyGivenNames hit l1 ix l' at eq
    extract_lets +onlyGivenNames F' at eq
    have ld := leads_load (p := p) hF hD (a := A) (u := off.toUInt16) m.addr (l' := l') (F' := F') (by rw [m.ext]) (by rw [m.ext])
    obtain ⟨z, w', L⟩ := ld
    by_cases hh : (hit != 0) = true
    · rw [ite_eq_left hh] at eq
      have hh : lookup F 80 l off ≠ 0 := by simpa using hh
      exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, h.put (op' := .alu64Reg .mov D.toUInt8 (hit - 1).toUInt8) (mov_word hD) rfl (became_hit hF m hr hD hh), .none rfl bits⟩, z, w', L⟩
    · rw [ite_eq_right hh] at eq
      by_cases hf : inFrame C 10 off 8 = true
      · rw [ite_eq_left hf] at eq
        rw [← m.ext] at hf
        obtain ⟨_, f1, f2, f3⟩ := inFrame_ok h.ctx (w := .b8) rfl hf
        exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, h.put (frameLoad8_word hD off) rfl (became_frameLoad m hr hD .b8 ⟨f1, f2, f3⟩), .none rfl bits⟩, z, w', L⟩
      · rw [ite_eq_right hf] at eq
        extract_lets s' at eq
        have hP := same ((10 == r0 && off == off0) = true) (fun h => ⟨eq_of_beq ((Bool.and_eq_true _ _).mp h).1, eq_of_beq ((Bool.and_eq_true _ _).mp h).2⟩)
        by_cases hr10 : C.r10Win = true
        · rw [ite_eq_left hr10] at eq
          exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, hP, .one _ 10 off 8 rfl (by decide) (fun ho => by rw [← ten_bit]; exact bne_iff_ne.mp ho) (fun b hb hn => by rw [ten_bit] at hn; exact bit_new (by decide) hb (bit_and _ _ _ hn)) trivial⟩, z, w', L⟩
        · rw [ite_eq_right hr10] at eq
          exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, hP, .none rfl bits⟩, z, w', L⟩
  · replace eq := eq.trans (ite_eq_right h8)
    extract_lets +onlyGivenNames bytes l' at eq
    have w' := hF.kill hD
    have L := leads_set (p := p) hF hD (op := .ldx w D.toUInt8 S.toUInt8 A.toInt16) rfl
    by_cases hf : inFrame C base off bytes = true
    · rw [ite_eq_left hf] at eq
      rw [← m.ext] at hf
      obtain ⟨hb10, f1, f2, f3⟩ := inFrame_ok h.ctx (width_bytes w) hf
      subst hb10
      exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, h.put (frameLoad_word hD off w) rfl
        (became_frameLoad m hr hD w ⟨f1, f2, f3⟩), .none rfl bits⟩, rfl, w', L⟩
    · rw [ite_eq_right hf] at eq
      extract_lets s' at eq
      have hP := same ((base == r0 && off == off0) = true) (fun h => ⟨eq_of_beq ((Bool.and_eq_true _ _).mp h).1, eq_of_beq ((Bool.and_eq_true _ _).mp h).2⟩)
      by_cases hr10 : (decide (base < 10) || base == 10 && C.r10Win) = true
      · rw [ite_eq_left hr10] at eq
        have hb11 : base < 11 := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr10
          rcases hr10 with h | ⟨h, _⟩
          · exact lt_trans32 h (by decide)
          · rw [h]; decide
        exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, hP, .one _ base off bytes rfl hb11 (fun ho => bne_iff_ne.mp ho) (fun b hb hn => bit_new hb11 hb (bit_and _ _ _ hn)) trivial⟩, rfl, w', L⟩
      · rw [ite_eq_right hr10] at eq
        exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, hP, .none rfl bits⟩, rfl, w', L⟩

/-! ## Stores -/

theorem Here.put2 (h : Here p nb C op pc e c o l k s F) {K : VmState → Prop} {op' : IrOpView} {v v2 : UInt64} (hv : (v, v2) = op'.encodeSlot) (hb : Became p K op' op) :
    Put p K op pc s (w64 (w64 s (pc <<< 4) v) ((pc <<< 4) + 8) v2) op' := by
  have hl := h.low; have hr := h.room
  obtain ⟨a1, a2, a3⟩ := w64_slot s (Nat.lt_trans h.low (by decide)) h.room v
  have e : w64 (w64 s (pc <<< 4) v) ((pc <<< 4) + 8) v2 = baWriteU64LE (w64 s (pc <<< 4) v) (16 * pc.toNat + 8) v2 := by
    show baWriteU64LE _ (HShiftLeft.hShiftLeft pc (4 : UInt32) + 8).toNat _ = _
    rw [at_add (by rw [SlabCursor.u32_shl4_toNat (Nat.lt_trans h.low (by decide))]; show _ + 8 < _; omega), SlabCursor.u32_shl4_toNat (Nat.lt_trans h.low (by decide))]; rfl
  rw [e]
  refine ⟨by rw [baWriteU64LE_size]; exact a1, fun q hq => ?_, ?_, hb⟩
  · rw [← a3 q hq]
    unfold rawAt; rw [baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega)]
  · rw [← hv, Prod.ext_iff]
    have a2 := congrArg Prod.fst a2
    unfold rawAt at a2 ⊢
    exact ⟨by rw [baReadU64LE_write_disjoint _ _ _ _ (by omega)]; exact a2, baReadU64LE_write_self _ _ _ (by rw [a1]; omega)⟩

theorem arm_stx {w : MemWidth} {D S : UInt32} {A : UInt16} (hD : D < 16) (hS : S < 16) (h : Here p nb C (.stx w D.toUInt8 S.toUInt8 A.toInt16) pc e c o l k s F) (i b live : UInt32) (X T B : ByteArray) :
    ∃ c' o' l' k' live' s' F' T', forward C i b pc e c o l k live s F X T B = forward C i b (pc + 1) e c' o' l' k' live' s' F' X T' B ∧
      Adv p (.stx w D.toUInt8 S.toUInt8 A.toInt16) pc c o l k live s F T c' o' l' k' live' s' F' T' := by
  have elo : r64 s (pc <<< 4) = packLo 8 (memWidthToU8 w) D.toUInt8 S.toUInt8 A 0 := h.lo
  have hF := h.wf
  have eq := forward.eq_1 C i b pc e c o l k live s F X T B
  rw [ite_eq_left h.lt] at eq
  replace eq := eq.trans (ite_eq_right (by rw [elo, tag_pack]; decide))
  replace eq := eq.trans (ite_eq_right (by rw [elo, tag_pack]; decide))
  replace eq := eq.trans (ite_eq_left (by rw [elo, tag_pack]; decide))
  rw [elo, tag_pack, dst_pack, src_pack, op_pack, off_pack, back8 hD, back8 hS, show (8 : UInt8).toUInt32 = 8 from rfl] at eq
  extract_lets +onlyGivenNames d1 off0 v off1 moved base off wd bytes r0 r at eq
  have m : Moved p c o l k F D A base off := moved_ok hF hD A (moved := moved) (by show (v != 0 && _) = _; rw [show v = nib o (copyOf c D) from nib_guard _ _]; rfl)
    (by show (if moved = true then v - 1 else d1) = _; rw [show v = nib o (copyOf c D) from nib_guard _ _]) rfl
  have hr := hF.shape.c.copyOf hD
  have hv : r = S ∨ r < 11 := hF.shape.c.copyOf hS
  have hv16 : r < 16 := hF.shape.c.copyOf_lt hS
  have ev : ∀ vm, Holds p c o l k F vm → Rg vm r = Rg vm S := fun vm hk => Known.copyOf hk hS
  clear_value base off r
  have wv : withOff (withDst (withSrc (packLo 8 (memWidthToU8 w) D.toUInt8 S.toUInt8 A 0) r) base) off = (IrOpView.stx w base.toUInt8 r.toUInt8 off.toUInt16.toInt16).encodeSlot.1 := by
    rw [withSrc_pack _ _ _ _ _ _ hv16, withDst_pack _ _ _ _ _ _ m.lt, withOff_pack]; rfl
  have hb := width_bytes w
  by_cases h8 : (base == 10) = true
  · replace eq := eq.trans (ite_eq_left h8)
    have hb10 := eq_of_beq h8
    subst hb10
    extract_lets +onlyGivenNames l1 k1 ix keep known l' k' F' at eq
    have facts : F'.size = F.size ∧ WfF c o l' k' F' ∧ Leads p (.stx w D.toUInt8 S.toUInt8 A.toInt16) (Holds p c o l k F) (Holds p c o l' k' F') := by
      by_cases hk : keep = true
      · have h2 : ((8 : UInt32) == 8 && wd == 3 && decide (r < 11)) = true := hk
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
        have hw := (width_three w).mp h2.1.2
        subst hw
        have := leads_keep (p := p) hF (op := .stx .b8 D.toUInt8 S.toUInt8 A.toInt16) (u := off.toUInt16) (r := r) (b := bytes) h2.2 hb (fun vm hh => by rw [m.addr vm hh, ev vm hh]; rfl)
        rw [m.ext] at this
        rw [show l' = ins l1 ix (r + 1) from ite_eq_left hk, show k' = ins k1 ix (r + 1) from ite_eq_left hk, show F' = _ from ite_eq_left hk]
        exact this
      · have := leads_store (p := p) hF (op := .stx w D.toUInt8 S.toUInt8 A.toInt16) (u := off.toUInt16) (b := bytes) hb (fun vm hh => ⟨_, by rw [m.addr vm hh]; rfl⟩)
        rw [m.ext] at this
        rw [show l' = l1 from ite_eq_right hk, show k' = k1 from ite_eq_right hk, show F' = F from ite_eq_right hk]
        exact ⟨rfl, this⟩
    obtain ⟨z, w', L⟩ := facts
    by_cases hh : known = true
    · rw [ite_eq_left hh] at eq
      have h2 : (((8 : UInt32) == 8 && wd == 3 && decide (r < 11)) && lookup F 112 k off == r + 1) = true := hh
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      have hw := (width_three w).mp h2.1.1.2
      subst hw
      exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, h.put2 (op' := .nop 1) rfl (became_known m hr hv h2.1.2 ev h2.2), .none rfl fun _ _ h => h⟩, z, w', L⟩
    · rw [ite_eq_right hh] at eq
      by_cases hf : inFrame C 10 off bytes = true
      · rw [ite_eq_left hf] at eq
        rw [← m.ext] at hf
        obtain ⟨_, f1, f2, f3⟩ := inFrame_ok h.ctx hb hf
        exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, h.put (frameStore_word hv16 off w) rfl
          (became_frameStore m hr hv hv16 ev w ⟨f1, f2, f3⟩), .none rfl fun _ _ h => h⟩, z, w', L⟩
      · rw [ite_eq_right hf] at eq
        extract_lets s' at eq
        have hP : Put p (Holds p c o l k F) (.stx w D.toUInt8 S.toUInt8 A.toInt16) pc s s' (.stx w (10 : UInt32).toUInt8 r.toUInt8 off.toUInt16.toInt16) := h.put wv rfl (became_stx m hr hv hv16 ev w)
        by_cases hr10 : C.r10Win = true
        · rw [ite_eq_left hr10] at eq
          exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, hP, .one _ 10 off bytes rfl (by decide) (fun ho => by rw [← ten_bit]; exact bne_iff_ne.mp ho) (fun b hb hn => by rw [ten_bit] at hn; exact bit_new (by decide) hb hn) trivial⟩, z, w', L⟩
        · rw [ite_eq_right hr10] at eq
          exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, hP, .none rfl fun _ _ h => h⟩, z, w', L⟩
  · replace eq := eq.trans (ite_eq_right h8)
    extract_lets +onlyGivenNames s' at eq
    obtain ⟨w', L⟩ := leads_wild (p := p) hF (op := .stx w D.toUInt8 S.toUInt8 A.toInt16) (fun vm => ⟨_, rfl⟩)
    have hP : Put p (Holds p c o l k F) (.stx w D.toUInt8 S.toUInt8 A.toInt16) pc s s' (.stx w base.toUInt8 r.toUInt8 off.toUInt16.toInt16) := h.keep wv rfl (became_stx m hr hv hv16 ev w) (fun hp => by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
      obtain ⟨⟨e1, e2⟩, e3⟩ := hp
      have e3 : r = S := e3.elim (fun h => absurd h (by decide)) id
      rw [wv, e1, e2, e3, show off0 = ext16 A from rfl, ext16_back])
    by_cases hr10 : base < 10
    · rw [ite_eq_left hr10] at eq
      have hb11 := lt_trans32 hr10 (show (10 : UInt32) ≤ 11 by decide)
      exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, hP, .one _ base off bytes rfl hb11 (fun ho => bne_iff_ne.mp ho) (fun b hb hn => bit_new hb11 hb hn) trivial⟩, rfl, w', L⟩
    · rw [ite_eq_right hr10] at eq
      exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, hP, .none rfl fun _ _ h => h⟩, rfl, w', L⟩

theorem arm_stImm {w : MemWidth} {D : UInt32} {A : UInt16} {I : Int32} (hD : D < 16) (h : Here p nb C (.stImm w D.toUInt8 A.toInt16 I) pc e c o l k s F) (i b live : UInt32) (X T B : ByteArray) :
    ∃ c' o' l' k' live' s' F' T', forward C i b pc e c o l k live s F X T B = forward C i b (pc + 1) e c' o' l' k' live' s' F' X T' B ∧
      Adv p (.stImm w D.toUInt8 A.toInt16 I) pc c o l k live s F T c' o' l' k' live' s' F' T' := by
  have elo : r64 s (pc <<< 4) = packLo 9 (memWidthToU8 w) D.toUInt8 0 A 0 := h.lo
  have hF := h.wf
  have eq := forward.eq_1 C i b pc e c o l k live s F X T B
  rw [ite_eq_left h.lt] at eq
  replace eq := eq.trans (ite_eq_right (by rw [elo, tag_pack]; decide))
  replace eq := eq.trans (ite_eq_right (by rw [elo, tag_pack]; decide))
  replace eq := eq.trans (ite_eq_left (by rw [elo, tag_pack]; decide))
  rw [elo, tag_pack, dst_pack, src_pack, op_pack, off_pack, back8 hD, show (9 : UInt8).toUInt32 = 9 from rfl] at eq
  extract_lets +onlyGivenNames d1 off0 v off1 moved base off wd bytes r0 r at eq
  have m : Moved p c o l k F D A base off := moved_ok hF hD A (moved := moved) (by show (v != 0 && _) = _; rw [show v = nib o (copyOf c D) from nib_guard _ _]; rfl)
    (by show (if moved = true then v - 1 else d1) = _; rw [show v = nib o (copyOf c D) from nib_guard _ _]) rfl
  have hr := hF.shape.c.copyOf hD
  clear_value base off
  have wv : withOff (withDst (packLo 9 (memWidthToU8 w) D.toUInt8 0 A 0) base) off = (IrOpView.stImm w base.toUInt8 off.toUInt16.toInt16 I).encodeSlot.1 := by
    rw [withDst_pack _ _ _ _ _ _ m.lt, withOff_pack]; rfl
  have hb := width_bytes w
  by_cases h8 : (base == 10) = true
  · replace eq := eq.trans (ite_eq_left h8)
    have hb10 := eq_of_beq h8
    subst hb10
    extract_lets +onlyGivenNames l1 k1 ix keep known l' k' F' at eq
    have hk : ¬ keep = true := by
      show ¬ ((9 : UInt32) == 8 && _ && _) = true
      rw [show ((9 : UInt32) == 8) = false from rfl, Bool.false_and, Bool.false_and]; decide
    have hh : ¬ known = true := fun h => hk ((Bool.and_eq_true _ _).mp h).1
    obtain ⟨w', L⟩ := leads_store (p := p) hF (op := .stImm w D.toUInt8 A.toInt16 I) (u := off.toUInt16) (b := bytes) hb (fun vm hh => ⟨_, by rw [m.addr vm hh]; rfl⟩)
    rw [m.ext] at w' L
    rw [show l' = l1 from ite_eq_right hk, show k' = k1 from ite_eq_right hk, show F' = F from ite_eq_right hk, ite_eq_right hh] at eq
    by_cases hf : inFrame C 10 off bytes = true
    · rw [ite_eq_left hf] at eq
      rw [← m.ext] at hf
      obtain ⟨_, f1, f2, f3⟩ := inFrame_ok h.ctx hb hf
      exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, h.put (frameStImm_word (r := r) rfl off w I) rfl
        (became_frameStImm m hr w I ⟨f1, f2, f3⟩), .none rfl fun _ _ h => h⟩, rfl, w', L⟩
    · rw [ite_eq_right hf] at eq
      extract_lets s' at eq
      have hP : Put p (Holds p c o l k F) (.stImm w D.toUInt8 A.toInt16 I) pc s s' (.stImm w (10 : UInt32).toUInt8 off.toUInt16.toInt16 I) := h.put wv rfl (became_stImm m hr w I)
      by_cases hr10 : C.r10Win = true
      · rw [ite_eq_left hr10] at eq
        exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, hP, .one _ 10 off bytes rfl (by decide) (fun ho => by rw [← ten_bit]; exact bne_iff_ne.mp ho) (fun b hb hn => by rw [ten_bit] at hn; exact bit_new (by decide) hb hn) trivial⟩, rfl, w', L⟩
      · rw [ite_eq_right hr10] at eq
        exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, hP, .none rfl fun _ _ h => h⟩, rfl, w', L⟩
  · replace eq := eq.trans (ite_eq_right h8)
    extract_lets +onlyGivenNames s' at eq
    obtain ⟨w', L⟩ := leads_wild (p := p) hF (op := .stImm w D.toUInt8 A.toInt16 I) (fun vm => ⟨_, rfl⟩)
    have hP : Put p (Holds p c o l k F) (.stImm w D.toUInt8 A.toInt16 I) pc s s' (.stImm w base.toUInt8 off.toUInt16.toInt16 I) := h.keep wv rfl (became_stImm m hr w I) (fun hp => by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
      obtain ⟨⟨e1, e2⟩, e3⟩ := hp
      rw [wv, e1, e2, show off0 = ext16 A from rfl, ext16_back])
    by_cases hr10 : base < 10
    · rw [ite_eq_left hr10] at eq
      have hb11 := lt_trans32 hr10 (show (10 : UInt32) ≤ 11 by decide)
      exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, hP, .one _ base off bytes rfl hb11 (fun ho => bne_iff_ne.mp ho) (fun b hb hn => bit_new hb11 hb hn) trivial⟩, rfl, w', L⟩
    · rw [ite_eq_right hr10] at eq
      exact ⟨_, _, _, _, _, _, _, _, eq, ⟨_, hP, .none rfl fun _ _ h => h⟩, rfl, w', L⟩

end

end Trjitt.Ir.FlatOptimizer.Fwd
