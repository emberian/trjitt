-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatFwdRuns
import Trjitt.Ir.FlatFwdAccess

/-!
# What a slot becomes

`Became p K op' op`: the walk writes `op'` where `op` was, `op'` is `op` rewritten in one of the ways the later parts know, and on a machine with `K` it does the same step.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Fwd

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.FusedPipeline
open Trjitt.Ir.IrOpView (packLo packHi)

/-- No register above 15 in the word. -/
def Small (op : IrOpView) : Prop := tagOf op.encodeSlot.1 = 17 ∨ op.encodeSlot.1 &&& 0xF0F00000 = 0

structure Became (p : PackedIrProg) (K : VmState → Prop) (op' op : IrOpView) : Prop where
  wf    : op'.WellFormed
  small : Small op'
  frame : FrameOpOk p.version p.cfg op'
  rel   : ∃ mid, FusedFrameWinSlotRel op' mid ∧ ForwardSlotRel mid op ∧ Same p mid op K

/-- An access that may still go through a window. -/
def IsAccess : IrOpView → Prop
  | .ldx .. | .stx .. | .stImm .. => True
  | _ => False

/-- An operation of a program before lowering. -/
def Early : IrOpView → Prop
  | .frameBump .. | .fastFrameLoad .. | .fastFrameStoreReg .. | .fastFrameStoreImm .. | .checkedWindow .. | .fastWinLoad .. | .fastWinStoreReg .. | .fastWinStoreImm .. | .fusedCmpBranch .. | .macroOp .. => False
  | _ => True

/-! ## Registers of a word -/

theorem small_pack (b0 b1 b2 b3 : UInt8) (a b : UInt16) : packLo b0 b1 b2 b3 a b &&& 0xF0F00000 = 0 ↔ b2.toUInt32 < 16 ∧ b3.toUInt32 < 16 := by
  have hF : ∀ k : Fin 64, (0xF0F00000 : UInt64).toBitVec.getLsbD k.val = decide ((20 ≤ k.val ∧ k.val < 24) ∨ (28 ≤ k.val ∧ k.val < 32)) := by decide
  have low : ∀ x : UInt8, (∀ j, 4 ≤ j → j < 8 → x.toBitVec.getLsbD j = false) ↔ x.toUInt32 < 16 := fun x => by
    rw [UInt32.lt_iff_toNat_lt, UInt8.toNat_toUInt32]
    constructor
    · intro h
      have := BitVec.eq_of_getLsbD_eq (x := x.toBitVec) (y := x.toBitVec &&& 15#8) (fun i hi => by
        rw [BitVec.getLsbD_and, (by decide : ∀ k : Fin 8, (15#8).getLsbD k.val = decide (k.val < 4)) ⟨i, hi⟩]
        by_cases h4 : i < 4
        · simp [h4]
        · rw [h i (by omega) hi]; rfl)
      have h2 := congrArg BitVec.toNat this
      rw [BitVec.toNat_and] at h2
      have : x.toBitVec.toNat ≤ 15 := h2 ▸ Nat.and_le_right
      exact Nat.lt_succ_of_le this
    · intro h j h1 h2
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (n := 2) (by decide) h1))
  rw [← low, ← low]
  constructor
  · intro h
    have bit : ∀ i < 64, ((packLo b0 b1 b2 b3 a b).toBitVec.getLsbD i && decide ((20 ≤ i ∧ i < 24) ∨ (28 ≤ i ∧ i < 32))) = false := fun i hi => by
      rw [← hF ⟨i, hi⟩, ← and64, h]; simp
    constructor <;> intro j h1 h2
    · have := bit (16 + j) (by omega)
      rw [pack_bit _ _ _ _ _ _ _ (by omega)] at this
      simpa [show ¬ (16 + j < 8) by omega, show ¬ (16 + j < 16) by omega, show 16 + j < 24 by omega, show 20 ≤ 16 + j by omega] using this
    · have := bit (24 + j) (by omega)
      rw [pack_bit _ _ _ _ _ _ _ (by omega)] at this
      simpa [show ¬ (24 + j < 8) by omega, show ¬ (24 + j < 16) by omega, show ¬ (24 + j < 24) by omega, show 24 + j < 32 by omega, show 28 ≤ 24 + j by omega] using this
  · rintro ⟨h2, h3⟩
    apply ext64; intro i hi
    rw [and64, hF ⟨i, hi⟩, pack_bit _ _ _ _ _ _ _ hi]
    by_cases c : (20 ≤ i ∧ i < 24) ∨ (28 ≤ i ∧ i < 32)
    · rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left c2, h2 _ (by omega) (by omega)]; simp
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left c2, h3 _ (by omega) (by omega)]; simp
    · simp [c]

theorem small_of {op : IrOpView} {b0 b1 b2 b3 : UInt8} {a b : UInt16} (e : op.encodeSlot.1 = packLo b0 b1 b2 b3 a b) (h2 : b2.toUInt32 < 16) (h3 : b3.toUInt32 < 16) : Small op := by
  unfold Small; rw [e]; exact .inr ((small_pack _ _ _ _ _ _).mpr ⟨h2, h3⟩)
theorem Small.regs {op : IrOpView} (h : Small op) {b0 b1 b2 b3 : UInt8} {a b : UInt16} (e : op.encodeSlot.1 = packLo b0 b1 b2 b3 a b) (h0 : b0 ≠ 17) : b2.toUInt32 < 16 ∧ b3.toUInt32 < 16 := by
  unfold Small at h; rw [e, tag_pack] at h
  refine (small_pack _ _ _ _ _ _).mp (h.resolve_left fun e => h0 ?_)
  have := congrArg UInt32.toUInt8 e; simpa using this

theorem back8 {r : UInt32} (h : r < 16) : r.toUInt8.toUInt32 = r := by
  apply UInt32.toNat_inj.mp; rw [UInt8.toNat_toUInt32, u8_small h]

/-! ## Frame accesses -/

theorem inFrame_ok {p : PackedIrProg} {nb : Nat} {C : Ctx} (hC : CtxOf p nb C) {base b : UInt32} {u : UInt16} {w : MemWidth} (hb : b.toNat = w.bytes.toNat) (h : inFrame C base (ext16 u) b = true) :
    base = 10 ∧ p.version.manualStackFrameBump = false ∧ -(p.cfg.stackFrameSize : Int) ≤ u.toInt16.toInt ∧ u.toInt16.toInt + (w.bytes.toNat : Int) ≤ 0 := by
  unfold inFrame at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have h1 := Int32.le_iff_toInt_le.mp h1
  have h2 := Int32.le_iff_toInt_le.mp h2
  rw [hC.least] at h1
  change (frameMin p.version p.cfg).toInt32.toInt ≤ _ at h1
  rw [Int16.toInt_toInt32, ext16_int] at h1
  have hw : w.bytes.toNat ≤ 8 ∧ 0 < w.bytes.toNat := by cases w <;> decide
  rw [ext16_int, int32_val, UInt32.toNat_sub, hb] at h2
  change _ ≤ (if (2 ^ 32 - w.bytes.toNat + 0) % 2 ^ 32 < _ then (((2 ^ 32 - w.bytes.toNat + 0) % 2 ^ 32 : Nat) : Int) else (((2 ^ 32 - w.bytes.toNat + 0) % 2 ^ 32 : Nat) : Int) - _) at h2
  have h2 : u.toInt16.toInt ≤ -(w.bytes.toNat : Int) := by split at h2 <;> omega
  unfold frameMin at h1
  split at h1
  · rw [show (32767 : Int16).toInt = 32767 from rfl] at h1; omega
  · rename_i hm
    refine ⟨h0, by simpa using hm, ?_, by omega⟩
    split at h1
    · rw [show (-32768 : Int16).toInt = -32768 from rfl] at h1; omega
    · rw [Int16.toInt_ofInt_of_le (by omega) (by omega)] at h1; exact h1

/-! ## The ways to rewrite -/

section
variable {p : PackedIrProg} {K : VmState → Prop}

theorem Became.refl {op : IrOpView} (h0 : Early op) (hs : Small op) : Became p K op op where
  wf := by cases op <;> first | trivial | exact h0.elim
  small := hs
  frame := by cases op <;> first | trivial | exact h0.elim
  rel := ⟨op, .inl rfl, .refl op, .refl _ _ _⟩

/-- Rewritten, and not lowered. -/
theorem Became.of {op' op : IrOpView} (h0 : Early op') (hs : Small op') (hr : ForwardSlotRel op' op) (h : Same p op' op K) : Became p K op' op :=
  let k := Became.refl (p := p) (K := K) h0 hs
  ⟨k.wf, k.small, k.frame, op', .inl rfl, hr, h⟩

theorem regSub {r r' : UInt32} (h : r' = r ∨ r' < 11) : RegSub r'.toUInt8 r.toUInt8 := h.imp (fun e => by rw [e]) fun h => by
  rw [u8_small (lt_trans32 h (by decide))]; exact lt11 h
theorem reg11 {r : UInt32} (h : r < 11) : r.toUInt8.toNat < 11 := by rw [u8_small (lt_trans32 h (by decide))]; exact lt11 h

variable {c o l k : UInt64} {F : ByteArray}

theorem early_small {b : UInt32} (h : b < 16) : b.toUInt8.toUInt32 < 16 := by rw [back8 h]; exact h

/-- Copies and origins of a load, of a store, of a store of a constant. -/
theorem Moved.ldx {r base off : UInt32} {a : UInt16} (m : Moved p c o l k F r a base off) (hr : copyOf c r = r ∨ copyOf c r < 11) (w : MemWidth) (d : Reg) :
    ∃ x, CopySlotRel x (.ldx w d r.toUInt8 a.toInt16) ∧ OriginSlotRel (.ldx w d base.toUInt8 off.toUInt16.toInt16) x := by
  rcases m.way with ⟨e1, e2⟩ | h
  · rw [e1, e2]; exact ⟨_, .ldx _ _ _ _ _ (regSub hr), .refl _⟩
  · exact ⟨_, .refl _, .ldx _ _ _ _ _ _ (reg11 h)⟩
theorem Moved.stx {r base off v v' : UInt32} {a : UInt16} (m : Moved p c o l k F r a base off) (hr : copyOf c r = r ∨ copyOf c r < 11) (hv : v' = v ∨ v' < 11) (w : MemWidth) :
    ∃ x, CopySlotRel x (.stx w r.toUInt8 v.toUInt8 a.toInt16) ∧ OriginSlotRel (.stx w base.toUInt8 v'.toUInt8 off.toUInt16.toInt16) x := by
  rcases m.way with ⟨e1, e2⟩ | h
  · rw [e1, e2]; exact ⟨_, .stx _ _ _ _ _ _ (regSub hr) (regSub hv), .refl _⟩
  · exact ⟨_, .stx _ _ _ _ r.toUInt8 v'.toUInt8 (.inl rfl) (regSub hv), .stx _ _ _ _ _ _ (reg11 h)⟩
theorem Moved.stImm {r base off : UInt32} {a : UInt16} (m : Moved p c o l k F r a base off) (hr : copyOf c r = r ∨ copyOf c r < 11) (w : MemWidth) (i : Int32) :
    ∃ x, CopySlotRel x (.stImm w r.toUInt8 a.toInt16 i) ∧ OriginSlotRel (.stImm w base.toUInt8 off.toUInt16.toInt16 i) x := by
  rcases m.way with ⟨e1, e2⟩ | h
  · rw [e1, e2]; exact ⟨_, .stImm _ _ _ _ _ (regSub hr), .refl _⟩
  · exact ⟨_, .refl _, .stImm _ _ _ _ _ _ (reg11 h)⟩

theorem ten8 : (10 : UInt32).toUInt8 = 10 := rfl

/-! ### Loads -/

theorem became_ldx {r base off d : UInt32} {a : UInt16} (m : Moved p c o l k F r a base off) (hr : copyOf c r = r ∨ copyOf c r < 11) (hd : d < 16) (w : MemWidth) :
    Became p (Holds p c o l k F) (.ldx w d.toUInt8 base.toUInt8 off.toUInt16.toInt16) (.ldx w d.toUInt8 r.toUInt8 a.toInt16) := by
  obtain ⟨x, h1, h2⟩ := m.ldx hr w d.toUInt8
  exact .of trivial (small_of rfl (early_small hd) (early_small m.lt)) ⟨_, _, _, h1, h2, .refl _, .refl _⟩ (same_ldx m.addr)
theorem became_frameLoad {r off d : UInt32} {a : UInt16} (m : Moved p c o l k F r a 10 off) (hr : copyOf c r = r ∨ copyOf c r < 11) (hd : d < 16) (w : MemWidth)
    (hf : FrameOpOk p.version p.cfg (.fastFrameLoad w d.toUInt8 off.toUInt16.toInt16)) :
    Became p (Holds p c o l k F) (.fastFrameLoad w d.toUInt8 off.toUInt16.toInt16) (.ldx w d.toUInt8 r.toUInt8 a.toInt16) := by
  obtain ⟨x, h1, h2⟩ := m.ldx hr w d.toUInt8
  have h3 := same_ldx (p := p) (w := w) (d := d.toUInt8) m.addr
  rw [ten8] at h2 h3
  exact ⟨trivial, small_of rfl (early_small hd) (by decide), hf, _, .inr (.inl ⟨w, _, _, rfl, rfl⟩), ⟨_, _, _, h1, h2, .refl _, .refl _⟩, h3⟩
theorem became_hit (hF : WfF c o l k F) {r off d : UInt32} {a : UInt16} (m : Moved p c o l k F r a 10 off) (hr : copyOf c r = r ∨ copyOf c r < 11) (hd : d < 16) (hit : lookup F 80 l off ≠ 0) :
    Became p (Holds p c o l k F) (.alu64Reg .mov d.toUInt8 (lookup F 80 l off - 1).toUInt8) (.ldx .b8 d.toUInt8 r.toUInt8 a.toInt16) := by
  obtain ⟨x, h1, h2⟩ := m.ldx hr .b8 d.toUInt8
  have e := lookup_hit (F := F) (at_ := 80) (t := l) (u := off.toUInt16) (by rw [m.ext]; exact hit)
  rw [m.ext] at e
  obtain ⟨e1, e2, e3⟩ := e
  have hix := frameIdx_lt off
  have h11 := pred_lt e2 (hF.shape.l _ hix e2).1
  rw [e1]
  refine .of trivial (small_of rfl (early_small hd) (early_small (lt_trans32 h11 (by decide)))) ⟨_, _, _, h1, h2, .ldx _ _ _ (reg11 h11), .refl _⟩ (same_hit fun vm hk => ?_)
  rw [← m.addr vm hk]
  have := hk.load _ hix e2
  rw [e3] at this; exact this

/-! ### Stores -/

theorem became_stx {r base off v v' : UInt32} {a : UInt16} (m : Moved p c o l k F r a base off) (hr : copyOf c r = r ∨ copyOf c r < 11) (hv : v' = v ∨ v' < 11) (hv16 : v' < 16)
    (ev : ∀ vm, Holds p c o l k F vm → Rg vm v' = Rg vm v) (w : MemWidth) :
    Became p (Holds p c o l k F) (.stx w base.toUInt8 v'.toUInt8 off.toUInt16.toInt16) (.stx w r.toUInt8 v.toUInt8 a.toInt16) := by
  obtain ⟨x, h1, h2⟩ := m.stx hr hv w
  exact .of trivial (small_of rfl (early_small m.lt) (early_small hv16)) ⟨_, _, _, h1, h2, .refl _, .refl _⟩ (same_stx fun vm hk => ⟨m.addr vm hk, ev vm hk⟩)
theorem became_frameStore {r off v v' : UInt32} {a : UInt16} (m : Moved p c o l k F r a 10 off) (hr : copyOf c r = r ∨ copyOf c r < 11) (hv : v' = v ∨ v' < 11) (hv16 : v' < 16)
    (ev : ∀ vm, Holds p c o l k F vm → Rg vm v' = Rg vm v) (w : MemWidth) (hf : FrameOpOk p.version p.cfg (.fastFrameStoreReg w v'.toUInt8 off.toUInt16.toInt16)) :
    Became p (Holds p c o l k F) (.fastFrameStoreReg w v'.toUInt8 off.toUInt16.toInt16) (.stx w r.toUInt8 v.toUInt8 a.toInt16) := by
  obtain ⟨x, h1, h2⟩ := m.stx hr hv w
  have h3 := same_stx (p := p) (w := w) fun vm hk => ⟨m.addr vm hk, ev vm hk⟩
  rw [ten8] at h2 h3
  exact ⟨trivial, small_of rfl (early_small hv16) (by decide), hf, _, .inr (.inr (.inl ⟨w, _, _, rfl, rfl⟩)), ⟨_, _, _, h1, h2, .refl _, .refl _⟩, h3⟩
theorem became_known {r off v v' : UInt32} {a : UInt16} (m : Moved p c o l k F r a 10 off) (hr : copyOf c r = r ∨ copyOf c r < 11) (hv : v' = v ∨ v' < 11) (hv11 : v' < 11)
    (ev : ∀ vm, Holds p c o l k F vm → Rg vm v' = Rg vm v) (hit : lookup F 112 k off = v' + 1) :
    Became p (Holds p c o l k F) (.nop 1) (.stx .b8 r.toUInt8 v.toUInt8 a.toInt16) := by
  obtain ⟨x, h1, h2⟩ := m.stx hr hv .b8
  obtain ⟨s1, s2, s3, s4⟩ := succ_ok hv11
  have e := lookup_hit (F := F) (at_ := 112) (t := k) (u := off.toUInt16) (by rw [m.ext, hit]; exact s3)
  rw [m.ext] at e
  obtain ⟨e1, e2, e3⟩ := e
  refine .of trivial (small_of rfl (by decide) (by decide)) ⟨_, _, _, h1, h2, .refl _, .stx _ _⟩ (same_known fun vm hk => ?_)
  have := hk.store _ (frameIdx_lt off) e2
  rw [e3, ← e1, hit, s4, m.addr vm hk, ev vm hk] at this; exact this

theorem became_stImm {r base off : UInt32} {a : UInt16} (m : Moved p c o l k F r a base off) (hr : copyOf c r = r ∨ copyOf c r < 11) (w : MemWidth) (i : Int32) :
    Became p (Holds p c o l k F) (.stImm w base.toUInt8 off.toUInt16.toInt16 i) (.stImm w r.toUInt8 a.toInt16 i) := by
  obtain ⟨x, h1, h2⟩ := m.stImm hr w i
  exact .of trivial (small_of rfl (early_small m.lt) (by decide)) ⟨_, _, _, h1, h2, .refl _, .refl _⟩ (same_stImm m.addr)
theorem became_frameStImm {r off : UInt32} {a : UInt16} (m : Moved p c o l k F r a 10 off) (hr : copyOf c r = r ∨ copyOf c r < 11) (w : MemWidth) (i : Int32)
    (hf : FrameOpOk p.version p.cfg (.fastFrameStoreImm w off.toUInt16.toInt16 i)) :
    Became p (Holds p c o l k F) (.fastFrameStoreImm w off.toUInt16.toInt16 i) (.stImm w r.toUInt8 a.toInt16 i) := by
  obtain ⟨x, h1, h2⟩ := m.stImm hr w i
  have h3 := same_stImm (p := p) (w := w) (i := i) m.addr
  rw [ten8] at h2 h3
  exact ⟨trivial, small_of rfl (by decide) (by decide), hf, _, .inr (.inr (.inr (.inl ⟨w, _, _, rfl, rfl⟩))), ⟨_, _, _, h1, h2, .refl _, .refl _⟩, h3⟩

/-! ### The frame moved by hand -/

theorem became_bump (i : Int32) (hm : p.version.manualStackFrameBump = true) : Became p K (.frameBump i) (.alu64Imm .add 10 i) :=
  ⟨trivial, small_of rfl (by decide) (by decide), hm, _, .inr (.inr (.inr (.inr (.inl ⟨i, rfl, rfl⟩)))), .refl _, .refl _ _ _⟩

/-! ## Lowered by `windows` -/

theorem width_lt (w : MemWidth) : memWidthToU8 w < 4 := by cases w <;> decide

theorem Became.window {op' op : IrOpView} (h : Became p K op' op) (ha : IsAccess op') {ws delta : UInt32} (hs : ws < 2) (hd : delta.toNat < 2 ^ 16) :
    ∃ op2, (lowered op'.encodeSlot.1 ws delta, op'.encodeSlot.2) = op2.encodeSlot ∧ Became p K op2 op := by
  obtain ⟨mid, h1, h2, h3⟩ := h.rel
  have hs8 : ws.toUInt8.toNat < 2 := by rw [u8_small (lt_trans32 hs (by decide))]; exact UInt32.lt_iff_toNat_lt.mp hs
  cases op' with
  | ldx w d s off =>
    have e := fusedFrameWinSlotRel_inv_ldx h1
    subst e
    obtain ⟨r1, r2⟩ := h.small.regs (op := .ldx w d s off) rfl (by decide)
    have e : lowered (IrOpView.ldx w d s off).encodeSlot.1 ws delta = (IrOpView.fastWinLoad ws.toUInt8 w d s off delta.toUInt16).encodeSlot.1 := window_word 7 _ d s _ 0 (by decide) (width_lt w) hs hd
    exact ⟨_, Prod.ext e rfl, hs8, small_of rfl r1 r2, trivial, _, .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, hs8, rfl, rfl⟩))))), h2, h3⟩
  | stx w d s off =>
    have e := fusedFrameWinSlotRel_inv_stx h1
    subst e
    obtain ⟨r1, r2⟩ := h.small.regs (op := .stx w d s off) rfl (by decide)
    have e : lowered (IrOpView.stx w d s off).encodeSlot.1 ws delta = (IrOpView.fastWinStoreReg ws.toUInt8 w d s off delta.toUInt16).encodeSlot.1 := window_word 8 _ d s _ 0 (by decide) (width_lt w) hs hd
    exact ⟨_, Prod.ext e rfl, hs8, small_of rfl r1 r2, trivial, _, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, hs8, rfl, rfl⟩)))))), h2, h3⟩
  | stImm w d off i =>
    have e := fusedFrameWinSlotRel_inv_stImm h1
    subst e
    obtain ⟨r1, r2⟩ := h.small.regs (op := .stImm w d off i) rfl (by decide)
    have e : lowered (IrOpView.stImm w d off i).encodeSlot.1 ws delta = (IrOpView.fastWinStoreImm ws.toUInt8 w d off delta.toUInt16 i).encodeSlot.1 := window_word 9 _ d 0 _ 0 (by decide) (width_lt w) hs hd
    exact ⟨_, Prod.ext e rfl, hs8, small_of rfl r1 r2, trivial, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, _, hs8, rfl, rfl⟩)))))), h2, h3⟩
  | _ => exact ha.elim

end

end Trjitt.Ir.FlatOptimizer.Fwd
