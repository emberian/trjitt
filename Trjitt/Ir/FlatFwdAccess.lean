-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatFwdLeads
import Trjitt.Tactics.OpenPrivate

/-!
# Loads and stores

`moved_ok`: the place that `forward` gives an access is the place it had. Then what loads and stores leave of the facts, and which rewritten operations do the same step.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Fwd

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.FusedPipeline

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

open_private Trjitt.Ir.FusedPipeline.stepOpView_nop1_of_pos_cu from Trjitt.Ir.FusedPipeline

section
variable {p : PackedIrProg} {c o l k : UInt64} {F : ByteArray}

/-- An access from register `r` at `a` becomes one from `base` at `off`. -/
structure Moved (p : PackedIrProg) (c o l k : UInt64) (F : ByteArray) (r : UInt32) (a : UInt16) (base off : UInt32) : Prop where
  lt    : base < 16
  ext   : ext16 off.toUInt16 = off
  /-- As copies and origins rewrite it. -/
  way   : (base = copyOf c r ∧ off.toUInt16 = a) ∨ base < 11
  addr  : ∀ vm, Holds p c o l k F vm → Rg vm base + off64 off.toUInt16 = Rg vm r + off64 a

theorem moved_ok (h : WfF c o l k F) {r : UInt32} (hr : r < 16) (a : UInt16) {moved : Bool} {base off : UInt32}
    (em : moved = (nib o (copyOf c r) != 0 && fits16 (ext16 a + rowD F 32 (copyOf c r)))) (eb : base = if moved then nib o (copyOf c r) - 1 else copyOf c r)
    (eo : off = if moved then ext16 a + rowD F 32 (copyOf c r) else ext16 a) : Moved p c o l k F r a base off := by
  have hr1 := h.shape.c.copyOf_lt hr
  cases moved with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at eb eo
    subst eb eo
    exact ⟨hr1, by rw [ext16_back], .inl ⟨rfl, ext16_back a⟩, fun vm hk => by rw [ext16_back, Known.copyOf hk hr]⟩
  | true =>
    simp only [↓reduceIte] at eb eo
    have em := em.symm
    simp only [Bool.and_eq_true, bne_iff_ne] at em
    subst eb eo
    have h11 := pred_lt em.1 (h.shape.o _ hr1 em.1).2
    refine ⟨lt_trans32 h11 (by decide), fits16_ext em.2, .inr h11, fun vm hk => ?_⟩
    rw [folded em.2, ← UInt64.add_assoc, ← hk.dist _ hr1 em.1, Known.copyOf hk hr]

theorem succ_ok {x : UInt32} (hx : x < 11) : x + 1 < 12 ∧ x + 1 < 16 ∧ x + 1 ≠ 0 ∧ x + 1 - 1 = x := by
  have := lt11 hx
  have e : (x + 1).toNat = x.toNat + 1 := at_add (by show _ + 1 < _; omega)
  refine ⟨UInt32.lt_iff_toNat_lt.mpr (by rw [e]; show _ < 12; omega), UInt32.lt_iff_toNat_lt.mpr (by rw [e]; show _ < 16; omega), fun e0 => ?_, by simp⟩
  rw [e0] at e; exact absurd e (by show ¬ 0 = _; omega)

/-! ## The frame's eight bytes loaded -/

theorem leads_load (h : WfF c o l k F) {d r : UInt32} (hd : d < 16) {a u : UInt16} (addr : ∀ vm, Holds p c o l k F vm → Rg vm 10 + off64 u = Rg vm r + off64 a) {l' : UInt64} {F' : ByteArray}
    (el : l' = if d < 10 then ins (killIn l d) (frameIdx (ext16 u)) (d + 1) else killIn l d) (eF : F' = if d < 10 then w16 F (80 + (frameIdx (ext16 u) <<< 1)) u else F) :
    F'.size = F.size ∧ WfF (killReg c d) (killReg o d) l' (killIn k d) F' ∧
    Leads p (.ldx .b8 d.toUInt8 r.toUInt8 a.toInt16) (Holds p c o l k F) (Holds p (killReg c d) (killReg o d) l' (killIn k d) F') := by
  have hw : writes (.ldx .b8 d.toUInt8 r.toUInt8 a.toInt16) = some d.toUInt8 := rfl
  have hkill := h.kill hd
  by_cases h10 : d < 10
  · rw [ite_eq_left h10] at el eF
    subst el eF
    have h11 := lt_trans32 h10 (show (10 : UInt32) ≤ 11 by decide)
    obtain ⟨s1, s2, s3, s4⟩ := succ_ok h11
    have hi := frameIdx_lt (ext16 u)
    obtain ⟨⟨z, q1, q2, q3, q4⟩, _⟩ := w16_row F h.size hi u
    refine ⟨z, ⟨by rw [z]; exact h.size, ⟨hkill.shape.c, hkill.shape.o, hkill.shape.l.ins hi s1 q2 (by rw [q1]), fun i hi h0 => by rw [q4 i hi]; exact hkill.shape.k i hi h0⟩⟩, fun sys st st' hg hcu hk hs => ?_⟩
    obtain ⟨v, e1, e2, g⟩ := step_writes hw hs
    obtain ⟨a1, a2⟩ := regs_after e1 hg hd
    have hk' := set_known h hd hw hk hs
    have hk2 : Known p.cfg (killReg c d) (killReg o d) (killIn l d) (killIn k d) (rowD (w16 F (80 + (frameIdx (ext16 u) <<< 1)) u) 32) (rowX F 80) (rowX (w16 F (80 + (frameIdx (ext16 u) <<< 1)) u) 112) st'.vm :=
      Known.rows hk' hkill.shape.o (fun i hi _ => q3 i hi) (fun _ _ _ => rfl) (fun i hi _ => q4 i hi)
    refine hk2.insL hi s2 q2 ?_
    have ne10 : (10 : UInt32) ≠ d := fun e => by rw [← e] at h10; exact absurd h10 (by decide)
    rw [q1, s4, a1 h11, a2 10 (by decide) ne10, addr _ hk, e2]; exact g
  · rw [ite_eq_right h10] at el eF
    subst el eF
    exact ⟨rfl, hkill, leads_set h hd hw⟩

/-! ## Stores -/

/-- A store to the frame of a value that is not kept. -/
theorem leads_store (h : WfF c o l k F) {op : IrOpView} {w : MemWidth} {u : UInt16} {b : UInt32} (hb : b.toNat = w.bytes.toNat)
    (hw : ∀ vm, Holds p c o l k F vm → ∃ v, stores vm op = some (w, Rg vm 10 + off64 u, v)) :
    WfF c o (overlap F 80 l (ext16 u) b) (overlap F 112 k (ext16 u) b) F ∧ Leads p op (Holds p c o l k F) (Holds p c o (overlap F 80 l (ext16 u) b) (overlap F 112 k (ext16 u) b) F) := by
  have hb8 : b.toNat ≤ 8 := by rw [hb]; cases w <;> decide
  refine ⟨⟨h.size, h.shape.sub (.refl _) (.refl _) (overlap_sub _ _ _ _ _) (overlap_sub _ _ _ _ _)⟩, fun sys st st' hg hcu hk hs => ?_⟩
  obtain ⟨v, e⟩ := hw _ hk
  obtain ⟨e1, e2⟩ := step_stores e hs
  exact (Known.stored hk (overlap_sub F 80 l (ext16 u) b) (overlap_sub F 112 k (ext16 u) b) e2 (fun i hi h0 => hb ▸ overlap_apart h.shape.l hb8 hi h0) (fun i hi h0 => hb ▸ overlap_apart h.shape.k hb8 hi h0)).same e1 rfl

/-- A register's eight bytes stored to the frame. -/
theorem leads_keep (h : WfF c o l k F) {op : IrOpView} {u : UInt16} {r b : UInt32} (hr : r < 11) (hb : b.toNat = 8)
    (hw : ∀ vm, Holds p c o l k F vm → stores vm op = some (.b8, Rg vm 10 + off64 u, Rg vm r)) :
    let ix := frameIdx (ext16 u)
    let F' := w16 (w16 F (80 + (ix <<< 1)) u) (112 + (ix <<< 1)) u
    F'.size = F.size ∧ WfF c o (ins (overlap F 80 l (ext16 u) b) ix (r + 1)) (ins (overlap F 112 k (ext16 u) b) ix (r + 1)) F' ∧
      Leads p op (Holds p c o l k F) (Holds p c o (ins (overlap F 80 l (ext16 u) b) ix (r + 1)) (ins (overlap F 112 k (ext16 u) b) ix (r + 1)) F') := by
  intro ix F'
  have hi := frameIdx_lt (ext16 u)
  obtain ⟨s1, s2, s3, s4⟩ := succ_ok hr
  obtain ⟨w', L⟩ := leads_store (p := p) h (op := op) (w := .b8) (u := u) (b := b) hb (fun vm hk => ⟨_, hw vm hk⟩)
  obtain ⟨⟨z, q1, q2, q3, q4⟩, _⟩ := w16_row F h.size hi u
  obtain ⟨_, ⟨z', t1, t2, t3, t4⟩⟩ := w16_row (w16 F (80 + (ix <<< 1)) u) (by rw [z]; exact h.size) hi u
  have x1 : rowX F' 80 ix = u := (t4 ix hi).trans q1
  have x2 : ∀ i < 16, i ≠ ix → rowX F' 80 i = rowX F 80 i := fun i h1 h2 => (t4 i h1).trans (q2 i h1 h2)
  have y2 : ∀ i < 16, i ≠ ix → rowX F' 112 i = rowX F 112 i := fun i h1 h2 => (t2 i h1 h2).trans (q4 i h1)
  have dd : ∀ i < 11, rowD F' 32 i = rowD F 32 i := fun i h1 => (t3 i h1).trans (q3 i h1)
  refine ⟨z'.trans z, ⟨by show 144 ≤ F'.size; rw [z'.trans z]; exact h.size, ⟨w'.shape.c, w'.shape.o, w'.shape.l.ins hi s1 x2 (by rw [x1]), w'.shape.k.ins hi s1 y2 (by rw [t1])⟩⟩, fun sys st st' hg hcu hk hs => ?_⟩
  obtain ⟨e1, e2⟩ := step_stores (hw _ hk) hs
  have eR : ∀ i, Rg st'.vm i = Rg st.vm i := fun i => by unfold Rg VmState.getReg; rw [e1]
  have K0 : Known p.cfg c o (overlap F 80 l (ext16 u) b) (overlap F 112 k (ext16 u) b) (rowD F' 32) (rowX F 80) (rowX F 112) st'.vm :=
    Known.rows (L sys st st' hg hcu hk hs) w'.shape.o (fun i hi _ => dd i hi) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  refine (K0.insL hi s2 x2 ?_).insK hi s2 y2 ?_
  · rw [x1, s4, eR, eR]; exact guestMem_loadWithCfg_storeWithCfg_b8_self _ _ _ _ _ e2
  · rw [t1, s4, eR, eR]; exact DeadStoreAndCopyDce.guestMem_storeWithCfg_b8_idempotent _ _ _ e2

/-- A store elsewhere: registers stay, and nothing is known of the frame. -/
theorem leads_wild (h : WfF c o l k F) {op : IrOpView} (hw : ∀ vm : VmState, ∃ e, stores vm op = some e) :
    WfF c o 0 0 F ∧ Leads p op (Holds p c o l k F) (Holds p c o 0 0 F) := by
  refine ⟨⟨h.size, h.shape.sub (.refl _) (.refl _) (.zero _) (.zero _)⟩, fun sys st st' hg hcu hk hs => ?_⟩
  obtain ⟨⟨w, a, v⟩, e⟩ := hw st.vm
  obtain ⟨e1, _⟩ := step_stores e hs
  have eR : ∀ i, Rg st'.vm i = Rg st.vm i := fun i => by unfold Rg VmState.getReg; rw [e1]
  exact ⟨fun r hr h0 => by rw [eR, eR]; exact hk.copy r hr h0, fun r hr h0 => by rw [eR, eR]; exact hk.dist r hr h0, fun i _ h0 => absurd (nib_zero i) h0, fun i _ h0 => absurd (nib_zero i) h0⟩

/-- Branches and `nop`. -/
theorem leads_plain {op : IrOpView} (h : match op with | .ja _ | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .nop _ => True | _ => False) :
    Leads p op (Holds p c o l k F) (Holds p c o l k F) := fun sys st st' _ _ hk hs => by
  obtain ⟨e1, e2⟩ := step_plain h hs
  exact Known.same hk e1 e2

/-! ## The same step -/

theorem cu_reg (vm : VmState) (n : Int64) (r : Reg) : ({ vm with cu := n } : VmState).getReg r = vm.getReg r := rfl

theorem same_ldx {w : MemWidth} {d : Reg} {b r : UInt32} {u a : UInt16} {K : VmState → Prop} (h : ∀ vm, K vm → Rg vm b + off64 u = Rg vm r + off64 a) :
    Same p (.ldx w d b.toUInt8 u.toInt16) (.ldx w d r.toUInt8 a.toInt16) K := fun sys st _ _ hk => by
  have e : st.vm.getReg b.toUInt8 + sextInt64 u.toInt16.toInt = st.vm.getReg r.toUInt8 + sextInt64 a.toInt16.toInt := h _ hk
  simp only [stepOpView, cu_reg, e, IrOpView.slotSpan]
theorem same_stx {w : MemWidth} {b d r r' : UInt32} {u a : UInt16} {K : VmState → Prop} (h : ∀ vm, K vm → Rg vm b + off64 u = Rg vm d + off64 a ∧ Rg vm r' = Rg vm r) :
    Same p (.stx w b.toUInt8 r'.toUInt8 u.toInt16) (.stx w d.toUInt8 r.toUInt8 a.toInt16) K := fun sys st _ _ hk => by
  obtain ⟨h1, h2⟩ := h _ hk
  have e : st.vm.getReg b.toUInt8 + sextInt64 u.toInt16.toInt = st.vm.getReg d.toUInt8 + sextInt64 a.toInt16.toInt := h1
  have e2 : st.vm.getReg r'.toUInt8 = st.vm.getReg r.toUInt8 := h2
  simp only [stepOpView, cu_reg, e, e2, IrOpView.slotSpan]
theorem same_stImm {w : MemWidth} {b d : UInt32} {u a : UInt16} {i : Int32} {K : VmState → Prop} (h : ∀ vm, K vm → Rg vm b + off64 u = Rg vm d + off64 a) :
    Same p (.stImm w b.toUInt8 u.toInt16 i) (.stImm w d.toUInt8 a.toInt16 i) K := fun sys st _ _ hk => by
  have e : st.vm.getReg b.toUInt8 + sextInt64 u.toInt16.toInt = st.vm.getReg d.toUInt8 + sextInt64 a.toInt16.toInt := h _ hk
  simp only [stepOpView, cu_reg, e, IrOpView.slotSpan]

/-- A frame load of what a register holds. -/
theorem same_hit {d : Reg} {r v : UInt32} {a : UInt16} {K : VmState → Prop} (h : ∀ vm, K vm → vm.mem.loadWithCfg p.cfg .b8 (Rg vm r + off64 a) = some (Rg vm v)) :
    Same p (.alu64Reg .mov d v.toUInt8) (.ldx .b8 d r.toUInt8 a.toInt16) K := fun sys st _ _ hk => by
  have e : st.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg r.toUInt8 + sextInt64 a.toInt16.toInt) = some (st.vm.getReg v.toUInt8) := h _ hk
  simp only [stepOpView, cu_reg, e, evalAlu64, IrOpView.slotSpan, Bool.false_and]
/-- A store of what the frame holds. -/
theorem same_known {d r : UInt32} {a : UInt16} {K : VmState → Prop} (h : ∀ vm, K vm → vm.mem.storeWithCfg p.cfg .b8 (Rg vm d + off64 a) (Rg vm r) = some vm.mem) :
    Same p (.nop 1) (.stx .b8 d.toUInt8 r.toUInt8 a.toInt16) K := fun sys st _ hcu hk => by
  have e : st.vm.mem.storeWithCfg p.cfg .b8 (st.vm.getReg d.toUInt8 + sextInt64 a.toInt16.toInt) (st.vm.getReg r.toUInt8) = some st.vm.mem := h _ hk
  rw [stepOpView_nop1_of_pos_cu p sys st hcu]
  simp only [stepOpView, cu_reg, e, IrOpView.slotSpan, Bool.false_and]

theorem same_alu {op : AluOp} {d : Reg} {r r' : UInt32} {K : VmState → Prop} (h : ∀ vm, K vm → Rg vm r' = Rg vm r) :
    Same p (.alu64Reg op d r'.toUInt8) (.alu64Reg op d r.toUInt8) K ∧ Same p (.alu32Reg op d r'.toUInt8) (.alu32Reg op d r.toUInt8) K := by
  constructor <;> intro sys st _ _ hk <;>
    · have e : st.vm.getReg r'.toUInt8 = st.vm.getReg r.toUInt8 := h _ hk
      simp only [stepOpView, cu_reg, e, IrOpView.slotSpan]
theorem same_jcc {q : JmpCond} {off : Int16} {i : Int32} {d d' r r' : UInt32} {K : VmState → Prop} (h : ∀ vm, K vm → Rg vm d' = Rg vm d ∧ Rg vm r' = Rg vm r) :
    Same p (.jcc64Imm q d'.toUInt8 off i) (.jcc64Imm q d.toUInt8 off i) K ∧ Same p (.jcc32Imm q d'.toUInt8 off i) (.jcc32Imm q d.toUInt8 off i) K ∧
    Same p (.jcc64Reg q d'.toUInt8 r'.toUInt8 off) (.jcc64Reg q d.toUInt8 r.toUInt8 off) K ∧ Same p (.jcc32Reg q d'.toUInt8 r'.toUInt8 off) (.jcc32Reg q d.toUInt8 r.toUInt8 off) K := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro sys st _ _ hk <;>
    · obtain ⟨h1, h2⟩ := h _ hk
      have e1 : st.vm.getReg d'.toUInt8 = st.vm.getReg d.toUInt8 := h1
      have e2 : st.vm.getReg r'.toUInt8 = st.vm.getReg r.toUInt8 := h2
      simp only [stepOpView, cu_reg, e1, e2, IrOpView.slotSpan]; try rfl

end

end Trjitt.Ir.FlatOptimizer.Fwd
