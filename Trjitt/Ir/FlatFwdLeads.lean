-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatFwdStep

/-!
# The new tables hold behind the operation

One lemma for each way `forward` writes the tables: a register changes, a move, a constant added, a load and a store.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Fwd

open Trjitt.Sbpf Trjitt.FastByteSlab

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

/-! ## Rows after a write -/

theorem at32 (t : ByteArray) {r : UInt32} (hr : r < 16) : rowD t 32 r = baReadU32LE t (32 + 4 * r.toNat) := rowD_at t (a := 32) (by decide) hr
theorem at80 (t : ByteArray) {r : UInt32} (hr : r < 16) : rowX t 80 r = baReadU16LE t (80 + 2 * r.toNat) := rowX_at t (a := 80) (by decide) hr
theorem at112 (t : ByteArray) {r : UInt32} (hr : r < 16) : rowX t 112 r = baReadU16LE t (112 + 2 * r.toNat) := rowX_at t (a := 112) (by decide) hr

theorem w32_row (F : ByteArray) (h : 144 ≤ F.size) {d : UInt32} (hd : d < 11) (v : UInt32) :
    let F' := w32 F (32 + (d <<< 2)) v
    F'.size = F.size ∧ rowD F' 32 d = v ∧ (∀ i < 11, i ≠ d → rowD F' 32 i = rowD F 32 i) ∧ (∀ i < 16, rowX F' 80 i = rowX F 80 i) ∧ ∀ i < 16, rowX F' 112 i = rowX F 112 i := by
  have hd' := lt11 hd
  have hd16 : d < 16 := lt_trans32 hd (by decide)
  have e : w32 F (32 + (d <<< 2)) v = baWriteU32LE F (32 + 4 * d.toNat) v := by
    show baWriteU32LE F (32 + HShiftLeft.hShiftLeft d (2 : UInt32)).toNat v = _
    rw [at_add (by rw [shl2_nat hd16]; show 32 + _ < _; omega), shl2_nat hd16]; rfl
  dsimp only
  rw [e]
  refine ⟨by simp, ?_, fun i hi hne => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [at32 _ hd16]; exact baReadU32LE_write_self _ _ _ (by omega)
  · have := u32_ne hne; have := lt11 hi
    rw [at32 _ (lt_trans32 hi (by decide)), at32 _ (lt_trans32 hi (by decide))]
    exact baReadU32LE_write_disjoint _ _ _ _ (by omega)
  · have := lt16 hi
    first | rw [at80 _ hi, at80 _ hi] | rw [at112 _ hi, at112 _ hi]
    exact r16_kept (kept_w32 _ _ _ _ _ (by omega)) (by simp)
  · have := lt16 hi
    first | rw [at80 _ hi, at80 _ hi] | rw [at112 _ hi, at112 _ hi]
    exact r16_kept (kept_w32 _ _ _ _ _ (by omega)) (by simp)

theorem w16_row (F : ByteArray) (h : 144 ≤ F.size) {d : UInt32} (hd : d < 16) (v : UInt16) :
    (let F' := w16 F (80 + (d <<< 1)) v
     F'.size = F.size ∧ rowX F' 80 d = v ∧ (∀ i < 16, i ≠ d → rowX F' 80 i = rowX F 80 i) ∧ (∀ i < 11, rowD F' 32 i = rowD F 32 i) ∧ ∀ i < 16, rowX F' 112 i = rowX F 112 i) ∧
    (let F' := w16 F (112 + (d <<< 1)) v
     F'.size = F.size ∧ rowX F' 112 d = v ∧ (∀ i < 16, i ≠ d → rowX F' 112 i = rowX F 112 i) ∧ (∀ i < 11, rowD F' 32 i = rowD F 32 i) ∧ ∀ i < 16, rowX F' 80 i = rowX F 80 i) := by
  have hd' := lt16 hd
  have e : w16 F (80 + (d <<< 1)) v = baWriteU16LE F (80 + 2 * d.toNat) v := by
    show baWriteU16LE F (80 + HShiftLeft.hShiftLeft d (1 : UInt32)).toNat v = _
    rw [at_add (by rw [shl1_nat hd]; show 80 + _ < _; omega), shl1_nat hd]; rfl
  have e' : w16 F (112 + (d <<< 1)) v = baWriteU16LE F (112 + 2 * d.toNat) v := by
    show baWriteU16LE F (112 + HShiftLeft.hShiftLeft d (1 : UInt32)).toNat v = _
    rw [at_add (by rw [shl1_nat hd]; show 112 + _ < _; omega), shl1_nat hd]; rfl
  dsimp only
  rw [e, e']
  have out : ∀ (a b n : Nat), b + n ≤ a ∨ a + 2 ≤ b → Copied (baWriteU16LE F a v) b F b n := fun a b n h => kept_w16 _ _ _ _ _ h
  refine ⟨⟨by simp, ?_, fun i hi hne => ?_, fun i hi => ?_, fun i hi => ?_⟩, ⟨by simp, ?_, fun i hi hne => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · (first | rw [at80 _ hd] | rw [at112 _ hd]); exact baReadU16LE_write_self _ _ _ (by omega)
  · have := u32_ne hne; have := lt16 hi
    first | rw [at80 _ hi, at80 _ hi] | rw [at112 _ hi, at112 _ hi]
    exact r16_kept (out _ _ _ (by omega)) (by simp)
  · have := lt11 hi
    rw [at32 _ (lt_trans32 hi (by decide)), at32 _ (lt_trans32 hi (by decide))]
    exact r32_kept (out _ _ _ (by omega)) (by simp)
  · have := lt16 hi
    first | rw [at80 _ hi, at80 _ hi] | rw [at112 _ hi, at112 _ hi]
    exact r16_kept (out _ _ _ (by omega)) (by simp)
  · (first | rw [at80 _ hd] | rw [at112 _ hd]); exact baReadU16LE_write_self _ _ _ (by omega)
  · have := u32_ne hne; have := lt16 hi
    first | rw [at80 _ hi, at80 _ hi] | rw [at112 _ hi, at112 _ hi]
    exact r16_kept (out _ _ _ (by omega)) (by simp)
  · have := lt11 hi
    rw [at32 _ (lt_trans32 hi (by decide)), at32 _ (lt_trans32 hi (by decide))]
    exact r32_kept (out _ _ _ (by omega)) (by simp)
  · have := lt16 hi
    first | rw [at80 _ hi, at80 _ hi] | rw [at112 _ hi, at112 _ hi]
    exact r16_kept (out _ _ _ (by omega)) (by simp)

/-! ## A register changes -/

section
variable {p : PackedIrProg} {c o l k : UInt64} {F : ByteArray}

abbrev Holds (p : PackedIrProg) (c o l k : UInt64) (F : ByteArray) : VmState → Prop := InF p.cfg c o l k F

theorem WfF.kill (h : WfF c o l k F) {d : UInt32} (hd : d < 16) : WfF (killReg c d) (killReg o d) (killIn l d) (killIn k d) F := ⟨h.size, h.shape.kill hd⟩

theorem set_known (h : WfF c o l k F) {d : UInt32} (hd : d < 16) {op : IrOpView} (hw : writes op = some d.toUInt8) {sys : SyscallHandler} {st st' : PackedIrState}
    (hk : Holds p c o l k F st.vm) (hs : Reaches (stepOpView p sys op st false) st') : Holds p (killReg c d) (killReg o d) (killIn l d) (killIn k d) F st'.vm := by
  obtain ⟨v, e1, e2, _⟩ := step_writes hw hs
  exact (Known.set hk h.shape hd v).same e1 e2
theorem leads_set (h : WfF c o l k F) {d : UInt32} (hd : d < 16) {op : IrOpView} (hw : writes op = some d.toUInt8) :
    Leads p op (Holds p c o l k F) (Holds p (killReg c d) (killReg o d) (killIn l d) (killIn k d) F) := fun _ _ _ _ _ hk hs => set_known h hd hw hk hs
/-- Fewer facts. -/
theorem Leads.less {c' o' l' k' : UInt64} {op : IrOpView} {K : VmState → Prop} (h : Leads p op K (Holds p c o l k F)) (hc : Sub c' c) (ho : Sub o' o) (hl : Sub l' l) (hk : Sub k' k) :
    Leads p op K (Holds p c' o' l' k' F) := fun s a b h1 h2 h3 h4 => Known.sub (h s a b h1 h2 h3 h4) hc ho hl hk
theorem Holds.none (vm : VmState) : Holds p 0 0 0 0 F vm := Known.none _ _ _ _ _

/-- Registers as the numbers `forward` has of them. -/
theorem regs_after {vm vm' : VmState} {d : UInt32} {v : UInt64} (e : vm'.regs = (vm.setReg d.toUInt8 v).regs) (hr : RegsWf vm) (hd : d < 16) :
    (d < 11 → Rg vm' d = v) ∧ ∀ r < 16, r ≠ d → Rg vm' r = Rg vm r := by
  have q : ∀ r, Rg vm' r = Rg (vm.setReg d.toUInt8 v) r := fun r => by unfold Rg VmState.getReg; rw [e]
  exact ⟨fun h => by rw [q]; exact R_set_self hr h v, fun r h hne => by rw [q]; exact R_set_ne vm h hd hne v⟩

/-! ### An entry for the changed register in `o` -/

theorem dist_entry (h : WfF c o l k F) {d v w : UInt32} (hd : d < 11) (hv : v ≠ 0) (hv12 : v < 12) {op : IrOpView} (hw : writes op = some d.toUInt8) (hvd : v ≠ d + 1)
    (val : ∀ vm u, Holds p c o l k F vm → Gives p vm u op → u = Rg vm (v - 1) + dist64 w) :
    WfF (killReg c d) (ins (killReg o d) d v) (killIn l d) (killIn k d) (w32 F (32 + (d <<< 2)) w) ∧
    Leads p op (Holds p c o l k F) (Holds p (killReg c d) (ins (killReg o d) d v) (killIn l d) (killIn k d) (w32 F (32 + (d <<< 2)) w)) := by
  have hd16 : d < 16 := lt_trans32 hd (by decide)
  have w' := h.kill hd16
  obtain ⟨s, r1, r2, r3, r4⟩ := w32_row F h.size hd w
  refine ⟨⟨by rw [s]; exact h.size, ?_⟩, fun sys st st' hr _ hk hs => ?_⟩
  · have := w'.shape.rows (x' := rowX (w32 F (32 + (d <<< 2)) w) 80) (y' := rowX (w32 F (32 + (d <<< 2)) w) 112) (fun i hi _ => r3 i hi) (fun i hi _ => r4 i hi)
    exact ⟨this.c, this.o.ins hd hv12, this.l, this.k⟩
  · obtain ⟨u, e1, e2, g⟩ := step_writes hw hs
    obtain ⟨a1, a2⟩ := regs_after e1 hr hd16
    have hk' := set_known h hd16 hw hk hs
    have hk2 : Known p.cfg (killReg c d) (killReg o d) (killIn l d) (killIn k d) (rowD F 32) (rowX (w32 F (32 + (d <<< 2)) w) 80) (rowX (w32 F (32 + (d <<< 2)) w) 112) st'.vm :=
      Known.rows hk' w'.shape.o (fun _ _ _ => rfl) (fun i hi _ => r3 i hi) (fun i hi _ => r4 i hi)
    refine hk2.insO hd16 (lt_trans32 hv12 (by decide)) r2 w'.shape.o ?_
    rw [r1, a1 hd, a2 _ (pred_lt16 hv (lt_trans32 hv12 (by decide))) (fun e => hvd (pred_eq hv e))]
    exact val _ _ hk g

/-! ### `mov d, r` -/

theorem leads_mov (h : WfF c o l k F) {d r : UInt32} (hd : d < 11) (hr : r < 11) {c' o' : UInt64} {w : UInt32}
    (ec : c' = if d == r then c else ins (killReg c d) d ((if copyOf c r != d then copyOf c r else r) + 1))
    (eo : (o', w) = if d == copyOf c r then (o, rowD F 32 d) else
      if nib o (copyOf c r) != 0 && nib o (copyOf c r) != d + 1 then (ins (killReg o d) d (nib o (copyOf c r)), rowD F 32 (copyOf c r)) else (ins (killReg o d) d (copyOf c r + 1), 0)) :
    WfF c' o' (killIn l d) (killIn k d) (w32 F (32 + (d <<< 2)) w) ∧
    Leads p (.alu64Reg .mov d.toUInt8 r.toUInt8) (Holds p c o l k F) (Holds p c' o' (killIn l d) (killIn k d) (w32 F (32 + (d <<< 2)) w)) := by
  have hd16 : d < 16 := lt_trans32 hd (by decide)
  have hr16 : r < 16 := lt_trans32 hr (by decide)
  have hw : writes (.alu64Reg .mov d.toUInt8 r.toUInt8) = some d.toUInt8 := rfl
  have hx : copyOf c r < 11 := (h.shape.c.copyOf hr16).elim (fun e => by rw [e]; exact hr) id
  have hx16 : copyOf c r < 16 := lt_trans32 hx (by decide)
  have suc : ∀ {x : UInt32}, x < 11 → x + 1 < 12 ∧ x + 1 ≠ 0 ∧ x + 1 - 1 = x := fun {x} hx => by
    have := lt11 hx
    have e : (x + 1).toNat = x.toNat + 1 := at_add (by show _ + 1 < _; omega)
    refine ⟨UInt32.lt_iff_toNat_lt.mpr (by rw [e]; show _ < 12; omega), fun e0 => ?_, by simp⟩
    rw [e0] at e; exact absurd e (by show ¬ 0 = _; omega)
  -- the copies, and the distances, each with the other tables killed
  have killed := h.kill hd16
  obtain ⟨s, r1, r2, r3, r4⟩ := w32_row F h.size hd w
  have unmoved : d = copyOf c r → ∀ (st st' : PackedIrState) (u : UInt64), RegsWf st.vm → Holds p c o l k F st.vm → st'.vm.regs = (st.vm.setReg d.toUInt8 u).regs → u = Rg st.vm r →
      ∀ i < 16, Rg st'.vm i = Rg st.vm i := fun e st st' u hg hk e1 g i hi => by
    obtain ⟨a1, a2⟩ := regs_after e1 hg hd16
    by_cases hid : i = d
    · rw [hid, a1 hd, g, ← Known.copyOf hk hr16, e]
    · exact a2 i hi hid
  have partC : Regs c' ∧ ∀ sys (st st' : PackedIrState), RegsWf st.vm → Holds p c o l k F st.vm → Reaches (stepOpView p sys (.alu64Reg .mov d.toUInt8 r.toUInt8) st false) st' →
      ∀ i < 16, nib c' i ≠ 0 → Rg st'.vm i = Rg st'.vm (nib c' i - 1) := by
    by_cases hdr : d = r
    · have ec : c' = c := ec.trans (ite_eq_left (by simp [hdr]))
      rw [ec]
      refine ⟨h.shape.c, fun sys st st' hg hk hs i hi h0 => ?_⟩
      obtain ⟨u, e1, e2, g⟩ := step_writes hw hs
      obtain ⟨a1, a2⟩ := regs_after e1 hg hd16
      have same : ∀ i < 16, Rg st'.vm i = Rg st.vm i := fun i hi => by
        by_cases hid : i = d
        · rw [hid, a1 hd, hdr]; exact g
        · exact a2 i hi hid
      rw [same i hi, same _ (pred_lt16 h0 (nib_lt _ _))]; exact hk.copy i hi h0
    · have ec := ec.trans (ite_eq_right (by simpa using hdr))
      let x := if copyOf c r != d then copyOf c r else r
      have x11 : x < 11 := by show (if _ then _ else _) < _; split <;> assumption
      have xd : x ≠ d := by
        show (if copyOf c r != d then copyOf c r else r) ≠ d
        split
        · rename_i hc; simpa using hc
        · exact fun e => hdr e.symm
      have xv : ∀ vm, Holds p c o l k F vm → Rg vm x = Rg vm r := fun vm hk => by
        show Rg vm (if copyOf c r != d then copyOf c r else r) = _
        split
        · exact Known.copyOf hk hr16
        · rfl
      obtain ⟨s1, s2, s3⟩ := suc x11
      have ec : c' = ins (killReg c d) d (x + 1) := ec
      rw [ec]
      refine ⟨killed.shape.c.ins hd s1, fun sys st st' hg hk hs => ?_⟩
      obtain ⟨u, e1, e2, g⟩ := step_writes hw hs
      obtain ⟨a1, a2⟩ := regs_after e1 hg hd16
      have := (set_known h hd16 hw hk hs).insC hd16 (lt_trans32 s1 (by decide)) (by rw [s3, a1 hd, a2 x (lt_trans32 x11 (by decide)) xd, xv _ hk]; exact g)
      exact this.copy
  have partO : Regs o' ∧ ∀ sys (st st' : PackedIrState), RegsWf st.vm → ¬ st.vm.cu ≤ 0 → Holds p c o l k F st.vm → Reaches (stepOpView p sys (.alu64Reg .mov d.toUInt8 r.toUInt8) st false) st' →
      ∀ i < 16, nib o' i ≠ 0 → Rg st'.vm i = Rg st'.vm (nib o' i - 1) + dist64 (rowD (w32 F (32 + (d <<< 2)) w) 32 i) := by
    by_cases hdr : d = copyOf c r
    · rw [ite_eq_left (by simp [← hdr])] at eo
      obtain ⟨rfl, ew⟩ := Prod.mk.inj eo
      refine ⟨h.shape.o, fun sys st st' hg _ hk hs i hi h0 => ?_⟩
      obtain ⟨u, e1, e2, g⟩ := step_writes hw hs
      have same := unmoved hdr st st' u hg hk e1 g
      have i11 := (h.shape.o i hi h0).1
      rw [same i hi, same _ (pred_lt16 h0 (nib_lt _ _)), show rowD (w32 F (32 + (d <<< 2)) w) 32 i = rowD F 32 i from ?_]
      · exact hk.dist i hi h0
      · by_cases hid : i = d
        · rw [hid, r1, ew]
        · exact r2 i i11 hid
    · rw [ite_eq_right (by simpa using hdr)] at eo
      by_cases hv : (nib o (copyOf c r) != 0 && nib o (copyOf c r) != d + 1) = true
      · rw [ite_eq_left hv] at eo
        obtain ⟨rfl, ew⟩ := Prod.mk.inj eo
        simp only [Bool.and_eq_true, bne_iff_ne] at hv
        have := dist_entry (p := p) h (w := w) hd hv.1 (h.shape.o _ hx16 hv.1).2 hw hv.2 (fun vm u hk g => by
          rw [ew, ← hk.dist _ hx16 hv.1, Known.copyOf hk hr16]; exact g)
        exact ⟨this.1.shape.o, fun sys st st' h1 h2 h3 h4 => (this.2 sys st st' h1 h2 h3 h4).dist⟩
      · rw [ite_eq_right hv] at eo
        obtain ⟨rfl, ew⟩ := Prod.mk.inj eo
        obtain ⟨s1, s2, s3⟩ := suc hx
        have := dist_entry (p := p) h (w := w) hd s2 s1 hw (fun e => hdr (by have := congrArg (· - 1) e; simpa using this.symm)) (fun vm u hk g => by
          rw [ew, s3, Known.copyOf hk hr16, show dist64 0 = 0 from rfl, UInt64.add_zero]; exact g)
        exact ⟨this.1.shape.o, fun sys st st' h1 h2 h3 h4 => (this.2 sys st st' h1 h2 h3 h4).dist⟩
  have sh := killed.shape.rows (x' := rowX (w32 F (32 + (d <<< 2)) w) 80) (y' := rowX (w32 F (32 + (d <<< 2)) w) 112) (fun i hi _ => r3 i hi) (fun i hi _ => r4 i hi)
  refine ⟨⟨by rw [s]; exact h.size, partC.1, partO.1, sh.l, sh.k⟩, fun sys st st' hg hcu hk hs => ?_⟩
  have hk2 : Known p.cfg (killReg c d) (killReg o d) (killIn l d) (killIn k d) (rowD F 32) (rowX (w32 F (32 + (d <<< 2)) w) 80) (rowX (w32 F (32 + (d <<< 2)) w) 112) st'.vm :=
    Known.rows (set_known h hd16 hw hk hs) killed.shape.o (fun _ _ _ => rfl) (fun i hi _ => r3 i hi) (fun i hi _ => r4 i hi)
  exact ⟨partC.2 sys st st' hg hk hs, partO.2 sys st st' hg hcu hk hs, hk2.load, hk2.store⟩

/-! ### A constant added to a register -/

theorem leads_add (h : WfF c o l k F) {d w : UInt32} (hd : d < 16) (sub : Bool) (hsw : sub = true → p.version.swapSubImm = false) (h0 : nib o d ≠ 0) (hne : nib o d ≠ d + 1)
    {a : Int64} (ea : a = if sub then (rowD F 32 d).toInt32.toInt64 - w.toInt32.toInt64 else (rowD F 32 d).toInt32.toInt64 + w.toInt32.toInt64) (hfit : (a == a.toInt32.toInt64) = true) :
    WfF (killReg c d) (ins (killReg o d) d (nib o d)) (killIn l d) (killIn k d) (w32 F (32 + (d <<< 2)) a.toInt32.toUInt32) ∧
    Leads p (.alu64Imm (if sub then .sub else .add) d.toUInt8 w.toInt32) (Holds p c o l k F)
      (Holds p (killReg c d) (ins (killReg o d) d (nib o d)) (killIn l d) (killIn k d) (w32 F (32 + (d <<< 2)) a.toInt32.toUInt32)) := by
  obtain ⟨h11, h12⟩ := h.shape.o d hd h0
  refine dist_entry h h11 h0 h12 rfl hne fun vm u hk g => ?_
  have e := hk.dist d hd h0
  cases sub with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ea g
    subst ea
    rw [moved_add hfit, ← UInt64.add_assoc, ← e]; exact g
  | true =>
    simp only [↓reduceIte] at ea g
    subst ea
    have g := g (hsw rfl)
    rw [moved_sub hfit, g, show vm.getReg d.toUInt8 = Rg vm d from rfl, e]
    show _ + _ - dist64 w = _
    rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc]

end

end Trjitt.Ir.FlatOptimizer.Fwd
