-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatFwdNibbles
import Trjitt.Ir.StackAliasFold

/-!
# What the four tables of `forward` say of the machine

`c`, `o`, `l`, `k` are the words of nibbles; `d` the distances of `o`, `x` and `y` the offsets of `l` and `k`. The lemmas say what is known behind a write to a register and behind a store.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Fwd

open Trjitt.Sbpf Trjitt.FastByteSlab

/-- The register with number `r`. -/
def Rg (vm : VmState) (r : UInt32) : UInt64 := vm.getReg r.toUInt8
/-- An offset of 16 bits as the walk holds it, and as an address has it; and a distance as an address has it. -/
def ext16 (u : UInt16) : UInt32 := u.toInt16.toInt32.toUInt32
def off64 (u : UInt16) : UInt64 := sextInt64 u.toInt16.toInt
def dist64 (w : UInt32) : UInt64 := sextInt64 w.toInt32.toInt

structure Known (cfg : AgaveConfig) (c o l k : UInt64) (d : UInt32 → UInt32) (x y : UInt32 → UInt16) (vm : VmState) : Prop where
  copy  : ∀ r < 16, nib c r ≠ 0 → Rg vm r = Rg vm (nib c r - 1)
  dist  : ∀ r < 16, nib o r ≠ 0 → Rg vm r = Rg vm (nib o r - 1) + dist64 (d r)
  load  : ∀ i < 16, nib l i ≠ 0 → vm.mem.loadWithCfg cfg .b8 (Rg vm 10 + off64 (x i)) = some (Rg vm (nib l i - 1))
  store : ∀ i < 16, nib k i ≠ 0 → vm.mem.storeWithCfg cfg .b8 (Rg vm 10 + off64 (y i)) (Rg vm (nib k i - 1)) = some vm.mem

/-- A table by registers names registers below 11 only, and has entries for them only. -/
def Regs (t : UInt64) : Prop := ∀ r < 16, nib t r ≠ 0 → r < 11 ∧ nib t r < 12
/-- A table by places in the frame: an entry sits where its offset says. -/
def Places (t : UInt64) (x : UInt32 → UInt16) : Prop := ∀ i < 16, nib t i ≠ 0 → nib t i < 12 ∧ frameIdx (ext16 (x i)) = i

structure Shape (c o l k : UInt64) (x y : UInt32 → UInt16) : Prop where
  c : Regs c
  o : Regs o
  l : Places l x
  k : Places k y

/-! ## Numbers -/

theorem u8_small {a : UInt32} (h : a < 16) : a.toUInt8.toNat = a.toNat := by
  rw [UInt32.toNat_toUInt8]; have := lt16 h; omega
theorem u8_ne {a b : UInt32} (ha : a < 16) (hb : b < 16) (h : a ≠ b) : a.toUInt8 ≠ b.toUInt8 := fun e =>
  u32_ne h (by rw [← u8_small ha, ← u8_small hb, e])
theorem pred_toNat {a : UInt32} (h : a ≠ 0) : (a - 1).toNat = a.toNat - 1 := by
  have h0 : a.toNat ≠ 0 := fun e => h (UInt32.toNat_inj.mp e)
  have h1 : (1 : UInt32) ≤ a := UInt32.le_iff_toNat_le.mpr (by show 1 ≤ a.toNat; omega)
  rw [UInt32.toNat_sub_of_le _ _ h1]; rfl
theorem pred_lt {a : UInt32} (h : a ≠ 0) (h12 : a < 12) : a - 1 < 11 := by
  rw [UInt32.lt_iff_toNat_lt] at h12 ⊢; rw [pred_toNat h]
  have : (12 : UInt32).toNat = 12 := rfl
  have : (11 : UInt32).toNat = 11 := rfl
  have h0 : a.toNat ≠ 0 := fun e => h (UInt32.toNat_inj.mp e)
  omega
theorem pred_lt16 {a : UInt32} (h : a ≠ 0) (h16 : a < 16) : a - 1 < 16 := by
  rw [UInt32.lt_iff_toNat_lt] at h16 ⊢; rw [pred_toNat h]; omega
theorem lt_trans32 {a b c : UInt32} (h : a < b) (k : b ≤ c) : a < c := by
  rw [UInt32.lt_iff_toNat_lt] at h ⊢; rw [UInt32.le_iff_toNat_le] at k; omega
theorem pred_eq {a b : UInt32} (h : a ≠ 0) (e : a - 1 = b) : a = b + 1 := by rw [← e]; simp

theorem R_set_self {vm : VmState} (h : RegsWf vm) {r : UInt32} (hr : r < 11) (v : UInt64) : Rg (vm.setReg r.toUInt8 v) r = v :=
  vmState_getReg_setReg_self vm _ v (by
    have h1 := u8_small (lt_trans32 hr (by decide)); have h2 : r.toNat < 11 := UInt32.lt_iff_toNat_lt.mp hr
    unfold RegsWf at h; omega)
theorem R_set_ne (vm : VmState) {r d : UInt32} (hr : r < 16) (hd : d < 16) (h : r ≠ d) (v : UInt64) : Rg (vm.setReg d.toUInt8 v) r = Rg vm r :=
  vmState_getReg_setReg_ne vm _ _ v (u8_ne hr hd h)

/-! ## The tables behind a step -/

section
variable {cfg : AgaveConfig} {c o l k c' o' l' k' : UInt64} {d : UInt32 → UInt32} {x y : UInt32 → UInt16} {vm vm' : VmState}

theorem Regs.sub {t t' : UInt64} (h : Regs t) (s : Sub t' t) : Regs t' := fun r hr h0 => by have e := s.ne hr h0; rw [e] at h0 ⊢; exact h r hr h0
theorem Places.sub {t t' : UInt64} (h : Places t x) (s : Sub t' t) : Places t' x := fun r hr h0 => by have e := s.ne hr h0; rw [e] at h0 ⊢; exact h r hr h0
theorem Regs.zero : Regs 0 := fun r _ h => absurd (nib_zero r) h
theorem Places.zero : Places 0 x := fun r _ h => absurd (nib_zero r) h

theorem Shape.sub (h : Shape c o l k x y) (hc : Sub c' c) (ho : Sub o' o) (hl : Sub l' l) (hk : Sub k' k) : Shape c' o' l' k' x y :=
  ⟨h.c.sub hc, h.o.sub ho, h.l.sub hl, h.k.sub hk⟩

theorem Known.sub (h : Known cfg c o l k d x y vm) (hc : Sub c' c) (ho : Sub o' o) (hl : Sub l' l) (hk : Sub k' k) : Known cfg c' o' l' k' d x y vm where
  copy r hr h0 := by have e := hc.ne hr h0; rw [e] at h0 ⊢; exact h.copy r hr h0
  dist r hr h0 := by have e := ho.ne hr h0; rw [e] at h0 ⊢; exact h.dist r hr h0
  load r hr h0 := by have e := hl.ne hr h0; rw [e] at h0 ⊢; exact h.load r hr h0
  store r hr h0 := by have e := hk.ne hr h0; rw [e] at h0 ⊢; exact h.store r hr h0

theorem Known.none (cfg : AgaveConfig) (d : UInt32 → UInt32) (x y : UInt32 → UInt16) (vm : VmState) : Known cfg 0 0 0 0 d x y vm :=
  ⟨fun r _ h => absurd (nib_zero r) h, fun r _ h => absurd (nib_zero r) h, fun r _ h => absurd (nib_zero r) h, fun r _ h => absurd (nib_zero r) h⟩

theorem Known.same (h : Known cfg c o l k d x y vm) (hr : vm'.regs = vm.regs) (hm : vm'.mem = vm.mem) : Known cfg c o l k d x y vm' := by
  have e : ∀ r, Rg vm' r = Rg vm r := fun r => by unfold Rg VmState.getReg; rw [hr]
  constructor
  · intro r h1 h2; rw [e, e]; exact h.copy r h1 h2
  · intro r h1 h2; rw [e, e]; exact h.dist r h1 h2
  · intro r h1 h2; rw [e, e, hm]; exact h.load r h1 h2
  · intro r h1 h2; rw [e, e, hm]; exact h.store r h1 h2

/-- Register `n` changes. -/
theorem Known.set (h : Known cfg c o l k d x y vm) (s : Shape c o l k x y) {n : UInt32} (hn : n < 16) (v : UInt64) :
    Known cfg (killReg c n) (killReg o n) (killIn l n) (killIn k n) d x y (vm.setReg n.toUInt8 v) := by
  have named : ∀ {a : UInt32}, a ≠ 0 → a < 12 → (n < 15 → a ≠ n + 1) → Rg (vm.setReg n.toUInt8 v) (a - 1) = Rg vm (a - 1) := fun h0 h12 hne =>
    R_set_ne vm (lt_trans32 (pred_lt h0 h12) (by decide)) hn (fun e => by
      by_cases h15 : n < 15
      · exact hne h15 (pred_eq h0 e)
      · have h1 := UInt32.lt_iff_toNat_lt.mp (pred_lt h0 h12)
        rw [e] at h1
        exact h15 (UInt32.lt_iff_toNat_lt.mpr (Nat.lt_trans h1 (by decide)))) v
  have ten : (n < 15 → n ≠ 10) → Rg (vm.setReg n.toUInt8 v) 10 = Rg vm 10 := fun hne =>
    R_set_ne vm (by decide) hn (fun e => hne (by rw [← e]; decide) e.symm) v
  have kr : ∀ {t : UInt64}, Regs t → ∀ r < 16, nib (killReg t n) r ≠ 0 →
      nib (killReg t n) r = nib t r ∧ Rg (vm.setReg n.toUInt8 v) r = Rg vm r ∧ Rg (vm.setReg n.toUInt8 v) (nib t r - 1) = Rg vm (nib t r - 1) := fun {t} ht r hr h0 => by
    have e := (killReg_sub t hn).ne hr h0
    refine ⟨e, R_set_ne vm hr hn (fun e => by subst e; exact h0 (killReg_self t hn)) v, ?_⟩
    have h1 := fun h15 => (killReg_ne t h15 hr).resolve_left h0
    rw [e] at h0 h1
    exact named h0 (ht r hr h0).2 h1
  have kp : ∀ {t : UInt64} {x}, Places t x → ∀ r < 16, nib (killIn t n) r ≠ 0 →
      nib (killIn t n) r = nib t r ∧ Rg (vm.setReg n.toUInt8 v) 10 = Rg vm 10 ∧ Rg (vm.setReg n.toUInt8 v) (nib t r - 1) = Rg vm (nib t r - 1) := fun {t x} ht r hr h0 => by
    have e := (killIn_sub t n).ne hr h0
    have h1 := fun h15 => (killIn_ne t h15 hr).resolve_left h0
    rw [e] at h0 h1
    exact ⟨e, ten fun h => (h1 h).2, named h0 (ht r hr h0).1 fun h => (h1 h).1⟩
  constructor
  · intro r hr h0; obtain ⟨e, e1, e2⟩ := kr s.c r hr h0; rw [e] at h0 ⊢; rw [e1, e2]; exact h.copy r hr h0
  · intro r hr h0; obtain ⟨e, e1, e2⟩ := kr s.o r hr h0; rw [e] at h0 ⊢; rw [e1, e2]; exact h.dist r hr h0
  · intro r hr h0; obtain ⟨e, e1, e2⟩ := kp s.l r hr h0; rw [e] at h0 ⊢; rw [e1, e2]; exact h.load r hr h0
  · intro r hr h0; obtain ⟨e, e1, e2⟩ := kp s.k r hr h0; rw [e] at h0 ⊢; rw [e1, e2]; exact h.store r hr h0

theorem Shape.kill (s : Shape c o l k x y) {n : UInt32} (hn : n < 16) : Shape (killReg c n) (killReg o n) (killIn l n) (killIn k n) x y :=
  s.sub (killReg_sub c hn) (killReg_sub o hn) (killIn_sub l n) (killIn_sub k n)

/-! ### A new entry -/

theorem Known.insC (h : Known cfg c o l k d x y vm) {r v : UInt32} (hr : r < 16) (hv : v < 16) (e : Rg vm r = Rg vm (v - 1)) : Known cfg (ins c r v) o l k d x y vm where
  copy i hi h0 := by
    rw [nib_ins c hr hi hv] at h0 ⊢
    split
    · rename_i e1; subst e1; exact e
    · rename_i e1; rw [ite_eq_right e1] at h0; exact h.copy i hi h0
  dist := h.dist
  load := h.load
  store := h.store
theorem Known.insO {d' : UInt32 → UInt32} (h : Known cfg c o l k d x y vm) {r v : UInt32} (hr : r < 16) (hv : v < 16) (hd : ∀ i < 11, i ≠ r → d' i = d i) (ho : Regs o)
    (e : Rg vm r = Rg vm (v - 1) + dist64 (d' r)) : Known cfg c (ins o r v) l k d' x y vm where
  copy := h.copy
  dist i hi h0 := by
    rw [nib_ins o hr hi hv] at h0 ⊢
    split
    · rename_i e1; subst e1; exact e
    · rename_i e1; rw [ite_eq_right e1] at h0; rw [hd i (ho i hi h0).1 e1]; exact h.dist i hi h0
  load := h.load
  store := h.store
theorem Known.insL {x' : UInt32 → UInt16} (h : Known cfg c o l k d x y vm) {r v : UInt32} (hr : r < 16) (hv : v < 16) (hd : ∀ i < 16, i ≠ r → x' i = x i)
    (e : vm.mem.loadWithCfg cfg .b8 (Rg vm 10 + off64 (x' r)) = some (Rg vm (v - 1))) : Known cfg c o (ins l r v) k d x' y vm where
  copy := h.copy
  dist := h.dist
  load i hi h0 := by
    rw [nib_ins l hr hi hv] at h0 ⊢
    split
    · rename_i e1; subst e1; exact e
    · rename_i e1; rw [ite_eq_right e1] at h0; rw [hd i hi e1]; exact h.load i hi h0
  store := h.store
theorem Known.insK {y' : UInt32 → UInt16} (h : Known cfg c o l k d x y vm) {r v : UInt32} (hr : r < 16) (hv : v < 16) (hd : ∀ i < 16, i ≠ r → y' i = y i)
    (e : vm.mem.storeWithCfg cfg .b8 (Rg vm 10 + off64 (y' r)) (Rg vm (v - 1)) = some vm.mem) : Known cfg c o l (ins k r v) d x y' vm where
  copy := h.copy
  dist := h.dist
  load := h.load
  store i hi h0 := by
    rw [nib_ins k hr hi hv] at h0 ⊢
    split
    · rename_i e1; subst e1; exact e
    · rename_i e1; rw [ite_eq_right e1] at h0; rw [hd i hi e1]; exact h.store i hi h0

theorem Regs.ins {t : UInt64} (h : Regs t) {r v : UInt32} (hr : r < 11) (hv : v < 12) : Regs (ins t r v) := fun i hi h0 => by
  rw [nib_ins t (lt_trans32 hr (by decide)) hi (lt_trans32 hv (by decide))] at h0 ⊢
  split
  · rename_i e1; subst e1; exact ⟨hr, hv⟩
  · rename_i e1; rw [ite_eq_right e1] at h0; exact h i hi h0
theorem Places.ins {x' : UInt32 → UInt16} {t : UInt64} (h : Places t x) {r v : UInt32} (hr : r < 16) (hv : v < 12) (hd : ∀ i < 16, i ≠ r → x' i = x i) (e : frameIdx (ext16 (x' r)) = r) :
    Places (ins t r v) x' := fun i hi h0 => by
  rw [nib_ins t hr hi (lt_trans32 hv (by decide))] at h0 ⊢
  split
  · rename_i e1; subst e1; exact ⟨hv, e⟩
  · rename_i e1; rw [ite_eq_right e1] at h0; rw [hd i hi e1]; exact h i hi h0

/-! ### Reading the tables -/

theorem Known.copyOf (h : Known cfg c o l k d x y vm) {r : UInt32} (hr : r < 16) : Rg vm (copyOf c r) = Rg vm r := by
  rcases copyOf_cases c r with e | ⟨h0, e⟩
  · rw [e]
  · rw [e]; exact (h.copy r hr h0).symm
theorem Regs.copyOf {t : UInt64} (h : Regs t) {r : UInt32} (hr : r < 16) : FlatOptimizer.copyOf t r = r ∨ FlatOptimizer.copyOf t r < 11 := by
  rcases copyOf_cases t r with e | ⟨h0, e⟩
  · exact .inl e
  · rw [e]; exact .inr (pred_lt h0 (h r hr h0).2)
theorem Regs.copyOf_lt {t : UInt64} (h : Regs t) {r : UInt32} (hr : r < 16) : FlatOptimizer.copyOf t r < 16 := by
  rcases h.copyOf hr with e | e
  · rw [e]; exact hr
  · exact lt_trans32 e (by decide)

end

end Trjitt.Ir.FlatOptimizer.Fwd
