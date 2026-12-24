-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindCheck
import Trjitt.Decompile.KindMem

/-!
# What a certificate's state says of the machine

`KRel L σ ρ m p`: with the variables `ρ` and the graph's memory `m`, the program's state `p` is what `σ` says.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

theorem Vl.ev_plus (ρ : Vals) (x : Vl) (d : UInt64) : (x.plus d).ev ρ = x.ev ρ + d := by
  cases x <;> simp [Vl.plus, Vl.ev, UInt64.add_assoc]

theorem Vl.ok_plus {n : Nat} {x : Vl} (d : UInt64) (h : x.ok n = true) : (x.plus d).ok n = true := by cases x <;> exact h

theorem Vl.ev_push {ρ : Vals} {x : Vl} (h : x.ok ρ.size = true) (y : UInt64) : x.ev (ρ.push y) = x.ev ρ := by
  cases x with
  | k c => rfl
  | v i c =>
    have hi : i < ρ.size := by simpa [Vl.ok] using h
    simp only [Vl.ev, Array.getD_eq_getD_getElem?, Array.getElem?_push]
    rw [ite_eq_right (by omega)]

theorem Vl.ok_mono {n k : Nat} {x : Vl} (h : x.ok n = true) (hk : n ≤ k) : x.ok k = true := by
  cases x with
  | k c => rfl
  | v i c => simp only [Vl.ok, decide_eq_true_eq] at h ⊢; omega

theorem Vl.ev_new (ρ : Vals) (y : UInt64) : (Vl.v ρ.size 0).ev (ρ.push y) = y := by simp [Vl.ev, Array.getD_eq_getD_getElem?]

/-- A value that is known: it is made of the variables there are, and worth `y`. -/
def Is (ρ : Vals) (x : Option Vl) (y : UInt64) : Prop := ∀ v, x = some v → v.ok ρ.size = true ∧ y = v.ev ρ

theorem Is.push {ρ : Vals} {x : Option Vl} {y : UInt64} (h : Is ρ x y) (z : UInt64) : Is (ρ.push z) x y := by
  intro v hv
  obtain ⟨h1, h2⟩ := h v hv
  exact ⟨Vl.ok_mono h1 (by simp), by rw [Vl.ev_push h1]; exact h2⟩

structure FrameIs (ρ : Vals) (f : KFrame) (c : CallFrame) : Prop where
  ret : f.ret.ok ρ.size = true ∧ c.returnPc = (f.ret.ev ρ).toNat
  r6 : Is ρ f.r6 c.savedR6
  r7 : Is ρ f.r7 c.savedR7
  r8 : Is ρ f.r8 c.savedR8
  r9 : Is ρ f.r9 c.savedR9
  r10 : c.savedR10 = f.r10

theorem FrameIs.push {ρ : Vals} {f : KFrame} {c : CallFrame} (h : FrameIs ρ f c) (z : UInt64) : FrameIs (ρ.push z) f c :=
  ⟨⟨Vl.ok_mono h.ret.1 (by simp), by rw [Vl.ev_push h.ret.1]; exact h.ret.2⟩, h.r6.push z, h.r7.push z, h.r8.push z, h.r9.push z, h.r10⟩

/-- The callers, innermost first. -/
inductive FramesAre (ρ : Vals) : List KFrame → List CallFrame → Prop
  | nil : FramesAre ρ [] []
  | cons {f c l k} : FrameIs ρ f c → FramesAre ρ l k → FramesAre ρ (f :: l) (c :: k)

theorem FramesAre.push {ρ : Vals} {l : List KFrame} {k : List CallFrame} (h : FramesAre ρ l k) (z : UInt64) : FramesAre (ρ.push z) l k := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.push z) ih

theorem FramesAre.length {ρ : Vals} {l : List KFrame} {k : List CallFrame} (h : FramesAre ρ l k) : l.length = k.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- An address in one of the ranges. -/
def InStale (l : List (Nat × Nat)) (x : Nat) : Prop := ∃ s ∈ l, s.1 ≤ x ∧ x < s.2

/-- The stack and the heap are where they are, may be written, no two regions share an address, and none goes past the last. -/
structure World (L : Lims) (m : GuestMem) : Prop where
  apart : Apart m
  fits  : Fits m
  stack : m.stack.vaddr = 0x200000000 ∧ L.stack ≤ m.stack.data.size ∧ m.stack.writable = true
  heap  : m.heap.vaddr = 0x300000000 ∧ L.heap ≤ m.heap.data.size ∧ m.heap.writable = true
  image : m.rodata.writable = false
  /-- The facts are where they are said to be, each in one region. -/
  given : ∀ (w : MemWidth) (c : UInt64), L.given c.toNat w.bytes.toNat = true → (m.load w c).isSome = true
  solid : L.solid = true → Solid m

theorem World.same {L : Lims} {m m' : GuestMem} (h : World L m) (hl : SameLay m' m) : World L m' := by
  have e1 := hl.reg (.flat .stack); have e2 := hl.reg (.flat .heap); have e3 := hl.reg (.flat .rodata)
  simp only [regionAt, getRegion] at e1 e2 e3
  exact ⟨h.apart.same hl.symm, h.fits.same hl.symm, ⟨e1.1.trans h.stack.1, by rw [e1.2.1]; exact h.stack.2.1, e1.2.2.trans h.stack.2.2⟩,
    ⟨e2.1.trans h.heap.1, by rw [e2.2.1]; exact h.heap.2.1, e2.2.2.trans h.heap.2.2⟩, e3.2.2.trans h.image, fun w c hc => by
      have := h.given w c hc
      rw [load_place, Option.isSome_map] at this ⊢
      rw [place_same hl]; exact this, fun hs => (h.solid hs).same hl.symm⟩

structure CellIs (ρ : Vals) (m : GuestMem) (c : Cell) : Prop where
  a : c.a.ok ρ.size = true
  x : c.x.ok ρ.size = true
  eq : m.load c.w (c.a.ev ρ) = some (c.x.ev ρ)

theorem CellIs.push {ρ : Vals} {m : GuestMem} {c : Cell} (h : CellIs ρ m c) (z : UInt64) : CellIs (ρ.push z) m c :=
  ⟨Vl.ok_mono h.a (by simp), Vl.ok_mono h.x (by simp), by rw [Vl.ev_push h.a, Vl.ev_push h.x]; exact h.eq⟩

structure BndIs (ρ : Vals) (b : Bnd) : Prop where
  a : b.a.ok ρ.size = true
  lo : b.lo ≤ b.a.ev ρ
  hi : b.a.ev ρ ≤ b.hi

theorem BndIs.push {ρ : Vals} {b : Bnd} (h : BndIs ρ b) (z : UInt64) : BndIs (ρ.push z) b :=
  ⟨Vl.ok_mono h.a (by simp), by rw [Vl.ev_push h.a]; exact h.lo, by rw [Vl.ev_push h.a]; exact h.hi⟩

/-- An address of the stack or the heap. -/
def OwnAddr (L : Lims) (a : Nat) : Prop := (0x200000000 ≤ a ∧ a < 0x200000000 + L.stack) ∨ (0x300000000 ≤ a ∧ a < 0x300000000 + L.heap)

/-- The byte at the guest address `a` is zero, in whatever region it is. -/
def ZeroAt (m : GuestMem) (a : Nat) : Prop := ∀ ix i, i < (regionAt m ix).data.size → (regionAt m ix).vaddr.toNat + i = a → (regionAt m ix).data.get! i = 0

/-- The byte at the guest address `a` is what a run finds there. -/
def FirstAt (L : Lims) (m : GuestMem) (a : Nat) : Prop := ∀ ix i, i < (regionAt m ix).data.size → (regionAt m ix).vaddr.toNat + i = a → (regionAt m ix).data.get! i = L.byte a

theorem Lims.byte_own {L : Lims} {a : Nat} (h : OwnAddr L a) : L.byte a = 0 := by
  have : L.own a 1 = true := by
    unfold Lims.own OwnAddr at *
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  unfold Lims.byte
  rw [ite_eq_left this]

theorem FirstAt.of_zero {L : Lims} {m : GuestMem} {a : Nat} (ho : OwnAddr L a) (h : ZeroAt m a) : FirstAt L m a := fun ix i h1 h2 => by rw [Lims.byte_own ho]; exact h ix i h1 h2
theorem FirstAt.zero {L : Lims} {m : GuestMem} {a : Nat} (ho : OwnAddr L a) (h : FirstAt L m a) : ZeroAt m a := fun ix i h1 h2 => by rw [← Lims.byte_own ho]; exact h ix i h1 h2

/-- **What a certificate's state says.** -/
structure KRel (L : Lims) (σ : KSt) (ρ : Vals) (m : GuestMem) (p : VmState) : Prop where
  pc : p.pc = σ.pc
  vars : ρ.size = σ.n
  psz : p.regs.size = 11
  ssz : σ.regs.size = 11
  regs : ∀ r, r < 11 → Is ρ (σ.regs.getD r none) p.regs[r]!
  frames : FramesAre ρ σ.frames p.frames.toList.reverse
  units : Is ρ σ.units p.cu.toUInt64
  cells : ∀ c ∈ σ.cells, CellIs ρ p.mem c
  mem : MemRel (InStale σ.stale) p.mem m
  bnds : ∀ b ∈ σ.bnds, BndIs ρ b
  world : World L p.mem
  /-- What the graph left out is the stack's and the heap's. -/
  own : ∀ a, InStale σ.stale a → OwnAddr L a
  zero : ∀ a, InStale σ.zero a → FirstAt L p.mem a

section
variable {L : Lims} {σ : KSt} {ρ : Vals} {m : GuestMem} {p : VmState}

theorem KRel.reg (h : KRel L σ ρ m p) {r : Reg} (hr : r.toNat < 11) : Is ρ (σ.reg r) (p.getReg r) := h.regs _ hr

/-- A register with no limit: where it is known, it is one of the eleven. -/
theorem KRel.reg' (h : KRel L σ ρ m p) (r : Reg) : Is ρ (σ.reg r) (p.getReg r) := by
  by_cases hr : r.toNat < 11
  · exact h.reg hr
  · intro v hv
    unfold KSt.reg at hv
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [h.ssz]; omega)] at hv
    cases hv

theorem set_getD (a : Array (Option Vl)) (i j : Nat) (x : Option Vl) (hi : i < a.size) :
    (a.setIfInBounds i x).getD j none = if j = i then x else a.getD j none := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h; simp [hi]
  · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)]

theorem setReg_get (p : VmState) (d : Reg) (y : UInt64) (hs : p.regs.size = 11) (_ : d.toNat < 11) (r : Nat) (hr : r < 11) :
    (p.setReg d y).regs[r]! = if r = d.toNat then y else p.regs[r]! := by
  simp only [VmState.setReg, Array.set!_eq_setIfInBounds]
  rw [getElem!_pos _ r (by simp [hs, hr]), getElem!_pos _ r (by omega), Array.getElem_setIfInBounds]
  by_cases h : r = d.toNat
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)]

theorem regs_set (h : ∀ r, r < 11 → Is ρ (σ.regs.getD r none) p.regs[r]!) (hp : p.regs.size = 11) (hs : σ.regs.size = 11) {d : Reg} (hd : d.toNat < 11)
    {x : Option Vl} {y : UInt64} (hx : Is ρ x y) : ∀ r, r < 11 → Is ρ ((σ.set d x).regs.getD r none) (p.setReg d y).regs[r]! := by
  intro r hr
  rw [setReg_get p d y hp hd r hr]
  simp only [KSt.set]
  rw [set_getD _ _ _ _ (by omega)]
  split
  · exact hx
  · exact h r hr

/-- Another variable changes nothing of what is known. -/
theorem KRel.push (h : KRel L σ ρ m p) (z : UInt64) : KRel L { σ with n := σ.n + 1 } (ρ.push z) m p where
  pc := h.pc
  vars := by simp [h.vars]
  psz := h.psz
  ssz := h.ssz
  regs := fun r hr => (h.regs r hr).push z
  frames := h.frames.push z
  units := h.units.push z
  cells := fun c hc => (h.cells c hc).push z
  mem := h.mem
  bnds := fun b hb => (h.bnds b hb).push z
  world := h.world
  own := h.own
  zero := h.zero

theorem KRel.setReg (h : KRel L σ ρ m p) {d : Reg} (hd : d.toNat < 11) {x : Option Vl} {y : UInt64} (hx : Is ρ x y) : KRel L (σ.set d x) ρ m (p.setReg d y) where
  pc := h.pc
  vars := h.vars
  psz := by simp [VmState.setReg, h.psz]
  ssz := by simp [KSt.set, h.ssz]
  regs := regs_set h.regs h.psz h.ssz hd hx
  frames := h.frames
  units := h.units
  cells := h.cells
  mem := h.mem
  bnds := h.bnds
  world := h.world
  own := h.own
  zero := h.zero

theorem Is.new (z : UInt64) (h : ρ.size = σ.n) : Is (ρ.push z) (some (.v σ.n 0)) z := by
  intro v hv; cases hv
  exact ⟨by simp [Vl.ok, h], by rw [← h]; exact (Vl.ev_new ρ z).symm⟩

/-- A new variable in a register. -/
theorem KRel.defReg (h : KRel L σ ρ m p) {d : Reg} (hd : d.toNat < 11) (z : UInt64) : KRel L (σ.def d) (ρ.push z) m (p.setReg d z) :=
  (h.push z).setReg hd (Is.new z h.vars)

end

/-! ## Units -/

theorem cu_step {c : Int64} {x : UInt64} (h : c.toUInt64 = x) : (c - 1).toUInt64 = x + (0 - 1) := by
  subst h
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]
  show (c - 1).toBitVec = _
  rw [Int64.toBitVec_sub]
  show c.toBitVec - 1#64 = c.toBitVec + (0#64 - 1#64)
  bv_omega

end Trjitt.Decompile.Kind
