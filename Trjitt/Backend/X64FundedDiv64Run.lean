-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Tactics.OpenPrivate
import Trjitt.Backend.X64FundedDiv64Walk
import Trjitt.Backend.X64FundedMulti3Memory
import Trjitt.Decompile.Udiv128Step

/-!
# The packed program does what the walk says

`run_sound`: where `run` returns a charge and a state, every packed run from a matching entry state goes
to the caller in just that many units, with the registers and stack words that the state's terms denote.
-/

set_option autoImplicit false
namespace Trjitt.Backend.X64FundedDiv64
open Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile Trjitt.Decompile.Summary Trjitt.Decompile.Udiv128
open Trjitt.Backend.FrameGuest Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64BlockRun (Took GPath)
open Trjitt.Backend.X64FundedMulti3 (withTail withTail_get backToCaller)
open Trjitt.Backend.X64FundedMulti3.Native (Words putWord applyWords put_size put_addr put_writable)
open_private Trjitt.Backend.X64FundedMulti3.Native.hit Trjitt.Backend.X64FundedMulti3.Native.offset
  Trjitt.Backend.X64FundedMulti3.Native.byteExt from Trjitt.Backend.X64FundedMulti3Memory
open_private Trjitt.Backend.X64FundedMulti3.withTail_set from Trjitt.Backend.X64FundedMulti3

variable {ρ : Nat → UInt64} {F : Facts} {ir : PackedIrProg} {sys : SyscallHandler}

/-! ## Words of the stack -/

/-- Where the output and the first frame lie in the stack. -/
structure Place where
  out : Nat
  frame : Nat

def Place.at (P : Place) : Cell → Nat
  | .out i => P.out + i
  | .frame i => P.frame + i

def Place.words (P : Place) (ρ : Nat → UInt64) (l : Cells) : Words := l.map fun x => (P.at x.1, x.2.den ρ)

/-- The addresses in the variables `0` and `1` belong to the place, and the three frames are in the stack. -/
structure Laid (P : Place) (ρ : Nat → UInt64) (size : Nat) : Prop where
  frame : (ρ 0).toNat = stackBase.toNat + P.frame + 4096
  out : (ρ 1).toNat = stackBase.toNat + P.out
  below : P.out + 16 ≤ P.frame
  fits : P.frame + 12288 ≤ size
  wraps : stackBase.toNat + P.frame + 12288 < 2 ^ 64

def Cell.ok : Cell → Prop
  | .out i => i + 8 ≤ 16
  | .frame i => i + 8 ≤ 12288

theorem Laid.fit {P : Place} {size : Nat} (L : Laid P ρ size) {c : Cell} (h : c.ok) : P.at c + 8 ≤ size := by
  have := L.below; have := L.fits
  cases c <;> simp only [Cell.ok, Place.at] at * <;> omega

theorem Laid.apart {P : Place} {size : Nat} (L : Laid P ρ size) {a b : Cell} (ha : a.ok) (hb : b.ok) (h : a.apart b = true) :
    P.at a + 8 ≤ P.at b ∨ P.at b + 8 ≤ P.at a := by
  have := L.below
  cases a <;> cases b <;> simp only [Cell.ok, Cell.apart, Place.at, decide_eq_true_eq] at * <;> omega

/-- `a + off` lies where `cellAt` says. -/
theorem cellAt_sound {P : Place} {size : Nat} (L : Laid P ρ size) {a : T} {off : Int16} {c : Cell} (h : cellAt a off = some c) :
    c.ok ∧ (a.den ρ + off16 off).toNat = stackBase.toNat + P.at c := by
  have key (i : Nat) (k : UInt64)
      (h : (let n := (k + off16 off + (if i = 0 then 4096 else 0)).toNat
        if i = 0 then if n + 8 ≤ 12288 then some (Cell.frame n) else none
        else if i = 1 then if n = 0 ∨ n = 8 then some (Cell.out n) else none
        else none) = some c) :
      c.ok ∧ (ρ i + (k + off16 off)).toNat = stackBase.toNat + P.at c := by
    have hf := L.frame; have ho := L.out; have hb := L.below; have hw := L.wraps
    generalize k + off16 off = z at h ⊢
    dsimp only at h
    split at h
    · rename_i hi
      subst hi
      split at h
      · rename_i hn
        cases h
        refine ⟨hn, ?_⟩
        simp only [Place.at]
        have e4 : (4096 : UInt64).toNat = 4096 := rfl
        rw [UInt64.toNat_add] at hn ⊢
        rw [UInt64.toNat_add]
        have := z.toNat_lt
        omega
      · cases h
    · split at h
      · rename_i hi
        subst hi
        split at h
        · rename_i hn
          cases h
          have e0 : (z + 0) = z := UInt64.add_zero z
          rw [e0] at hn ⊢
          refine ⟨by simp only [Cell.ok]; omega, ?_⟩
          simp only [Place.at]
          rw [UInt64.toNat_add]
          omega
        · cases h
      · cases h
  unfold cellAt at h
  dsimp only at h
  split at h
  · rename_i i
    have := key i 0 h
    rwa [UInt64.zero_add] at this
  · rename_i i k
    have := key i k h
    rw [← UInt64.add_assoc] at this
    simpa only [T.den, UInt64.one_mul] using this
  · cases h

/-! ## The list of words is the memory -/

def Tidy (l : Cells) : Prop := (∀ x ∈ l, x.1.ok) ∧ l.Pairwise fun x y => x.1.apart y.1 = true

theorem apart_symm (a b : Cell) : a.apart b = b.apart a := by
  cases a <;> cases b <;> simp only [Cell.apart] <;> congr 1 <;> exact propext or_comm

theorem put_comm (m : GuestMem) {i j : Nat} (x y : UInt64) (hi : i + 8 ≤ m.stack.data.size) (hj : j + 8 ≤ m.stack.data.size)
    (h : i + 8 ≤ j ∨ j + 8 ≤ i) : putWord (putWord m i x) j y = putWord (putWord m j y) i x := by
  suffices e : writeBytesLE (writeBytesLE m.stack.data i .b8 x) j .b8 y = writeBytesLE (writeBytesLE m.stack.data j .b8 y) i .b8 x by
    unfold putWord; dsimp only; rw [e]
  refine byteExt (by simp only [writeBytesLE_size]) ?_
  have w (b : ByteArray) (o : Nat) (v : UInt64) (h : o + 8 ≤ b.size) (k : Nat) :
      (writeBytesLE b o .b8 v).get! k = if o ≤ k ∧ k < o + 8 then u64ByteLE v (k - o) else b.get! k :=
    byteArray_get!_writeBytesLE b o .b8 v h k
  intro k
  rw [w _ _ _ (by rw [writeBytesLE_size]; exact hj), w _ _ _ hi, w _ _ _ (by rw [writeBytesLE_size]; exact hi), w _ _ _ hj]
  by_cases a : i ≤ k ∧ k < i + 8
  · have b : ¬(j ≤ k ∧ k < j + 8) := by omega
    rw [ite_eq_right b, ite_eq_right b]
  · rw [ite_eq_right a, ite_eq_right a]

theorem put_twice (m : GuestMem) (i : Nat) (x y : UInt64) (hi : i + 8 ≤ m.stack.data.size) :
    putWord (putWord m i x) i y = putWord m i y := by
  suffices e : writeBytesLE (writeBytesLE m.stack.data i .b8 x) i .b8 y = writeBytesLE m.stack.data i .b8 y by
    simp only [putWord, e]
  refine byteExt (by simp only [writeBytesLE_size]) ?_
  intro j
  rw [byteArray_get!_writeBytesLE _ _ _ _ (by rw [writeBytesLE_size]; exact hi), byteArray_get!_writeBytesLE _ _ _ _ hi,
    byteArray_get!_writeBytesLE _ _ _ _ hi]
  split <;> rfl

theorem write_eq (m : GuestMem) (i : Nat) (x : UInt64) : writeRegionBytes m .stack i .b8 x = putWord m i x := rfl

attribute [local irreducible] putWord

theorem layout (m : GuestMem) (xs : Words) :
    (applyWords m xs).stack.data.size = m.stack.data.size ∧ (applyWords m xs).stack.writable = m.stack.writable ∧
    (applyWords m xs).stack.vaddr = m.stack.vaddr := by
  induction xs generalizing m with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a xs ih =>
    obtain ⟨i, x⟩ := a
    obtain ⟨h1, h2, h3⟩ := ih (putWord m i x)
    exact ⟨h1.trans (put_size m i x), h2.trans (put_writable m i x), h3.trans (put_addr m i x)⟩

theorem apply_append (m : GuestMem) (xs ys : Words) : applyWords m (xs ++ ys) = applyWords (applyWords m xs) ys := by
  induction xs generalizing m with
  | nil => rfl
  | cons a xs ih => exact ih _

/-- A store behind stores to other words may come first. -/
theorem put_last (m : GuestMem) {i : Nat} (x : UInt64) (hi : i + 8 ≤ m.stack.data.size) : ∀ (xs : Words),
    (∀ w ∈ xs, w.1 + 8 ≤ m.stack.data.size ∧ (i + 8 ≤ w.1 ∨ w.1 + 8 ≤ i)) →
    putWord (applyWords m xs) i x = applyWords (putWord m i x) xs := by
  intro xs
  induction xs generalizing m with
  | nil => intro _; rfl
  | cons a xs ih =>
    obtain ⟨j, y⟩ := a
    intro h
    obtain ⟨hj, hd⟩ := h _ List.mem_cons_self
    rw [applyWords, applyWords, ih (putWord m j y) (by rw [put_size]; exact hi) (fun w hw => by
      rw [put_size]; exact h w (List.mem_cons_of_mem _ hw)), put_comm m x y hi hj hd]

theorem put_sound {P : Place} {m : GuestMem} (L : Laid P ρ m.stack.data.size) {c : Cell} (hc : c.ok) {v : T} :
    ∀ {l l' : Cells}, Tidy l → Cells.put c v l = some l' →
    Tidy l' ∧ applyWords m (P.words ρ l') = putWord (applyWords m (P.words ρ l)) (P.at c) (v.den ρ) ∧
      ∀ x ∈ l', x.1 = c ∨ ∃ y ∈ l, y.1 = x.1 := by
  intro l
  induction l generalizing m with
  | nil =>
    intro l' _ h
    cases h
    exact ⟨⟨by simpa using hc, List.pairwise_singleton ..⟩, rfl, by simp⟩
  | cons a l ih =>
    obtain ⟨x, t⟩ := a
    intro l' ht h
    obtain ⟨hok, hp⟩ := ht
    have hx := hok _ List.mem_cons_self
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.mp hp
    have tl : Tidy l := ⟨fun y hy => hok y (List.mem_cons_of_mem _ hy), hp2⟩
    rw [Cells.put] at h
    split at h
    · rename_i e
      subst e
      cases h
      refine ⟨⟨fun y hy => ?_, List.pairwise_cons.mpr ⟨hp1, hp2⟩⟩, ?_, ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact tl.1 y hy
      · simp only [Place.words, List.map_cons, applyWords]
        rw [put_last _ _ (by rw [put_size]; exact L.fit hx), put_twice _ _ _ _ (L.fit hx)]
        intro w hw
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
        rw [put_size]
        exact ⟨L.fit (tl.1 y hy), L.apart hx (tl.1 y hy) (hp1 y hy)⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact .inl rfl
        · exact .inr ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
    · split at h
      · rename_i hne ha
        obtain ⟨l'', hl, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨t1, t2, t3⟩ := ih (m := putWord m (P.at x) (t.den ρ)) (by rw [put_size]; exact L) tl hl
        refine ⟨⟨fun y hy => ?_, List.pairwise_cons.mpr ⟨fun y hy => ?_, t1.2⟩⟩, ?_, ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact hx
          · exact t1.1 y hy
        · rcases t3 y hy with e | ⟨z, hz, e⟩
          · rw [e]; exact ha
          · rw [← e]; exact hp1 z hz
        · simpa only [Place.words, List.map_cons, applyWords] using t2
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact .inr ⟨_, List.mem_cons_self, rfl⟩
          · rcases t3 y hy with e | ⟨z, hz, e⟩
            · exact .inl e
            · exact .inr ⟨z, List.mem_cons_of_mem _ hz, e⟩
      · cases h

theorem get_sound {P : Place} {m : GuestMem} (L : Laid P ρ m.stack.data.size) {c : Cell} {v : T} :
    ∀ {l : Cells}, Tidy l → l.get c = some v →
    c.ok ∧ readU64LE (applyWords m (P.words ρ l)).stack.data (P.at c) = v.den ρ := by
  intro l
  induction l generalizing m with
  | nil => intro _ h; cases h
  | cons a l ih =>
    obtain ⟨x, t⟩ := a
    intro ht h
    obtain ⟨hok, hp⟩ := ht
    have hx := hok _ List.mem_cons_self
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.mp hp
    have tl : Tidy l := ⟨fun y hy => hok y (List.mem_cons_of_mem _ hy), hp2⟩
    simp only [Cells.get, List.lookup] at h
    simp only [Place.words, List.map_cons, applyWords]
    split at h
    · rename_i e
      have e : c = x := eq_of_beq e
      subst e
      cases h
      refine ⟨hx, ?_⟩
      change readU64LE (applyWords _ (P.words ρ l)).stack.data _ = _
      rw [← put_last _ _ (L.fit hx)]
      · exact hit _ _ _ (by rw [(layout ..).1]; exact L.fit hx)
      · intro w hw
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
        exact ⟨L.fit (tl.1 y hy), L.apart hx (tl.1 y hy) (hp1 y hy)⟩
    · exact ih (m := putWord m (P.at x) (t.den ρ)) (by rw [put_size]; exact L) tl h

/-! ## One slot -/

/-- The callee's state `s`, `k` units later. -/
def vmAt (s : VmState) (pc k : Nat) (R : Regs) (m : GuestMem) (fr : Array CallFrame) : VmState :=
  { s with pc, cu := s.cu - Int64.ofInt k, regs := withTail R s, mem := m, frames := fr }

abbrev at' (s : VmState) (pc k : Nat) (R : Regs) (m : GuestMem) (fr : Array CallFrame) : PackedIrState :=
  PackedIrState.clearWins (vmAt s pc k R m fr)

def Saved.frame (v : Saved) (ρ : Nat → UInt64) : CallFrame :=
  { savedR6 := v.r6.den ρ, savedR7 := v.r7.den ρ, savedR8 := v.r8.den ρ, savedR9 := v.r9.den ρ,
    savedR10 := v.r10.den ρ, returnPc := v.ret }

/-- The frames of the open calls on top of `l`. -/
def stack (ρ : Nat → UInt64) (l : Array CallFrame) : List Saved → Array CallFrame
  | [] => l
  | v :: vs => (stack ρ l vs).push (v.frame ρ)

theorem stack_size (l : Array CallFrame) (vs : List Saved) : (stack ρ l vs).size = l.size + vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [stack, Array.size_push, ih, List.length_cons, Nat.add_assoc]

theorem den_tidy {l : Names} (h : ∀ x ∈ l, x.1.den ρ = x.2.den ρ) (t : T) : (tidy l t).den ρ = t.den ρ := by
  unfold tidy
  split
  · rfl
  · rfl
  · cases e : l.lookup t with
    | none => rfl
    | some u =>
      have mem : ∀ {l : Names}, l.lookup t = some u → (t, u) ∈ l := by
        intro l
        induction l with
        | nil => intro h; cases h
        | cons x l ih =>
          intro he
          simp only [List.lookup] at he
          split at he
          · rename_i eq; cases he; rw [beq_iff_eq.mp eq]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih he)
      exact (h _ (mem e)).symm

structure Rel (P : Place) (ρ : Nat → UInt64) (s : VmState) (c : Cur) (R : Regs) (m : GuestMem) (fr : Array CallFrame) : Prop where
  regs : ∀ i, i < 11 → R.get i = (c.regs i).den ρ
  mem : m = applyWords s.mem (P.words ρ c.cells)
  tidy : Tidy c.cells
  frames : fr = stack ρ s.frames c.inner
  names : ∀ x ∈ c.names, x.1.den ρ = x.2.den ρ

theorem set_ok {P : Place} {s : VmState} {c : Cur} {R : Regs} {m : GuestMem} {fr : Array CallFrame} (h : Rel P ρ s c R m fr)
    (pc : Nat) (d : Reg) {t : T} {v : UInt64} (e : v = t.den ρ) :
    Rel P ρ s { c with pc, regs := setT c.regs d t } (R.set d.toNat v) m fr := by
  refine ⟨fun i hi => ?_, h.mem, h.tidy, h.frames, h.names⟩
  rw [Regs.get_set, File.get_set _ _ _ _ hi]
  split
  · exact e
  · exact h.regs i hi

/-- What the walk needs of the program and of the memory at entry. -/
structure Setup (P : Place) (ρ : Nat → UInt64) (F : Facts) (ir : PackedIrProg) (s : VmState) : Prop where
  facts : Holds ρ F
  swap : ir.version.swapSubImm = false
  pqr : ir.version.enablePqr = false
  gaps : ir.cfg.enableStackFrameGaps = false
  bump : callFrameBump ir.version ir.cfg = 4096
  vaddr : s.mem.stack.vaddr = stackBase
  writable : s.mem.stack.writable = true
  laid : Laid P ρ s.mem.stack.data.size
  frames : 0 < s.frames.size
  depth : s.frames.size + 2 < ir.cfg.maxCallDepth

theorem alu_ok {P : Place} {s : VmState} (H : Setup P ρ F ir s) {op : AluOp} {imm : Bool} {a b t : T}
    (h : aluT false F op a b = some t) : evalAlu64 ir.version op imm (a.den ρ) (b.den ρ) = some (t.den ρ) :=
  aluT_sound (fun h => by cases h) H.facts (by rw [H.swap, H.pqr]; simp) h

theorem aluW_ok {P : Place} {s : VmState} (H : Setup P ρ F ir s) {op : AluOp} {imm : Bool} {a b t : T}
    (h : aluW F op a b = some t) : evalAlu64 ir.version op imm (a.den ρ) (b.den ρ) = some (t.den ρ) := by
  unfold aluW at h
  split at h
  · rename_i hc
    obtain ⟨rfl, rfl, hs⟩ := hc
    cases h
    have hb := Nat.lt_of_le_of_lt (UB_sound H.facts a) hs
    change some (a.den ρ >>> ((32 : UInt64) &&& 63)) = some 0
    congr 1
    apply UInt64.toNat_inj.mp
    rw [show ((32 : UInt64) &&& 63) = 32 by decide, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hb
  · exact alu_ok H h

theorem same_ok {j : JmpCond} {t : Bool} (h : same j = some t) (x : UInt64) : evalJcc64 j x x = t := by
  unfold same at h
  split at h <;> cases h <;> simp [evalJcc64]

theorem taken_ok {P : Place} {s : VmState} (H : Setup P ρ F ir s) {j : JmpCond} {a b : T} {t : Bool}
    (h : taken F j a b = some t) : evalJcc64 j (a.den ρ) (b.den ρ) = t := by
  unfold taken at h
  split at h
  · rename_i v pol e
    cases h
    exact condT_sound (fun h => by cases h) H.facts e
  · split at h
    · rename_i e
      subst e
      exact same_ok h _
    · cases h

variable {P : Place} {s : VmState} {c u : Cur} {k n : Nat} {R : Regs} {m : GuestMem} {fr : Array CallFrame}

theorem hot (hl : ¬(s.cu - Int64.ofInt k) ≤ 0) (hp : c.pc < ir.numSlots) :
    stepPackedIr ir sys (at' s c.pc k R m fr) = stepOpView ir sys (ir.getSlot c.pc) (at' s c.pc k R m fr) false := by
  simp only [stepPackedIr, at', PackedIrState.clearWins, vmAt, hl, Nat.not_le.mpr hp, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- One slot of one unit. -/
def Steps (ir : PackedIrProg) (sys : SyscallHandler) (ρ : Nat → UInt64) (P : Place) (s : VmState) (op : IrOpView) (c u : Cur) (k : Nat) (R : Regs)
    (m : GuestMem) (fr : Array CallFrame) : Prop :=
  ∃ R' m', stepOpView ir sys op (at' s c.pc k R m fr) false = .cont (at' s u.pc (k + 1) R' m' fr) ∧ Rel P ρ s u R' m' fr

local macro "unfold_step" : tactic =>
  `(tactic| simp only [at', PackedIrState.clearWins, vmAt, stepOpView, VmState.getReg, PackedIrState.setReg,
      VmState.setReg, PackedIrState.invalidateWin, PackedIrState.getWin, tick, IrOpView.slotSpan, Bool.false_and, ite_self])

theorem alu_step (H : Setup P ρ F ir s) (h : Rel P ρ s c R m fr) {op : AluOp} {d : Reg} {b : T} {imm : Bool} {x : UInt64}
    (hx : x = b.den ρ) (e : c.alu F op d b (c.pc + 1) = some u) :
    d.toNat < 11 ∧ ∃ v, evalAlu64 ir.version op imm (R.get d.toNat) x = some v ∧ u.pc = c.pc + 1 ∧
      Rel P ρ s u (R.set d.toNat v) m fr ∧ v = (u.regs d.toNat).den ρ := by
  unfold Cur.alu at e
  split at e
  · rename_i hd
    have hd := of_decide_eq_true hd
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp e
    refine ⟨hd, t.den ρ, ?_, rfl, set_ok h _ d (den_tidy h.names t).symm, ?_⟩
    · rw [h.regs _ hd, hx]; exact aluW_ok H ht
    · rw [File.get_set _ _ _ _ hd, ite_eq_left ⟨rfl, hd⟩, den_tidy h.names]
  · cases e

theorem step_alu (H : Setup P ρ F ir s) (h : Rel P ρ s c R m fr) {op : AluOp} {d a : Reg} (ha : a.toNat < 11)
    (e : c.alu F op d (c.regs a.toNat) (c.pc + 1) = some u) : Steps ir sys ρ P s (.alu64Reg op d a) c u k R m fr := by
  obtain ⟨hd, v, hv, hpc, hr, -⟩ := alu_step (imm := false) H h (h.regs _ ha) e
  refine ⟨_, m, ?_, hr⟩
  unfold_step
  simp only [withTail_get _ _ hd, withTail_get _ _ ha, hv, withTail_set _ _ _ hd, hpc]

theorem step_alui (H : Setup P ρ F ir s) (h : Rel P ρ s c R m fr) {op : AluOp} {d : Reg} {x : Int32}
    (e : c.alu F op d (.k (sext32To64 x)) (c.pc + 1) = some u) : Steps ir sys ρ P s (.alu64Imm op d x) c u k R m fr := by
  obtain ⟨hd, v, hv, hpc, hr, -⟩ := alu_step (imm := true) H h (x := sext32To64 x) rfl e
  refine ⟨_, m, ?_, hr⟩
  unfold_step
  simp only [withTail_get _ _ hd, hv, withTail_set _ _ _ hd, hpc]

theorem off_eq (off : Int16) : off16 off = sextInt64 off.toInt := rfl

theorem load_word (H : Setup P ρ F ir s) (h : Rel P ρ s c R m fr) {a : Reg} {off : Int16} {t : T} (ha : a.toNat < 11)
    (e : (cellAt (c.regs a.toNat) off).bind c.cells.get = some t) :
    m.loadWithCfg ir.cfg .b8 (R.get a.toNat + sextInt64 off.toInt) = some (t.den ρ) := by
  obtain ⟨x, hx, hg⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨ho, hadr⟩ := cellAt_sound H.laid hx
  obtain ⟨-, hr⟩ := get_sound H.laid h.tidy hg
  rw [← h.regs _ ha, off_eq] at hadr
  have hl := layout s.mem (P.words ρ c.cells)
  rw [h.mem]
  rw [load_stack H.gaps (offset (hl.2.2.trans H.vaddr) hadr (by rw [hl.1]; exact H.laid.fit ho))]
  exact congrArg some hr

theorem step_load (H : Setup P ρ F ir s) (h : Rel P ρ s c R m fr) {d a : Reg} {off : Int16} (e : c.load d a off = some u) :
    Steps ir sys ρ P s (.ldx .b8 d a off) c u k R m fr := by
  unfold Cur.load at e
  split at e
  · rename_i hda
    obtain ⟨hd, ha⟩ := Bool.and_eq_true_iff.mp hda
    have hd := of_decide_eq_true hd
    have ha := of_decide_eq_true ha
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp e
    refine ⟨R.set d.toNat (t.den ρ), m, ?_, set_ok h _ d rfl⟩
    unfold_step
    simp only [withTail_get _ _ ha, load_word H h ha ht, withTail_set _ _ _ hd]
  · cases e

theorem store_word (H : Setup P ρ F ir s) (h : Rel P ρ s c R m fr) {d a : Reg} {off : Int16} (e : c.store d a off = some u) :
    d.toNat < 11 ∧ a.toNat < 11 ∧ u.pc = c.pc + 1 ∧
    ∃ m', m.storeWithCfg ir.cfg .b8 (R.get d.toNat + sextInt64 off.toInt) (R.get a.toNat) = some m' ∧ Rel P ρ s u R m' fr := by
  unfold Cur.store at e
  split at e
  · rename_i hda
    obtain ⟨hd, ha⟩ := Bool.and_eq_true_iff.mp hda
    have hd := of_decide_eq_true hd
    have ha := of_decide_eq_true ha
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨x, hx, hp⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨ho, hadr⟩ := cellAt_sound H.laid hx
    obtain ⟨t1, t2, -⟩ := put_sound H.laid ho h.tidy hp
    rw [← h.regs _ hd, off_eq] at hadr
    have lay := layout s.mem (P.words ρ c.cells)
    refine ⟨hd, ha, rfl, _, ?_, ⟨h.regs, rfl, t1, h.frames, h.names⟩⟩
    rw [h.mem, store_stack H.gaps (lay.2.1.trans H.writable) (offset (lay.2.2.trans H.vaddr) hadr (by rw [lay.1]; exact H.laid.fit ho)),
      h.regs _ ha]
    rw [write_eq]
    exact congrArg some t2.symm
  · cases e

theorem step_store (H : Setup P ρ F ir s) (h : Rel P ρ s c R m fr) {d a : Reg} {off : Int16} (e : c.store d a off = some u) :
    Steps ir sys ρ P s (.stx .b8 d a off) c u k R m fr := by
  obtain ⟨hd, ha, hpc, m', hm, hr⟩ := store_word H h e
  refine ⟨R, m', ?_, hr⟩
  unfold_step
  simp only [withTail_get _ _ hd, withTail_get _ _ ha, hm, hpc]

theorem jump_ok (H : Setup P ρ F ir s) (h : Rel P ρ s c R m fr) {j : JmpCond} {a b : T} {off : Int16} (e : c.jump F j a b off = some u) :
    u.pc = (if evalJcc64 j (a.den ρ) (b.den ρ) then jumpTargetPc c.pc off else c.pc + 1) ∧ Rel P ρ s u R m fr := by
  unfold Cur.jump at e
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp e
  exact ⟨by rw [taken_ok H ht], h.regs, h.mem, h.tidy, h.frames, h.names⟩

/-- A slot that goes on to another state is one slot for `Took`. -/
theorem took_macro {cost : Nat} {st : PackedIrState} {ooc : Nat → Nat} (hc : 1 < cost)
    (hb : (cost : Int) ≤ (s.cu - Int64.ofInt k).toInt)
    (hs : stepPackedIr ir sys (at' s c.pc k R m fr) = stepMacroCond (at' s c.pc k R m fr) cost ooc st) :
    Took ir sys cost (at' s c.pc k R m fr) st := by
  refine .inr ⟨fun j => { (vmAt s c.pc k R m fr) with cu := (s.cu - Int64.ofInt k) - Int64.ofInt j, pc := ooc j }, ?_, hc⟩
  rw [hs, stepMacroCond]
  dsimp only
  change (cost : Int) ≤ (at' s c.pc k R m fr).vm.cu.toInt at hb
  rw [show Nat.max 1 cost = cost from Nat.max_eq_right (by omega), ite_eq_right (Int.not_lt.mpr hb), ite_eq_right (Nat.not_le.mpr hc)]
  rfl

set_option maxHeartbeats 1000000 in
theorem next_sound (H : Setup P ρ F ir s) (h : Rel P ρ s c R m fr) (hp : c.pc < ir.numSlots)
    (e : next F c (ir.getSlot c.pc) = some (n, u)) (hb : (n : Int) ≤ (s.cu - Int64.ofInt k).toInt)
    (hl : ¬(s.cu - Int64.ofInt k) ≤ 0) :
    ∃ R' m', Took ir sys n (at' s c.pc k R m fr) (at' s u.pc (k + n) R' m' fr) ∧ Rel P ρ s u R' m' fr := by
  have one {op : IrOpView} (ho : ir.getSlot c.pc = op) (hs : Steps ir sys ρ P s op c u k R m fr) :
      ∃ R' m', Took ir sys 1 (at' s c.pc k R m fr) (at' s u.pc (k + 1) R' m' fr) ∧ Rel P ρ s u R' m' fr := by
    obtain ⟨R', m', h1, h2⟩ := hs
    exact ⟨R', m', .inl ⟨by rw [hot hl hp, ho]; exact h1, rfl⟩, h2⟩
  generalize ho : ir.getSlot c.pc = op at e
  unfold next at e
  split at e
  · split at e
    · rename_i ha
      obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      exact one ho (step_alu H h (of_decide_eq_true ha) hv)
    · cases e
  · obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    exact one ho (step_alui H h hv)
  · split at e
    · rename_i d x hd
      have hd := of_decide_eq_true hd
      cases e
      refine one ho ⟨R.set d.toNat x, m, ?_, set_ok h _ d rfl⟩
      unfold_step
      simp only [withTail_set _ _ _ hd]
    · cases e
  · obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    exact one ho (step_load H h hv)
  · obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    exact one ho (step_load (sys := sys) (a := 10) H h hv)
  · obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    exact one ho (step_store H h hv)
  · obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    exact one ho (step_store (sys := sys) (d := 10) H h hv)
  · obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    refine one ho ?_
    rename_i d a o _
    obtain ⟨hd, ha, hpc, m', hm, hr⟩ := store_word H h hv
    refine ⟨R, m', ?_, hr⟩
    unfold_step
    have hm' : m.store .b8 (R.get d.toNat + sextInt64 o.toInt) (R.get a.toNat) = some m' := by
      rw [GuestMem.storeWithCfg, H.gaps] at hm; exact hm
    simp only [H.gaps, Bool.false_eq_true, ↓reduceIte, execFastWinStore, VmState.getReg, withTail_get _ _ hd, withTail_get _ _ ha, hm', hpc]
  · cases e
    refine one ho ⟨R, m, ?_, h.regs, h.mem, h.tidy, h.frames, h.names⟩
    unfold_step
  · split at e
    · rename_i hd
      have hd := of_decide_eq_true hd
      obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      obtain ⟨hpc, hr⟩ := jump_ok H h hv
      refine one ho ⟨R, m, ?_, hr⟩
      unfold_step
      simp only [withTail_get _ _ hd, h.regs _ hd, hpc]
      rfl
    · cases e
  · split at e
    · rename_i hda
      obtain ⟨hd, ha⟩ := Bool.and_eq_true_iff.mp hda
      have hd := of_decide_eq_true hd
      have ha := of_decide_eq_true ha
      obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      obtain ⟨hpc, hr⟩ := jump_ok H h hv
      refine one ho ⟨R, m, ?_, hr⟩
      unfold_step
      simp only [withTail_get _ _ hd, withTail_get _ _ ha, h.regs _ hd, h.regs _ ha, hpc]
    · cases e
  · split at e
    · rename_i d a hda
      obtain ⟨hd, ha⟩ := Bool.and_eq_true_iff.mp hda
      have hd := of_decide_eq_true hd
      have ha := of_decide_eq_true ha
      cases e
      refine ⟨_, m, ?_, set_ok h _ d (v := zext32 (R.get a.toNat)) (by rw [den_mkLow32 H.facts, h.regs _ ha]; rfl)⟩
      refine took_macro (c := c) (ooc := fun j => c.pc + j) (by decide) hb ?_
      rw [hot hl hp, ho]
      simp only [at', PackedIrState.clearWins, vmAt, stepOpView, stepMacroOp, VmState.getReg, withTail_get _ _ ha, stepMacroFixed,
        PackedIrState.setReg, VmState.setReg, withTail_set _ _ _ hd, PackedIrState.invalidateWin]
      rw [← sub_ofInt s.cu k 3]
      rfl
    · cases e
  · split at e
    · rename_i d a hda
      obtain ⟨hd, ha⟩ := Bool.and_eq_true_iff.mp hda
      have hd := of_decide_eq_true hd
      have ha := of_decide_eq_true ha
      cases e
      refine ⟨_, m, ?_, set_ok h _ d (v := zext32 (R.get a.toNat)) (by rw [den_mkLow32 H.facts, h.regs _ ha]; rfl)⟩
      refine took_macro (c := c) (ooc := fun j => c.pc + j) (by decide) hb ?_
      rw [hot hl hp, ho]
      simp only [at', PackedIrState.clearWins, vmAt, stepOpView, stepMacroOp, VmState.getReg, withTail_get _ _ ha, stepMacroFixed,
        PackedIrState.setReg, VmState.setReg, withTail_set _ _ _ hd, PackedIrState.invalidateWin]
      rw [← sub_ofInt s.cu k 2]
      rfl
    · cases e
  · split at e
    · rename_i d a hda
      obtain ⟨hd, ha⟩ := Bool.and_eq_true_iff.mp hda
      have hd := of_decide_eq_true hd
      have ha := of_decide_eq_true ha
      obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      obtain ⟨x, hx, ht⟩ := Option.bind_eq_some_iff.mp ht
      have h1 : some (R.get a.toNat <<< (32 : UInt64)) = some (x.den ρ) := by
        have hy := alu_ok (imm := true) H hx
        simp only [evalAlu64, T.den, show ((32 : UInt64) &&& 63) = 32 by decide] at hy
        rw [h.regs _ ha]; exact hy
      have h2 : some (arsh64 (x.den ρ) 32) = some (t.den ρ) := by
        have hy := alu_ok (imm := true) H ht
        simp only [evalAlu64, T.den] at hy
        exact hy
      refine ⟨_, m, ?_, set_ok h _ d (v := arsh64 (R.get a.toNat <<< (32 : UInt64)) 32) (by
        rw [Option.some.inj h1]; exact Option.some.inj h2)⟩
      refine took_macro (c := c) (ooc := fun j => c.pc + j) (by decide) hb ?_
      rw [hot hl hp, ho]
      simp only [at', PackedIrState.clearWins, vmAt, stepOpView, stepMacroOp, VmState.getReg, withTail_get _ _ ha, stepMacroFixed,
        PackedIrState.setReg, VmState.setReg, withTail_set _ _ _ hd, PackedIrState.invalidateWin]
      rw [← sub_ofInt s.cu k 2]
      rfl
    · cases e
  · split at e
    · rename_i d a b tag hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      obtain ⟨⟨hd, ha⟩, ⟨hb', himm⟩, hinv⟩ := hc
      have hd := of_decide_eq_true hd
      have ha := of_decide_eq_true ha
      have hb' := of_decide_eq_true hb'
      have himm' : ((tag >>> 8) &&& 1 == 1) = false := beq_eq_false_iff_ne.mpr himm
      have hinv' : ((tag >>> 16) &&& 1 == 1) = false := beq_eq_false_iff_ne.mpr hinv
      obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      have hj := taken_ok H ht
      rw [← h.regs _ ha, ← h.regs _ hb'] at hj
      refine ⟨_, m, ?_, set_ok h _ d (v := if t then 1 else 0) (by cases t <;> rfl)⟩
      refine took_macro (c := c) (ooc := fun j => c.pc + j) (by cases t <;> decide) hb ?_
      rw [hot hl hp, ho]
      simp only [at', PackedIrState.clearWins, vmAt, stepOpView, stepMacroOp, VmState.getReg, withTail_get _ _ ha, withTail_get _ _ hb',
        himm', hinv', Bool.false_eq_true, ↓reduceIte, hj, PackedIrState.setReg, VmState.setReg, withTail_set _ _ _ hd, PackedIrState.invalidateWin]
      rw [← sub_ofInt s.cu k _]
      cases t <;> rfl
    · cases e
  · split at e
    · rename_i d a x hda
      obtain ⟨hd, ha⟩ := Bool.and_eq_true_iff.mp hda
      have hd := of_decide_eq_true hd
      have ha := of_decide_eq_true ha
      cases e
      refine ⟨_, m, ?_, set_ok h _ d (v := R.get a.toNat + sext32To64 (Int32.ofUInt32 x)) (by rw [den_mkAdd, h.regs _ ha]; rfl)⟩
      refine took_macro (c := c) (ooc := fun j => c.pc + j) (by decide) hb ?_
      rw [hot hl hp, ho]
      simp only [at', PackedIrState.clearWins, vmAt, stepOpView, stepMacroOp, VmState.getReg, withTail_get _ _ ha, stepMacroFixed,
        PackedIrState.setReg, VmState.setReg, withTail_set _ _ _ hd, PackedIrState.invalidateWin]
      rw [← sub_ofInt s.cu k 2]
      rfl
    · cases e
  · dsimp only at e
    split at e
    · rename_i d a x y tag imm hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      obtain ⟨⟨⟨hd, ha⟩, hx, hy⟩, hr, himm⟩ := hc
      have hd := of_decide_eq_true hd
      have ha := of_decide_eq_true ha
      have hx := of_decide_eq_true hx
      have hy := of_decide_eq_true hy
      have hr := of_decide_eq_true hr
      have himm' : ((tag >>> 8) &&& 1 == 1) = false := beq_eq_false_iff_ne.mpr himm
      obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      have hj := taken_ok H ht
      rw [← h.regs _ ha, ← h.regs _ hr] at hj
      refine ⟨_, m, ?_, set_ok h _ d (v := if t then R.get x.toNat else R.get y.toNat) (by
        cases t
        · exact h.regs _ hy
        · exact h.regs _ hx)⟩
      have hs : stepPackedIr ir sys (at' s c.pc k R m fr) = stepMacroCond (at' s c.pc k R m fr) (if t then 1 else 2) (fun j => c.pc + j)
          (at' s (c.pc + 2) (k + (if t then 1 else 2)) (R.set d.toNat (if t then R.get x.toNat else R.get y.toNat)) m fr) := by
        rw [hot hl hp, ho]
        simp only [at', PackedIrState.clearWins, vmAt, stepOpView, stepMacroOp, VmState.getReg, withTail_get _ _ ha, withTail_get _ _ hx,
          withTail_get _ _ hy, withTail_get _ _ hr, himm', Bool.false_eq_true, ↓reduceIte, hj, PackedIrState.setReg, VmState.setReg,
          withTail_set _ _ _ hd, PackedIrState.invalidateWin]
        rw [← sub_ofInt s.cu k _]
        cases t <;> rfl
      cases t with
      | false => exact took_macro (c := c) (by decide) hb hs
      | true =>
        refine .inl ⟨?_, rfl⟩
        rw [hs, stepMacroCond]
        have hb' : ¬(at' s c.pc k R m fr).vm.cu.toInt < ((1 : Nat) : Int) := Int.not_lt.mpr hb
        simp only [↓reduceIte, show Nat.max 1 1 = 1 from rfl, hb', Nat.le_refl]
    · cases e
  · split at e
    · rename_i imm op j d a o x y hc
      obtain ⟨hand, hia⟩ := hc
      obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      obtain ⟨w, hw, hj⟩ := Option.bind_eq_some_iff.mp hv
      have hx : (if imm then sext32To64 x else R.get a.toNat) = (if imm then T.k (sext32To64 x) else c.regs a.toNat).den ρ := by
        cases imm
        · exact h.regs _ (of_decide_eq_true hia)
        · rfl
      obtain ⟨hd, z, hz, hpc, hr, hzr⟩ := alu_step (imm := imm) H h hx hw
      obtain ⟨hpc', hr'⟩ := jump_ok H hr hj
      refine ⟨_, m, ?_, hr'⟩
      have hw' : fusedWritesDst op = true := by cases op <;> first | rfl | exact absurd rfl hand
      have hrhs : (if imm then sext32To64 x else (withTail R s)[a.toNat]!) = (if imm then sext32To64 x else R.get a.toNat) := by
        cases imm
        · exact withTail_get _ _ (of_decide_eq_true hia)
        · rfl
      have hpos : ¬(s.cu - Int64.ofInt (k + 1 : Nat)) ≤ 0 := by
        rw [← tick]
        have hlo := (s.cu - Int64.ofInt k).toInt_lt
        rw [Int64.le_iff_toInt_le, Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le (by omega) (by omega)]
        change ¬_ ≤ (0 : Int)
        omega
      refine .inr ⟨fun _ => { vmAt s (c.pc + 1) (k + 1) (R.set d.toNat z) m fr with }, ?_, by decide⟩
      rw [hot hl hp, ho]
      simp only [at', PackedIrState.clearWins, vmAt, stepOpView, VmState.getReg, VmState.setReg, tick, Bool.false_eq_true, ↓reduceIte,
        withTail_get _ _ hd, hrhs, hz, hw', withTail_set _ _ _ hd, hpos, IrOpView.slotSpan, Bool.false_and]
      rw [ite_eq_left hw', withTail_set _ _ _ hd, tick, tick, hpc', hpc, ← hzr]
      rfl
    · split at e
      · rename_i imm op j d a o x y _ hc
        obtain ⟨rfl, hc⟩ := hc
        obtain ⟨rfl, hd⟩ := Bool.and_eq_true_iff.mp hc
        have hd := of_decide_eq_true hd
        obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp e
        cases e
        obtain ⟨t, ht, hj⟩ := Option.bind_eq_some_iff.mp hv
        have hz := aluW_ok (imm := true) H ht
        rw [← h.regs _ hd] at hz
        have hr1 : Rel P ρ s { c with pc := c.pc + 1 } R m fr := ⟨h.regs, h.mem, h.tidy, h.frames, h.names⟩
        obtain ⟨hpc', hr'⟩ := jump_ok H hr1 hj
        refine ⟨_, m, ?_, hr'⟩
        have hw' : fusedWritesDst .and = false := rfl
        have hpos : ¬(s.cu - Int64.ofInt (k + 1 : Nat)) ≤ 0 := by
          rw [← tick]
          have hlo := (s.cu - Int64.ofInt k).toInt_lt
          rw [Int64.le_iff_toInt_le, Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le (by omega) (by omega)]
          change ¬_ ≤ (0 : Int)
          omega
        refine .inr ⟨fun _ => { vmAt s (c.pc + 1) (k + 1) R m fr with }, ?_, by decide⟩
        rw [hot hl hp, ho]
        have hz' : evalAlu64 ir.version .and true (R.get d.toNat) (sext32To64 x) = some (t.den ρ) := hz
        simp only [at', PackedIrState.clearWins, vmAt, stepOpView, VmState.getReg, VmState.setReg, tick, Bool.false_eq_true, ↓reduceIte,
          withTail_get _ _ hd, hz', hw', hpos, IrOpView.slotSpan, Bool.false_and]
        rw [tick, tick, hpc']
        rfl
      · cases e
  · cases e

theorem pair_sound (H : Setup P ρ F ir s) (h : Rel P ρ s c R m fr) (hp : c.pc < ir.numSlots) (e : pairOf ir c (ir.getSlot c.pc) = some u)
    (hb : (2 : Int) ≤ (s.cu - Int64.ofInt k).toInt) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0) :
    ∃ R' m', Took ir sys 2 (at' s c.pc k R m fr) (at' s u.pc (k + 2) R' m' fr) ∧ Rel P ρ s u R' m' fr := by
  generalize ho : ir.getSlot c.pc = op at e
  unfold pairOf at e
  split at e
  · split at e
    · rename_i w a b _ _ _ _ d _ off _ h2
      unfold Cur.pair at e
      split at e
      · rename_i hoff
        obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.mp e
        cases e
        obtain ⟨hd, ha, -, m1, hm1, hr1⟩ := store_word H h hv
        obtain ⟨-, hb', -, m2, hm2, hr2⟩ := store_word H hr1 hz
        have lo : (off - 8).toInt = off.toInt - 8 := by
          have := off.toInt_lt
          rw [Int16.toInt_sub, show (8 : Int16).toInt = 8 from rfl]
          exact Int.bmod_eq_of_le (by omega) (by omega)
        rw [lo] at hm1
        have hcu : ¬(s.cu - Int64.ofInt k).toInt < 2 := Int.not_lt.mpr hb
        refine ⟨R, m2, .inr ⟨fun _ => { vmAt s (c.pc + 1) (k + 1) R m1 fr with }, ?_, by decide⟩, hr2.regs, hr2.mem, hr2.tidy, hr2.frames, hr2.names⟩
        rw [hot hl hp, ho]
        simp only [at', PackedIrState.clearWins, vmAt, stepOpView, stepMacroOp, PackedIrState.getWin, ite_self, stepWinStorePairCold, h2,
          VmState.getReg, withTail_get _ _ hd, withTail_get _ _ ha, withTail_get _ _ hb', hm1, hm2, hcu, ↓reduceIte]
        rw [← sub_ofInt s.cu k 2, ← sub_ofInt s.cu k 1]
        rfl
      · cases e
    · cases e
  · cases e

/-! ## The whole call -/

theorem next_pos {op : IrOpView} (e : next F c op = some (n, u)) : 1 ≤ n := by
  unfold next at e
  split at e
  all_goals try dsimp only at e
  all_goals try split at e
  all_goals try split at e
  all_goals first
    | (obtain ⟨t, _, e⟩ := Option.map_eq_some_iff.mp e; cases e; cases t <;> decide)
    | cases e; done
    | (obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp e; cases e; decide)
    | (cases e; decide)

theorem top_next {n : Nat} (h : n < 2) : (top (n + 1)).den ρ = (top n).den ρ + 4096 := by
  match n, h with
  | 0, _ => simp only [top, T.den, UInt64.one_mul]
  | 1, _ =>
    simp only [top, T.den, UInt64.one_mul]
    rw [UInt64.add_assoc]
    rfl

theorem enter_sound (H : Setup P ρ F ir s) (h : Rel P ρ s c R m fr) {f : UInt32} (hp : c.pc < ir.numSlots) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0)
    (ho : ir.getSlot c.pc = .callImm f) (hf : (decide (f.toNat ≥ ir.numSlots) || ir.getSlot f.toNat == .empty) = false)
    (e : c.enter f.toNat = some u) :
    ∃ R' fr', stepPackedIr ir sys (at' s c.pc k R m fr) = .cont (at' s u.pc (k + 1) R' m fr') ∧ Rel P ρ s u R' m fr' := by
  unfold Cur.enter at e
  split at e
  · rename_i hc
    obtain ⟨hi, h10⟩ := Bool.and_eq_true_iff.mp hc
    have h10 := of_decide_eq_true h10
    have hlen := of_decide_eq_true hi
    have hfr := h.frames
    cases e
    have g (i : Nat) (hi : i < 11) := h.regs i hi
    refine ⟨R.set 10 (R.get 10 + 4096), fr.push ⟨R.get 6, R.get 7, R.get 8, R.get 9, R.get 10, c.pc + 1⟩, ?_, ?_⟩
    · rw [hot hl hp, ho]
      have hd : ¬fr.size + 1 ≥ ir.cfg.maxCallDepth := by
        rw [hfr, stack_size]; have := H.depth; omega
      have r6 : ((6 : UInt8).toNat) = 6 := rfl
      have r7 : ((7 : UInt8).toNat) = 7 := rfl
      have r8 : ((8 : UInt8).toNat) = 8 := rfl
      have r9 : ((9 : UInt8).toNat) = 9 := rfl
      have r10 : ((10 : UInt8).toNat) = 10 := rfl
      simp only [at', PackedIrState.clearWins, vmAt, stepOpView, hf, Bool.false_eq_true, ↓reduceIte, hd, VmState.getReg, VmState.setReg,
        tick, IrOpView.slotSpan, Bool.false_and, H.bump, r6, r7, r8, r9, r10, withTail_get _ _ (show 6 < 11 by decide),
        withTail_get _ _ (show 7 < 11 by decide), withTail_get _ _ (show 8 < 11 by decide), withTail_get _ _ (show 9 < 11 by decide),
        withTail_get _ _ (show 10 < 11 by decide), withTail_set _ _ _ (show 10 < 11 by decide)]
    · refine ⟨fun i hi => ?_, h.mem, h.tidy, ?_, h.names⟩
      · rw [Regs.get_set, File.get_set _ _ _ _ hi, show (10 : Reg).toNat = 10 from rfl]
        split
        · rw [g 10 (by decide), h10]; exact (top_next hlen).symm
        · exact g i hi
      · dsimp only
        rw [hfr]
        simp only [stack, Saved.frame, g 6 (by decide), g 7 (by decide), g 8 (by decide), g 9 (by decide), g 10 (by decide)]
  · cases e

def restoreRegs (R : Regs) (f : CallFrame) : Regs :=
  ((((R.set 6 f.savedR6).set 7 f.savedR7).set 8 f.savedR8).set 9 f.savedR9).set 10 f.savedR10

theorem exit_step (hp : c.pc < ir.numSlots) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0) (ho : ir.getSlot c.pc = .exit) (hf : 0 < fr.size) :
    stepPackedIr ir sys (at' s c.pc k R m fr) =
      .cont (at' s fr.back!.returnPc (k + 1) (restoreRegs R fr.back!) m fr.pop) := by
  have r6 : ((6 : UInt8).toNat) = 6 := rfl
  have r7 : ((7 : UInt8).toNat) = 7 := rfl
  have r8 : ((8 : UInt8).toNat) = 8 := rfl
  have r9 : ((9 : UInt8).toNat) = 9 := rfl
  have r10 : ((10 : UInt8).toNat) = 10 := rfl
  rw [hot hl hp, ho]
  simp only [at', PackedIrState.clearWins, vmAt, stepOpView, ite_eq_left hf, VmState.setReg, tick, Bool.false_and, r6, r7, r8, r9, r10,
    withTail_set _ _ _ (show 6 < 11 by decide), withTail_set _ _ _ (show 7 < 11 by decide), withTail_set _ _ _ (show 8 < 11 by decide),
    withTail_set _ _ _ (show 9 < 11 by decide), withTail_set _ _ _ (show 10 < 11 by decide), restoreRegs, gt_iff_lt]

theorem leave_ok {v : Saved} {l : List Saved} (h : Rel P ρ s c R m fr) :
    Rel P ρ s (c.leave v l) (restoreRegs R (v.frame ρ)) m (stack ρ s.frames l) := by
  refine ⟨fun i hi => ?_, h.mem, h.tidy, rfl, h.names⟩
  have g := h.regs i hi
  unfold restoreRegs Cur.leave Saved.frame
  simp only [Regs.get_set, File.get_set _ _ _ _ hi, show (6 : Reg).toNat = 6 from rfl, show (7 : Reg).toNat = 7 from rfl, show (8 : Reg).toNat = 8 from rfl,
    show (9 : Reg).toNat = 9 from rfl, show (10 : Reg).toNat = 10 from rfl]
  repeat (first | (split; rfl) | exact g)

theorem run_sound (H : Setup P ρ F ir s) : ∀ {fuel n k : Nat} {c e : Cur} {R : Regs} {m : GuestMem} {fr : Array CallFrame},
    run ir F fuel c = some (n, e) → Rel P ρ s c R m fr → Budget s (k + n) →
    1 ≤ n ∧ ∃ R' m', GPath ir sys n (at' s c.pc k R m fr) (.clearWins (backToCaller s (k + n) R' m')) ∧ Rel P ρ s e R' m' s.frames := by
  intro fuel
  induction fuel with
  | zero => intro n k c e R m fr h; cases h
  | succ fuel ih =>
    intro n k c e R m fr h hr hb
    rw [run] at h
    split at h
    · cases h
    rename_i hlt
    have hp : c.pc < ir.numSlots := by omega
    have go {j : Nat} {u : Cur} {R1 : Regs} {m1 : GuestMem} {fr1 : Array CallFrame} (hj : 1 ≤ j)
        (ht : ∀ n', n = n' + j → Took ir sys j (at' s c.pc k R m fr) (at' s u.pc (k + j) R1 m1 fr1))
        (hr1 : Rel P ρ s u R1 m1 fr1) (hrun : (run ir F fuel u).map (fun x => (x.1 + j, x.2)) = some (n, e)) :
        1 ≤ n ∧ ∃ R' m', GPath ir sys n (at' s c.pc k R m fr) (.clearWins (backToCaller s (k + n) R' m')) ∧ Rel P ρ s e R' m' s.frames := by
      obtain ⟨⟨n', e'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hrun
      cases h2
      obtain ⟨-, R', m', g, r⟩ := ih (k := k + j) h1 hr1 (by rwa [show k + j + n' = k + (n' + j) by omega])
      refine ⟨by omega, R', m', .step (ht n' rfl) ?_, r⟩
      rwa [show k + j + n' = k + (n' + j) by omega] at g
    split at h
    · rename_i ho
      split at h
      · rename_i hi
        cases h
        have hl := live hb (k := k) (by omega)
        have hfr := hr.frames
        rw [hi] at hfr
        change fr = s.frames at hfr
        subst hfr
        refine ⟨Nat.le_refl 1, R, m, ?_, hr⟩
        refine GPath.step (c := 1) (.inl ⟨?_, rfl⟩) (.refl _)
        rw [exit_step hp hl ho H.frames]
        rfl
      · rename_i v l hi
        have hn : 1 ≤ n := by
          obtain ⟨⟨n', e'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
          cases h2; omega
        have hl := live hb (k := k) (by omega)
        have hfr := hr.frames
        rw [hi] at hfr
        change fr = (stack ρ s.frames l).push (v.frame ρ) at hfr
        refine go (Nat.le_refl 1) (fun n' _ => .inl ⟨?_, rfl⟩) (leave_ok hr) h
        subst hfr
        rw [exit_step hp hl ho (by simp)]
        simp only [Array.back!_push, Array.pop_push]
        rfl
    · rename_i f ho
      split at h
      · cases h
      rename_i hf
      split at h
      · rename_i u hu
        have hn : 1 ≤ n := by
          obtain ⟨⟨n', e'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
          cases h2; omega
        have hl := live hb (k := k) (by omega)
        obtain ⟨R1, fr1, h1, h2⟩ := enter_sound (sys := sys) H hr hp hl ho (Bool.eq_false_iff.mpr hf) hu
        exact go (Nat.le_refl 1) (fun _ _ => .inl ⟨h1, rfl⟩) h2 h
      · cases h
    · split at h
      · rename_i j u hs
        obtain ⟨⟨n', e'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
        have h3 : n = n' + j := by cases h2; rfl
        have hj := next_pos hs
        have hl := live hb (k := k) (by omega)
        have hcu := spent hb (k := k) (by omega)
        obtain ⟨R1, m1, t, r⟩ := next_sound (sys := sys) H hr hp hs (by unfold Budget at hb; omega) hl
        exact go hj (fun _ _ => t) r h
      · split at h
        · rename_i u hs
          obtain ⟨⟨n', e'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
          have h3 : n = n' + 2 := by cases h2; rfl
          have hl := live hb (k := k) (by omega)
          have hcu := spent hb (k := k) (by omega)
          obtain ⟨R1, m1, t, r⟩ := pair_sound (sys := sys) H hr hp hs (by unfold Budget at hb; omega) hl
          exact go (by decide) (fun _ _ => t) r h
        · cases h

theorem one_sound (H : Setup P ρ F ir s) (hr : Rel P ρ s c R m fr) (e : one ir F c = some (n, u)) (hb : Budget s (k + n)) :
    1 ≤ n ∧ ∃ R' m' fr', Took ir sys n (at' s c.pc k R m fr) (at' s u.pc (k + n) R' m' fr') ∧ Rel P ρ s u R' m' fr' := by
  unfold one at e
  split at e
  · cases e
  rename_i hlt
  have hp : c.pc < ir.numSlots := by omega
  split at e
  · rename_i ho
    split at e
    · cases e
    · rename_i v l hi
      cases e
      have hl := live hb (k := k) (by omega)
      have hfr := hr.frames
      rw [hi] at hfr
      change fr = (stack ρ s.frames l).push (v.frame ρ) at hfr
      refine ⟨Nat.le_refl 1, _, m, _, .inl ⟨?_, rfl⟩, leave_ok hr⟩
      subst hfr
      rw [exit_step hp hl ho (by simp)]
      simp only [Array.back!_push, Array.pop_push]
      rfl
  · rename_i f ho
    split at e
    · cases e
    rename_i hf
    obtain ⟨v, hu, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    have hl := live hb (k := k) (by omega)
    obtain ⟨R1, fr1, h1, h2⟩ := enter_sound (sys := sys) H hr hp hl ho (Bool.eq_false_iff.mpr hf) hu
    exact ⟨Nat.le_refl 1, R1, m, fr1, .inl ⟨h1, rfl⟩, h2⟩
  · split at e
    · rename_i x hs
      cases e
      have hj := next_pos hs
      have hl := live hb (k := k) (by omega)
      have hcu := spent hb (k := k) (by omega)
      obtain ⟨R1, m1, t, r⟩ := next_sound (sys := sys) H hr hp hs (by unfold Budget at hb; omega) hl
      exact ⟨hj, R1, m1, fr, t, r⟩
    · obtain ⟨v, hs, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      have hl := live hb (k := k) (by omega)
      have hcu := spent hb (k := k) (by omega)
      obtain ⟨R1, m1, t, r⟩ := pair_sound (sys := sys) H hr hp hs (by unfold Budget at hb; omega) hl
      exact ⟨by decide, R1, m1, fr, t, r⟩

theorem pre_mono (F : Facts) : ∀ (fuel k : Nat) (c : Cur), k ≤ (pre ir F fuel k c).1 := by
  intro fuel
  induction fuel with
  | zero => intro k c; exact Nat.le_refl k
  | succ fuel ih =>
    intro k c
    rw [pre]
    split
    · rename_i j u _
      have := ih (k + j) u; omega
    · exact Nat.le_refl k

/-- What holds of the whole call from the state where the walk stopped holds from the start. -/
theorem pre_sound {e : Cur} (H : Setup P ρ F ir s) : ∀ {fuel k K n : Nat} {c u : Cur} {R : Regs} {m : GuestMem} {fr : Array CallFrame},
    pre ir F fuel k c = (K, u) → Rel P ρ s c R m fr → Budget s (K + n) →
    (∀ {R1 : Regs} {m1 : GuestMem} {fr1 : Array CallFrame}, Rel P ρ s u R1 m1 fr1 →
      ∃ R' m', GPath ir sys n (at' s u.pc K R1 m1 fr1) (.clearWins (backToCaller s (K + n) R' m')) ∧ Rel P ρ s e R' m' s.frames) →
    ∃ R' m', GPath ir sys (K - k + n) (at' s c.pc k R m fr) (.clearWins (backToCaller s (K + n) R' m')) ∧ Rel P ρ s e R' m' s.frames := by
  intro fuel
  induction fuel with
  | zero =>
    intro k K n c u R m fr h hr hb go
    cases h
    rw [Nat.sub_self, Nat.zero_add]
    exact go hr
  | succ fuel ih =>
    intro k K n c u R m fr h hr hb go
    rw [pre] at h
    split at h
    · rename_i j v hv
      have hK : k + j ≤ K := by
        have := pre_mono (ir := ir) F fuel (k + j) v
        rw [h] at this; exact this
      obtain ⟨hj, R1, m1, fr1, t, r⟩ := one_sound (sys := sys) (k := k) H hr hv (by unfold Budget at hb ⊢; omega)
      obtain ⟨R', m', g, r'⟩ := ih h r hb go
      refine ⟨R', m', ?_, r'⟩
      rw [show K - k + n = (K - (k + j) + n) + j by omega]
      exact .step t g
    · cases h
      rw [Nat.sub_self, Nat.zero_add]
      exact go hr

#trjitt_verify_axioms run_sound
#trjitt_verify_axioms pre_sound

end Trjitt.Backend.X64FundedDiv64
