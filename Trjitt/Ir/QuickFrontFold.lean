import Trjitt.Ir.QuickFrontMov
import Trjitt.Ir.QuickFrontStep2

/-! # What main's fold and macro loop leave in each slot -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold QuickMacroFusion

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.StackAliasFold.foldStackAliasLoop Trjitt.Ir.StackAliasFold.isEntryBarrier Trjitt.Ir.StackAliasFold.nextAliasPair from Trjitt.Ir.StackAliasFold

/-! ## Words of a slab -/

theorem write_words {s : ByteArray} {i : Nat} (h : 16 * i + 16 ≤ s.size) (a b : UInt64) (q : Nat) :
    (loW (writeSlotRawSlots s (16 * i) a b) q, hiW (writeSlotRawSlots s (16 * i) a b) q) = if q = i then (a, b) else (loW s q, hiW s q) := by
  unfold writeSlotRawSlots loW hiW
  rw [ite_eq_left h]
  split
  · rename_i e; subst e
    rw [baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_self _ _ _ (by omega), baReadU64LE_write_self _ _ _ (by rw [baWriteU64LE_size]; omega)]
  · rw [baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega), baReadU64LE_write_disjoint _ _ _ _ (by omega),
      baReadU64LE_write_disjoint _ _ _ _ (by omega)]

theorem set_slots (p : PackedIrProg) (i : Nat) (op : IrOpView) : (p.setSlot i op).slots = writeSlotRawSlots p.slots (16 * i) op.encodeSlot.1 op.encodeSlot.2 :=
  (congrArg PackedIrProg.slots (mk_writeSlotRawSlots_eq_setSlot p i op)).symm

theorem set_words {p : PackedIrProg} {i : Nat} (h : 16 * i + 16 ≤ p.slots.size) (op : IrOpView) (q : Nat) :
    (loW (p.setSlot i op).slots q, hiW (p.setSlot i op).slots q) = if q = i then op.encodeSlot else (loW p.slots q, hiW p.slots q) := by
  rw [set_slots, write_words h]

theorem set_size (p : PackedIrProg) (i : Nat) (op : IrOpView) : (p.setSlot i op).slots.size = p.slots.size := by rw [set_slots, writeSlotRawSlots_size]

theorem get_words {p : PackedIrProg} {q : Nat} (h : 16 * q + 16 ≤ p.slots.size) : p.getSlot q = IrOpView.decodeSlot (loW p.slots q) (hiW p.slots q) := by
  unfold PackedIrProg.getSlot loW hiW
  rw [PackedIrProg.getSlotRaw_eq_fast]
  unfold PackedIrProg.getSlotRawFast
  rw [ite_eq_left h]

/-! ## The program -/

/-- The program whose slots are lowered: `lead` is what the split left, `barr` the places where the fold forgets, and `slots` the lifted text. -/
structure Src (ver : Version) (cfg : AgaveConfig) (T : ByteArray) (n entry : Nat) (lead barr : ByteArray) (slots : ByteArray) : Prop where
  size     : T.size = 8 * n
  small    : n < 2 ^ 25
  slab     : slots.size = 16 * n
  slot     : ∀ q < n, (loW slots q, hiW slots q) = slot0 ver T n q
  fine     : ∀ q < n, Fine ver T n q
  leadSize : lead.size = (n + 7) / 8
  first    : (⟨n, lead⟩ : BitSet).test 0 = true
  leadOp   : ∀ q < n, (⟨n, lead⟩ : BitSet).test q = true → opcT T q ≠ 0
  sub      : ∀ q < n, (⟨n, barr⟩ : BitSet).test q = true → (⟨n, lead⟩ : BitSet).test q = true

def srcProg (ver : Version) (cfg : AgaveConfig) (T : ByteArray) (n entry : Nat) (lead slots : ByteArray) : PackedIrProg := ⟨ver, cfg, entry, n, slots, ⟨n, lead⟩, T⟩

section
variable {ver : Version} {cfg : AgaveConfig} {T : ByteArray} {n entry : Nat} {lead barr slots : ByteArray}

theorem Src.op (P : Src ver cfg T n entry lead barr slots) {q : Nat} (h : q < n) : (srcProg ver cfg T n entry lead slots).getSlot q = op0 ver T n q := by
  rw [get_words (by show 16 * q + 16 ≤ slots.size; rw [P.slab]; omega)]
  have := P.slot q h
  show IrOpView.decodeSlot (loW slots q) (hiW slots q) = _
  unfold op0
  rw [← this]

/-- The two environments with which main's fold comes to slot `q`. -/
def envAt (p : PackedIrProg) (barr : BitSet) (hcr : Bool) : Nat → AliasEnv × AliasEnv
  | 0 => (.empty, .empty)
  | q + 1 =>
    let e := envAt p barr hcr q
    let x := stepAliasOp p.version (!hcr) (if isEntryBarrier p barr hcr q then .empty else e.1) (p.getSlot q)
    nextAliasPair x.2.1 x.2.2 e.2

def curAt (p : PackedIrProg) (barr : BitSet) (hcr : Bool) (q : Nat) : AliasEnv := if isEntryBarrier p barr hcr q then .empty else (envAt p barr hcr q).1

/-- The words of slot `q` behind the fold. -/
def folded (ver : Version) (cfg : AgaveConfig) (T : ByteArray) (n entry : Nat) (lead barr slots : ByteArray) (hcr : Bool) (q : Nat) : UInt64 × UInt64 :=
  s1 ver T n (!hcr) (curAt (srcProg ver cfg T n entry lead slots) ⟨n, barr⟩ hcr q) q

theorem fold_words (P : Src ver cfg T n entry lead barr slots) (hcr : Bool) : ∀ rem pc e0 e1 acc, rem + pc = n →
    (e0, e1) = envAt (srcProg ver cfg T n entry lead slots) ⟨n, barr⟩ hcr pc → acc.slots.size = 16 * n → (∀ q, pc ≤ q → q < n → (loW acc.slots q, hiW acc.slots q) = slot0 ver T n q) →
    ∃ s, foldStackAliasLoop (srcProg ver cfg T n entry lead slots) ⟨n, barr⟩ hcr rem pc e0 e1 acc = { acc with slots := s } ∧ s.size = 16 * n ∧
      ∀ q, (loW s q, hiW s q) = if pc ≤ q ∧ q < n then folded ver cfg T n entry lead barr slots hcr q else (loW acc.slots q, hiW acc.slots q) := by
  intro rem
  induction rem with
  | zero =>
    intro pc e0 e1 acc hr he hsz hw
    exact ⟨acc.slots, rfl, hsz, fun q => by rw [ite_eq_right (by omega)]⟩
  | succ rem ih =>
    intro pc e0 e1 acc hr he hsz hw
    have hlt : pc < n := by omega
    have hop := P.op (entry := entry) hlt
    unfold foldStackAliasLoop
    dsimp only
    rw [hop]
    have hcur : (if isEntryBarrier (srcProg ver cfg T n entry lead slots) ⟨n, barr⟩ hcr pc then AliasEnv.empty else e0) = curAt (srcProg ver cfg T n entry lead slots) ⟨n, barr⟩ hcr pc := by
      unfold curAt; rw [← he]
    rw [hcur]
    simp only [show (srcProg ver cfg T n entry lead slots).version = ver from rfl]
    have hnext : nextAliasPair (stepAliasOp ver (!hcr) (curAt (srcProg ver cfg T n entry lead slots) ⟨n, barr⟩ hcr pc) (op0 ver T n pc)).2.1
        (stepAliasOp ver (!hcr) (curAt (srcProg ver cfg T n entry lead slots) ⟨n, barr⟩ hcr pc) (op0 ver T n pc)).2.2 e1 = envAt (srcProg ver cfg T n entry lead slots) ⟨n, barr⟩ hcr (pc + 1) := by
      unfold envAt
      dsimp only
      rw [hop, ← he]; unfold curAt; rw [← he]; rfl
    have hf : folded ver cfg T n entry lead barr slots hcr pc = match (stepAliasOp ver (!hcr) (curAt (srcProg ver cfg T n entry lead slots) ⟨n, barr⟩ hcr pc) (op0 ver T n pc)).1 with
      | some op => op.encodeSlot | none => slot0 ver T n pc := rfl
    cases hx : (stepAliasOp ver (!hcr) (curAt (srcProg ver cfg T n entry lead slots) ⟨n, barr⟩ hcr pc) (op0 ver T n pc)).1 with
    | none =>
      rw [hx] at hf
      obtain ⟨s, e, h1, h2⟩ := ih (pc + 1) _ _ acc (by omega) hnext hsz fun q h1 h2 => hw q (by omega) h2
      refine ⟨s, e, h1, fun q => ?_⟩
      rw [h2]
      by_cases hq : q = pc
      · subst hq; rw [ite_eq_right (by omega), ite_eq_left ⟨Nat.le_refl _, hlt⟩, hf]; exact hw _ (Nat.le_refl _) hlt
      · by_cases h : pc ≤ q ∧ q < n
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
    | some op =>
      rw [hx] at hf
      have hfit : 16 * pc + 16 ≤ acc.slots.size := by omega
      obtain ⟨s, e, h1, h2⟩ := ih (pc + 1) _ _ (acc.setSlot pc op) (by omega) hnext (by rw [set_size, hsz]) fun q h1 h2 => by
        rw [set_words hfit, ite_eq_right (by omega)]; exact hw q (by omega) h2
      refine ⟨s, e.trans ?_, h1, fun q => ?_⟩
      · rw [← mk_writeSlotRawSlots_eq_setSlot]
      rw [h2, set_words hfit]
      by_cases hq : q = pc
      · subst hq; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left ⟨Nat.le_refl _, hlt⟩, hf]
      · by_cases h : pc ≤ q ∧ q < n
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right hq]

end

/-! ## The macro loop -/

/-- Where the matcher looks next when it comes to slot `q`: `q` or less, or behind a macro that covers `q`. -/
def reach (M : Nat → Option (IrOpView × Nat)) : Nat → Nat
  | 0 => 0
  | q + 1 => if q < reach M q then reach M q else match M q with | some x => q + x.2 | none => reach M q

/-- The macro that begins at `q`. -/
def headOp (M : Nat → Option (IrOpView × Nat)) (q : Nat) : Option IrOpView := if q < reach M q then none else (M q).map (·.1)

theorem reach_in {M : Nat → Option (IrOpView × Nat)} {q sp : Nat} (op : IrOpView) (h : reach M q ≤ q) (hm : M q = some (op, sp)) : ∀ k, 1 ≤ k → k ≤ sp → reach M (q + k) = q + sp := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hk
    rw [← Nat.add_assoc, reach]
    by_cases h0 : k = 0
    · subst h0; rw [Nat.add_zero, ite_eq_right (by omega), hm]
    · rw [ih (by omega) (by omega), ite_eq_left (by omega)]

/-- The words `w` of slot `q` with the macro that begins there written over them. -/
def withMac (M : Nat → Option (IrOpView × Nat)) (w : UInt64 × UInt64) (q : Nat) : UInt64 × UInt64 := match headOp M q with | some op => op.encodeSlot | none => w

theorem macro_words {p : PackedIrProg} {barr : BitSet} {n : Nat} (hn : p.numSlots = n) (hp : p.slots.size = 16 * n) {M : Nat → Option (IrOpView × Nat)}
    (hM : ∀ q < n, matchQuickMacro p barr q = M q) (hsp : ∀ q < n, ∀ x, M q = some x → 2 ≤ x.2) : ∀ rem pc acc, n ≤ rem + pc → reach M pc ≤ pc → acc.slots.size = 16 * n →
    ∃ s, quickMacroLoop p barr rem pc acc = { acc with slots := s } ∧ s.size = 16 * n ∧
      ∀ q, (loW s q, hiW s q) = if pc ≤ q ∧ q < n then withMac M (loW acc.slots q, hiW acc.slots q) q else (loW acc.slots q, hiW acc.slots q) := by
  intro rem
  induction rem with
  | zero => intro pc acc hr _ hsz; exact ⟨acc.slots, rfl, hsz, fun q => by rw [ite_eq_right (by omega)]⟩
  | succ rem ih =>
    intro pc acc hr hre hsz
    unfold quickMacroLoop
    by_cases h : pc ≥ p.numSlots
    · rw [ite_eq_left h]; exact ⟨acc.slots, rfl, hsz, fun q => by rw [ite_eq_right (by omega)]⟩
    rw [ite_eq_right h, hM pc (by omega)]
    cases hm : M pc with
    | none =>
      have hr1 : reach M (pc + 1) ≤ pc + 1 := by rw [reach, ite_eq_right (by omega), hm]; exact Nat.le_succ_of_le hre
      obtain ⟨s, e, h1, h2⟩ := ih (pc + 1) acc (by omega) hr1 hsz
      refine ⟨s, e, h1, fun q => ?_⟩
      rw [h2]
      by_cases hq : q = pc
      · subst hq
        rw [ite_eq_right (by omega), ite_eq_left ⟨Nat.le_refl _, by omega⟩]
        unfold withMac headOp; rw [ite_eq_right (by omega), hm]; rfl
      · by_cases h : pc ≤ q ∧ q < n
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
    | some x =>
      obtain ⟨op, sp⟩ := x
      have h2sp : 2 ≤ sp := hsp pc (by omega) _ hm
      have hin := reach_in op hre hm
      have hfit : 16 * pc + 16 ≤ acc.slots.size := by omega
      obtain ⟨s, e, h1, h2⟩ := ih (pc + sp) (acc.setSlot pc op) (by omega) (by rw [hin sp (by omega) (Nat.le_refl _)]; exact Nat.le_refl _) (by rw [set_size, hsz])
      refine ⟨s, e.trans ?_, h1, fun q => ?_⟩
      · rw [← mk_writeSlotRawSlots_eq_setSlot]
      rw [h2, set_words hfit]
      by_cases hq : q = pc
      · subst hq
        rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left ⟨Nat.le_refl _, by omega⟩]
        unfold withMac headOp; rw [ite_eq_right (by omega), hm]; rfl
      · rw [ite_eq_right hq]
        by_cases h3 : pc < q ∧ q < pc + sp ∧ q < n
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          have := hin (q - pc) (by omega) (by omega)
          rw [show pc + (q - pc) = q by omega] at this
          unfold withMac headOp; rw [ite_eq_left (by omega)]
        · by_cases h : pc ≤ q ∧ q < n
          · rw [ite_eq_left h, ite_eq_left (by omega)]
          · rw [ite_eq_right h, ite_eq_right (by omega)]

end Trjitt.Ir.QuickFront.Fuse
