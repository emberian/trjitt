import Trjitt.Ir.QuickFrontWords

/-! # `lowerLoop` finishes a group -/
namespace Trjitt.Ir.QuickFront
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor FusedPipeline

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.FusedPipeline.rd from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.wr from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.recAt from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.noRun from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.growTable from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.addCandidate from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.openRun from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.recordAccess from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.assignWindows from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.rewriteCandidates from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.bitOf from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.Walk from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.Walk.framed from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.lowerLoop from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.negWidth_toInt from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.baReadU32LE_zeroByteArray_fp from Trjitt.Ir.FusedPipeline

variable {p : PackedIrProg} {mprot : BitSet}

/-! ## The words that main writes -/

theorem width_code (w : UInt8) (h : w < 4) : memWidthToU8 (memWidthOfU8 w) = w ∧ (memWidthOfU8 w).bytes.toNat = 2 ^ w.toNat := by
  have h : w.toNat < 4 := h
  have : ∀ w : Fin 4, memWidthToU8 (memWidthOfU8 w.val.toUInt8) = w.val.toUInt8 ∧ (memWidthOfU8 w.val.toUInt8).bytes.toNat = 2 ^ w.val.toUInt8.toNat := by decide
  have := this ⟨w.toNat, h⟩
  simpa using this

theorem off_code (h : UInt16) : (Int16.ofUInt16 h).toUInt16 = h := by simp

theorem imm_code (hi : UInt64) (h : hi ▷ 32 = 0) : IrOpView.packHi (Int32.ofUInt32 (IrOpView.word0 hi)).toUInt32 0 = hi := by
  have : (Int32.ofUInt32 (IrOpView.word0 hi)).toUInt32 = hi.toUInt32 := by simp [IrOpView.word0]
  rw [this]
  have e := pair_split hi
  rw [h] at e
  exact e

/-- The words of a lowered slab after one write. -/
def Wrote (s s' : ByteArray) (pc : Nat) (lo : UInt64) : Prop :=
  s'.size = s.size ∧ ∀ q, loW s' q = (if q = pc then lo else loW s q) ∧ hiW s' q = hiW s q

theorem wrote_of {s : ByteArray} {pc : Nat} {lo hi : UInt64} (h : 16 * pc + 16 ≤ s.size) (hh : hi = hiW s pc) : Wrote s (writeSlotRawSlots s (16 * pc) lo hi) pc lo := by
  refine ⟨writeSlotRawSlots_size _ _ _ _, fun q => ?_⟩
  have := writeSlot_words s pc q lo hi h
  refine ⟨this.1, ?_⟩
  rw [this.2]; split
  · rename_i e; rw [e, hh]
  · rfl

theorem lowerFrame_words (hsz : p.slots.size = 16 * p.numSlots) (s : Lowered p mprot) (pos : UInt32) (pc : Nat) (hpos : pos.toNat = 16 * pc) (hpc : pc < p.numSlots)
    (hunp : mprot.test pc = false) (hin : InFrame p (baReadU64LE s.1 (16 * pc))) (ok : WordOk (loW s.1 pc) (hiW s.1 pc))
    (h7 : IrOpView.byte0 (loW s.1 pc) - 7 < 3) (hb : (if (IrOpView.byte0 (loW s.1 pc) == 7) = true then IrOpView.byte3 (loW s.1 pc) else IrOpView.byte2 (loW s.1 pc)) = 10) :
    Wrote s.1 (lowerFrame hsz s pos pc hpos hpc hunp hin).1 pc
      (IrOpView.packLo (IrOpView.byte0 (loW s.1 pc) + 14) (IrOpView.byte1 (loW s.1 pc))
        (if (IrOpView.byte0 (loW s.1 pc) == 7) = true then IrOpView.byte2 (loW s.1 pc) else if (IrOpView.byte0 (loW s.1 pc) == 8) = true then IrOpView.byte3 (loW s.1 pc) else 0) 0
        (IrOpView.half2 (loW s.1 pc)) 0) := by
  unfold loW at ok h7 hb ⊢
  unfold hiW at ok
  have fit : 16 * pc + 16 ≤ s.1.size := by rw [s.2.size, hsz]; omega
  have hw := (width_code _ (ok.acc h7).1).1
  unfold lowerFrame fusedW fusedOff
  simp only [hpos]
  have three : IrOpView.byte0 (baReadU64LE s.1 (16 * pc)) = 7 ∨ IrOpView.byte0 (baReadU64LE s.1 (16 * pc)) = 8 ∨ IrOpView.byte0 (baReadU64LE s.1 (16 * pc)) = 9 :=
    u8_all (P := fun t => t - 7 < 3 → t = 7 ∨ t = 8 ∨ t = 9) (by decide +kernel) _ h7
  rcases three with e | e | e
  · have hb : IrOpView.byte3 (baReadU64LE s.1 (16 * pc)) = 10 := by rw [e] at hb; exact hb
    rw [dite_eq_left e, dite_eq_left hb]
    simp only [IrOpView.encodeSlot, off_code, hw]
    rw [e]
    exact wrote_of fit (ok.hi.1 (.inl e)).symm
  · have hb : IrOpView.byte2 (baReadU64LE s.1 (16 * pc)) = 10 := by rw [e] at hb; exact hb
    rw [dite_eq_right (by rw [e]; decide), dite_eq_left e, dite_eq_left hb]
    simp only [IrOpView.encodeSlot, off_code, hw]
    rw [e]
    exact wrote_of fit (ok.hi.1 (.inr e)).symm
  · have hb : IrOpView.byte2 (baReadU64LE s.1 (16 * pc)) = 10 := by rw [e] at hb; exact hb
    rw [dite_eq_right (by rw [e]; decide), dite_eq_right (by rw [e]; decide), dite_eq_left e, dite_eq_left hb]
    simp only [IrOpView.encodeSlot, off_code, hw]
    rw [e, imm_code _ (ok.hi.2 (.inl e))]
    exact wrote_of fit rfl

theorem lowerBump_words (hsz : p.slots.size = 16 * p.numSlots) (hman : p.version.manualStackFrameBump = true) (s : Lowered p mprot) (pos : UInt32) (pc : Nat)
    (hpos : pos.toNat = 16 * pc) (hpc : pc < p.numSlots) (hunp : mprot.test pc = false) (ok : WordOk (loW s.1 pc) (hiW s.1 pc))
    (h1 : IrOpView.byte0 (loW s.1 pc) = 1) (h2 : IrOpView.byte2 (loW s.1 pc) = 10) : Wrote s.1 (lowerBump hsz hman s pos pc hpos hpc hunp).1 pc 20 := by
  unfold loW at ok h1 h2
  unfold hiW at ok
  have fit : 16 * pc + 16 ≤ s.1.size := by rw [s.2.size, hsz]; omega
  unfold lowerBump
  simp only [hpos]
  rw [dite_eq_left ⟨h1, ok.bump h1 h2, h2⟩]
  simp only [IrOpView.encodeSlot]
  rw [imm_code _ (ok.hi.2 (.inr h1)), show IrOpView.packLo 20 0 0 0 0 0 = 20 by decide]
  exact wrote_of fit rfl

/-- `lo` in the window code of main: the least offset as a number of 32 bits. -/
theorem lowerWin_words (hsz : p.slots.size = 16 * p.numSlots) (s : Lowered p mprot) (pos : UInt32) (pc : Nat) (hpos : pos.toNat = 16 * pc) (hpc : pc < p.numSlots)
    (hunp : mprot.test pc = false) (ws : Bool) (hws : ((if ws then 1 else 0 : UInt8)).toNat < 2) (m : UInt32) (hm : m < 0x10000) (ok : WordOk (loW s.1 pc) (hiW s.1 pc))
    (h7 : IrOpView.byte0 (loW s.1 pc) - 7 < 3) (h9 : IrOpView.byte0 (loW s.1 pc) = 9 → IrOpView.byte3 (loW s.1 pc) = 0) :
    Wrote s.1 (lowerWin hsz s pos pc hpos hpc hunp (if ws then 1 else 0) hws (Int32.ofUInt32 (m - 0x8000))).1 pc (winLo (loW s.1 pc) (addOf ws m)) := by
  unfold loW at ok h7 h9 ⊢
  unfold hiW at ok
  have fit : 16 * pc + 16 ≤ s.1.size := by rw [s.2.size, hsz]; omega
  have hm : m.toNat < 65536 := UInt32.lt_iff_toNat_lt.mp hm
  have hw := (width_code _ (ok.acc h7).1).1
  have hw4 : (IrOpView.byte1 (baReadU64LE s.1 (16 * pc))).toNat < 4 := (ok.acc h7).1
  have off : (((Int16.ofUInt16 (IrOpView.half2 (baReadU64LE s.1 (16 * pc)))).toInt32 - Int32.ofUInt32 (m - 0x8000)).toUInt32.toUInt16).toNat =
      ((IrOpView.half2 (baReadU64LE s.1 (16 * pc))).toNat + 2 ^ 15 + 2 ^ 16 - m.toNat) % 2 ^ 16 := delta_nat _ _ hm
  have ht : (IrOpView.byte0 (baReadU64LE s.1 (16 * pc))).toNat ≤ 18 := ok.tag
  have pk := winLo_pack (IrOpView.byte0 (baReadU64LE s.1 (16 * pc))) (IrOpView.byte1 (baReadU64LE s.1 (16 * pc))) (IrOpView.byte2 (baReadU64LE s.1 (16 * pc))) (IrOpView.byte3 (baReadU64LE s.1 (16 * pc))) (IrOpView.half2 (baReadU64LE s.1 (16 * pc))) ws m
    hw4 ht hm _ off
  have fields := lo_fields (baReadU64LE s.1 (16 * pc))
  rw [top_zero (ok.acc h7).2] at fields
  rw [← fields] at pk
  have sh : ∀ w : UInt8, w < 4 → ((if ws then 1 else 0 : UInt8) &&& (1 : UInt8)) ||| (w <<< (1 : UInt8)) = 2 * w + (if ws then 1 else 0) := by
    intro w hw
    have h : w.toNat < 4 := hw
    have : ∀ (w : Fin 4) (ws : Bool), ((if ws then 1 else 0 : UInt8) &&& (1 : UInt8)) ||| (w.val.toUInt8 <<< (1 : UInt8)) = 2 * w.val.toUInt8 + (if ws then 1 else 0) := by decide
    have := this ⟨w.toNat, h⟩ ws
    simpa using this
  have sh := sh _ (ok.acc h7).1
  unfold lowerWin fusedW fusedOff
  simp only [hpos]
  have three : IrOpView.byte0 (baReadU64LE s.1 (16 * pc)) = 7 ∨ IrOpView.byte0 (baReadU64LE s.1 (16 * pc)) = 8 ∨ IrOpView.byte0 (baReadU64LE s.1 (16 * pc)) = 9 :=
    u8_all (P := fun t => t - 7 < 3 → t = 7 ∨ t = 8 ∨ t = 9) (by decide +kernel) _ h7
  rw [pk]
  rcases three with e | e | e
  · rw [dite_eq_left e]
    simp only [IrOpView.encodeSlot, off_code, hw, sh]
    rw [e]
    exact wrote_of fit (ok.hi.1 (.inl e)).symm
  · rw [dite_eq_right (by rw [e]; decide), dite_eq_left e]
    simp only [IrOpView.encodeSlot, off_code, hw, sh]
    rw [e]
    exact wrote_of fit (ok.hi.1 (.inr e)).symm
  · rw [dite_eq_right (by rw [e]; decide), dite_eq_right (by rw [e]; decide), dite_eq_left e]
    simp only [IrOpView.encodeSlot, off_code, hw, sh]
    rw [e, imm_code _ (ok.hi.2 (.inl e)), h9 e]
    exact wrote_of fit rfl

/-! ## The table of main -/

theorem rd_eq (t : ByteArray) (p : UInt32) : rd t p = r32 t p := rfl
theorem wr_eq (t : ByteArray) (p v : UInt32) : wr t p v = w32 t p v := rfl

theorem r32_c {t : ByteArray} {p : UInt32} {k : Nat} (h : p.toNat = 4 * k) : r32 t p = cell t k := by unfold r32 cell; rw [h]
theorem w32_c {t : ByteArray} {p v : UInt32} {j : Nat} (h : p.toNat = 4 * j) (hs : 4 * j + 4 ≤ t.size) (k : Nat) :
    cell (w32 t p v) k = if k = j then v else cell t k := by unfold w32; rw [h]; exact cell_w32 t j k v hs
theorem w32_s (t : ByteArray) (p v : UInt32) : (w32 t p v).size = t.size := baWriteU32LE_size _ _ _

theorem recAt_nat {i : Nat} (h : i ≤ 2 ^ 26) : (recAt i.toUInt32).toNat = 4 * (16 + 8 * i) := by
  unfold recAt
  have e : (i.toUInt32 <<< (5 : UInt32)).toNat = 32 * i := by
    rw [UInt32.toNat_shiftLeft, toU32 (by omega), show (5 : UInt32).toNat % 32 = 5 from rfl, Nat.shiftLeft_eq]; omega
  rw [u32_add_toNat (by rw [e]; show 64 + _ < _; omega), e]; show 64 + _ = _; omega

theorem recAt_add {i : Nat} (h : i ≤ 2 ^ 26) (k : UInt32) (j : Nat) (hk : k.toNat = 4 * j) (hj : j < 8) : (recAt i.toUInt32 + k).toNat = 4 * (16 + 8 * i + j) := by
  rw [u32_add_toNat (by rw [recAt_nat h]; omega), recAt_nat h]; omega

/-- Main's table `t` holds the runs `g`. Offsets are numbers with a sign there. -/
structure MTab (t : ByteArray) (g : Runs) : Prop where
  runs  : cell t 0 = g.runs.size.toUInt32
  cands : cell t 1 = g.cands.size.toUInt32
  opn   : ∀ r : UInt8, r ≤ 10 → g.isOpen r = true → cell t (2 + r.toNat) = (g.opn r.toNat).toUInt32
  run   : ∀ i, i < g.runs.size → cell t (16 + 8 * i) = g.runs[i]!.first.toUInt32 ∧ cell t (16 + 8 * i + 1) = g.runs[i]!.last.toUInt32 ∧
    cell t (16 + 8 * i + 2) = g.runs[i]!.lo - 0x8000 ∧ cell t (16 + 8 * i + 3) = g.runs[i]!.hi - 0x8000 ∧ cell t (16 + 8 * i + 4) = g.runs[i]!.count.toUInt32
  hi    : ∀ i, i < g.runs.size → g.runs[i]!.hi ≤ 0x10008
  cand  : ∀ i, i < g.cands.size → cell t (16 + 8 * i + 6) = g.cands[i]!.1.toUInt32 ∧ cell t (16 + 8 * i + 7) = g.cands[i]!.2.toUInt32
  size  : (t.size = 0 ∧ g.cands.size = 0) ∨ (2112 ≤ t.size ∧ 64 + 32 * g.cands.size ≤ t.size)

/-- A table without runs. -/
def TabOk (t : ByteArray) : Prop := cell t 0 = 0 ∧ cell t 1 = 0 ∧ (t.size = 0 ∨ 2112 ≤ t.size)

theorem TabOk.tab {t : ByteArray} (h : TabOk t) : MTab t {} :=
  ⟨h.1, h.2.1, fun r _ h => absurd h (by show ¬ ((0 : UInt32) >>> r.toUInt32 &&& 1 != 0) = true; rw [UInt32.zero_shiftRight]; decide), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), h.2.2.elim (fun h => .inl ⟨h, rfl⟩) fun h => .inr ⟨h, by show 64 + 32 * 0 ≤ _; omega⟩⟩

theorem TabOk.empty : TabOk .empty := ⟨rfl, rfl, .inl rfl⟩

/-! ### Offsets with a sign -/

theorem i32_ext {a b : Int32} (h : a.toUInt32 = b.toUInt32) : a = b := by cases a; cases b; exact congrArg Int32.ofUInt32 h

def sgn (x : UInt32) : Int32 := Int32.ofUInt32 (x - 0x8000)

theorem sgn_int {x : UInt32} (h : x ≤ 0x10008) : (sgn x).toInt = (x.toNat : Int) - 32768 := by
  have h : x.toNat ≤ 0x10008 := h
  have a := i32_cases (sgn x)
  rw [show (sgn x).toUInt32 = x - 0x8000 from by simp [sgn], UInt32.toNat_sub, show (0x8000 : UInt32).toNat = 2 ^ 15 from rfl] at a
  split at a <;> omega

theorem sgn_u32 (x : UInt32) : (sgn x).toUInt32 = x - 0x8000 := by simp [sgn]

theorem sgn_lt {x y : UInt32} (hx : x ≤ 0x10008) (hy : y ≤ 0x10008) : sgn x < sgn y ↔ x < y := by
  rw [Int32.lt_iff_toInt_lt, sgn_int hx, sgn_int hy, UInt32.lt_iff_toNat_lt]; omega

theorem sgn_min {x z : UInt32} (hx : x ≤ 0x10008) (hz : z ≤ 0x10008) : (if sgn x < sgn z then sgn x else sgn z) = sgn (if x < z then x else z) := by
  have e := sgn_lt hx hz
  by_cases c : x < z
  · have c' := e.mpr c; simp only [c, c', ↓reduceIte]
  · have c' := mt e.mp c; simp only [c, c', ↓reduceIte]

theorem sgn_max {x z : UInt32} (hx : x ≤ 0x10008) (hz : z ≤ 0x10008) : (if sgn x > sgn z then sgn x else sgn z) = sgn (if x > z then x else z) := by
  have e : sgn x > sgn z ↔ x > z := sgn_lt hz hx
  by_cases c : x > z
  · have c' := e.mpr c; simp only [c, c', ↓reduceIte]
  · have c' := mt e.mp c; simp only [c, c', ↓reduceIte]

theorem sgn_sub {lo hi : UInt32} (h : lo < hi) (hh : hi ≤ 0x10008) : sgn hi - sgn lo ≤ 256 ↔ hi - lo ≤ 256 := by
  have h1 := UInt32.lt_iff_toNat_lt.mp h
  have h2 : hi.toNat ≤ 0x10008 := hh
  have e : sgn hi - sgn lo = Int32.ofUInt32 (hi - lo) := by
    apply i32_ext
    rw [Int32.toUInt32_sub, sgn_u32, sgn_u32]
    apply UInt32.toNat_inj.mp
    have : (Int32.ofUInt32 (hi - lo)).toUInt32 = hi - lo := by simp
    rw [this]
    simp only [UInt32.toNat_sub, show (0x8000 : UInt32).toNat = 2 ^ 15 from rfl]
    omega
  have d : (hi - lo).toNat = hi.toNat - lo.toNat := UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))
  rw [e, Int32.le_iff_toInt_le, UInt32.le_iff_toNat_le, i32_cases, show (Int32.ofUInt32 (hi - lo)).toUInt32 = hi - lo from by simp, d, show (256 : Int32).toInt = 256 from rfl,
    show (256 : UInt32).toNat = 256 from rfl]
  split <;> omega

theorem sgn_off (h : UInt16) : (Int16.ofUInt16 h).toInt32 = sgn (h ^^^ 0x8000).toUInt32 := by
  apply i32_ext
  apply UInt32.toNat_inj.mp
  have := h.toNat_lt
  rw [sext_nat, sgn_u32, UInt32.toNat_sub, biased, show (0x8000 : UInt32).toNat = 2 ^ 15 from rfl]
  split <;> omega

theorem width_nat (w : UInt8) (h : w < 4) : ((1 : UInt32) ◁ w.toUInt32).toNat = 2 ^ w.toNat ∧ 2 ^ w.toNat ≤ 8 := by
  have h : w.toNat < 4 := h
  have : ∀ w : Fin 4, ((1 : UInt32) ◁ w.val.toUInt8.toUInt32).toNat = 2 ^ w.val.toUInt8.toNat ∧ 2 ^ w.val.toUInt8.toNat ≤ 8 := by decide
  have := this ⟨w.toNat, h⟩
  simpa using this

theorem end_nat (h : UInt16) (w : UInt8) (hw : w < 4) : ((h ^^^ 0x8000).toUInt32 + (1 : UInt32) ◁ w.toUInt32).toNat = (h ^^^ 0x8000).toUInt32.toNat + 2 ^ w.toNat ∧ 0 < 2 ^ w.toNat ∧
    (h ^^^ 0x8000).toUInt32.toNat < 65536 := by
  obtain ⟨a, b⟩ := width_nat w hw
  have := biased h
  refine ⟨by rw [u32_add_toNat (by rw [a]; omega), a], Nat.two_pow_pos _, by omega⟩

theorem sgn_end (h : UInt16) (w : UInt8) (hw : w < 4) : (Int16.ofUInt16 h).toInt32 - (negWidth w).toInt32 = sgn ((h ^^^ 0x8000).toUInt32 + (1 : UInt32) ◁ w.toUInt32) := by
  obtain ⟨a, b, c⟩ := end_nat h w hw
  have hw' := (width_nat w hw).2
  have nw : (negWidth w).toInt32.toUInt32.toNat = 2 ^ 32 - 2 ^ w.toNat := by
    have h : w.toNat < 4 := hw
    have : ∀ w : Fin 4, (negWidth w.val.toUInt8).toInt32.toUInt32.toNat = 2 ^ 32 - 2 ^ w.val.toUInt8.toNat := by decide
    have := this ⟨w.toNat, h⟩
    simpa using this
  apply i32_ext
  apply UInt32.toNat_inj.mp
  rw [Int32.toUInt32_sub, sgn_off, sgn_u32, sgn_u32]
  simp only [UInt32.toNat_sub, a, nw, show (0x8000 : UInt32).toNat = 2 ^ 15 from rfl]
  omega

/-! ### An access -/

theorem MTab.grow {t : ByteArray} {g : Runs} (h : MTab t g) (le : g.runs.size ≤ g.cands.size) (op : ∀ r : UInt8, r ≤ 10 → g.isOpen r = true → g.opn r.toNat < g.runs.size)
    (hc : g.cands.size ≤ 2 ^ 25) :
    ∃ t', (if (recAt (rd t 4) + 32).toNat ≤ t.size then t else growTable t) = t' ∧ MTab t' g ∧
      96 + 32 * g.cands.size ≤ t'.size := by
  have nc : rd t 4 = g.cands.size.toUInt32 := (r32_c (k := 1) rfl).trans h.cands
  have a : (recAt (rd t 4) + 32).toNat = 96 + 32 * g.cands.size := by
    rw [nc, u32_add_toNat (by rw [recAt_nat (by omega)]; show _ + 32 < _; omega), recAt_nat (by omega)]; show _ + 32 = _; omega
  rw [a]
  split
  · rename_i room; exact ⟨t, rfl, h, room⟩
  · refine ⟨_, rfl, ?_⟩
    unfold growTable
    rcases h.size with ⟨z, zc⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left (by rw [z]; rfl), z]
      have zr : g.runs.size = 0 := by omega
      have c0 : ∀ k, cell (zeroByteArray (0 + 64 + 32 * 64)) k = 0 := by
        intro k; exact baReadU32LE_zeroByteArray_fp _ _
      refine ⟨⟨by rw [c0, zr]; rfl, by rw [c0, zc]; rfl, fun r h1 h2 => by have := op r h1 h2; omega, fun i hi => by omega, fun i hi => by omega, fun i hi => by omega, .inr ?_⟩, ?_⟩ <;>
        rw [zeroByteArray_size] <;> omega
    · rw [ite_eq_right (by rw [show (t.size == 0) = false from beq_eq_false_iff_ne.mpr (by omega)]; exact Bool.false_ne_true)]
      have c : ∀ k, 4 * k + 4 ≤ t.size → cell (t ++ zeroByteArray t.size) k = cell t k := fun k hk => cell_append_zero t _ k hk
      refine ⟨⟨by rw [c _ (by omega)]; exact h.runs, by rw [c _ (by omega)]; exact h.cands, fun r h1 h2 => ?_, fun i hi => ?_, h.hi, fun i hi => ?_, .inr ?_⟩, ?_⟩
      · have : r.toNat ≤ 10 := h1
        rw [c _ (by omega)]; exact h.opn r h1 h2
      · rw [c _ (by omega), c _ (by omega), c _ (by omega), c _ (by omega), c _ (by omega)]; exact h.run i hi
      · rw [c _ (by omega), c _ (by omega)]; exact h.cand i hi
      · rw [ByteArray.size_append, zeroByteArray_size]; omega
      · rw [ByteArray.size_append, zeroByteArray_size]; omega

theorem succ_u32 {k : Nat} (h : k + 1 < 2 ^ 32) : k.toUInt32 + 1 = (k + 1).toUInt32 :=
  u32_of (by rw [u32_add_toNat (by rw [toU32 (by omega)]; exact h), toU32 (by omega)]; rfl)

theorem open_addr {b : UInt8} (h : b ≤ 10) : ((8 : UInt32) + (b.toUInt32 <<< (2 : UInt32))).toNat = 4 * (2 + b.toNat) := by
  have h : b.toNat ≤ 10 := h
  have e : (b.toUInt32 <<< (2 : UInt32)).toNat = 4 * b.toNat := by
    rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, show (2 : UInt32).toNat % 32 = 2 from rfl, Nat.shiftLeft_eq]; omega
  rw [u32_add_toNat (by rw [e]; show 8 + _ < _; omega), e]; show 8 + _ = _; omega

theorem cand_cells {t : ByteArray} {i : Nat} {pc rid : UInt32} (hi : i ≤ 2 ^ 25) (hs : 96 + 32 * i ≤ t.size) (k : Nat) :
    cell (addCandidate t i.toUInt32 pc rid) k = if k = 1 then (i + 1).toUInt32 else if k = 16 + 8 * i + 7 then rid else if k = 16 + 8 * i + 6 then pc else cell t k := by
  unfold addCandidate
  simp only [wr_eq]
  rw [w32_c (j := 1) rfl (by simp only [w32_s]; omega), w32_c (recAt_add (by omega) 28 7 rfl (by omega)) (by simp only [w32_s]; omega), w32_c (recAt_add (by omega) 24 6 rfl (by omega)) (by omega),
    succ_u32 (by omega)]

theorem cand_size (t : ByteArray) (i pc rid : UInt32) : (addCandidate t i pc rid).size = t.size := by
  unfold addCandidate; simp only [wr_eq, w32_s]

/-- A new run. -/
theorem open_tab {t : ByteArray} {g : Runs} {b0 q : Nat} {b : UInt8} {x y : UInt32} (T : MTab t g) (ok : RunsOk b0 q g) (hq : q < 2 ^ 25) (hb : b ≤ 10)
    (room : 96 + 32 * g.cands.size ≤ t.size) (hs : 2112 ≤ t.size) (hy : y ≤ 0x10008) :
    MTab (openRun t g.cands.size.toUInt32 q.toUInt32 b (sgn x) (sgn y))
        { g with runs := g.runs.push ⟨q, q, x, y, 1⟩, cands := g.cands.push (q, g.runs.size), opn := fun k => if k = b.toNat then g.runs.size else g.opn k } ∧
      cell (openRun t g.cands.size.toUInt32 q.toUInt32 b (sgn x) (sgn y)) (2 + b.toNat) = g.runs.size.toUInt32 := by
  have few := ok.few
  have le := ok.le
  have hb' : b.toNat ≤ 10 := hb
  have all : ∀ k, cell (openRun t g.cands.size.toUInt32 q.toUInt32 b (sgn x) (sgn y)) k =
      if k = 1 then (g.cands.size + 1).toUInt32 else if k = 16 + 8 * g.cands.size + 7 then g.runs.size.toUInt32 else if k = 16 + 8 * g.cands.size + 6 then q.toUInt32 else
      if k = 0 then (g.runs.size + 1).toUInt32 else if k = 2 + b.toNat then g.runs.size.toUInt32 else if k = 16 + 8 * g.runs.size + 4 then 1 else
      if k = 16 + 8 * g.runs.size + 3 then y - 0x8000 else if k = 16 + 8 * g.runs.size + 2 then x - 0x8000 else if k = 16 + 8 * g.runs.size + 1 then q.toUInt32 else
      if k = 16 + 8 * g.runs.size then q.toUInt32 else cell t k := by
    intro k
    have r0 : rd t 0 = g.runs.size.toUInt32 := (r32_c (k := 0) rfl).trans T.runs
    unfold openRun
    rw [r0]
    simp only [wr_eq]
    rw [cand_cells (by omega) (by simp only [w32_s]; omega), w32_c (j := 0) rfl (by simp only [w32_s]; omega), w32_c (open_addr hb) (by simp only [w32_s]; omega),
      w32_c (recAt_add (by omega) 16 4 rfl (by omega)) (by simp only [w32_s]; omega), w32_c (recAt_add (by omega) 12 3 rfl (by omega)) (by simp only [w32_s]; omega),
      w32_c (recAt_add (by omega) 8 2 rfl (by omega)) (by simp only [w32_s]; omega), w32_c (recAt_add (by omega) 4 1 rfl (by omega)) (by simp only [w32_s]; omega),
      w32_c (recAt_nat (by omega)) (by omega), succ_u32 (by omega), sgn_u32, sgn_u32]
  have size : (openRun t g.cands.size.toUInt32 q.toUInt32 b (sgn x) (sgn y)).size = t.size := by
    unfold openRun; simp only [wr_eq, cand_size, w32_s]
  generalize openRun t g.cands.size.toUInt32 q.toUInt32 b (sgn x) (sgn y) = t' at all size
  refine ⟨⟨?_, ?_, fun r h1 h2 => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, .inr ⟨by omega, by simp only [Array.size_push]; omega⟩⟩, ?_⟩
  · simp only [Array.size_push]
    rw [all]; repeat rw [ite_eq_right (by omega)]
    rw [ite_eq_left rfl]
  · simp only [Array.size_push]
    rw [all, ite_eq_left rfl]
  · have hr : r.toNat ≤ 10 := h1
    dsimp only
    rw [all, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases e : r.toNat = b.toNat
    · rw [ite_eq_left (by omega), ite_eq_left e]
    · repeat rw [ite_eq_right (by omega)]
      exact T.opn r h1 h2
  · simp only [Array.size_push] at hi
    rw [push_get!]
    by_cases e : i = g.runs.size
    · subst e
      rw [ite_eq_left rfl]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [all] <;> (repeat rw [ite_eq_right (by omega)]) <;> rw [ite_eq_left rfl]
      rfl
    · rw [ite_eq_right e]
      obtain ⟨d0, d1, d2, d3, d4⟩ := T.run i (by omega)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [all] <;> (repeat rw [ite_eq_right (by omega)]) <;> assumption
  · simp only [Array.size_push] at hi
    rw [push_get!]
    split
    · exact hy
    · exact T.hi i (by omega)
  · simp only [Array.size_push] at hi
    rw [push_get!]
    by_cases e : i = g.cands.size
    · subst e
      rw [ite_eq_left rfl]
      refine ⟨?_, ?_⟩ <;> rw [all] <;> (repeat rw [ite_eq_right (by omega)]) <;> rw [ite_eq_left rfl]
    · rw [ite_eq_right e]
      obtain ⟨d0, d1⟩ := T.cand i (by omega)
      refine ⟨?_, ?_⟩ <;> rw [all] <;> (repeat rw [ite_eq_right (by omega)]) <;> assumption
  · rw [all, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem record_tab {t : ByteArray} {g : Runs} {b0 q : Nat} {b w : UInt8} {h : UInt16} (T : MTab t g) (ok : RunsOk b0 q g) (hq : q < 2 ^ 25) (hb : b ≤ 10) (hw : w < 4) :
    MTab (recordAccess t (g.isOpen b) q.toUInt32 b w (Int16.ofUInt16 h)) (g.access q b (h ^^^ 0x8000).toUInt32 ((h ^^^ 0x8000).toUInt32 + (1 : UInt32) ◁ w.toUInt32)) ∧
      cell (recordAccess t (g.isOpen b) q.toUInt32 b w (Int16.ofUInt16 h)) (2 + b.toNat) =
        ((g.access q b (h ^^^ 0x8000).toUInt32 ((h ^^^ 0x8000).toUInt32 + (1 : UInt32) ◁ w.toUInt32)).opn b.toNat).toUInt32 := by
  have few := ok.few
  have le := ok.le
  have hb' : b.toNat ≤ 10 := hb
  obtain ⟨t1, ht1, T1, room⟩ := T.grow le ok.opn (by omega)
  have hs1 : 2112 ≤ t1.size := by rcases T1.size with h | h <;> omega
  obtain ⟨ye, yp, xl⟩ := end_nat h w hw
  have yw := (width_nat w hw).2
  have nc : rd t 4 = g.cands.size.toUInt32 := (r32_c (k := 1) rfl).trans T.cands
  unfold recordAccess
  dsimp only
  rw [ht1, nc, sgn_end h w hw, sgn_off h]
  generalize (h ^^^ 0x8000).toUInt32 = x at ye xl ⊢
  generalize x + (1 : UInt32) ◁ w.toUInt32 = y at ye ⊢
  have hy : y ≤ 0x10008 := UInt32.le_iff_toNat_le.mpr (by show _ ≤ 65544; omega)
  have hx : x ≤ 0x10008 := UInt32.le_iff_toNat_le.mpr (by show _ ≤ 65544; omega)
  by_cases ho : g.isOpen b = true
  · rw [ite_eq_left ho]
    have hk := ok.opn b hb ho
    have hr := ok.run _ hk
    obtain ⟨c0, c1, c2, c3, c4⟩ := T1.run _ hk
    have oc : rd t1 ((8 : UInt32) + (b.toUInt32 <<< (2 : UInt32))) = (g.opn b.toNat).toUInt32 := (r32_c (open_addr hb)).trans (T1.opn b hb ho)
    have hlo : g.runs[g.opn b.toNat]!.lo ≤ 0x10008 := UInt32.le_iff_toNat_le.mpr (by have := UInt32.lt_iff_toNat_lt.mp hr.2.2.2; show _ ≤ 65544; have h2 : (0x10000 : UInt32).toNat = 65536 := rfl; omega)
    have hhi := T1.hi _ hk
    simp only [rd_eq] at oc ⊢
    have a2 := (r32_c (t := t1) (recAt_add (i := g.opn b.toNat) (by omega) 8 2 rfl (by omega))).trans c2
    have a3 := (r32_c (t := t1) (recAt_add (i := g.opn b.toNat) (by omega) 12 3 rfl (by omega))).trans c3
    have a4 := (r32_c (t := t1) (recAt_add (i := g.opn b.toNat) (by omega) 16 4 rfl (by omega))).trans c4
    simp only [oc, a2, a3, a4]
    rw [show Int32.ofUInt32 (g.runs[g.opn b.toNat]!.lo - 0x8000) = sgn g.runs[g.opn b.toNat]!.lo from rfl,
      show Int32.ofUInt32 (g.runs[g.opn b.toNat]!.hi - 0x8000) = sgn g.runs[g.opn b.toNat]!.hi from rfl]
    have el : (if sgn x < sgn g.runs[g.opn b.toNat]!.lo then sgn x else sgn g.runs[g.opn b.toNat]!.lo) = sgn (g.low b x) := sgn_min hx hlo
    have eh : (if sgn y > sgn g.runs[g.opn b.toNat]!.hi then sgn y else sgn g.runs[g.opn b.toNat]!.hi) = sgn (g.high b y) := sgn_max hy hhi
    have hhy : g.high b y ≤ 0x10008 := by unfold Runs.high; split <;> assumption
    have lt : g.low b x < g.high b y := by
      have a : (g.low b x).toNat ≤ x.toNat := by
        unfold Runs.low; split
        · exact Nat.le_refl _
        · rename_i c; have := mt UInt32.lt_iff_toNat_lt.mpr c; omega
      have b : y.toNat ≤ (g.high b y).toNat := by
        unfold Runs.high; split
        · exact Nat.le_refl _
        · rename_i c; have := mt UInt32.lt_iff_toNat_lt.mpr c; omega
      exact UInt32.lt_iff_toNat_lt.mpr (by omega)
    rw [el, eh]
    by_cases c : g.high b y - g.low b x ≤ 256
    · rw [ite_eq_left ((sgn_sub lt hhy).mpr c), Runs.access_open (by rw [ho, decide_eq_true c]; rfl)]
      simp only [wr_eq]
      have all : ∀ k, cell (addCandidate (w32 (w32 (w32 (w32 t1 (recAt (g.opn b.toNat).toUInt32 + 4) q.toUInt32) (recAt (g.opn b.toNat).toUInt32 + 8) (sgn (g.low b x)).toUInt32)
            (recAt (g.opn b.toNat).toUInt32 + 12) (sgn (g.high b y)).toUInt32) (recAt (g.opn b.toNat).toUInt32 + 16) (g.runs[g.opn b.toNat]!.count.toUInt32 + 1))
            g.cands.size.toUInt32 q.toUInt32 (g.opn b.toNat).toUInt32) k =
          if k = 1 then (g.cands.size + 1).toUInt32 else if k = 16 + 8 * g.cands.size + 7 then (g.opn b.toNat).toUInt32 else if k = 16 + 8 * g.cands.size + 6 then q.toUInt32 else
          if k = 16 + 8 * g.opn b.toNat + 4 then (g.runs[g.opn b.toNat]!.count + 1).toUInt32 else if k = 16 + 8 * g.opn b.toNat + 3 then g.high b y - 0x8000 else
          if k = 16 + 8 * g.opn b.toNat + 2 then g.low b x - 0x8000 else if k = 16 + 8 * g.opn b.toNat + 1 then q.toUInt32 else cell t1 k := by
        intro k
        rw [cand_cells (by omega) (by simp only [w32_s]; omega), w32_c (recAt_add (by omega) 16 4 rfl (by omega)) (by simp only [w32_s]; omega),
          w32_c (recAt_add (by omega) 12 3 rfl (by omega)) (by simp only [w32_s]; omega), w32_c (recAt_add (by omega) 8 2 rfl (by omega)) (by simp only [w32_s]; omega),
          w32_c (recAt_add (by omega) 4 1 rfl (by omega)) (by omega), succ_u32 (by omega), sgn_u32, sgn_u32]
      have size : (addCandidate (w32 (w32 (w32 (w32 t1 (recAt (g.opn b.toNat).toUInt32 + 4) q.toUInt32) (recAt (g.opn b.toNat).toUInt32 + 8) (sgn (g.low b x)).toUInt32)
            (recAt (g.opn b.toNat).toUInt32 + 12) (sgn (g.high b y)).toUInt32) (recAt (g.opn b.toNat).toUInt32 + 16) (g.runs[g.opn b.toNat]!.count.toUInt32 + 1))
            g.cands.size.toUInt32 q.toUInt32 (g.opn b.toNat).toUInt32).size = t1.size := by simp only [cand_size, w32_s]
      generalize addCandidate _ _ _ _ = t' at all size ⊢
      refine ⟨⟨?_, ?_, fun r h1 h2 => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, .inr ⟨by omega, by simp only [Array.size_push]; omega⟩⟩, ?_⟩
      · simp only [Array.size_set!]
        rw [all]; repeat rw [ite_eq_right (by omega)]
        exact T1.runs
      · simp only [Array.size_push]
        rw [all, ite_eq_left rfl]
      · have hr : r.toNat ≤ 10 := h1
        rw [all]; repeat rw [ite_eq_right (by omega)]
        exact T1.opn r h1 h2
      · simp only [Array.size_set!] at hi
        rw [set!_get! _ _ _ _ hk]
        obtain ⟨d0, d1, d2, d3, d4⟩ := T1.run i hi
        by_cases e : g.opn b.toNat = i
        · subst e
          rw [ite_eq_left rfl]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [all] <;> (repeat rw [ite_eq_right (by omega)]) <;> first | assumption | rw [ite_eq_left rfl]
        · rw [ite_eq_right e]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [all] <;> (repeat rw [ite_eq_right (by omega)]) <;> assumption
      · simp only [Array.size_set!] at hi
        rw [set!_get! _ _ _ _ hk]
        split
        · exact hhy
        · exact T1.hi i hi
      · simp only [Array.size_push] at hi
        rw [push_get!]
        by_cases e : i = g.cands.size
        · subst e
          rw [ite_eq_left rfl]
          refine ⟨?_, ?_⟩ <;> rw [all] <;> (repeat rw [ite_eq_right (by omega)]) <;> rw [ite_eq_left rfl]
        · rw [ite_eq_right e]
          obtain ⟨d0, d1⟩ := T1.cand i (by omega)
          refine ⟨?_, ?_⟩ <;> rw [all] <;> (repeat rw [ite_eq_right (by omega)]) <;> assumption
      · rw [all]; repeat rw [ite_eq_right (by omega)]
        exact T1.opn b hb ho
    · rw [ite_eq_right (mt (sgn_sub lt hhy).mp c), Runs.access_new (by rw [decide_eq_false c, Bool.and_false]; exact Bool.false_ne_true)]
      have := open_tab (x := x) T1 ok hq hb room hs1 hy
      exact ⟨this.1, by rw [this.2]; dsimp only; rw [ite_eq_left rfl]⟩
  · rw [ite_eq_right ho, Runs.access_new (by rw [Bool.eq_false_iff.mpr ho, Bool.false_and]; exact Bool.false_ne_true)]
    have := open_tab (x := x) T1 ok hq hb room hs1 hy
    exact ⟨this.1, by rw [this.2]; dsimp only; rw [ite_eq_left rfl]⟩

/-! ### The windows of the runs -/

/-- `r` is the number of the run `o`, or of none. -/
def Num (size : Nat) (r : UInt32) (o : Option Nat) : Prop := match o with | none => r = 0xFFFFFFFF | some i => i < size ∧ r = i.toUInt32

theorem lt_u32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a.toUInt32 < b.toUInt32 ↔ a < b := by rw [UInt32.lt_iff_toNat_lt, toU32 ha, toU32 hb]
theorem le_u32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a.toUInt32 ≤ b.toUInt32 ↔ a ≤ b := by rw [UInt32.le_iff_toNat_le, toU32 ha, toU32 hb]
theorem eq_u32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a.toUInt32 = b.toUInt32 ↔ a = b := by
  constructor
  · intro h; have := congrArg UInt32.toNat h; rwa [toU32 ha, toU32 hb] at this
  · rintro rfl; rfl

/-- What `assignWindows` reads of the runs. -/
structure Reads (t : ByteArray) (runs : Array Run) : Prop where
  room  : 64 + 32 * runs.size ≤ t.size
  small : runs.size ≤ 2 ^ 25
  run   : ∀ i, i < runs.size → cell t (16 + 8 * i) = runs[i]!.first.toUInt32 ∧ cell t (16 + 8 * i + 1) = runs[i]!.last.toUInt32 ∧ cell t (16 + 8 * i + 4) = runs[i]!.count.toUInt32 ∧
    runs[i]!.last < 2 ^ 26 ∧ runs[i]!.count < 2 ^ 26 ∧ runs[i]!.first < 2 ^ 26
  inc   : ∀ i j, i < j → j < runs.size → runs[i]!.first < runs[j]!.first

theorem over_main {t : ByteArray} {runs : Array Run} (U : Reads t runs) {r : UInt32} {o : Option Nat} (h : Num runs.size r o) {first : Nat} (hf : first < 2 ^ 26) :
    (r == noRun || decide (rd t (recAt r + 4) < first.toUInt32)) = Runs.over runs o first := by
  have small := U.small
  match o, h with
  | none, h => cases h; rfl
  | some i, ⟨hi, hr⟩ =>
    subst hr
    have ne : (i.toUInt32 == noRun) = false := by
      rw [beq_eq_false_iff_ne]; intro e
      have := congrArg UInt32.toNat e
      rw [toU32 (by omega)] at this
      have h2 : (noRun : UInt32).toNat = 4294967295 := rfl
      omega
    obtain ⟨-, u1, -, u4, -, -⟩ := U.run i hi
    have a := (r32_c (t := t) (recAt_add (i := i) (by omega) 4 1 rfl (by omega))).trans u1
    rw [ne, Bool.false_or, rd_eq, a]
    exact decide_eq_decide.mpr (lt_u32 (by omega) (by omega))

theorem count_main {t : ByteArray} {runs : Array Run} (U : Reads t runs) {r : UInt32} {o : Option Nat} (h : Num runs.size r o) {first : Nat} (ho : Runs.over runs o first = false) :
    rd t (recAt r + 16) = runs[o.getD 0]!.count.toUInt32 ∧ rd t (recAt r) = runs[o.getD 0]!.first.toUInt32 ∧ runs[o.getD 0]!.count < 2 ^ 26 ∧ runs[o.getD 0]!.first < 2 ^ 26 ∧ o.getD 0 < runs.size := by
  have small := U.small
  match o, h with
  | none, h => cases ho
  | some i, ⟨hi, hr⟩ =>
    subst hr
    obtain ⟨u1, -, u2, -, u5, u6⟩ := U.run i hi
    exact ⟨(r32_c (t := t) (recAt_add (i := i) (by omega) 16 4 rfl (by omega))).trans u2, (r32_c (t := t) (recAt_nat (i := i) (by omega))).trans u1, u5, u6, hi⟩

theorem assign_main {runs : Array Run} (nr : UInt32) (hnr : nr = runs.size.toUInt32) :
    ∀ k i (r0 r1 : UInt32) o0 o1 t, runs.size = i + k → Num runs.size r0 o0 → Num runs.size r1 o1 → Reads t runs →
      ∃ t', assignWindows nr i.toUInt32 r0 r1 t = t' ∧ t'.size = t.size ∧
        (∀ j, i ≤ j → j < runs.size → cell t' (16 + 8 * j + 5) = if (windowsFrom runs k i o0 o1)[j - i]! then 1 else 0) ∧
        ∀ c, (∀ j, i ≤ j → j < runs.size → c ≠ 16 + 8 * j + 5) → cell t' c = cell t c
  | 0, i, r0, r1, o0, o1, t, hk, _, _, U => by
    have small := U.small
    refine ⟨t, ?_, rfl, fun j h1 h2 => by omega, fun _ _ => rfl⟩
    rw [assignWindows, dite_eq_right (fun h => by have := UInt32.lt_iff_toNat_lt.mp h; rw [hnr, toU32 (by omega), toU32 (by omega)] at this; omega)]
  | k + 1, i, r0, r1, o0, o1, t, hk, a0, a1, U => by
    have small := U.small
    have room := U.room
    have hi : i < runs.size := by omega
    have h : i.toUInt32 < nr := by rw [hnr]; exact (lt_u32 (by omega) (by omega)).mpr hi
    obtain ⟨u3, -, -, -, -, u6⟩ := U.run i hi
    have adr : Num runs.size i.toUInt32 (some i) := ⟨hi, rfl⟩
    have go : ∀ (w : Bool) (r0' r1' : UInt32) (o0' o1' : Option Nat), Num runs.size r0' o0' → Num runs.size r1' o1' →
        ∃ t', assignWindows nr (i.toUInt32 + 1) r0' r1' (w32 t (recAt i.toUInt32 + 20) (if w then 1 else 0)) = t' ∧ t'.size = t.size ∧
          (∀ j, i ≤ j → j < runs.size → cell t' (16 + 8 * j + 5) = if (w :: windowsFrom runs k (i + 1) o0' o1')[j - i]! then 1 else 0) ∧
          ∀ c, (∀ j, i ≤ j → j < runs.size → c ≠ 16 + 8 * j + 5) → cell t' c = cell t c := by
      intro w r0' r1' o0' o1' b0 b1
      have wc := w32_c (t := t) (v := if w then 1 else 0) (recAt_add (i := i) (by omega) 20 5 rfl (by omega)) (by omega)
      obtain ⟨t', e, h1, h2, h3⟩ := assign_main nr hnr k (i + 1) r0' r1' o0' o1' (w32 t (recAt i.toUInt32 + 20) (if w then 1 else 0)) (by omega) b0 b1
        ⟨by rw [w32_s]; exact room, small, fun j hj => by
          rw [wc, wc, wc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact U.run j hj, U.inc⟩
      rw [w32_s] at h1
      refine ⟨t', by rw [succ_u32 (by omega)]; exact e, h1, fun j g1 g2 => ?_, fun c hc => ?_⟩
      · by_cases ej : j = i
        · subst ej
          rw [h3 _ (fun j' _ _ => by omega), wc, ite_eq_left rfl, Nat.sub_self]; rfl
        · rw [h2 j (by omega) g2, show j - i = (j - (i + 1)) + 1 by omega]; rfl
      · rw [h3 c fun j g1 g2 => hc j (by omega) g2, wc, ite_eq_right (hc i (Nat.le_refl _) hi)]
    rw [assignWindows, dite_eq_left h]
    dsimp only
    have fst : rd t (recAt i.toUInt32) = runs[i]!.first.toUInt32 := (r32_c (t := t) (recAt_nat (i := i) (by omega))).trans u3
    rw [fst, over_main U a0 u6, over_main U a1 u6]
    unfold windowsFrom
    dsimp only
    have cmp : (Runs.over runs o0 runs[i]!.first || (!Runs.over runs o1 runs[i]!.first &&
        (decide (rd t (recAt r0 + 16) < rd t (recAt r1 + 16)) || (rd t (recAt r0 + 16) == rd t (recAt r1 + 16) && decide (rd t (recAt r0) ≤ rd t (recAt r1)))))) =
        (Runs.over runs o0 runs[i]!.first || (!Runs.over runs o1 runs[i]!.first &&
        (decide (runs[o0.getD 0]!.count < runs[o1.getD 0]!.count) || (runs[o0.getD 0]!.count == runs[o1.getD 0]!.count && decide (o0.getD 0 ≤ o1.getD 0))))) := by
      cases h0 : Runs.over runs o0 runs[i]!.first
      · cases h1 : Runs.over runs o1 runs[i]!.first
        · obtain ⟨c0, e0, d0, f0, g0⟩ := count_main U a0 h0
          obtain ⟨c1, e1, d1, f1, g1⟩ := count_main U a1 h1
          rw [c0, c1, e0, e1]
          have x1 := lt_u32 (a := runs[o0.getD 0]!.count) (b := runs[o1.getD 0]!.count) (by omega) (by omega)
          have x2 := eq_u32 (a := runs[o0.getD 0]!.count) (b := runs[o1.getD 0]!.count) (by omega) (by omega)
          have x3 : runs[o0.getD 0]!.first.toUInt32 ≤ runs[o1.getD 0]!.first.toUInt32 ↔ o0.getD 0 ≤ o1.getD 0 := by
            rw [le_u32 (by omega) (by omega)]
            constructor
            · intro h; apply Classical.byContradiction; intro c
              have := U.inc _ _ (Nat.lt_of_not_le c) g0; omega
            · intro h
              rcases Nat.lt_or_eq_of_le h with h | h
              · exact Nat.le_of_lt (U.inc _ _ h g1)
              · rw [h]; exact Nat.le_refl _
          rw [decide_eq_decide.mpr x1, decide_eq_decide.mpr x3]
          have : (runs[o0.getD 0]!.count.toUInt32 == runs[o1.getD 0]!.count.toUInt32) = (runs[o0.getD 0]!.count == runs[o1.getD 0]!.count) := by
            rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact x2
          rw [this]
        · rfl
      · rfl
    rw [cmp]
    split
    · exact go false _ _ (some i) o1 adr a1
    · exact go true _ _ o0 (some i) a0 adr

/-! ### The accesses -/

/-- What `rewriteCandidates` asks of the slot of an access. -/
structure AccOk (lo hi : UInt64) : Prop extends WordOk lo hi where
  acc7 : IrOpView.byte0 lo - 7 < 3
  imm3 : IrOpView.byte0 lo = 9 → IrOpView.byte3 lo = 0

theorem no_prot (q : UInt32) : testU32 (BitSet.empty 0) q = false := by
  rw [testU32_eq]; unfold BitSet.test BitSet.empty; dsimp only
  rw [ite_eq_right (by show ¬ _ < (ByteArray.size _); simp)]

theorem lowerWin_eq (hsz : p.slots.size = 16 * p.numSlots) (s : Lowered p mprot) (pos : UInt32) (pc : Nat) (hpos : pos.toNat = 16 * pc) (hpc : pc < p.numSlots)
    (hunp : mprot.test pc = false) (ws' : UInt8) (hws' : ws'.toNat < 2) (mo : Int32) (ws : Bool) (m : UInt32) (e1 : ws' = if ws then 1 else 0) (e2 : mo = sgn m) (hm : m < 0x10000)
    (ok : AccOk (loW s.1 pc) (hiW s.1 pc)) : Wrote s.1 (lowerWin hsz s pos pc hpos hpc hunp ws' hws' mo).1 pc (winLo (loW s.1 pc) (addOf ws m)) := by
  subst e1; subst e2
  exact lowerWin_words hsz s pos pc hpos hpc hunp ws hws' m hm ok.toWordOk ok.acc7 ok.imm3

theorem rewrite_main {t : ByteArray} {G : Runs} {b e : Nat} (hsz : p.slots.size = 16 * p.numSlots) (n : UInt32) (hn : n.toNat = p.numSlots) (hn27 : n.toNat < 2 ^ 27)
    (prot : BitSet) (hprot : prot = mprot) (hmp : mprot = BitSet.empty 0) (ok : RunsOk b e G) (hen : e ≤ n.toNat) (hn25 : n.toNat ≤ 2 ^ 25)
    (cand : ∀ i, i < G.cands.size → cell t (16 + 8 * i + 6) = G.cands[i]!.1.toUInt32 ∧ cell t (16 + 8 * i + 7) = G.cands[i]!.2.toUInt32)
    (runs : ∀ i, i < G.runs.size → cell t (16 + 8 * i + 2) = G.runs[i]!.lo - 0x8000 ∧ cell t (16 + 8 * i + 5) = if (winsOf G)[i]! then 1 else 0) :
    ∀ k i (s : Lowered p mprot), G.cands.size = i + k → (∀ j, i ≤ j → j < G.cands.size → AccOk (loW s.1 G.cands[j]!.1) (hiW s.1 G.cands[j]!.1)) →
      let s' := rewriteCandidates mprot prot hprot hsz n hn hn27 t G.cands.size.toUInt32 i.toUInt32 s
      (∀ q, hiW s'.1 q = hiW s.1 q) ∧
      (∀ j, i ≤ j → j < G.cands.size → loW s'.1 G.cands[j]!.1 = winLo (loW s.1 G.cands[j]!.1) (addOf (winsOf G)[G.cands[j]!.2]! G.runs[G.cands[j]!.2]!.lo)) ∧
      ∀ q, (∀ j, i ≤ j → j < G.cands.size → G.cands[j]!.1 ≠ q) → loW s'.1 q = loW s.1 q
  | 0, i, s, hk, _ => by
    have few := ok.few
    dsimp only
    rw [rewriteCandidates, dite_eq_right (fun h => by have := UInt32.lt_iff_toNat_lt.mp h; rw [toU32 (by omega), toU32 (by omega)] at this; omega)]
    exact ⟨fun _ => rfl, fun j h1 h2 => by omega, fun _ _ => rfl⟩
  | k + 1, i, s, hk, acc => by
    have few := ok.few
    have le := ok.le
    have hi : i < G.cands.size := by omega
    have h : i.toUInt32 < G.cands.size.toUInt32 := (lt_u32 (by omega) (by omega)).mpr hi
    have hc := ok.cand i hi
    have hr := ok.run _ hc.2.2
    obtain ⟨c1, c2⟩ := cand i hi
    obtain ⟨d1, d2⟩ := runs _ hc.2.2
    have e1 : rd t (recAt i.toUInt32 + 24) = G.cands[i]!.1.toUInt32 := (r32_c (t := t) (recAt_add (i := i) (by omega) 24 6 rfl (by omega))).trans c1
    have e2 : rd t (recAt i.toUInt32 + 28) = G.cands[i]!.2.toUInt32 := (r32_c (t := t) (recAt_add (i := i) (by omega) 28 7 rfl (by omega))).trans c2
    have e3 : rd t (recAt (rd t (recAt i.toUInt32 + 28)) + 8) = G.runs[G.cands[i]!.2]!.lo - 0x8000 := by
      rw [e2]; exact (r32_c (t := t) (recAt_add (i := G.cands[i]!.2) (by omega) 8 2 rfl (by omega))).trans d1
    have e4 : rd t (recAt (rd t (recAt i.toUInt32 + 28)) + 20) = if (winsOf G)[G.cands[i]!.2]! then 1 else 0 := by
      rw [e2]; exact (r32_c (t := t) (recAt_add (i := G.cands[i]!.2) (by omega) 20 5 rfl (by omega))).trans d2
    have pn : (rd t (recAt i.toUInt32 + 24)).toNat = G.cands[i]!.1 := by rw [e1, toU32 (by omega)]
    have hcond : rd t (recAt i.toUInt32 + 24) < n ∧ testU32 prot (rd t (recAt i.toUInt32 + 24)) = false :=
      ⟨UInt32.lt_iff_toNat_lt.mpr (by rw [pn]; omega), by rw [hprot, hmp]; exact no_prot _⟩
    dsimp only
    rw [rewriteCandidates, dite_eq_left h]
    dsimp only
    rw [dite_eq_left hcond, succ_u32 (by omega)]
    have w := lowerWin_eq hsz s (rd t (recAt i.toUInt32 + 24) <<< 4) (rd t (recAt i.toUInt32 + 24)).toNat (u32_shl4_toNat (by rw [pn]; omega)) (by rw [pn]; omega)
      (by rw [hmp, ← testU32_eq]; exact no_prot _) (if rd t (recAt (rd t (recAt i.toUInt32 + 28)) + 20) == 0 then 0 else 1) (by split <;> decide)
      (Int32.ofUInt32 (rd t (recAt (rd t (recAt i.toUInt32 + 28)) + 8))) (winsOf G)[G.cands[i]!.2]! G.runs[G.cands[i]!.2]!.lo
      (by rw [e4]; cases (winsOf G)[G.cands[i]!.2]! <;> rfl) (by rw [e3]; rfl) hr.2.2.2 (by rw [pn]; exact acc i (Nat.le_refl _) hi)
    generalize lowerWin _ _ _ _ _ _ _ _ _ _ = s1 at w ⊢
    rw [pn] at w
    obtain ⟨w1, w2⟩ := w
    obtain ⟨r2, r3, r4⟩ := rewrite_main hsz n hn hn27 prot hprot hmp ok hen hn25 cand runs k (i + 1) s1 (by omega) (fun j h1 h2 => by
      rw [(w2 _).1, (w2 _).2, ite_eq_right (Nat.ne_of_gt (ok.inc _ _ (by omega) h2))]; exact acc j (by omega) h2)
    refine ⟨fun q => (r2 q).trans (w2 q).2, fun j h1 h2 => ?_, fun q hq => ?_⟩
    · by_cases ej : j = i
      · subst ej
        rw [r4 _ fun j' g1 g2 => Nat.ne_of_gt (ok.inc _ _ (by omega) g2), (w2 _).1, ite_eq_left rfl]
      · rw [r3 j (by omega) h2, (w2 _).1, ite_eq_right (Nat.ne_of_gt (ok.inc _ _ (by omega) h2))]
    · rw [r4 q fun j g1 g2 => hq j (by omega) g2, (w2 q).1, ite_eq_right fun e => hq i (Nat.le_refl _) hi e.symm]

/-! ## The walk over a group -/

open_private Trjitt.Ir.FusedPipeline.Walk.n from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.Walk.r10Win from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.Walk.prot from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.Walk.protEq from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.Walk.size from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.Walk.nEq from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.Walk.least from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.Walk.leastEq from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.Walk.manual from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.Walk.manEq from Trjitt.Ir.FrameWindowScan
open_private Trjitt.Ir.FusedPipeline.Walk.small from Trjitt.Ir.FrameWindowScan

theorem step_none {win10 : Bool} {g : Runs} {q : Nat} {lo : UInt64} {k : UInt32} (h : evOf win10 lo = (none, k)) : g.step win10 q lo = { g with live := g.live &&& k } := by
  unfold Runs.step; rw [h]

theorem step_some {win10 : Bool} {g : Runs} {q : Nat} {lo : UInt64} {b : UInt8} {x y k : UInt32} (h : evOf win10 lo = (some (b, x, y), k)) :
    g.step win10 q lo = { g.access q b x y with live := (g.live ||| ((1 : UInt32) ◁ b.toUInt32)) &&& k } := by
  unfold Runs.step; rw [h]

theorem MTab.and {t : ByteArray} {g : Runs} (T : MTab t g) (k : UInt32) : MTab t { g with live := g.live &&& k } :=
  ⟨T.runs, T.cands, fun r hr ho => T.opn r hr (by
    rw [Runs.isOpen_eq _ r hr] at ho ⊢
    dsimp only at ho
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and] at ho
    exact (Bool.and_eq_true_iff.mp ho).1), T.run, T.hi, T.cand, T.size⟩

theorem MTab.acc {t : ByteArray} {g : Runs} {q : Nat} {b : UInt8} {x y k : UInt32} (hb : b ≤ 10) (T : MTab t (g.access q b x y))
    (o : cell t (2 + b.toNat) = ((g.access q b x y).opn b.toNat).toUInt32) : MTab t { g.access q b x y with live := (g.live ||| ((1 : UInt32) ◁ b.toUInt32)) &&& k } :=
  ⟨T.runs, T.cands, fun r hr ho => by
    by_cases er : r = b
    · subst er; exact o
    · refine T.opn r hr ?_
      rw [Runs.isOpen_eq _ r hr] at ho ⊢
      dsimp only at ho
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_or, BitVec.getLsbD_or, bit_shl b hb, decide_eq_false (fun e => er (UInt8.toNat_inj.mp e)), Bool.or_false] at ho
      have := (Bool.and_eq_true_iff.mp ho).1
      by_cases o : (g.isOpen b && decide (g.high b y - g.low b x ≤ 256)) = true
      · rw [Runs.access_open o]; exact this
      · rw [Runs.access_new o]; exact this, T.run, T.hi, T.cand, T.size⟩

/-- The bases with an open run, in 16 bits and in 32. -/
def Same (a : UInt16) (b : UInt32) : Prop := ∀ i, i ≤ 10 → a.toBitVec.getLsbD i = b.toBitVec.getLsbD i

theorem bitOf_bit (r : UInt8) (h : r ≤ 10) (i : Nat) (hi : i ≤ 10) : (bitOf r).toBitVec.getLsbD i = decide (i = r.toNat) := by
  have hr : r.toNat ≤ 10 := h
  have : ∀ (r : Fin 11) (i : Fin 11), (bitOf r.val.toUInt8).toBitVec.getLsbD i.val = decide (i.val = r.val) := by decide +kernel
  have := this ⟨r.toNat, by omega⟩ ⟨i, by omega⟩
  simpa using this

theorem Same.gone {a : UInt16} {b : UInt32} (h : Same a b) (r : UInt8) (hr : r ≤ 10) : Same (a &&& ~~~(bitOf r)) (b &&& ~~~((1 : UInt32) ◁ r.toUInt32)) := fun i hi => by
  rw [UInt16.toBitVec_and, UInt32.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_and, UInt16.toBitVec_not, UInt32.toBitVec_not, BitVec.getLsbD_not, BitVec.getLsbD_not, h i hi,
    bitOf_bit r hr i hi, bit_shl r hr i, decide_eq_true (by omega : i < 16), decide_eq_true (by omega : i < 32)]

theorem Same.add {a : UInt16} {b : UInt32} (h : Same a b) (r : UInt8) (hr : r ≤ 10) : Same (a ||| bitOf r) (b ||| (1 : UInt32) ◁ r.toUInt32) := fun i hi => by
  rw [UInt16.toBitVec_or, UInt32.toBitVec_or, BitVec.getLsbD_or, BitVec.getLsbD_or, h i hi, bitOf_bit r hr i hi, bit_shl r hr i]

theorem Same.all {a : UInt16} {b : UInt32} (h : Same a b) : Same (a &&& ~~~(0 : UInt16)) (b &&& 0xFFFFFFFF) := fun i hi => by
  have h1 : ∀ i : Fin 11, (~~~(0 : UInt16)).toBitVec.getLsbD i.val = true := by decide
  have h2 : ∀ i : Fin 11, (0xFFFFFFFF : UInt32).toBitVec.getLsbD i.val = true := by decide
  rw [UInt16.toBitVec_and, UInt32.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_and, h i hi, h1 ⟨i, by omega⟩, h2 ⟨i, by omega⟩]

theorem Same.keep {a : UInt16} {b : UInt32} (h : Same a b) : Same a (b &&& 0xFFFFFFFF) := fun i hi => by
  have h2 : ∀ i : Fin 11, (0xFFFFFFFF : UInt32).toBitVec.getLsbD i.val = true := by decide
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and, h i hi, h2 ⟨i, by omega⟩, Bool.and_true]

theorem Same.none (b : UInt32) : Same 0 (b &&& 0) := fun i _ => by rw [UInt32.and_zero]; show (0#16).getLsbD i = (0#32).getLsbD i; simp

theorem Same.r10 {a : UInt16} {b : UInt32} (h : Same a b) : Same (a &&& ~~~(bitOf 10)) (b &&& 0x3FF) := fun i hi => by
  have h1 : ∀ i : Fin 11, (~~~(bitOf 10)).toBitVec.getLsbD i.val = (0x3FF : UInt32).toBitVec.getLsbD i.val := by decide +kernel
  rw [UInt16.toBitVec_and, UInt32.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_and, h i hi, h1 ⟨i, by omega⟩]

theorem Same.isOpen {a : UInt16} {g : Runs} (h : Same a g.live) (r : UInt8) (hr : r ≤ 10) : (a &&& bitOf r != 0) = g.isOpen r := by
  have hr' : r.toNat ≤ 10 := hr
  rw [Runs.isOpen_eq g r hr, ← h r.toNat hr']
  have e : a &&& bitOf r = if a.toBitVec.getLsbD r.toNat then bitOf r else 0 := by
    apply UInt16.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have bb : (bitOf r).toBitVec.getLsbD i = decide (i = r.toNat) := by
      have : ∀ (r : Fin 11) (i : Fin 16), (bitOf r.val.toUInt8).toBitVec.getLsbD i.val = decide (i.val = r.val) := by decide +kernel
      have := this ⟨r.toNat, by omega⟩ ⟨i, hi⟩
      simpa using this
    rw [UInt16.toBitVec_and, BitVec.getLsbD_and, bb]
    by_cases c : i = r.toNat
    · subst c; cases ha : a.toBitVec.getLsbD r.toNat
      · simp
      · simp [bb]
    · cases ha : a.toBitVec.getLsbD r.toNat <;> simp [c, bb]
  have nz : (bitOf r != 0) = true := by
    have : ∀ (r : Fin 11), (bitOf r.val.toUInt8 != 0) = true := by decide +kernel
    have := this ⟨r.toNat, by omega⟩
    simpa using this
  rw [e]
  cases a.toBitVec.getLsbD r.toNat
  · rfl
  · exact nz

/-- What `lower_group` asks of the slots of the group. -/
structure SlotsOk (L H : Nat → UInt64) (b e : Nat) : Prop where
  word : ∀ q, b ≤ q → q < e → WordOk (L q) (H q)
  imm3 : ∀ q, b ≤ q → q < e → IrOpView.byte0 (L q) = 9 → IrOpView.byte3 (L q) = 0
  wide : ∀ q, b ≤ q → q < e → IrOpView.byte0 (L q) = 6 → q + 1 < e ∧ L (q + 1) = 0
  half : ∀ q, b ≤ q → q < e → IrOpView.byte0 (L q) = 0 → b < q ∧ IrOpView.byte0 (L (q - 1)) = 6

/-- One step of the walk that goes on for `len` slots. -/
structure Step (W : Walk p mprot) (nb e cur : UInt32) (he : e ≤ (n W)) (live : UInt16) (t : ByteArray) (s : Lowered p mprot) (g : Runs) (L : Nat → UInt64) (len : Nat)
    (cur' : UInt32) (live' : UInt16) (t' : ByteArray) (s' : Lowered p mprot) : Prop where
  eq   : lowerLoop W nb e cur he live t s = lowerLoop W nb e cur' he live' t' s'
  far  : cur'.toNat = cur.toNat + len
  tab  : MTab t' (runsFrom (r10Win W) (fun k => fr p.version p.cfg (L k)) len cur.toNat g)
  live : Same live' (runsFrom (r10Win W) (fun k => fr p.version p.cfg (L k)) len cur.toNat g).live
  word : ∀ q, hiW s'.1 q = hiW s.1 q ∧ loW s'.1 q = if cur.toNat ≤ q ∧ q < cur.toNat + len then fr p.version p.cfg (L q) else loW s.1 q

theorem lt10_alu {t : UInt8} (h : t - 1 < 6) : t < 10 := u8_all (P := fun t => t - 1 < 6 → t < 10) (by decide +kernel) _ h
theorem lt10_acc {t : UInt8} (h : t - 7 < 3) : t < 10 := u8_all (P := fun t => t - 7 < 3 → t < 10) (by decide +kernel) _ h

theorem fr_plain {ver : Version} {cfg : AgaveConfig} {lo : UInt64} (h : ¬ IrOpView.byte0 lo - 7 < 3)
    (h2 : ¬ (ver.manualStackFrameBump = true ∧ IrOpView.byte0 lo = 1 ∧ IrOpView.byte2 lo = 10)) : fr ver cfg lo = lo := by
  unfold fr
  dsimp only
  rw [ite_eq_right h, ite_eq_right]
  rintro ⟨a, b, c⟩
  rw [b] at c
  exact h2 ⟨a, b, c⟩

theorem fr_bump {ver : Version} {cfg : AgaveConfig} {lo : UInt64} (h1 : ver.manualStackFrameBump = true) (h2 : IrOpView.byte0 lo = 1) (h3 : IrOpView.byte2 lo = 10) :
    fr ver cfg lo = 20 := by
  unfold fr
  dsimp only
  rw [ite_eq_right (by rw [h2]; decide), ite_eq_left ⟨h1, h2, by rw [h2]; exact h3⟩]

/-- The base of an access. -/
def baseW (lo : UInt64) : UInt8 := if (IrOpView.byte0 lo == 7) = true then IrOpView.byte3 lo else IrOpView.byte2 lo

theorem fr_frame {ver : Version} {cfg : AgaveConfig} {lo : UInt64} (h : IrOpView.byte0 lo - 7 < 3) (hb : baseW lo = 10) (h1 : frameMin ver cfg ≤ fusedOff lo)
    (h2 : fusedOff lo ≤ negWidth (IrOpView.byte1 lo)) : fr ver cfg lo = IrOpView.packLo (IrOpView.byte0 lo + 14) (IrOpView.byte1 lo)
      (if (IrOpView.byte0 lo == 7) = true then IrOpView.byte2 lo else if (IrOpView.byte0 lo == 8) = true then IrOpView.byte3 lo else 0) 0 (IrOpView.half2 lo) 0 := by
  unfold fr; dsimp only
  exact (ite_eq_left h).trans (ite_eq_left ⟨hb, h1, h2⟩)

theorem fr_far {ver : Version} {cfg : AgaveConfig} {lo : UInt64} (h : IrOpView.byte0 lo - 7 < 3)
    (hn : ¬ (baseW lo = 10 ∧ frameMin ver cfg ≤ fusedOff lo ∧ fusedOff lo ≤ negWidth (IrOpView.byte1 lo))) : fr ver cfg lo = lo := by
  unfold fr; dsimp only
  exact (ite_eq_left h).trans (ite_eq_right hn)

/-- The register that an access gives a new value. -/
def goneW (lo : UInt64) : UInt32 := if (IrOpView.byte0 lo == 7) = true then ~~~((1 : UInt32) ◁ (IrOpView.byte2 lo).toUInt32) else 0xFFFFFFFF

theorem ev_acc {win10 : Bool} {lo : UInt64} (h : IrOpView.byte0 lo - 7 < 3) : evOf win10 lo =
    (if (decide (baseW lo < 10) || win10) = true then some (baseW lo, (IrOpView.half2 lo ^^^ 0x8000).toUInt32, (IrOpView.half2 lo ^^^ 0x8000).toUInt32 + (1 : UInt32) ◁ (IrOpView.byte1 lo).toUInt32) else none,
      goneW lo) := by
  unfold evOf; dsimp only; rw [ite_eq_left h]; rfl

theorem three_tags {t : UInt8} (h : t - 7 < 3) : t = 7 ∨ t = 8 ∨ t = 9 := u8_all (P := fun t => t - 7 < 3 → t = 7 ∨ t = 8 ∨ t = 9) (by decide +kernel) _ h

theorem ev_frame {win10 : Bool} {lo : UInt64} (h : IrOpView.byte0 lo - 7 < 3) : evOf win10 (IrOpView.packLo (IrOpView.byte0 lo + 14) (IrOpView.byte1 lo)
      (if (IrOpView.byte0 lo == 7) = true then IrOpView.byte2 lo else if (IrOpView.byte0 lo == 8) = true then IrOpView.byte3 lo else 0) 0 (IrOpView.half2 lo) 0) = (none, goneW lo) := by
  unfold evOf goneW
  simp only [IrOpView.byte0_packLo, IrOpView.byte2_packLo]
  rcases three_tags h with e | e | e <;> rw [e] <;> rfl

theorem Same.goneW {a : UInt16} {b : UInt32} (h : Same a b) {lo : UInt64} (hr : IrOpView.byte2 lo ≤ 10) :
    Same (a &&& ~~~(if (IrOpView.byte0 lo == 7) = true then bitOf (IrOpView.byte2 lo) else 0)) (b &&& QuickFront.goneW lo) := by
  unfold QuickFront.goneW
  split
  · exact h.gone _ hr
  · exact h.all

theorem ev_none {win10 : Bool} {lo : UInt64} (h : ¬ IrOpView.byte0 lo - 7 < 3) : (evOf win10 lo).1 = none := by
  unfold evOf; dsimp only; rw [ite_eq_right h]

theorem ev_alu {win10 : Bool} {lo : UInt64} (h : IrOpView.byte0 lo - 1 < 6) : evOf win10 lo = (none, ~~~((1 : UInt32) ◁ (IrOpView.byte2 lo).toUInt32)) := by
  have h7 : ¬ IrOpView.byte0 lo - 7 < 3 := u8_all (P := fun t => t - 1 < 6 → ¬ t - 7 < 3) (by decide +kernel) _ h
  unfold evOf; dsimp only
  rw [ite_eq_right h7, ite_eq_left (by rw [decide_eq_true h]; rfl)]

theorem ev_flow {win10 : Bool} {lo : UInt64} (h : IrOpView.byte0 lo - 10 < 9) :
    evOf win10 lo = (none, if IrOpView.byte0 lo - 11 < 4 then 0xFFFFFFFF else 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := u8_all (P := fun t => t - 10 < 9 → ¬ t - 7 < 3 ∧ (decide (t - 1 < 6) || t == 21) = false ∧ (t == 10 || decide (t - 15 < 4)) = !decide (t - 11 < 4) ∧
    (t == 20) = false ∧ (t == 29) = false) (by decide +kernel) _ h
  unfold evOf; dsimp only
  rw [ite_eq_right h1, h2, h3, h4.1, h4.2]
  by_cases c : IrOpView.byte0 lo - 11 < 4
  · rw [decide_eq_true c, ite_eq_left c]; rfl
  · rw [decide_eq_false c, ite_eq_right c]; rfl

theorem runs_one (win10 : Bool) (f : Nat → UInt64) (q : Nat) (g : Runs) : runsFrom win10 f 1 q g = g.step win10 q (f q) := rfl

theorem walk_step (W : Walk p mprot) (hmp : mprot = BitSet.empty 0) (h25 : (n W).toNat ≤ 2 ^ 25) {nb e cur : UInt32} (he : e ≤ (n W)) {live : UInt16} {t : ByteArray} {s : Lowered p mprot}
    {g : Runs} {L H : Nat → UInt64} {b0 : Nat} (ok : SlotsOk L H b0 e.toNat) (hcur : cur < e) (hb0 : b0 ≤ cur.toNat) (h0 : IrOpView.byte0 (L cur.toNat) ≠ 0)
    (T : MTab t g) (R : RunsOk b0 cur.toNat g) (S : Same live g.live) (hw : ∀ q, cur.toNat ≤ q → q < e.toNat → loW s.1 q = L q ∧ hiW s.1 q = H q) :
    ∃ len live' t' s' cur', 0 < len ∧ cur.toNat + len ≤ e.toNat ∧ (cur.toNat + len < e.toNat → IrOpView.byte0 (L (cur.toNat + len)) ≠ 0) ∧ Step W nb e cur he live t s g L len cur' live' t' s' := by
  have hlt := UInt32.lt_iff_toNat_lt.mp hcur
  have hen := UInt32.le_iff_toNat_le.mp he
  have hcn : cur < (n W) := UInt32.lt_of_lt_of_le hcur he
  have w := ok.word cur.toNat hb0 hlt
  obtain ⟨lo_eq, hi_eq⟩ := hw cur.toNat (Nat.le_refl _) hlt
  have slab : s.1.size = 16 * (n W).toNat := by rw [s.2.size, (size W), (nEq W)]
  obtain ⟨e0, -, e2, -, -, -⟩ := loW_bytes s.1 cur.toNat (by omega)
  have pos : (cur <<< 4).toNat = 16 * cur.toNat := u32_shl4_toNat (by omega)
  have c1 : (cur + 1 + 0).toNat = cur.toNat + 1 := by
    have : (cur + 1).toNat = cur.toNat + 1 := u32_add_toNat (by show cur.toNat + 1 < 2 ^ 32; omega)
    rw [UInt32.add_zero, this]
  have u0 : ∀ h, s.1.uget (cur <<< 4 + 0).toUSize h = IrOpView.byte0 (L cur.toNat) := fun h => by
    rw [uget_eq_get!, u32_toUSize_toNat, UInt32.add_zero, pos, e0, lo_eq]
  have u2 : ∀ h, s.1.uget (cur <<< 4 + 2).toUSize h = IrOpView.byte2 (L cur.toNat) := fun h => by
    rw [uget_eq_get!, u32_toUSize_toNat, u32_add_toNat (by rw [pos]; show _ + 2 < _; omega), pos]
    show s.1.get! (16 * cur.toNat + 2) = _
    rw [e2, lo_eq]
  have rl : baReadU64LE s.1 (cur <<< 4).toNat = L cur.toNat := by rw [pos]; exact lo_eq
  have np : testU32 (prot W) cur = false := by rw [(protEq W), hmp]; exact no_prot _
  have next : IrOpView.byte0 (L cur.toNat) ≠ 6 → cur.toNat + 1 < e.toNat → IrOpView.byte0 (L (cur.toNat + 1)) ≠ 0 := fun h6 h1 h => by
    have := (ok.half (cur.toNat + 1) (by omega) h1 h).2
    rw [Nat.add_sub_cancel] at this; exact h6 this
  -- the slab stays
  have stay : fr p.version p.cfg (L cur.toNat) = L cur.toNat → ∀ q, hiW s.1 q = hiW s.1 q ∧ loW s.1 q = if cur.toNat ≤ q ∧ q < cur.toNat + 1 then fr p.version p.cfg (L q) else loW s.1 q := by
    intro hf q
    refine ⟨rfl, ?_⟩
    split
    · obtain rfl : q = cur.toNat := by omega
      rw [hf, lo_eq]
    · rfl
  have wrote : ∀ {s' : Lowered p mprot}, Wrote s.1 s'.1 cur.toNat (fr p.version p.cfg (L cur.toNat)) →
      ∀ q, hiW s'.1 q = hiW s.1 q ∧ loW s'.1 q = if cur.toNat ≤ q ∧ q < cur.toNat + 1 then fr p.version p.cfg (L q) else loW s.1 q := by
    intro s' h q
    refine ⟨(h.2 q).2, ?_⟩
    rw [(h.2 q).1]
    by_cases c : q = cur.toNat
    · subst c; rw [ite_eq_left rfl, ite_eq_left ⟨by omega, by omega⟩]
    · rw [ite_eq_right c, ite_eq_right (by omega)]
  have unf := lowerLoop.eq_def W nb e cur he live t s
  rw [dite_eq_left hcur] at unf
  simp only [u0, u2, rl] at unf
  have okw : WordOk (loW s.1 cur.toNat) (hiW s.1 cur.toNat) := by rw [lo_eq, hi_eq]; exact w
  have psz := (size W)
  have pn := (nEq W)
  by_cases a : IrOpView.byte0 (L cur.toNat) - 1 < 6
  · rw [ite_eq_left a] at unf
    have a7 : ¬ IrOpView.byte0 (L cur.toNat) - 7 < 3 := u8_all (P := fun t => t - 1 < 6 → ¬ t - 7 < 3) (by decide +kernel) _ a
    split at unf
    · rename_i h
      have h' := h.2
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      obtain ⟨⟨h1, h2⟩, -⟩ := h'
      have hman := h.1
      rw [manEq W] at hman
      have f := fr_bump (cfg := p.cfg) hman h1 h2
      have ev : evOf (r10Win W) (fr p.version p.cfg (L cur.toNat)) = (none, 0x3FF) := by rw [f]; cases r10Win W <;> decide
      refine ⟨1, _, _, _, _, by omega, by omega, next (by rw [h1]; decide), ⟨unf, c1, ?_, ?_, wrote ?_⟩⟩
      · rw [runs_one, step_none ev]; exact T.and _
      · rw [runs_one, step_none ev, h2]; exact S.r10
      · rw [f]
        exact lowerBump_words psz _ s _ _ _ _ _ okw (by rw [lo_eq]; exact h1) (by rw [lo_eq]; exact h2)
    · rename_i h
      have f : fr p.version p.cfg (L cur.toNat) = L cur.toNat := fr_plain a7 fun ⟨x, y, z⟩ => h ⟨by rw [manEq W]; exact x, by rw [y, z, np]; rfl⟩
      have ev := (congrArg (evOf (r10Win W)) f).trans (ev_alu a)
      have sm := S.gone _ (w.regs (lt10_alu a)).1
      by_cases six : IrOpView.byte0 (L cur.toNat) = 6
      · rw [six, ite_eq_left (by decide)] at unf
        obtain ⟨x1, x2⟩ := ok.wide _ hb0 hlt six
        have c2 : (cur + 1 + 1).toNat = cur.toNat + 2 := by
          have : (cur + 1).toNat = cur.toNat + 1 := u32_add_toNat (by show cur.toNat + 1 < 2 ^ 32; omega)
          rw [u32_add_toNat (by rw [this]; show _ + 1 < _; omega), this]; rfl
        have f0 : fr p.version p.cfg (L (cur.toNat + 1)) = 0 := by rw [x2]; exact fr_plain (by decide) fun h => absurd h.2.1 (by decide)
        have ev0 : evOf (r10Win W) (fr p.version p.cfg (L (cur.toNat + 1))) = (none, 0xFFFFFFFF) := by rw [f0]; cases r10Win W <;> decide
        have two : runsFrom (r10Win W) (fun k => fr p.version p.cfg (L k)) 2 cur.toNat g =
            { { g with live := g.live &&& ~~~((1 : UInt32) ◁ (IrOpView.byte2 (L cur.toNat)).toUInt32) } with live := (g.live &&& ~~~((1 : UInt32) ◁ (IrOpView.byte2 (L cur.toNat)).toUInt32)) &&& 0xFFFFFFFF } := by
          show ((g.step _ _ _).step _ _ _) = _
          rw [step_none ev, step_none ev0]
        refine ⟨2, _, _, _, _, by omega, by omega, fun h2 h3 => ?_, ⟨unf, c2, ?_, ?_, fun q => ⟨rfl, ?_⟩⟩⟩
        · have := (ok.half (cur.toNat + 2) (by omega) h2 h3).2
          rw [show cur.toNat + 2 - 1 = cur.toNat + 1 by omega, x2] at this
          exact absurd this (by decide)
        · rw [two]; exact (T.and _).and _
        · rw [two]; exact sm.keep
        · split
          · by_cases c : q = cur.toNat
            · rw [c, f, lo_eq]
            · obtain rfl : q = cur.toNat + 1 := by omega
              rw [f0, (hw _ (by omega) (by omega)).1, x2]
          · rfl
      · rw [show (IrOpView.byte0 (L cur.toNat) == 6) = false from beq_eq_false_iff_ne.mpr six, ite_eq_right Bool.false_ne_true] at unf
        refine ⟨1, _, _, _, _, by omega, by omega, next six, ⟨unf, c1, ?_, ?_, stay f⟩⟩
        · rw [runs_one, step_none ev]; exact T.and _
        · rw [runs_one, step_none ev]; exact sm
  rw [ite_eq_right a] at unf
  by_cases b : IrOpView.byte0 (L cur.toNat) - 7 < 3
  · rw [ite_eq_left b] at unf
    have n6 : IrOpView.byte0 (L cur.toNat) ≠ 6 := by rcases three_tags b with e | e | e <;> rw [e] <;> decide
    have b10 : baseW (L cur.toNat) ≤ 10 := by unfold baseW; split <;> first | exact (w.regs (lt10_acc b)).2 | exact (w.regs (lt10_acc b)).1
    have sm := S.goneW (lo := L cur.toNat) (w.regs (lt10_acc b)).1
    by_cases h : Walk.framed W (baseW (L cur.toNat)) (L cur.toNat) cur = true
    · have unf := unf.trans (dite_eq_left h)
      have h' := h
      unfold Walk.framed at h'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h'
      have h1 : baseW (L cur.toNat) = 10 := eq_of_beq h1
      rw [leastEq W] at h2
      have f := fr_frame b h1 h2 h3
      have ev := (congrArg (evOf (r10Win W)) f).trans (ev_frame b)
      refine ⟨1, _, _, _, _, by omega, by omega, next n6, ⟨unf, c1, ?_, ?_, wrote ?_⟩⟩
      · rw [runs_one, step_none ev]; exact T.and _
      · rw [runs_one, step_none ev]; exact sm
      · have := lowerFrame_words psz s (cur <<< 4) cur.toNat pos (by omega) (by rw [hmp, ← testU32_eq]; exact no_prot _) (by
          rw [show baReadU64LE s.1 (16 * cur.toNat) = L cur.toNat from lo_eq]; exact inFrame_of_min h2 h3) okw (by rw [lo_eq]; exact b) (by rw [lo_eq]; exact h1)
        rw [f]
        simp only [lo_eq] at this
        exact this
    · have unf := unf.trans (dite_eq_right h)
      rw [show (if (IrOpView.byte0 (L cur.toNat) == 7) = true then IrOpView.byte3 (L cur.toNat) else IrOpView.byte2 (L cur.toNat)) = baseW (L cur.toNat) from rfl] at unf
      have far : ¬ (baseW (L cur.toNat) = 10 ∧ frameMin p.version p.cfg ≤ fusedOff (L cur.toNat) ∧ fusedOff (L cur.toNat) ≤ negWidth (IrOpView.byte1 (L cur.toNat))) := by
        rintro ⟨h1, h2, h3⟩
        apply h
        unfold Walk.framed
        rw [leastEq W, h1, decide_eq_true h2, decide_eq_true h3, np]; rfl
      have f := fr_far b far
      have ev := (congrArg (evOf (r10Win W)) f).trans (ev_acc b)
      have cond : ((decide (baseW (L cur.toNat) < 10) || baseW (L cur.toNat) == 10 && r10Win W) && !testU32 (prot W) cur) = (decide (baseW (L cur.toNat) < 10) || r10Win W) := by
        rw [np, Bool.not_false, Bool.and_true]
        by_cases c : baseW (L cur.toNat) < 10
        · rw [decide_eq_true c]; rfl
        · have : baseW (L cur.toNat) = 10 := by
            apply UInt8.toNat_inj.mp
            have h1 : (baseW (L cur.toNat)).toNat ≤ 10 := b10
            have h2 : ¬ (baseW (L cur.toNat)).toNat < 10 := c
            show _ = 10; omega
          rw [this]; rfl
      rw [cond] at unf
      by_cases c : (decide (baseW (L cur.toNat) < 10) || r10Win W) = true
      · rw [ite_eq_left c, S.isOpen _ b10] at unf
        rw [ite_eq_left c] at ev
        have hw4 := (w.acc b).1
        have rcd := record_tab (h := IrOpView.half2 (L cur.toNat)) T R (by omega) b10 hw4
        rw [show cur.toNat.toUInt32 = cur from UInt32.ofNat_toNat] at rcd
        refine ⟨1, _, _, _, _, by omega, by omega, next n6, ⟨unf, c1, ?_, ?_, stay f⟩⟩
        · rw [runs_one, step_some ev]; exact MTab.acc b10 rcd.1 rcd.2
        · rw [runs_one, step_some ev]; exact (S.add _ b10).goneW (w.regs (lt10_acc b)).1
      · rw [ite_eq_right c] at unf ev
        refine ⟨1, _, _, _, _, by omega, by omega, next n6, ⟨unf, c1, ?_, ?_, stay f⟩⟩
        · rw [runs_one, step_none ev]; exact T.and _
        · rw [runs_one, step_none ev]; exact sm
  rw [ite_eq_right b] at unf
  have d : IrOpView.byte0 (L cur.toNat) - 10 < 9 := by
    have := u8_all (P := fun t => t ≤ 18 → t ≠ 0 → ¬ t - 1 < 6 → ¬ t - 7 < 3 → t - 10 < 9) (by decide +kernel) (IrOpView.byte0 (L cur.toNat))
    exact this w.tag h0 a b
  rw [ite_eq_left d] at unf
  have f : fr p.version p.cfg (L cur.toNat) = L cur.toNat := fr_plain b fun h => by rw [h.2.1] at d; exact absurd d (by decide)
  have ev := (congrArg (evOf (r10Win W)) f).trans (ev_flow d)
  refine ⟨1, _, _, _, _, by omega, by omega, next (fun h => by rw [h] at d; exact absurd d (by decide)), ⟨unf, c1, ?_, ?_, stay f⟩⟩
  · rw [runs_one, step_none ev]; exact T.and _
  · rw [runs_one, step_none ev]
    dsimp only
    split
    · exact S.keep
    · exact Same.none _

/-- What the frame accesses leave to the windows is an access as it was. -/
theorem cand_acc {win10 : Bool} {ver : Version} {cfg : AgaveConfig} {lo : UInt64} (h : isCand win10 (fr ver cfg lo) = true) :
    fr ver cfg lo = lo ∧ IrOpView.byte0 lo - 7 < 3 := by
  by_cases a : IrOpView.byte0 lo - 7 < 3
  · refine ⟨?_, a⟩
    by_cases f : baseW lo = 10 ∧ frameMin ver cfg ≤ fusedOff lo ∧ fusedOff lo ≤ negWidth (IrOpView.byte1 lo)
    · rw [fr_frame a f.1 f.2.1 f.2.2] at h
      unfold isCand at h; rw [ev_frame a] at h; cases h
    · exact fr_far a f
  · unfold isCand at h
    by_cases f : ver.manualStackFrameBump = true ∧ IrOpView.byte0 lo = 1 ∧ IrOpView.byte2 lo = 10
    · rw [fr_bump f.1 f.2.1 f.2.2, ev_none (by decide)] at h; cases h
    · rw [fr_plain a f, ev_none a] at h; cases h

theorem ev_ok {win10 : Bool} {ver : Version} {cfg : AgaveConfig} {lo hi : UInt64} (w : WordOk lo hi) : EvOk win10 (fr ver cfg lo) := by
  intro b x y h
  obtain ⟨f, a⟩ := cand_acc (win10 := win10) (ver := ver) (cfg := cfg) (lo := lo) (by unfold isCand; rw [h]; rfl)
  rw [f, ev_acc a] at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; unfold baseW; split <;> first | exact (w.regs (lt10_acc a)).2 | exact (w.regs (lt10_acc a)).1
  · cases h

theorem walk_group (W : Walk p mprot) (hmp : mprot = BitSet.empty 0) (h25 : (n W).toNat ≤ 2 ^ 25) {nb e : UInt32} (he : e ≤ (n W)) {L H : Nat → UInt64} {b0 : Nat}
    (ok : SlotsOk L H b0 e.toNat) : ∀ len (cur : UInt32) (live : UInt16) (t : ByteArray) (s : Lowered p mprot) (g : Runs), e.toNat = cur.toNat + len → b0 ≤ cur.toNat →
      (cur.toNat < e.toNat → IrOpView.byte0 (L cur.toNat) ≠ 0) → MTab t g → RunsOk b0 cur.toNat g → Same live g.live →
      (∀ q, cur.toNat ≤ q → q < e.toNat → loW s.1 q = L q ∧ hiW s.1 q = H q) →
      ∃ live' t' s', lowerLoop W nb e cur he live t s = lowerLoop W nb e e he live' t' s' ∧ MTab t' (runsFrom (r10Win W) (fun k => fr p.version p.cfg (L k)) len cur.toNat g) ∧
        ∀ q, hiW s'.1 q = hiW s.1 q ∧ loW s'.1 q = if cur.toNat ≤ q ∧ q < e.toNat then fr p.version p.cfg (L q) else loW s.1 q := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro cur live t s g hl hb h0 T R S hw
    by_cases hc : cur < e
    · have hlt := UInt32.lt_iff_toNat_lt.mp hc
      obtain ⟨k, live1, t1, s1, cur1, k0, kl, kn, st⟩ := walk_step W hmp h25 (nb := nb) he ok hc hb (h0 hlt) T R S hw
      have R1 := RunsOk.from (win10 := r10Win W) (f := fun k => fr p.version p.cfg (L k)) k cur.toNat g R fun q h1 h2 => ev_ok (ok.word q (by omega) (by omega))
      have far := st.far
      rw [← far] at R1 kn
      obtain ⟨live2, t2, s2, e2, T2, w2⟩ := ih (len - k) (by omega) cur1 live1 t1 s1 _ (by omega) (by omega) kn st.tab R1 st.live fun q h1 h2 => by
        have := st.word q
        rw [this.1, this.2, ite_eq_right (by omega)]
        exact hw q (by omega) h2
      refine ⟨live2, t2, s2, st.eq.trans e2, ?_, fun q => ⟨(w2 q).1.trans (st.word q).1, ?_⟩⟩
      · rw [far] at T2
        rw [show len = k + (len - k) by omega, runsFrom_add]; exact T2
      · rw [(w2 q).2, (st.word q).2, far]
        by_cases c1 : cur.toNat ≤ q ∧ q < e.toNat
        · rw [ite_eq_left c1]
          by_cases c2 : cur.toNat + k ≤ q
          · rw [ite_eq_left ⟨c2, c1.2⟩]
          · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_right c1, ite_eq_right (by omega), ite_eq_right (by omega)]
    · have := mt UInt32.lt_iff_toNat_lt.mpr hc
      obtain rfl : cur = e := UInt32.toNat_inj.mp (by omega)
      obtain rfl : len = 0 := by omega
      exact ⟨live, t, s, rfl, T, fun q => ⟨rfl, by rw [ite_eq_right (by omega)]⟩⟩

theorem grouped_congr {win10 : Bool} {f f' : Nat → UInt64} {b e q : Nat} (h : ∀ k, b ≤ k → k < e → f k = f' k) (hq : b ≤ q ∧ q < e) :
    grouped win10 f b e q = grouped win10 f' b e q := by
  unfold grouped
  rw [winOf_congr (f' := f') fun k h1 h2 => by rw [h k h1 h2], h q hq.1 hq.2]

/-- **A group in main's walk.** The walk from its first slot is the walk from its end with an empty table and a slab in which the group is finished. -/
theorem lower_group (W : Walk p mprot) (hmp : mprot = BitSet.empty 0) (h25 : (n W).toNat ≤ 2 ^ 25) {nb b e : UInt32} (he : e ≤ (n W)) (hbe : b < e) {t : ByteArray} (ht : TabOk t)
    (s : Lowered p mprot) (ok : SlotsOk (loW s.1) (hiW s.1) b.toNat e.toNat) :
    ∃ t' s', TabOk t' ∧ lowerLoop W nb e b he 0 t s = lowerLoop W nb e e he 0 t' s' ∧ s'.1.size = s.1.size ∧ ∀ q, hiW s'.1 q = hiW s.1 q ∧
      loW s'.1 q = if b.toNat ≤ q ∧ q < e.toNat then grouped (r10Win W) (fun k => fr p.version p.cfg (loW s.1 k)) b.toNat e.toNat q else loW s.1 q := by
  have hlt := UInt32.lt_iff_toNat_lt.mp hbe
  have hen := UInt32.le_iff_toNat_le.mp he
  have hsz := fun s' : Lowered p mprot => (s'.2.size.trans s.2.size.symm : s'.1.size = s.1.size)
  obtain ⟨live, t1, s1, e1, T, w1⟩ := walk_group W hmp h25 (nb := nb) he ok (e.toNat - b.toNat) b 0 t s {} (by omega) (Nat.le_refl _)
    (fun _ h => by have := (ok.half b.toNat (Nat.le_refl _) hlt h).1; omega) ht.tab (RunsOk.empty _) (fun i _ => by show (0#16).getLsbD i = (0#32).getLsbD i; simp) fun _ _ _ => ⟨rfl, rfl⟩
  -- the words of the slab after the walk
  have in1 : ∀ k, b.toNat ≤ k → k < e.toNat → fr p.version p.cfg (loW s.1 k) = loW s1.1 k := fun k h1 h2 => by rw [(w1 k).2, ite_eq_left ⟨h1, h2⟩]
  rw [show runsFrom (r10Win W) (fun k => fr p.version p.cfg (loW s.1 k)) (e.toNat - b.toNat) b.toNat {} = runsOf (r10Win W) (loW s1.1) b.toNat e.toNat from
    runsFrom_congr _ _ _ _ _ _ fun k h1 h2 => by rw [in1 k h1 (by omega)]] at T
  have ev : ∀ k, b.toNat ≤ k → k < e.toNat → EvOk (r10Win W) (loW s1.1 k) := fun k h1 h2 => by rw [← in1 k h1 h2]; exact ev_ok (ok.word k h1 h2)
  have R : RunsOk b.toNat e.toNat (runsOf (r10Win W) (loW s1.1) b.toNat e.toNat) := by
    have := RunsOk.from (win10 := r10Win W) (f := loW s1.1) (e.toNat - b.toNat) b.toNat {} (RunsOk.empty _) fun k h1 h2 => ev k h1 (by omega)
    rwa [show b.toNat + (e.toNat - b.toNat) = e.toNat by omega] at this
  have mem := fun x => runsFrom_mem (r10Win W) (loW s1.1) x (e.toNat - b.toNat) b.toNat {}
  have fin := fun out : Nat → UInt64 => grouped_of (win10 := r10Win W) (f := loW s1.1) (out := out) (Nat.le_of_lt hlt) ev (runsOf (r10Win W) (loW s1.1) b.toNat e.toNat) rfl
  rw [show runsFrom (r10Win W) (loW s1.1) (e.toNat - b.toNat) b.toNat {} = runsOf (r10Win W) (loW s1.1) b.toNat e.toNat from rfl] at mem
  generalize runsOf (r10Win W) (loW s1.1) b.toNat e.toNat = G at T R mem fin
  have few := R.few
  have le := R.le
  have finish : ∀ s2 : Lowered p mprot, (∀ q, hiW s2.1 q = hiW s1.1 q) →
      (∀ j, j < G.cands.size → loW s2.1 G.cands[j]!.1 = winLo (loW s1.1 G.cands[j]!.1) (addOf (winsOf G)[G.cands[j]!.2]! G.runs[G.cands[j]!.2]!.lo)) →
      (∀ q, (∀ j, j < G.cands.size → G.cands[j]!.1 ≠ q) → loW s2.1 q = loW s1.1 q) → ∀ q, hiW s2.1 q = hiW s.1 q ∧
      loW s2.1 q = if b.toNat ≤ q ∧ q < e.toNat then grouped (r10Win W) (fun k => fr p.version p.cfg (loW s.1 k)) b.toNat e.toNat q else loW s.1 q := by
    intro s2 h1 h2 h3 q
    refine ⟨(h1 q).trans (w1 q).1, ?_⟩
    rw [fin _ h2 h3 q]
    by_cases c : b.toNat ≤ q ∧ q < e.toNat
    · rw [ite_eq_left c, ite_eq_left c]
      exact (grouped_congr in1 c).symm
    · rw [ite_eq_right c, ite_eq_right c, (w1 q).2, ite_eq_right c]
  have u1 := lowerLoop.eq_def W nb e e he live t1 s1
  rw [dite_eq_right (UInt32.lt_irrefl e)] at u1
  dsimp only at u1
  have nc : rd t1 4 = G.cands.size.toUInt32 := (r32_c (k := 1) rfl).trans T.cands
  have nr : rd t1 0 = G.runs.size.toUInt32 := (r32_c (k := 0) rfl).trans T.runs
  by_cases z : G.cands.size = 0
  · -- no access may use a window
    have f : (rd t1 4 != 0) = false := by rw [nc, z]; rfl
    have u2 := lowerLoop.eq_def W nb e e he 0 t1 s1
    rw [dite_eq_right (UInt32.lt_irrefl e)] at u2
    dsimp only at u2
    refine ⟨t1, s1, ⟨by rw [T.runs, show G.runs.size = 0 by omega]; rfl, by rw [T.cands, z]; rfl, T.size.elim (fun h => .inl h.1) fun h => .inr h.1⟩, e1.trans (u1.trans u2.symm), hsz s1,
      finish s1 (fun _ => rfl) (fun j hj => by omega) fun _ _ => rfl⟩
  · have f : (rd t1 4 != 0) = true := by
      rw [nc, bne_iff_ne]; intro h
      have := congrArg UInt32.toNat h
      rw [toU32 (by omega)] at this; exact z this
    simp only [f, ↓reduceIte] at u1
    have room : 2112 ≤ t1.size ∧ 64 + 32 * G.cands.size ≤ t1.size := T.size.resolve_left fun h => z h.2
    obtain ⟨t2, a1, a2, a3, a4⟩ := assign_main (runs := G.runs) (rd t1 0) nr G.runs.size 0 noRun noRun none none t1 (by omega) rfl rfl
      ⟨by omega, by omega, fun i hi => by
        obtain ⟨d0, d1, d2, d3, d4⟩ := T.run i hi
        have := R.run i hi
        exact ⟨d0, d1, d4, by omega, by omega, by omega⟩, R.first⟩
    have a1 : assignWindows (rd t1 0) 0 noRun noRun t1 = t2 := a1
    simp only [a1] at u1
    have c1 : rd t2 4 = G.cands.size.toUInt32 := by
      have : rd t2 4 = cell t2 1 := r32_c (k := 1) rfl
      rw [this, a4 1 fun j _ _ => by omega, T.cands]
    have acc : ∀ j, 0 ≤ j → j < G.cands.size → AccOk (loW s1.1 G.cands[j]!.1) (hiW s1.1 G.cands[j]!.1) := by
      intro j _ hj
      have hc := R.cand j hj
      have m := (mem G.cands[j]!.1).mp ⟨G.cands[j]!, by rw [getElem!_pos G.cands j hj]; exact Array.getElem_mem hj, rfl⟩
      have m : isCand (r10Win W) (loW s1.1 G.cands[j]!.1) = true := m.elim (fun ⟨_, h, _⟩ => absurd h (Array.not_mem_empty _)) fun h => h.2.2
      rw [← in1 _ hc.1 hc.2.1] at m ⊢
      obtain ⟨f1, f2⟩ := cand_acc m
      rw [f1, (w1 _).1]
      exact ⟨ok.word _ hc.1 hc.2.1, f2, ok.imm3 _ hc.1 hc.2.1⟩
    have rw' := rewrite_main (size W) (n W) (nEq W) (small W) (prot W) (protEq W) hmp R hen h25
      (fun i hi => by rw [a4 _ fun j _ _ => by omega, a4 _ fun j _ _ => by omega]; exact T.cand i hi)
      (fun i hi => ⟨by rw [a4 _ fun j _ _ => by omega]; exact (T.run i hi).2.2.1, by have := a3 i (Nat.zero_le _) hi; rwa [Nat.sub_zero] at this⟩) G.cands.size 0 s1 (by omega) acc
    dsimp only at rw'
    rw [← c1, show (0 : Nat).toUInt32 = 0 from rfl] at rw'
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = rewriteCandidates mprot (prot W) (protEq W) (size W) (n W) (nEq W) (small W) t2 (rd t2 4) 0 s1 := ⟨_, rfl⟩
    rw [← hs2] at rw'
    simp only [← hs2] at u1
    have w64c := cell_w64 t2 0
    have t3 : TabOk (baWriteU64LE t2 0 0) := by
      have h0 := w64c 0 0 (by omega)
      have h1 := w64c 1 0 (by omega)
      exact ⟨h0, h1, .inr (by rw [baWriteU64LE_size]; omega)⟩
    have u2 := lowerLoop.eq_def W nb e e he 0 (baWriteU64LE t2 0 0) s2
    rw [dite_eq_right (UInt32.lt_irrefl e)] at u2
    have f3 : (rd (baWriteU64LE t2 0 0) 4 != 0) = false := by
      have : rd (baWriteU64LE t2 0 0) 4 = cell (baWriteU64LE t2 0 0) 1 := r32_c (k := 1) rfl
      rw [this, t3.2.1]; rfl
    dsimp only at u2
    simp only [f3, Bool.false_eq_true, ↓reduceIte] at u2
    exact ⟨_, s2, t3, e1.trans (u1.trans u2.symm), hsz s2, finish s2 rw'.1 (fun j hj => rw'.2.1 j (Nat.zero_le _) hj) fun q hq => rw'.2.2 q fun j _ hj => hq j hj⟩

#trjitt_verify_axioms lower_group

end Trjitt.Ir.QuickFront
